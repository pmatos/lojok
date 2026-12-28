#!/usr/bin/env python3
"""Look for files on which lojok and Lean's own checker disagree.

    scripts/hunt.py [--seconds S] [--seed N] [--net NAME ...] [--jobs N]
                    [--checker PATH] [--variant "NAME=ENV... [PATH] [ARGS]" ...]
                    [--out DIR] [SEEDS ...]
    scripts/hunt.py --replay NET:SEED:NUMBER [--out DIR]

It makes new files out of the test files in SEEDS (default: tests/, and the
arena's tests if there is a checkout) with the nets in scripts/hunt_nets.py.
Lean's kernel judges each one, in the version that the file's format asks for,
and lojok must agree. A wrong accept, a wrong reject, a decline, a crash and a
timeout are all differences. Each kind of difference is cut down to a small
file in DIR (default: build/hunt), with a line that says how to make it again.

Each --variant checks a share of the files a second time in another way, such
as `--variant "threads -j 4"` or `--variant "small build/lojok-small"`.

Exits 1 if there is a difference that docs/m8-hunting.md does not explain, or a
fault in the hunt itself."""
import argparse
import collections
import ctypes
import json
import multiprocessing
import os
import pathlib
import queue
import random
import re
import select
import shlex
import subprocess
import sys
import tempfile
import time
import traceback

import hunt_nets
from hunt_model import Style, Unreadable, parse, write

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import diff_oracle

STATUS = {0: "accepted", 1: "rejected", 2: "declined"}
LARGEST = 48000     # bytes of a seed
STUCK = 300         # seconds after the end in which a worker must finish its file
SLOW = 10           # seconds that lojok has for a file that Lean judges in one
# Differences that docs/m8-hunting.md explains: lojok's verdict, its message
EXPLAINED = (
    ("declined", r"reference to a later declaration|used before the quotient is checked", "order"),
    ("declined", r"metadata in an inductive type", "metadata"),
    ("declined", r"may nest one type under binders with different names", "binder names"),
    ("declined", r"generated constant|quotient constant the export lacks", "missing"),
    ("declined", r"export format \S+ is newer than", "newer format"),
    ("declined", r"literal before the constants", "early literal"),
    ("declined", r"constructor's type has loose bound variables", "loose variables"),
    ("declined", r"quotient declaration with an unexpected name|unsafe declaration has the name of a quotient", "quotient names"),
    ("declined", r"duplicate key in the first line", "unclear header"),
    ("rejected", r"\b(literal|prelude|built-in|native)", "own names"),
)


LOOP = """
partial def judgeAll (input output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let code ← try checkExport [line.trimAscii.toString] false
    catch e => do IO.println (toString e); pure 1
  output.putStrLn s!"%s{code}"
  output.flush
  judgeAll input output

def main : IO Unit := do judgeAll (← IO.getStdin) (← IO.getStdout)
"""
END = "=== verdict "


def build_oracle(toolchain, out):
    """A leanchecker that judges one file after another, made from the
    toolchain's own source: only its main function is another one. It needs
    1 ms for a small file, where a new process takes 40."""
    exe = out / ("leanchecker-" + toolchain.split("---")[-1].replace(".", "_"))
    if exe.exists():
        return exe
    home = diff_oracle.TOOLCHAINS / toolchain
    if not home.exists():
        sys.exit("missing toolchain; run: elan toolchain install " + toolchain.replace("---", ":").replace("--", "/"))
    source, n = re.subn(r"^/--(?:(?!-/).)*-/\n(unsafe )?def main .*", lambda m: LOOP % END,
                        (home / "src" / "lean" / "LeanChecker.lean").read_text(), flags=re.S | re.M)
    if n != 1:
        sys.exit("cannot find the main function of leanchecker in " + toolchain)
    lean, c, new = exe.with_suffix(".lean"), exe.with_suffix(".c"), exe.with_suffix(".new")
    lean.write_text(source)
    subprocess.run([home / "bin" / "lean", "-c", c.name, lean.name], check=True, cwd=out)
    subprocess.run([home / "bin" / "leanc", "-O2", "-o", new.name, c.name, *(["-lLake"] if "import Lake" in source else [])], check=True, cwd=out)
    new.rename(exe)
    return exe


class Oracle:
    """Lean's kernel in a process that stays, for one toolchain."""

    def __init__(self, exe, toolchain):
        self.exe, self.toolchain, self.p = exe, toolchain, None

    def ask(self, path, timeout=5):
        if self.p is None:
            self.p = subprocess.Popen([self.exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, bufsize=0)
        self.p.stdin.write(str(path).encode() + b"\n")
        text, end = b"", time.monotonic() + timeout
        while True:
            left = end - time.monotonic()
            if left <= 0 or not select.select([self.p.stdout], [], [], left)[0]:
                self.close()
                return "timeout", ""
            more = os.read(self.p.stdout.fileno(), 65536)
            if not more:
                # the kernel stopped the process: only its exit code counts
                self.close()
                return self.official(path), "leanchecker stopped"
            text += more
            at = text.rfind(END.encode())
            if at >= 0 and text.endswith(b"\n"):
                why = text[:at].decode(errors="replace").strip().replace("\n", " ")
                return STATUS.get(int(text[at + len(END):]), "?"), re.sub(r"^.*?rejects the solution: ", "", why)

    def official(self, path):
        return diff_oracle.run([str(diff_oracle.leanchecker(self.toolchain)), "--from-export", str(path)], 20)

    def close(self):
        if self.p:
            self.p.kill()
            self.p.wait()
            self.p = None


class Seeds:
    """The files to start from, in groups that count alike, whatever their
    size: the files of a directory, and those with a feature that few have.
    Most seeds are files that Lean accepts, as a change to one it rejects is
    mostly rejected for the old reason."""

    FEATURES = {
        "nested": rb'"numNested":[1-9]', "mutual": rb'"numNested".*"numNested"', "indexed": rb'"numIndices":[1-9]', "k": rb'"k":true',
        "rec": rb'"isRec":true', "quot": rb'^\{"quot"', "opaque": rb'^\{"opaque"', "mdata": rb'"mdata"', "proj": rb'"proj"',
        "let": rb'"letE"', "nat": rb'"natVal"', "str": rb'"strVal"', "unsafe": rb'"isUnsafe":true|"unsafe"|"partial"',
        "imax": rb'"imax"', "3.1": rb'"version":"3\.1', "hints": rb'"regular":[1-9]|"hints":"opaque"'}

    def __init__(self, files):
        self.models, self.used = {}, []
        self.good, self.all = {}, {}
        for f in files:
            yaml, text = f.with_suffix(".yaml"), f.read_bytes()
            good = yaml.exists() and re.search(r"^outcome:\s*accept", yaml.read_text(), re.M)
            for group in [str(f.parent)] + [k for k, r in self.FEATURES.items() if re.search(r, text, re.M)]:
                self.all.setdefault(group, []).append(f)
                if good:
                    self.good.setdefault(group, []).append(f)
        self.good = self.good or self.all

    def pick(self, rng):
        groups = self.good if rng.random() < .85 else self.all
        f = rng.choice(groups[rng.choice(sorted(groups))])
        self.used.append(f)
        return f

    def text(self, rng):
        return self.pick(rng).read_bytes()

    def model(self, rng):
        f = self.pick(rng)
        if f not in self.models:
            try:
                self.models[f] = parse(f.read_bytes())
            except Unreadable:
                self.models[f] = None
        m = self.models[f]
        if m is None:
            return None
        m = m.copy()
        if rng.random() < .08:
            hunt_nets.leave_order(m, rng)
        return m


class Way:
    """One way to run lojok: a binary, arguments and settings."""

    def __init__(self, name, words, checker):
        self.name, self.env, self.args, self.exe = name, dict(os.environ, MODULAR_THREAD_BUSY_WAIT_US="0"), [], checker
        for w in words:
            if re.match(r"[A-Z_0-9]+=", w):
                self.env.update([w.split("=", 1)])
            elif os.path.exists(w):
                self.exe = os.path.abspath(w)
            else:
                self.args.append(w)

    def run(self, path, timeout=SLOW):
        try:
            p = subprocess.run([self.exe, *self.args, path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=self.env, timeout=timeout)
        except subprocess.TimeoutExpired:
            return "timeout", ""
        lines = p.stdout.decode(errors="replace").strip().splitlines()
        return STATUS.get(p.returncode, "error(%d)" % p.returncode), lines[-1] if lines else ""


class Hunter:
    def __init__(self, a, ways, oracles, files, work):
        self.a, self.ways, self.seeds, self.work = a, ways, Seeds(files), work
        self.oracles = {t: Oracle(e, t) for t, e in oracles.items()}
        self.path = work / "case.ndjson"
        self.digests = set(re.findall(r'"([0-9a-f]{64})"', "".join(f.read_text() for f in (ROOT / "lojok").glob("prelude*.mojo"))))

    def judge(self, text, way, path=None):
        path = path or self.path
        path.write_bytes(text)
        first = diff_oracle.oracle_for(path)
        lean, why = self.oracles[first].ask(path)
        if lean not in ("accepted", "rejected"):
            return None
        ours, message = way.run(path)
        if ours == "error(-9)":
            # killed for lack of memory, perhaps because of the others
            ours, message = way.run(path)
        if lean != ours and diff_oracle.format_of(text.split(b"\n", 1)[0]) is None:
            # The header does not say which of the two versions is meant.
            for name, o in self.oracles.items():
                if name != first and o.ask(path)[0] == ours:
                    return ours, ours, why, message
        return lean, ours, why, message

    def make(self, net, seed, number):
        rng = random.Random("%s:%s:%s" % (net, seed, number))
        self.seeds.used = []
        try:
            return hunt_nets.NETS[net](rng, self.seeds)
        except (Unreadable, RecursionError):
            return None

    def explained(self, text, lean, ours, way, why, message):
        """The reason why a difference is no fault, if there is a known one."""
        for f in self.seeds.used:
            r = self.judge(f.read_bytes(), way, self.work / "seed.ndjson")
            if r and r[:2] == (lean, ours):
                return "seed"
        if ours == "rejected" and lean == "accepted":
            try:
                if wide(parse(text).decls):
                    return "wide counts"
            except Unreadable:
                pass
        if ours == "timeout":
            return self.why_slow(text, lean, way, why)
        if ours == "declined" and "reduce too deeply" in message:
            if "deep recursion" in why:
                return "deep in Lean too"
            if self.own_definitions(text):
                return "own names"
        reason = self.known(ours, message)
        if reason is None:
            # Lean computes by name, lojok only if the definition is Lean's.
            # So Lean must agree with lojok once these names are others.
            try:
                m = parse(text)
                if hunt_nets.own_names(m) and self.lean(write(m)) == ours:
                    reason = "own names"
            except (Unreadable, RecursionError):
                pass
        return reason

    def own_definitions(self, text):
        """Whether lojok computes some operation by its definition, step by
        step, because the file does not have Lean's own definition of it."""
        path = self.work / "other.ndjson"
        path.write_bytes(text)
        p = subprocess.run([self.ways[0].exe, "--prelude-digests", path], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=SLOW)
        found = re.findall(r"^\S+ ([0-9a-f]{64})$", p.stdout.decode(errors="replace"), re.M)
        return any(d not in self.digests for d in found)

    def why_slow(self, text, lean, way, why):
        """lojok computes natively only with Lean's own definitions, and goes
        on after a declaration that it leaves undecided. Otherwise it may be
        slow, as long as its verdict is right in the end. Lean goes through a
        file in another order and stops at the first fault, so it may not have
        seen the declaration that takes long."""
        if self.own_definitions(text):
            return "own names"
        path = self.work / "other.ndjson"
        try:
            m = parse(text)
            if hunt_nets.uses_later(m):
                return "order"
            while lean == "rejected":
                at = re.search(r"while replaying declaration '(.*?)':", why)
                left = [d for d in m.decls if at and m.show_name(d[1].get("name", 0)) != at.group(1)]
                if len(left) in (0, len(m.decls)):
                    break
                m.decls = left
                path.write_bytes(write(m))
                verdict, why = self.oracles[diff_oracle.oracle_for(path)].ask(path)
                if verdict == "timeout":
                    return "slow in Lean too"
                if verdict != "rejected":
                    break
            path.write_bytes(text)
        except (Unreadable, RecursionError):
            pass
        # it may also have been killed for lack of memory, see judge
        for _ in range(2):
            ours, message = way.run(path, 6 * SLOW)
            if ours == lean:
                return "slow"
            if ours == "declined":
                return self.known(ours, message)
        return None

    def known(self, ours, message):
        return next((why for o, m, why in EXPLAINED if o == ours and re.search(m, message)), None)

    def lean(self, text):
        path = self.work / "other.ndjson"
        path.write_bytes(text)
        return self.oracles[diff_oracle.oracle_for(path)].ask(path)[0]

    def smaller(self, text, lean, ours, message, way):
        if ours == "timeout":
            return text
        kind = shape(message)
        path = self.work / "cut.ndjson"

        def still(m):
            r = self.judge(write(m), way, path)
            return r is not None and r[:2] == (lean, ours) and shape(r[3]) == kind
        try:
            m = parse(text)
            if still(m):
                return write(hunt_nets.cut(m, still, 6))
        except (Unreadable, RecursionError):
            pass
        return text


def wide(x):
    """Whether a record has a number that Lean cuts to 32 bits."""
    if isinstance(x, (list, tuple)):
        return any(wide(y) for y in x)
    return any(wide(y) for y in x.values()) if isinstance(x, dict) else type(x) is int and x >= 1 << 32


def shape(message):
    """A message without the names and numbers in it."""
    if re.search(r"_start \(|\bclone3? ", message):
        return "a crash"
    message = re.sub(r"'[^']*'|`[^`]*`|\d+|\S+\.rec\b|[\w.«»\[\]]*(Hunt|Claim|Other)[\w.]*", "#", message)
    return re.sub(r"\S*[^\x20-\x7e]\S*", "#", message)[:120]


def work(k, a, ways, oracles, files, out, results):
    with tempfile.TemporaryDirectory(prefix="worker-", dir=out) as w:
        hunt(k, a, ways, Hunter(a, ways, oracles, files, pathlib.Path(w)), results)


def one_case(case, a, ways, h, count, start, results):
    net = a.net[case % len(a.net)]
    text = h.make(net, a.seed, case)
    if text is None:
        count[net, "none"] += 1
        return
    used = [ways[0]] + ([ways[1 + case // len(a.net) % (len(ways) - 1)]] if len(ways) > 1 and case % 5 == 0 else [])
    for way in used:
        r = h.judge(text, way)
        if r is None:
            count[net, "unjudged"] += 1
            break
        lean, ours, why, message = r
        count[net, lean] += way is ways[0]
        if lean == ours:
            continue
        seeds = [str(f) for f in h.seeds.used]
        reason = h.explained(text, lean, ours, way, why, message)
        if reason == "seed":
            count[net, "as its seed"] += 1
            continue
        # lojok gives no reason when it accepts, Lean does
        about = message if ours != "accepted" else re.split(r" has type|\s{3}| for ", re.sub(r"^while replaying.*?: \(kernel\) ", "", why))[0]
        key = (lean, ours, shape(about), reason or "")
        results.put(("found", key, dict(net=net, number=case, way=way.name, lean=lean, ours=ours, why=why, message=message, after=time.monotonic() - start,
                                        reason=reason, seeds=seeds, text=text)))
        break


def hunt(k, a, ways, h, results):
    count = collections.Counter()
    start = time.monotonic()
    end, number, limit = start + a.seconds, k, a.count or 1 << 60
    while time.monotonic() < end and number < limit:
        case, number = number, number + a.jobs
        try:
            one_case(case, a, ways, h, count, start, results)
        except Exception:
            # a fault of the hunt itself must not end it, nor go unseen
            results.put(("broken", "%s:%s:%d" % (a.net[case % len(a.net)], a.seed, case), traceback.format_exc()))
            for o in h.oracles.values():
                o.close()
    for o in h.oracles.values():
        o.close()
    results.put(("done", k, count))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--checker", default=str(ROOT / "build" / "lojok"))
    ap.add_argument("--seconds", type=float, default=60)
    ap.add_argument("--count", type=int, help="stop after so many files, whatever the time")
    ap.add_argument("--seed", default="0")
    ap.add_argument("--net", action="append", choices=list(hunt_nets.NETS))
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--variant", action="append", default=[])
    ap.add_argument("--keep", type=int, default=2, help="how many files to cut down for each kind of difference")
    ap.add_argument("--replay", metavar="NET:SEED:NUMBER")
    ap.add_argument("--out", type=pathlib.Path, default=ROOT / "build" / "hunt")
    ap.add_argument("seeds", nargs="*", type=pathlib.Path)
    a = ap.parse_args()
    a.net = a.net or list(hunt_nets.NETS)
    if os.path.exists("/proc/self/oom_score_adj"):
        # some files take 10 GB, and a machine that runs out should stop those
        pathlib.Path("/proc/self/oom_score_adj").write_text("800")
    sys.setrecursionlimit(20000)
    # Without this every run of lojok clears 400 MB of large pages for its
    # tables, which takes most of the time on a small file.
    ctypes.CDLL(None).prctl(41, 1, 0, 0, 0)
    a.out.mkdir(parents=True, exist_ok=True)
    arena = pathlib.Path(os.environ.get("LOJOK_ARENA", pathlib.Path.home() / "dev" / "lean-kernel-arena")) / "tests"
    roots = a.seeds or [ROOT / "tests", *([arena] if arena.is_dir() else [])]
    files = [f for r in roots for f in (sorted(r.rglob("*.ndjson")) if r.is_dir() else [r]) if f.stat().st_size <= LARGEST]
    oracles = {t: build_oracle(t, ROOT / "build") for t in (diff_oracle.ORACLE_31, diff_oracle.ORACLE_32)}
    checker = os.path.abspath(a.checker)
    ways = [Way("plain", [], checker)] + [Way(v.split()[0], shlex.split(v)[1:], checker) for v in a.variant]

    if a.replay:
        net, a.seed, number = a.replay.split(":")
        h = Hunter(a, ways, oracles, files, a.out)
        text = h.make(net, a.seed, int(number))
        print("made from", *h.seeds.used)
        for way in ways:
            print(way.name, h.judge(text, way))
        print(h.path)
        return

    print("%d seeds, seed %s, nets %s, ways %s" % (len(files), a.seed, " ".join(a.net), " ".join(w.name for w in ways)), flush=True)
    results = multiprocessing.Queue()
    pool = [multiprocessing.Process(target=work, args=(k, a, ways, oracles, files, a.out, results)) for k in range(a.jobs)]
    start = time.monotonic()
    for p in pool:
        p.start()
    count, kinds, left = collections.Counter(), collections.defaultdict(list), len(pool)
    broken = []
    while left:
        try:
            what, key, x = results.get(timeout=5)
        except queue.Empty:
            # a worker that was killed says nothing, and one can be stuck
            if sum(bool(p.exitcode) for p in pool) >= left or time.monotonic() > start + a.seconds + STUCK:
                broken.append(("a worker", "%s\n" % [p.exitcode for p in pool]))
                break
            continue
        if what == "done":
            count += x
            left -= 1
        elif what == "broken":
            broken.append((key, x))
        else:
            kinds[key].append(x)
    took = time.monotonic() - start
    for p in pool:
        if left:
            p.terminate()
        p.join()
    for net in a.net:
        c = {k[1]: v for k, v in count.items() if k[0] == net}
        print("%-8s %6d files: Lean accepts %d, rejects %d; not judged %d, nothing made %d, as the seed %d" % (
            net, c.get("accepted", 0) + c.get("rejected", 0), c.get("accepted", 0), c.get("rejected", 0),
            c.get("unjudged", 0), c.get("none", 0), c.get("as its seed", 0)))
    total = sum(v for k, v in count.items() if k[1] in ("accepted", "rejected"))
    print("%d files in %.0f s, %d kinds of differences" % (total, took, len(kinds)), flush=True)
    bad = report(a, ways, oracles, files, kinds)
    if broken:
        print("\nTHE HUNT ITSELF FAILED, %d times: %s\n%s" % (len(broken), " ".join(where for where, _ in broken[:10]), broken[0][1]))
    sys.exit(1 if bad or broken else 0)


def report(a, ways, oracles, files, kinds):
    h = Hunter(a, ways, oracles, files, a.out)
    by_name, bad = {w.name: w for w in ways}, 0
    order = {("rejected", "accepted"): 0, ("accepted", "rejected"): 1}
    for n, (key, cases) in enumerate(sorted(kinds.items(), key=lambda x: (bool(x[0][3]), order.get(x[0][:2], 2), -len(x[1])))):
        lean, ours, message, reason = key
        bad += not reason
        title = "WRONG ACCEPT" if key[:2] == ("rejected", "accepted") else "WRONG REJECT" if key[:2] == ("accepted", "rejected") else ours.upper()
        print("\n%s%s, %d times, first after %.0f s: Lean %s, lojok %s %s" % (title, " (explained: %s)" % reason if reason else "", len(cases), min(c["after"] for c in cases), lean, ours, message))
        for i, c in enumerate(sorted(cases, key=lambda c: len(c["text"]))[:1 if reason else a.keep]):
            text = c["text"] if reason else h.smaller(c["text"], lean, ours, c["message"], by_name[c["way"]])
            path = a.out / ("%s-%d-%d.ndjson" % (title.lower().replace(" ", "-"), n, i))
            path.write_bytes(text)
            official = h.oracles[diff_oracle.oracle_for(path)].official(path)
            path.with_suffix(".txt").write_text(
                "leanchecker: %s (%s)\nlojok: %s (%s), run as %s\nmade by --replay %s:%s:%d\nfrom %s\n" % (
                    official, c["why"], ours, c["message"], c["way"], c["net"], a.seed, c["number"], " ".join(c["seeds"])))
            print("  %s (%d lines), %s:%s:%d as %s; leanchecker itself: %s; %s" % (
                path, text.count(b"\n"), c["net"], a.seed, c["number"], c["way"], official, c["why"][:160]))
            if not reason and len(text) < 4000:
                print("\n".join("    " + l for l in text.decode(errors="backslashreplace").splitlines()))
            sys.stdout.flush()
    return bad


if __name__ == "__main__":
    main()
