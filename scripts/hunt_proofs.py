#!/usr/bin/env python3
"""Look for changed real proofs on which lojok and Lean's kernel disagree.

    scripts/hunt_proofs.py [--seconds S] [--seed N] [--jobs N] [--checker PATH]
                           [--variant "NAME ENV=... [PATH] [ARGS]" ...] [--out DIR]

scripts/hunt_proofs.lean takes theorems and definitions of Lean's own library,
changes one thing in each and asks Lean's kernel about the result. lojok then
checks all of them in one file and has to fail exactly the same ones. The files
of scripts/hunt.py are small and strange; these are the terms of real proofs.

Each batch comes from one part of the library, in one of the two Lean versions
that lojok follows. Exits 1 if there is a difference, and leaves each one in DIR
(default: build/hunt-proofs) as a file with that declaration alone."""
import argparse
import collections
import concurrent.futures
import os
import pathlib
import random
import re
import shlex
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import diff_oracle
from hunt import Way

BATCH = 400


def build(toolchain, out):
    """The program that changes proofs, compiled with that toolchain."""
    home = diff_oracle.TOOLCHAINS / toolchain
    if not home.exists():
        sys.exit("missing toolchain; run: elan toolchain install " + toolchain.replace("---", ":").replace("--", "/"))
    exe = out / ("hunt-proofs-" + toolchain.split("---")[-1].replace(".", "_"))
    source = ROOT / "scripts" / "hunt_proofs.lean"
    if not exe.exists() or exe.stat().st_mtime < source.stat().st_mtime:
        lean, c, new = exe.with_suffix(".lean"), exe.with_suffix(".c"), exe.with_suffix(".new")
        lean.write_bytes(source.read_bytes())
        env = lean_env(toolchain)
        subprocess.run(["lean", "-c", c.name, lean.name], check=True, cwd=out, env=env)
        subprocess.run(["leanc", "-O2", "-rdynamic", "-o", new.name, c.name], check=True, cwd=out, env=env)
        new.rename(exe)
    return exe


def lean_env(toolchain):
    return dict(os.environ, PATH="%s:%s" % (diff_oracle.TOOLCHAINS / toolchain / "bin", os.environ["PATH"]))


def parts(toolchain):
    """The modules directly below Init and Std that have theorems to change."""
    src = diff_oracle.TOOLCHAINS / toolchain / "src" / "lean"
    return ["%s.%s" % (top, p) for top in ("Init", "Std")
            for p in sorted({f.relative_to(src / top).parts[0].removesuffix(".lean") for f in (src / top).rglob("*.lean")})]


def batch(a, ways, exes, number):
    rng = random.Random("%s:%d" % (a.seed, number))
    toolchain = rng.choice(sorted(exes))
    part, seed, way = rng.choice(parts(toolchain)), rng.randrange(1 << 30), ways[number % len(ways)]
    path, said = a.out / ("batch-%d.ndjson" % number), a.out / ("batch-%d.txt" % number)

    def make(only, dest):
        subprocess.run([exes[toolchain], dest, said, str(seed), str(BATCH), only, part.split(".")[0], "+" + part],
                       check=True, env=lean_env(toolchain), stdout=subprocess.DEVNULL, timeout=600)
    try:
        make("all", path)
        want = {}
        for line in said.read_text().splitlines():
            name, verdict, kind, original = line.split(" ", 3)
            want[name] = (verdict, kind, original)
        if not want:
            return collections.Counter(), []
        for _ in range(2):
            try:
                p = subprocess.run([way.exe, *way.args, path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   env=dict(way.env, LOJOK_KEEP_GOING="1"), timeout=600)
            except subprocess.TimeoutExpired:
                return collections.Counter(), [("no verdict: more than 600 s", part, "", "", way.name, number)]
            if p.returncode != -9:  # killed for lack of memory, perhaps because of the others
                break
        text = p.stdout.decode(errors="replace")
        failed = dict(re.findall(r"^failed: '([^']*)': (.*)$", text, re.M))
        last = text.strip().splitlines()[-1] if text.strip() else ""
        found = []
        if p.returncode != (1 if failed else 0):
            found.append(("no verdict: exit %d, %s" % (p.returncode, last), part, "", ""))
        for name in failed.keys() - want.keys():
            found.append(("WRONG REJECT", name, "from the library itself", failed[name]))
        for name, (verdict, kind, original) in want.items():
            if (name in failed) == (verdict == "accept"):
                one = a.out / ("%s-%d-%s.ndjson" % ("wrong-reject" if name in failed else "wrong-accept", number, name.split(".")[-1]))
                make(name.split(".")[-1], one)
                found.append(("WRONG REJECT" if name in failed else "WRONG ACCEPT", str(one), "%s in %s" % (kind, original), failed.get(name, "")))
        found = [(*x, way.name, number) for x in found]
        return collections.Counter(v[0] for v in want.values()), found
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as e:
        how = "exit %d" % e.returncode if hasattr(e, "returncode") else "more than %d s" % e.timeout
        return collections.Counter(), [("THE HUNT ITSELF FAILED: %s of %s" % (how, pathlib.Path(e.cmd[0]).name), part, "seed %d" % seed, "", way.name, number)]
    finally:
        path.unlink(missing_ok=True)
        said.unlink(missing_ok=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--checker", default=str(ROOT / "build" / "lojok"))
    ap.add_argument("--seconds", type=float, default=60)
    ap.add_argument("--seed", default="0")
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--variant", action="append", default=[])
    ap.add_argument("--out", type=pathlib.Path, default=ROOT / "build" / "hunt-proofs")
    a = ap.parse_args()
    a.out = a.out.resolve()
    a.out.mkdir(parents=True, exist_ok=True)
    exes = {t: build(t, ROOT / "build") for t in (diff_oracle.ORACLE_31, diff_oracle.ORACLE_32)}
    checker = os.path.abspath(a.checker)
    ways = [Way("plain", [], checker)] + [Way(v.split()[0], shlex.split(v)[1:], checker) for v in a.variant]
    if os.path.exists("/proc/self/oom_score_adj"):
        # a machine that runs out of memory should stop one of these processes
        pathlib.Path("/proc/self/oom_score_adj").write_text("800")
    count, found, start, number = collections.Counter(), [], time.monotonic(), 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        running = set()
        while running or time.monotonic() < start + a.seconds:
            while len(running) < a.jobs and time.monotonic() < start + a.seconds:
                running.add(pool.submit(batch, a, ways, exes, number))
                number += 1
            done, running = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for f in done:
                c, bad = f.result()
                count += c
                found += bad
                for kind, what, change, message, way, n in bad:
                    print("%s: %s (%s) %s [%s, batch %d]" % (kind, what, change, message, way, n), flush=True)
    print("%d changed proofs in %d batches, %.0f s: Lean accepts %d, rejects %d; %d differences" % (
        sum(count.values()), number, time.monotonic() - start, count["accept"], count["reject"], len(found)))
    sys.exit(1 if found else 0)


if __name__ == "__main__":
    main()
