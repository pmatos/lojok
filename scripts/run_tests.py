#!/usr/bin/env python3
"""Run lojok over a tree of NDJSON tests and check each verdict.

    scripts/run_tests.py [--checker PATH] [--jobs N] [--timeout S]
                         [--perf] [--args "..."] [DIR ...]

The expected outcome of FILE.ndjson comes from a sibling FILE.yaml
(`outcome: accept|reject|either`) if present, otherwise from a `good/` or
`bad/` path component. For `either` tests listed in tests/reference_either.txt
the reference verdict (leanchecker, see scripts/diff_oracle.py) is expected instead. A reference
verdict of `timeout` means the reference does not terminate: a timeout or a
decline is then correct and any verdict is WRONG. Exit codes follow the arena: 0 accept, 1 reject,
2 decline, anything else error. A decline is never counted as wrong,
except for the tests listed in tests/must_decide.txt (one path per line,
relative to the repository): those must get the expected verdict, and a
decline there counts as UNDECIDED. That list grows with each milestone.
The checker runs with MODULAR_THREAD_BUSY_WAIT_US=0, as in the arena entry.
Peak RSS is recorded; the arena runner has 16 GB of RAM.
Each test gets the `timeout:` of its FILE.yaml, or of its arena spec when the
arena checkout exists (LOJOK_ARENA, default ~/dev/lean-kernel-arena);
--timeout applies to tests without one. The tests closest to their limit are listed.
Exits 1 if any verdict is wrong or any run errored.
"""

import argparse
import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import threading
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
ENV = {**os.environ, "MODULAR_THREAD_BUSY_WAIT_US": "0"}
STATUS = {0: "accepted", 1: "rejected", 2: "declined"}


def load_either():
    out = {}
    f = ROOT / "tests" / "reference_either.txt"
    if f.exists():
        for line in f.read_text().splitlines():
            line = line.split("#")[0].split()
            if len(line) == 2:
                out[line[0]] = line[1]
    return out


EITHER = load_either()


def expected(path):
    exp = _outcome(path)
    if exp == "either":
        return EITHER.get(test_key(path), exp)
    return exp


def _outcome(path):
    yaml = path.with_suffix(".yaml")
    if yaml.exists():
        m = re.search(r"^outcome:\s*(\w+)", yaml.read_text(), re.M)
        if m:
            return m.group(1)
    parts = path.parts
    if "good" in parts:
        return "accept"
    if "bad" in parts:
        return "reject"
    return None


def own_timeout(path):
    yaml = path.with_suffix(".yaml")
    m = yaml.exists() and re.search(r"^timeout:\s*([0-9.]+)", yaml.read_text(), re.M)
    return float(m.group(1)) if m else None


def arena_timeouts():
    arena = pathlib.Path(os.environ.get("LOJOK_ARENA", pathlib.Path.home() / "dev" / "lean-kernel-arena"))
    out = {}
    if not (arena / "tests").is_dir():
        return out
    for y in (arena / "tests").rglob("*.yaml"):
        m = re.search(r"^timeout:\s*([0-9.]+)", y.read_text(), re.M)
        if m:
            out[str(y.relative_to(arena / "tests").with_suffix(""))] = float(m.group(1))
    return out


def test_key(path):
    parts = path.parts
    for root in ("good", "bad", "generated"):
        if root in parts:
            i = len(parts) - 1 - parts[::-1].index(root)
            return str(pathlib.Path(*parts[i + 1:]).with_suffix(""))
    return path.stem


def run_one(checker, extra, path, timeout, perf):
    cmd = [str(checker), *extra, str(path)]
    if perf:
        cmd = ["perf", "stat", "-x,", "-e", "instructions:u", *cmd]
    start = time.monotonic()
    with tempfile.TemporaryFile("w+") as out:
        p = subprocess.Popen(cmd, stdout=out, stderr=subprocess.STDOUT, env=ENV)
        timer = threading.Timer(timeout, p.kill)
        timer.start()
        _, wstatus, usage = os.wait4(p.pid, 0)
        timed_out = not timer.is_alive()
        timer.cancel()
        p.returncode = os.waitstatus_to_exitcode(wstatus)
        out.seek(0)
        text = out.read()
    wall = time.monotonic() - start
    rss = usage.ru_maxrss * 1024
    if timed_out:
        return "timeout", wall, None, rss, ""
    instr = None
    lines = []
    for line in text.splitlines():
        if perf and "instructions" in line and line.split(",")[0].isdigit():
            instr = int(line.split(",")[0])
        elif line.strip():
            lines.append(line)
    status = STATUS.get(p.returncode, f"error({p.returncode})")
    return status, wall, instr, rss, (lines[-1:] or [""])[0]


def verdict(exp, status):
    if exp == "timeout":
        if status.startswith("error"):
            return "error"
        return "correct" if status in ("timeout", "declined") else "WRONG"
    if status == "declined" or status == "timeout" or status.startswith("error"):
        return status.split("(")[0]
    if exp == "either":
        return "either"
    if exp is None:
        return "unknown"
    return "correct" if status == exp + "ed" else "WRONG"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", default=ROOT / "build" / "lojok")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=60)
    ap.add_argument("--perf", action="store_true",
                    help="count user-space instructions with perf")
    ap.add_argument("--args", default="", help="extra checker arguments")
    ap.add_argument("--verbose", "-v", action="store_true")
    ap.add_argument("dirs", nargs="*", default=[ROOT / "tests"],
                    help="test files or directories")
    a = ap.parse_args()
    must = set()
    must_file = ROOT / "tests" / "must_decide.txt"
    if must_file.exists():
        for line in must_file.read_text().splitlines():
            line = line.split("#")[0].strip()
            if line:
                must.add(line)

    files = []
    for d in map(pathlib.Path, a.dirs):
        files += sorted(d.rglob("*.ndjson")) if d.is_dir() else [d]
    if not files:
        sys.exit("no .ndjson files found")
    extra = a.args.split()
    limits = arena_timeouts()
    limit = {f: own_timeout(f) or limits.get(test_key(f), a.timeout) for f in files}
    counts = {}
    rows = []
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        futs = {pool.submit(run_one, a.checker, extra, f, limit[f], a.perf): f
                for f in files}
        for fut in concurrent.futures.as_completed(futs):
            f = futs[fut]
            status, wall, instr, rss, msg = fut.result()
            v = verdict(expected(f), status)
            rel = os.path.relpath(f.absolute(), ROOT)
            if rel in must and v != "correct" and v != "WRONG":
                v = "UNDECIDED"
            counts[v] = counts.get(v, 0) + 1
            rows.append((rel,
                         expected(f), status, v, wall, instr, rss, msg, limit[f]))

    rows.sort()
    for name, exp, status, v, wall, instr, rss, msg, _ in rows:
        if a.verbose or v in ("WRONG", "UNDECIDED", "error", "timeout", "unknown"):
            extra_info = f" {instr / 1e6:.1f}M instr" if instr else ""
            extra_info += f" {rss / 2**20:.0f}MiB" if rss else ""
            print(f"{v:8} {name}  expected={exp} got={status} "
                  f"{wall:.2f}s{extra_info}  {msg}")
    if limits:
        print("\nclosest to their timeout:")
        for r in sorted(rows, key=lambda r: r[4] / r[8], reverse=True)[:8]:
            print(f"  {r[4] / r[8]:5.0%}  {r[4]:7.1f}s of {r[8]:.0f}s  {r[0]}")
    total_instr = sum(r[5] or 0 for r in rows)
    peak = max(rows, key=lambda r: r[6] or 0)
    print(f"\npeak RSS {(peak[6] or 0) / 2**20:.0f}MiB on {peak[0]}")
    print(f"\n{len(rows)} tests: " +
          ", ".join(f"{k} {n}" for k, n in sorted(counts.items())))
    if a.perf:
        print(f"total instructions: {total_instr / 1e9:.3f}G")
    bad = sum(counts.get(k, 0) for k in ("WRONG", "UNDECIDED", "error", "timeout"))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
