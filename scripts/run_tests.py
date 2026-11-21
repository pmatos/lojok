#!/usr/bin/env python3
"""Run lojok over a tree of NDJSON tests and check each verdict.

    scripts/run_tests.py [--checker PATH] [--jobs N] [--timeout S]
                         [--perf] [--args "..."] [DIR ...]

The expected outcome of FILE.ndjson comes from a sibling FILE.yaml
(`outcome: accept|reject|either`) if present, otherwise from a `good/` or
`bad/` path component. Exit codes follow the arena: 0 accept, 1 reject,
2 decline, anything else error. A decline is never counted as wrong.
Each run is capped at 16 GiB of address space, like the arena runner.
Exits 1 if any verdict is wrong or any run errored.
"""

import argparse
import concurrent.futures
import pathlib
import re
import resource
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
MEM_LIMIT = 16 * 1024 ** 3
STATUS = {0: "accepted", 1: "rejected", 2: "declined"}


def expected(path):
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


def limit_memory():
    resource.setrlimit(resource.RLIMIT_AS, (MEM_LIMIT, MEM_LIMIT))


def run_one(checker, extra, path, timeout, perf):
    cmd = [str(checker), *extra, str(path)]
    if perf:
        cmd = ["perf", "stat", "-x,", "-e", "instructions:u", *cmd]
    start = time.monotonic()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True,
                           timeout=timeout, preexec_fn=limit_memory)
    except subprocess.TimeoutExpired:
        return "timeout", time.monotonic() - start, None, ""
    wall = time.monotonic() - start
    instr = None
    if perf:
        for line in p.stderr.splitlines():
            if "instructions" in line and line.split(",")[0].isdigit():
                instr = int(line.split(",")[0])
    status = STATUS.get(p.returncode, f"error({p.returncode})")
    tail = (p.stdout + p.stderr).strip().splitlines()[-1:] or [""]
    return status, wall, instr, tail[0]


def verdict(exp, status):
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
    ap.add_argument("dirs", nargs="*", default=[ROOT / "tests"])
    a = ap.parse_args()

    files = sorted(f for d in a.dirs for f in pathlib.Path(d).rglob("*.ndjson"))
    if not files:
        sys.exit("no .ndjson files found")
    extra = a.args.split()
    counts = {}
    rows = []
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        futs = {pool.submit(run_one, a.checker, extra, f, a.timeout, a.perf): f
                for f in files}
        for fut in concurrent.futures.as_completed(futs):
            f = futs[fut]
            status, wall, instr, msg = fut.result()
            v = verdict(expected(f), status)
            counts[v] = counts.get(v, 0) + 1
            rows.append((str(f.relative_to(ROOT) if f.is_relative_to(ROOT) else f),
                         expected(f), status, v, wall, instr, msg))

    rows.sort()
    for name, exp, status, v, wall, instr, msg in rows:
        if a.verbose or v in ("WRONG", "error", "timeout", "unknown"):
            extra_info = f" {instr / 1e6:.1f}M instr" if instr else ""
            print(f"{v:8} {name}  expected={exp} got={status} "
                  f"{wall:.2f}s{extra_info}  {msg}")
    total_instr = sum(r[5] or 0 for r in rows)
    print(f"\n{len(rows)} tests: " +
          ", ".join(f"{k} {n}" for k, n in sorted(counts.items())))
    if a.perf:
        print(f"total instructions: {total_instr / 1e9:.3f}G")
    bad = counts.get("WRONG", 0) + counts.get("error", 0) + counts.get("timeout", 0)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
