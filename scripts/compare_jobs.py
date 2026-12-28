#!/usr/bin/env python3
"""Check that -j N gives the same result as -j 1.

    scripts/compare_jobs.py [--threads N ...] [--chunk BYTES ...] [--keep-going] [--no-dump] [--args "..."] [PATH ...]

For every .ndjson file under PATH (default: tests/, files up to 50 MiB), runs lojok
with one thread and with N threads, with one reader and with N readers at each
chunk size (0 stands for one reader, lojok's default), and compares the exit
code and the dump (`--dump`), then the exit code and the deterministic `--stats`
lines of a full check: the verdict, the counts of checked, unknown and skipped
declarations, cache verification and literal operations. Cache hits and the
largest scratch use are not compared: at -j N the main thread checks inductive
blocks without the fast engine, so they differ by design.
Tiny chunk sizes put chunk boundaries everywhere, so they exercise the
parallel loader's merge on small files. --keep-going compares every failure
instead of the first (LOJOK_KEEP_GOING=1).
"""

import argparse
import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


EXTRA = []
STABLE = (b"checked ", b"cache_hits ", b"nat_ops ", b"failed: ")


def stable_lines(stdout):
    lines = stdout.strip().splitlines()
    out = [re.sub(rb"^cache_hits \d+ | check_ms \d+", b"", l) for l in lines if l.startswith(STABLE)]
    return b"\n".join(out + lines[-1:])


def run(checker, args, path, dump, timeout, keep_going):
    env = dict(os.environ, MODULAR_THREAD_BUSY_WAIT_US="0")
    if keep_going:
        env["LOJOK_KEEP_GOING"] = "1"
    cmd = [str(checker), *args] + (["--dump"] if dump else ["--stats", *EXTRA]) + [str(path)]
    try:
        p = subprocess.run(cmd, capture_output=True, env=env, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout", b""
    return p.returncode, (p.stdout if dump else stable_lines(p.stdout))


def compare(a, path):
    bad = []
    timed_out = False
    for dump in (False,) if a.no_dump else (True, False):
        ref = run(a.checker, [], path, dump, a.timeout, a.keep_going)
        timed_out |= ref[0] == "timeout"
        for threads in a.threads or [3, 8]:
            for c in a.chunk or [0, 1, 300, 64 * 1024 * 1024]:
                readers = ["--chunk", str(c)] if c > 0 else []
                got = run(a.checker, ["-j", str(threads), *readers], path, dump, a.timeout, a.keep_going)
                # checking every item can run one that crashes (tests/parallel);
                # then only the exit codes are comparable
                if a.keep_going and ref[0] != "timeout" and ref[0] < 0 and got[0] == ref[0]:
                    continue
                if got != ref:
                    what = "dump" if dump else "check"
                    bad.append(f"{path}: {what} with -j {threads} --chunk {c} gives exit {got[0]}, -j 1 gives exit {ref[0]}")
                    if not dump:
                        bad.append(f"  -j 1:\n{ref[1].decode()}\n  -j {threads}:\n{got[1].decode()}")
    return bad, timed_out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", default=ROOT / "build" / "lojok")
    ap.add_argument("--threads", type=int, action="append", help="thread counts (default: 3, 8)")
    ap.add_argument("--chunk", type=int, action="append", help="chunk sizes in bytes, 0 for one reader (default: 0, 1, 300, 64 MiB)")
    ap.add_argument("--keep-going", action="store_true", help="compare every failure (LOJOK_KEEP_GOING=1)")
    ap.add_argument("--no-dump", action="store_true", help="compare only full checks")
    ap.add_argument("--timeout", type=float, default=600)
    ap.add_argument("--args", default="", help="extra checker arguments for the full checks, e.g. '--verify-shallow 3'")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--max-size", type=int, default=50 * 1024 * 1024,
                    help="skip larger files found in directories (default: 50 MiB)")
    ap.add_argument("paths", nargs="*", default=[ROOT / "tests"])
    a = ap.parse_args()
    EXTRA.extend(a.args.split())
    files = []
    for p in map(pathlib.Path, a.paths):
        if p.is_dir():
            files += [f for f in sorted(p.rglob("*.ndjson")) if f.stat().st_size <= a.max_size]
        else:
            files.append(p)
    failures = []
    timeouts = []
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for f, (bad, timed_out) in zip(files, ex.map(lambda f: compare(a, f), files)):
            failures += bad
            if timed_out:
                timeouts.append(f)
    for f in failures:
        print(f)
    for f in timeouts:
        print(f"timeout at -j 1: {f}")
    print(f"{len(files)} files, {len(failures)} mismatches")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
