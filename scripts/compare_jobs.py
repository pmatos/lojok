#!/usr/bin/env python3
"""Check that -j N gives the same result as -j 1.

    scripts/compare_jobs.py [--threads N] [--chunk BYTES ...] [PATH ...]

For every .ndjson file under PATH (default: tests/, files up to 50 MiB), runs `lojok --dump`
with one thread and with N threads at each chunk size, and compares exit
codes and output. Tiny chunk sizes put chunk boundaries everywhere, so they
exercise the parallel loader's merge on small files.
"""

import argparse
import concurrent.futures
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def run(checker, args, path):
    env = dict(os.environ, MODULAR_THREAD_BUSY_WAIT_US="0")
    p = subprocess.run([str(checker), *args, "--dump", str(path)], capture_output=True, env=env, timeout=600)
    return p.returncode, p.stdout


def compare(checker, threads, chunks, path):
    ref = run(checker, [], path)
    bad = []
    for c in chunks:
        got = run(checker, ["-j", str(threads), "--chunk", str(c)], path)
        if got != ref:
            bad.append(f"{path}: -j {threads} --chunk {c} gives exit {got[0]}, -j 1 gives exit {ref[0]}")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", default=ROOT / "build" / "lojok")
    ap.add_argument("--threads", type=int, default=3)
    ap.add_argument("--chunk", type=int, action="append", help="chunk sizes in bytes (default: 1, 300, 64 MiB)")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--max-size", type=int, default=50 * 1024 * 1024,
                    help="skip larger files found in directories (default: 50 MiB)")
    ap.add_argument("paths", nargs="*", default=[ROOT / "tests"])
    a = ap.parse_args()
    chunks = a.chunk or [1, 300, 64 * 1024 * 1024]
    files = []
    for p in map(pathlib.Path, a.paths):
        if p.is_dir():
            files += [f for f in sorted(p.rglob("*.ndjson")) if f.stat().st_size <= a.max_size]
        else:
            files.append(p)
    failures = []
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for bad in ex.map(lambda f: compare(a.checker, a.threads, chunks, f), files):
            failures += bad
    for f in failures:
        print(f)
    print(f"{len(files)} files, {len(failures)} mismatches")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
