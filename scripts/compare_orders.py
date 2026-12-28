#!/usr/bin/env python3
"""Check that the order of names gives the same result as file order.

    scripts/compare_orders.py [--checker PATH] [--jobs N] [--args "..."] [PATH ...]

lojok checks a large file in the order of names (lojok/order.mojo), at -j N
in N processes (--args "-j N").
For every .ndjson file under PATH (default: tests/, files up to 50 MiB) this
forces that order (LOJOK_ORDER=names) and compares the exit code and the last
line with those of file order (LOJOK_ORDER=file). It also reports the accepted
files that did not pass in the order of names, which lojok then checks a second
time in file order: that costs time, and points to a mistake in the order.
Exits 1 if there is a difference.
"""

import argparse
import concurrent.futures
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def run(a, path, order):
    env = dict(os.environ, MODULAR_THREAD_BUSY_WAIT_US="0", LOJOK_FAST_LOG="1", LOJOK_ORDER=order)
    try:
        p = subprocess.run([a.checker, *a.args.split(), path], capture_output=True, env=env, timeout=a.timeout)
    except subprocess.TimeoutExpired:
        return "timeout", "", []
    lines = p.stdout.decode(errors="replace").splitlines()
    return p.returncode, lines[-1] if lines else "", lines


def compare(a, path):
    by_file = run(a, path, "file")
    by_name = run(a, path, "names")
    again = [l for l in by_name[2] if l.startswith("not in the order of names: ")]
    used = any(l.startswith("in the order of names: ") for l in by_name[2])
    return by_file[:2], by_name[:2], used, again


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", default=ROOT / "build" / "lojok")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=60)
    ap.add_argument("--args", default="", help="extra checker arguments")
    ap.add_argument("--max-size", type=int, default=50 * 1024 * 1024)
    ap.add_argument("paths", nargs="*", default=[ROOT / "tests"])
    a = ap.parse_args()
    files = []
    for p in map(pathlib.Path, a.paths):
        files += [f for f in sorted(p.rglob("*.ndjson")) if f.stat().st_size <= a.max_size] if p.is_dir() else [p]
    different = used = twice = 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for path, (by_file, by_name, in_names, again) in zip(files, ex.map(lambda f: compare(a, f), files)):
            used += in_names
            if by_file != by_name:
                different += 1
                print(f"DIFFERENT {path}: file order {by_file}, order of names {by_name}")
            elif by_file[0] == 0 and again:
                twice += 1
                print(f"checked twice {path}: {again[0]}")
    print(f"{len(files)} files, {used} checked in the order of names, {twice} accepted ones checked twice, {different} different")
    sys.exit(1 if different else 0)


if __name__ == "__main__":
    main()
