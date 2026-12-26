#!/usr/bin/env python3
"""Compare lojok's verdicts with the pinned reference kernels.

    scripts/diff_oracle.py [--checker PATH] [--jobs N] [--timeout S] PATH ...

Each PATH is an .ndjson file or a directory searched for them. The oracle is
`leanchecker --from-export` from an elan toolchain: v4.38.0-rc1 for export
format 3.2, v4.36.0 for any other file, or the one given by --toolchain. It
exits 0 to accept and 1 to reject. A lojok decline (exit 2) is reported but not
counted as a disagreement. Oracle verdicts are cached by file hash in
tests/.oracle-cache.json. Exits 1 if any verdict disagrees.
"""

import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import threading

ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLCHAINS = pathlib.Path.home() / ".elan" / "toolchains"
ORACLE_31 = "leanprover--lean4---v4.36.0"
ORACLE_32 = "leanprover--lean4---v4.38.0-rc1"
FORMAT_32 = re.compile(rb'"format"\s*:\s*\{\s*"version"\s*:\s*"3\.2\.')


def format_of(line):
    """The format version that a file's first line names, or None."""
    try:
        version = json.loads(line)["meta"]["format"]["version"]
        return version if isinstance(version, str) else None
    except (ValueError, KeyError, TypeError):
        return None


def oracle_for(path):
    with path.open("rb") as f:
        line = f.readline(4096)
    version = format_of(line)
    if version is not None:
        return ORACLE_32 if re.match(r"3\.2(\.|$)", version) else ORACLE_31
    return ORACLE_32 if FORMAT_32.search(line) else ORACLE_31


def leanchecker(oracle):
    return TOOLCHAINS / oracle / "bin" / "leanchecker"


STATUS = {0: "accepted", 1: "rejected", 2: "declined"}
CACHE = ROOT / "tests" / ".oracle-cache.json"
_lock = threading.Lock()
ENV = {**os.environ, "MODULAR_THREAD_BUSY_WAIT_US": "0"}


def run(cmd, timeout):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout,
                           env=ENV)
    except subprocess.TimeoutExpired:
        return "timeout"
    return STATUS.get(p.returncode, f"error({p.returncode})")


def oracle_verdict(cache, oracle, path, timeout):
    key = oracle + ":" + hashlib.sha256(path.read_bytes()).hexdigest()
    with _lock:
        if key in cache:
            return cache[key]
    verdict = run([str(leanchecker(oracle)), "--from-export", str(path)], timeout)
    if verdict in ("accepted", "rejected"):
        with _lock:
            cache[key] = verdict
    return verdict


def check(checker, cache, toolchain, path, timeout):
    oracle = oracle_verdict(cache, toolchain or oracle_for(path), path, timeout)
    ours = run([str(checker), str(path)], timeout)
    if ours == "declined":
        kind = "declined"
    elif ours == oracle:
        kind = "agree"
    else:
        kind = "DISAGREE"
    return path, oracle, ours, kind


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", default=ROOT / "build" / "lojok")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=600)
    ap.add_argument("--toolchain", help="elan toolchain directory name, for every file")
    ap.add_argument("paths", nargs="+")
    a = ap.parse_args()

    files = []
    for p in map(pathlib.Path, a.paths):
        files += sorted(p.rglob("*.ndjson")) if p.is_dir() else [p]
    for name in {a.toolchain or oracle_for(f) for f in files}:
        if not leanchecker(name).exists():
            sys.exit("missing oracle; run: elan toolchain install " +
                     name.replace("---", ":").replace("--", "/"))
    cache = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    counts = {}
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        results = list(pool.map(
            lambda f: check(a.checker, cache, a.toolchain, f, a.timeout), files))
    CACHE.parent.mkdir(parents=True, exist_ok=True)
    CACHE.write_text(json.dumps(cache, indent=0, sort_keys=True))
    for path, oracle, ours, kind in results:
        counts[kind] = counts.get(kind, 0) + 1
        if kind == "DISAGREE":
            print(f"DISAGREE {path}: official={oracle} lojok={ours}")
    print(f"{len(results)} files: " +
          ", ".join(f"{k} {n}" for k, n in sorted(counts.items())))
    sys.exit(1 if counts.get("DISAGREE") else 0)


if __name__ == "__main__":
    main()
