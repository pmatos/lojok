#!/usr/bin/env python3
"""Compare lojok with the official kernel on the Lean Kernel Challenge exports.

    scripts/bench_challenge.py [--checker PATH] [--official PATH]
                               [--timeout S] [PROBLEM ...]

Reads tests/generated/challenge/ (made by scripts/gen_challenge.py) and runs
each export through lojok at `-j 1` and through `leanchecker --from-export` of
Lean v4.37.0, one process at a time. The cost is the user-space instruction
count if `perf` can measure it, otherwise user CPU time, which varies between
runs.

For a case GROUP-K the cost of base.ndjson is subtracted, which leaves the
kernel's evaluation of `impl n`, the part that the challenge ranks. The other
exports are reported whole, so they include reading the file. The challenge
counts instructions with its own timer inside the official kernel; these
numbers are not its scores. Exits 1 unless every run accepts.
"""

import argparse
import os
import pathlib
import subprocess
import sys
import tempfile
import threading

import gen_challenge

ROOT = pathlib.Path(__file__).resolve().parent.parent
ENV = {**os.environ, "MODULAR_THREAD_BUSY_WAIT_US": "0"}
PERF = ["perf", "stat", "-x,", "-e", "instructions:u", "-o"]
STATUS = {0: "accepted", 1: "rejected", 2: "declined"}


def have_perf():
    try:
        with tempfile.NamedTemporaryFile("r") as out:
            subprocess.run([*PERF, out.name, "true"], check=True, capture_output=True)
            return read_perf(out) is not None
    except (OSError, subprocess.CalledProcessError):
        return False


def read_perf(out):
    for line in out.read().splitlines():
        field = line.split(",")[0]
        if "instructions" in line and field.isdigit():
            return int(field) / 1e9
    return None


def measure(cmd, timeout, perf):
    """Return (status, cost), the cost in G instructions or user CPU seconds."""
    with tempfile.NamedTemporaryFile("r") as out:
        full = [*PERF, out.name, *cmd] if perf else cmd
        p = subprocess.Popen(full, stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL, env=ENV,
                             start_new_session=True)
        timer = threading.Timer(timeout, os.killpg, (p.pid, 9))
        timer.start()
        _, wstatus, usage = os.wait4(p.pid, 0)
        timed_out = not timer.is_alive()
        timer.cancel()
        p.returncode = os.waitstatus_to_exitcode(wstatus)
        if timed_out:
            return "timeout", None
        status = STATUS.get(p.returncode, f"error({p.returncode})")
        cost = read_perf(out) if perf else usage.ru_utime
        return status, cost


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", default=ROOT / "build" / "lojok")
    ap.add_argument("--official", default=gen_challenge.LEAN_BIN / "leanchecker")
    ap.add_argument("--timeout", type=float, default=600)
    ap.add_argument("problems", nargs="*", metavar="PROBLEM")
    a = ap.parse_args()
    dirs = [gen_challenge.DEST / p for p in a.problems] or sorted(
        gen_challenge.DEST.glob("*"))
    if not dirs or not all(d.is_dir() for d in dirs):
        sys.exit("missing exports; run scripts/gen_challenge.py")
    perf = have_perf()
    print("cost in", "G user-space instructions" if perf else "user CPU seconds")
    print(f"{'export':24} {'lojok':>10} {'official':>10} {'ratio':>6}")
    ok = True
    for d in dirs:
        files = sorted(d.glob("*.ndjson"), key=lambda f: (f.stem != "base", f.stem))
        base = [0, 0]
        for f in files:
            cells = []
            costs = []
            for i, cmd in enumerate(([a.checker, "-j", "1"],
                                     [a.official, "--from-export"])):
                status, cost = measure([*map(str, cmd), str(f)], a.timeout, perf)
                ok &= status == "accepted"
                if status != "accepted" or cost is None:
                    cells.append(status)
                    continue
                if f.stem == "base":
                    base[i] = cost
                elif "-" in f.stem:
                    cost -= base[i]
                cells.append(f"{cost:.2f}")
                costs.append(cost)
            ratio = f"{costs[0] / costs[1]:.2f}" if len(costs) == 2 and costs[1] > 0 else "-"
            print(f"{d.name + '/' + f.stem:24} {cells[0]:>10} {cells[1]:>10} {ratio:>6}",
                  flush=True)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
