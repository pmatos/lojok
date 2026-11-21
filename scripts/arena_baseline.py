#!/usr/bin/env python3
"""Print the arena's current speed and correctness baseline.

Usage: scripts/arena_baseline.py [results.json]

Without an argument it downloads https://arena.lean-lang.org/results.json.
The arena ranks checkers by (bad tests not rejected, good tests not accepted,
mathlib instruction count, declines), so instructions are the speed metric.
"""

import collections
import json
import sys
import urllib.request

URL = "https://arena.lean-lang.org/results.json"
BIG = ["init-prelude", "init", "std", "mathlib", "cedar", "cslib",
       "reachability", "navier-stokes-euler", "con-leche", "perf/grind-ring-5"]
FOCUS = ["official-nightly", "nano-lean", "gruszka", "sokonanoda", "pestka"]


def load(path):
    if path:
        with open(path) as f:
            return json.load(f)
    with urllib.request.urlopen(URL) as r:
        return json.load(r)


def main():
    d = load(sys.argv[1] if len(sys.argv) > 1 else None)
    print("snapshot:", d["meta"]["timestamp"], d["meta"].get("git_revision_short"))
    by_test = collections.defaultdict(dict)
    for r in d["results"]:
        by_test[r["test"]][r["checker"]] = r

    print("\nmathlib, accepted, by instructions:")
    rows = [r for r in by_test["mathlib"].values() if r["status"] == "accepted"]
    rows.sort(key=lambda r: r["instructions"] or float("inf"))
    for r in rows[:8]:
        print(f"  {r['checker']:18} {r['instructions'] / 1e9:8.0f}G instr "
              f"{r['wall_time']:8.1f}s wall {r['cpu_time']:8.1f}s cpu "
              f"{r['max_rss'] / 1e9:5.1f}GB")

    print("\nbig tests (instructions G / wall s):")
    print(f"  {'test':22}" + "".join(f"{c:>20}" for c in FOCUS))
    for t in BIG:
        cells = []
        for c in FOCUS:
            r = by_test[t].get(c)
            if r and r["status"] == "accepted" and r["instructions"]:
                cells.append(f"{r['instructions'] / 1e9:9.1f} / {r['wall_time']:7.1f}")
            else:
                cells.append(r["status"] if r else "-")
        print(f"  {t:22}" + "".join(f"{x:>20}" for x in cells))

    print("\nofficial-nightly verdicts on outcome=either tests:")
    for t in d["tests"]:
        if t["outcome"] == "either":
            r = by_test[t["name"]].get("official-nightly")
            print(f"  {t['name']:45} {r['status'] if r else '-'}")


if __name__ == "__main__":
    main()
