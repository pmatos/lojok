#!/usr/bin/env python3
"""Compute each "pointer + large constant" next to its uses.

    scripts/sink_addresses.py IN.ll OUT.ll

The fast engine reaches its tables at constant distances from the checker
(FastChecker in lojok/fast.mojo). An x86 instruction can add such a constant
for free, but LLVM's optimiser moves the addition out of loops into a register
of its own. This undoes that in the optimised IR before llc sees it: every use
gets its own copy of the addition, which llc folds into the memory access.
"""

import re
import sys

ADD = re.compile(r"^  (%[\w.$-]+) = getelementptr i8, ptr (%[\w.$-]+), i64 (-?\d+)")
VALUE = re.compile(r"%[\w.$-]+")
LARGE = 4096


def main() -> None:
    adds: dict[str, tuple[str, str]] = {}
    copies = 0
    with open(sys.argv[1]) as src, open(sys.argv[2], "w") as dst:
        for line in src:
            if line.startswith("define"):
                adds = {}
            # a phi's operands belong to the blocks before it, so leave it
            elif adds and line.startswith("  ") and " = phi " not in line:
                body, sep, debug = line.partition(", !dbg")
                left, eq, right = body.partition(" = ") if body.startswith("  %") else ("", "", body)
                for name in dict.fromkeys(VALUE.findall(right)):
                    if name not in adds:
                        continue
                    base, offset = adds[name]
                    copies += 1
                    dst.write(f"  %sunk.{copies} = getelementptr i8, ptr {base}, i64 {offset}\n")
                    right = re.sub(re.escape(name) + r"(?![\w.$-])", f"%sunk.{copies}", right)
                line = left + eq + right + sep + debug
            m = ADD.match(line)
            if m and abs(int(m[3])) >= LARGE:
                adds[m[1]] = (m[2], m[3])
            dst.write(line)


main()
