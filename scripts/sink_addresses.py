#!/usr/bin/env python3
"""Compute addresses next to the loads and stores that use them.

    scripts/sink_addresses.py IN.ll OUT.ll

The fast engine reaches its tables at constant distances from the checker, or
at constant places (FastChecker in lojok/fast.mojo). An x86 instruction can
add such a constant for free, and an index times 2, 4 or 8, but LLVM's
optimiser moves these sums out of loops, or shares them between blocks, into a
register of their own. This undoes that in the optimised IR before llc sees
it: every use gets its own copy, which llc folds into the memory access.
"""

import re
import sys

ADD = re.compile(r"^  (%[\w.$-]+) = getelementptr i8, ptr (%[\w.$-]+), i64 (-?\d+)")
VALUE = re.compile(r"%[\w.$-]+")
LARGE = 4096
SHIFT = re.compile(r"^  (%[\w.$-]+) = shl (?:nuw |nsw )*i64 (%[\w.$-]+), ([123])\b")
PLACE = re.compile(
    r"^  (%[\w.$-]+) = getelementptr (?:inbounds |nuw |nusw )*(?:i8|\[([248]) x i8\]),"
    r" ptr inttoptr \(i64 (\d+) to ptr\), i64 (%[\w.$-]+)"
)
FIELD = re.compile(r"^  (%[\w.$-]+) = getelementptr (?:inbounds |nuw |nusw )*i8, ptr (%[\w.$-]+), i64 (-?\d+)")
SUM = re.compile(r"^  (%[\w.$-]+) = add (?:nuw |nsw )*i64 (%[\w.$-]+), (\d+)")
POINTER = re.compile(r"^  (%[\w.$-]+) = inttoptr i64 (%[\w.$-]+) to ptr")
ACCESS = re.compile(r"^(  (?:%[\w.$-]+ = load|store) .*, ptr )(%[\w.$-]+)(, align .*)$")
SHIFT_OF = {"2": 1, "4": 2, "8": 3}


def places(body: list[str]) -> dict[str, tuple[int, str, int]]:
    """The values in a function that are a constant plus an index shifted by
    up to 3: the constant, the index, the shift."""
    shifts, found, fields, sums = {}, {}, [], {}
    for line in body:
        if m := SHIFT.match(line):
            shifts[m[1]] = (m[2], int(m[3]))
        elif m := PLACE.match(line):
            found[m[1]] = (int(m[3]), m[4], SHIFT_OF.get(m[2], 0))
        elif m := SUM.match(line):
            if int(m[3]) >= LARGE:
                sums[m[1]] = (int(m[3]), m[2], 0)
        elif m := POINTER.match(line):
            if m[2] in sums:
                found[m[1]] = sums[m[2]]
        elif m := FIELD.match(line):
            fields.append((m[1], m[2], int(m[3])))
    for name, (at, index, shift) in found.items():
        if shift == 0 and index in shifts:
            found[name] = (at, *shifts[index])
    for name, base, offset in fields:
        if base in found:
            at, index, shift = found[base]
            found[name] = (at + offset, index, shift)
    return found


def sink_places(body: list[str]) -> list[str]:
    found = places(body)
    out = []
    copies = 0
    for line in body:
        m = ACCESS.match(line)
        if m and m[2] in found:
            at, index, shift = found[m[2]]
            copies += 1
            if shift:
                out.append(f"  %index.{copies} = shl i64 {index}, {shift}\n")
                index = f"%index.{copies}"
            out.append(f"  %place.{copies} = getelementptr i8, ptr inttoptr (i64 {at} to ptr), i64 {index}\n")
            line = f"{m[1]}%place.{copies}{m[3]}\n"
        out.append(line)
    return out


def sink_adds(body: list[str]) -> list[str]:
    adds: dict[str, tuple[str, str]] = {}
    out = []
    copies = 0
    for line in body:
        # a phi's operands belong to the blocks before it, so leave it
        if adds and line.startswith("  ") and " = phi " not in line:
            code, sep, debug = line.partition(", !dbg")
            left, eq, right = code.partition(" = ") if code.startswith("  %") else ("", "", code)
            for name in dict.fromkeys(VALUE.findall(right)):
                if name not in adds:
                    continue
                base, offset = adds[name]
                copies += 1
                out.append(f"  %sum.{copies} = getelementptr i8, ptr {base}, i64 {offset}\n")
                right = re.sub(re.escape(name) + r"(?![\w.$-])", f"%sum.{copies}", right)
            line = left + eq + right + sep + debug
        m = ADD.match(line)
        if m and abs(int(m[3])) >= LARGE:
            adds[m[1]] = (m[2], m[3])
        out.append(line)
    return out


def main() -> None:
    body: list[str] = []
    inside = False
    with open(sys.argv[1]) as src, open(sys.argv[2], "w") as dst:
        for line in src:
            if line.startswith("define"):
                inside = True
            if not inside:
                dst.write(line)
                continue
            body.append(line)
            if line.startswith("}"):
                dst.writelines(sink_adds(sink_places(body)))
                body = []
                inside = False


main()
