#!/usr/bin/env python3
"""Pass 32-bit numbers between functions as 64-bit ones.

    scripts/widen_ids.py IN.ll OUT.ll

The ids of nodes, values and environments are 32-bit numbers, and most are
used as 64-bit indexes. The upper half of a register that holds a 32-bit
argument is undefined on x86-64, so a function has to clear it with a move of
its own, although every caller has a number there whose upper half is clear
already. Here a caller extends the number, which is usually free, and the
argument is declared to be below 2^32, so that the function need not.

Only functions inside the program whose every use is an ordinary call change.
Results stay as they are: widening them costs more than it saves.
"""

import re
import sys

SYMBOL = re.compile(r'@"(?:[^"\\]|\\.)*"|@[\w.$-]+')
WIDE = "i64 noundef range(i64 0, 4294967296)"
LABEL = re.compile(r'"|[\w.$-]+:')
CALL = re.compile(r"\s+(?:%[\w.$-]+ = )?(?:tail |notail )?call ")


def parts(line: str) -> tuple[str, str, str, str] | None:
    """A definition's or call's line as what stands before the function's
    name, the name, the arguments and the rest."""
    m = SYMBOL.search(line)
    if not m or line[m.end() : m.end() + 1] != "(":
        return None
    depth, quoted = 0, False
    for i in range(m.end(), len(line)):
        c = line[i]
        if c == '"':
            quoted = not quoted
        elif not quoted and c == "(":
            depth += 1
        elif not quoted and c == ")":
            depth -= 1
            if depth == 0:
                return line[: m.start()], m[0], line[m.end() + 1 : i], line[i + 1 :]
    return None


def arguments(text: str) -> list[str]:
    found, depth, quoted, start = [], 0, False, 0
    for i, c in enumerate(text):
        if c == '"':
            quoted = not quoted
        elif quoted:
            continue
        elif c in "([{<":
            depth += 1
        elif c in ")]}>":
            depth -= 1
        elif c == "," and depth == 0:
            found.append(text[start:i].strip())
            start = i + 1
    if text[start:].strip():
        found.append(text[start:].strip())
    return found


def narrow(lines: list[str]) -> dict[str, list[int]]:
    """The functions to change, with the places of their 32-bit arguments."""
    uses: dict[str, int] = {}
    calls: dict[str, int] = {}
    places: dict[str, list[int]] = {}
    for line in lines:
        # metadata names functions too, but doesn't use them
        if "@" not in line or line[0] == "!":
            continue
        for name in SYMBOL.findall(line):
            uses[name] = uses.get(name, 0) + 1
        defined = line.startswith("define internal ")
        if (defined or CALL.match(line)) and (p := parts(line)):
            calls[p[1]] = calls.get(p[1], 0) + 1
            if defined:
                places[p[1]] = [i for i, a in enumerate(arguments(p[2])) if a.startswith("i32 ")]
    return {name: at for name, at in places.items() if at and uses[name] == calls[name]}


def define(line: str, at: list[int], out: list[str]) -> re.Pattern[str]:
    """Write a definition's first line, and return what finds its old
    arguments, which are called %narrow.N instead of %N from here on."""
    before, name, text, rest = parts(line)
    args = arguments(text)
    old = [args[i].split()[-1] for i in at]
    for i, v in zip(at, old):
        args[i] = f"{WIDE} %wide.{v[1:]}"
    out.append(f"{before}{name}({', '.join(args)}){rest}")
    return re.compile("|".join(rf"{re.escape(v)}(?![\w.$-])" for v in old))


def call(line: str, at: list[int], out: list[str], count: int) -> int:
    before, name, text, rest = parts(line)
    args = arguments(text)
    for i in at:
        v = args[i].split()[-1]
        if v in ("poison", "undef"):
            args[i] = f"i64 {v}"
        elif v[0] == "%":
            count += 1
            out.append(f"  %extended.{count} = zext i32 {v} to i64\n")
            args[i] = f"{WIDE} %extended.{count}"
        else:
            args[i] = f"{WIDE} {int(v) & 0xFFFFFFFF}"
    out.append(f"{before}{name}({', '.join(args)}){rest}")
    return count


def main() -> None:
    with open(sys.argv[1]) as src:
        lines = src.readlines()
    chosen = narrow(lines)
    out: list[str] = []
    count = 0
    old: re.Pattern[str] | None = None
    start: list[str] = []
    for line in lines:
        if line.startswith("define "):
            before, name, text, _ = parts(line)
            old = None
            if at := chosen.get(name):
                old = define(line, at, out)
                args = [a.split()[-1] for a in arguments(text)]
                # the first block takes the number after the arguments'
                start = [f"{sum(a[1:].isdigit() for a in args)}:\n"]
                start += [f"  %narrow.{args[i][1:]} = trunc i64 %wide.{args[i][1:]} to i32\n" for i in at]
                continue
        elif start:
            if LABEL.match(line):
                start[0] = line
                line = ""
            out += start
            start = []
        if old:
            line = old.sub(lambda m: "%narrow." + m[0][1:], line)
        if "@" in line and CALL.match(line) and (p := parts(line)) and p[1] in chosen:
            count = call(line, chosen[p[1]], out, count)
        elif line:
            out.append(line)
    with open(sys.argv[2], "w") as dst:
        dst.writelines(out)


if __name__ == "__main__":
    main()
