#!/usr/bin/env python3
"""Leave out register work that only rare paths need, or no path.

    scripts/spare_registers.py IN.ll FREQUENCIES OUT.ll

FREQUENCIES is what opt -passes='print<block-freq>' says about IN.ll. Two
steps, on the optimised IR of each function:

Late: LLVM makes a value once, before the first branch to a use of it, also
when all uses are on paths that seldom run, and then keeps a register for it.
A value that one cheap instruction makes from one other value is made again in
each block that uses it, if these blocks together run clearly less often.

Wide: the ids of the checker are 32-bit numbers, and most uses are 64-bit
indexes. x86-64 clears the upper half of a register with every 32-bit result,
but llc only relies on that inside a block, and adds a move in any other. A
number that is widened in another block than its own is kept as 64 bits here,
and so are the phis on its way; uses as 32 bits take the lower half, for free.
"""

import collections
import re
import sys

NAME = r'%(?:"[^"]*"|[-a-zA-Z$._0-9]+)'
VALUE = re.compile(NAME)
DEFINITION = re.compile(r"  (" + NAME + r") = (.*)")
LABEL = re.compile(r'("[^"]*"|[-a-zA-Z$._0-9]+):')
INCOMING = re.compile(r"\[ ([^\[\]]+?), (" + NAME + r") \]")
WIDENED = re.compile(r"zext (?:nneg )?i32 (" + NAME + r") to i64$")
CHEAP = re.compile(r"(?:lshr|shl|and|or|xor|add|sub|trunc|zext|sext|mul)\b(?! <)|getelementptr ")
FREQUENCY = re.compile(r" - .*float = ([^,]+), int = ")
RARER = 0.6


def variant(name: str, suffix: str) -> str:
    return name[:-1] + suffix + '"' if name.endswith('"') else '%"' + name[1:] + suffix + '"'


def replace(line: str, names: dict[str, str]) -> str:
    """The line with other names for the values it uses."""
    m = DEFINITION.match(line)
    at = m.start(2) if m else 0
    return line[:at] + VALUE.sub(lambda u: names.get(u[0], u[0]), line[at:])


class Function:
    """The lines of a function, by block. New lines go to the start of a block,
    behind its phis, to its end, or behind another line."""

    def __init__(self, lines: list[str]):
        self.lines = lines
        self.block = [0] * len(lines)
        self.labels: dict[str, int] = {}
        self.start: dict[int, int] = {}
        self.end: dict[int, int] = {}
        self.defined: dict[str, int] = {}
        self.uses = collections.defaultdict(set)
        self.at_start = collections.defaultdict(list)
        self.at_end = collections.defaultdict(list)
        self.behind = collections.defaultdict(list)
        self.dropped: set[int] = set()
        b = 0
        for i in range(1, len(lines) - 1):
            line = lines[i]
            if m := LABEL.match(line):
                b += b in self.end
                self.labels["%" + m[1]] = b
            self.block[i] = b
            if line.startswith("  "):
                if b not in self.start and " = phi " not in line:
                    self.start[b] = i
                if not line.startswith(("   ", "  ]")):
                    self.end[b] = i
            m = DEFINITION.match(line)
            if m:
                self.defined[m[1]] = i
            for name in VALUE.findall(m[2] if m else line):
                self.uses[name].add(i)

    def home(self, name: str) -> int:
        """The block that defines a value; arguments are in the first one."""
        return self.block[self.defined[name]] if name in self.defined else 0

    def incoming(self, i: int) -> list[tuple[str, int]]:
        """The values of the phi in line i, each with the block it is from."""
        # a first block without a label is named by its number
        return [(v, self.labels.get(b, 0)) for v, b in INCOMING.findall(self.lines[i])]

    def text(self) -> list[str]:
        out = []
        for i, line in enumerate(self.lines):
            b = self.block[i]
            if i == self.start.get(b):
                out += self.at_start[b]
            if i == self.end.get(b):
                out += self.at_end[b]
            if i not in self.dropped:
                out.append(line)
            out += self.behind[i]
        return out


def late(lines: list[str], often: list[float]) -> list[str]:
    f = Function(lines)
    assert max(f.block) + 1 == len(often), "frequencies of another file"
    # the copies made so far: their block and text, by a key below 0
    copies: dict[int, tuple[int, str]] = {}
    line_of = lambda i: copies[i][1] if i < 0 else f.lines[i]
    # from the last one up, so that what a copy uses may follow it
    for v, i in sorted(f.defined.items(), key=lambda d: -d[1]):
        made = DEFINITION.match(f.lines[i])[2]
        source = set(VALUE.findall(made))
        if not CHEAP.match(made) or "!" in made or len(source) != 1:
            continue
        sites = collections.defaultdict(list)
        for u in sorted(f.uses[v]):
            if " = phi " in line_of(u):
                for b in {b for x, b in f.incoming(u) if x == v}:
                    sites[b].append(u)
            else:
                sites[copies[u][0] if u < 0 else f.block[u]].append(u)
        if not sites or f.block[i] in sites or sum(often[b] for b in sites) >= RARER * often[f.block[i]]:
            continue
        for b, users in sites.items():
            copy = variant(v, f".c{b}")
            key = -1 - len(copies)
            copies[key] = (b, f"  {copy} = {made}")
            only_phis = all(" = phi " in line_of(u) for u in users)
            (f.at_end if only_phis else f.at_start)[b].insert(0, key)
            f.uses[next(iter(source))].add(key)
            for u in users:
                line = line_of(u)
                if u < 0:
                    copies[u] = (copies[u][0], replace(line, {v: copy}))
                elif " = phi " in line:
                    f.lines[u] = INCOMING.sub(
                        lambda m: f"[ {copy}, {m[2]} ]" if m[1] == v and f.labels.get(m[2], 0) == b else m[0], line
                    )
                else:
                    f.lines[u] = replace(line, {v: copy})
        f.dropped.add(i)
        f.uses[next(iter(source))].discard(i)
    for places in (f.at_start, f.at_end):
        for b in places:
            places[b] = [copies[key][1] for key in places[b]]
    return f.text()


def wide(lines: list[str]) -> list[str]:
    f = Function(lines)
    widened = collections.defaultdict(list)
    for v, i in f.defined.items():
        if m := WIDENED.match(DEFINITION.match(lines[i])[2]):
            widened[m[1]].append((v, i))
    is_phi = lambda v: v in f.defined and " = phi i32 " in lines[f.defined[v]]
    phis: set[str] = set()
    values: set[str] = set()
    todo = [v for v in widened if is_phi(v)]
    while todo:
        p = todo.pop()
        if p in phis:
            continue
        phis.add(p)
        for v, _ in f.incoming(f.defined[p]):
            if is_phi(v):
                todo.append(v)
            elif v[0] == "%":
                values.add(v)
    for v, zexts in widened.items():
        if v in f.defined and not is_phi(v) and any(f.block[i] != f.home(v) for _, i in zexts):
            values.add(v)
    if not phis and not values:
        return lines

    new_names = {}
    for v in phis | values:
        for z, i in widened[v]:
            new_names[z] = variant(v, ".w")
            f.dropped.add(i)
    for v in sorted(values):
        line = f"  {variant(v, '.w')} = zext i32 {v} to i64"
        if v in f.defined:
            f.behind[f.defined[v]].append(line)
        else:
            f.at_start[0].append(line)

    # the phis whose value the function returns: they need no index
    returned = {i for v, i in f.defined.items() for u in f.uses[v] if lines[u] == f"  ret i32 {v}"}
    todo = list(returned)
    while todo:
        i = todo.pop()
        if " = phi " in lines[i]:
            for v, _ in f.incoming(i):
                if v in f.defined and f.defined[v] not in returned:
                    returned.add(f.defined[v])
                    todo.append(f.defined[v])

    wide_phis = {f.defined[p] for p in phis}
    lower: dict[tuple[str, int], str] = {}

    def lower_half(v: str, b: int, places) -> str:
        if (v, b) not in lower:
            lower[v, b] = variant(v, f".t{b}")
            places[b].append(f"  {lower[v, b]} = trunc i64 {variant(v, '.w')} to i32")
        return lower[v, b]

    names = collections.defaultdict(dict)
    narrow_phis = set()
    for v in sorted(phis | values):
        for i in sorted(f.uses[v] - f.dropped - wide_phis):
            if " = phi " in lines[i]:
                narrow_phis.add(i)
            elif v in phis or f.block[i] != f.home(v):
                names[i][v] = lower_half(v, f.block[i], f.at_start)
    for i in sorted(narrow_phis):

        def narrow(m: re.Match) -> str:
            v, b = m[1], f.labels.get(m[2], 0)
            if v not in phis and (v not in values or b == f.home(v) or i in returned):
                return m[0]
            return f"[ {lower_half(v, b, f.at_end)}, {m[2]} ]"

        f.lines[i] = INCOMING.sub(narrow, lines[i])

    def widen(m: re.Match) -> str:
        v = m[1]
        if v[0] == "%":
            v = variant(v, ".w")
        elif v[0] == "-":
            v = str(int(v) + (1 << 32))
        elif v == "undef":
            v = "0"
        return f"[ {v}, {m[2]} ]"

    for p in phis:
        i = f.defined[p]
        f.lines[i] = f"  {variant(p, '.w')} = phi i64 " + INCOMING.sub(widen, lines[i].split(" = phi i32 ")[1])
    for i, line in enumerate(f.lines):
        if i not in wide_phis and VALUE.search(line):
            f.lines[i] = replace(line, new_names | names.get(i, {}))
    return f.text()


def main() -> None:
    often: list[list[float]] = []
    with open(sys.argv[2]) as src:
        for line in src:
            if line.startswith("block-frequency-info: "):
                often.append([])
            elif m := FREQUENCY.match(line):
                often[-1].append(float(m[1]))
    with open(sys.argv[1]) as src:
        lines = src.read().split("\n")
    out = []
    functions = iter(often)
    i = 0
    while i < len(lines):
        if lines[i].startswith("define "):
            j = lines.index("}", i) + 1
            out += wide(late(lines[i:j], next(functions)))
            i = j
        else:
            out.append(lines[i])
            i += 1
    assert next(functions, None) is None, "frequencies of another file"
    with open(sys.argv[3], "w") as dst:
        dst.write("\n".join(out))


main()
