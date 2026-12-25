#!/usr/bin/env python3
"""Check that rewritten LLVM IR still does what it did.

    scripts/check_rewrite.py BEFORE.ll AFTER.ll

For the scripts that change the optimised IR: sink_addresses.py, widen_ids.py
and spare_registers.py. They may move, copy and drop instructions that only
compute a value, and pass or keep a 32-bit number in 64 bits. llc finds a value
that is used before it is made or has the wrong type, but not a wrong value.
This does, without trusting any name the scripts give:

- A function keeps its blocks, and each block its steps: everything that is not
  known to only compute a value, in the same order. Steps at the same place
  stand for each other, and so do arguments.
- A computed value is its operation on such steps and arguments, however often
  it is made and where. Addresses and sums are compared as sums.
- Each step has to have the same text with the same values for its operands.
- The one other change is from i32 to i64, for a phi or for an argument in a
  definition and every call of it. The new one then stands for the old one
  with zeros above, and is only right if it gets such values.

Anything else that differs is an error, so this can refuse a right rewrite but
should not pass a wrong one.
"""

import re
import sys

NAME = r'%(?:"[^"]*"|[-\w.$]+)'
TOKEN = re.compile(rf'(label )?({NAME})|"(?:[^"\\]|\\.)*"')
SYMBOL = re.compile(r'@"(?:[^"\\]|\\.)*"|@[\w.$-]+')
DEFINITION = re.compile(rf"\s+({NAME}) = (.*)", re.S)
LABEL = re.compile(r'("[^"]*"|[-\w.$]+):')
INCOMING = re.compile(rf"\[ ([^\[\]]+?), ({NAME}) \]")
PURE = re.compile(
    r"(?:getelementptr|icmp|fcmp|extractvalue|insertvalue|zext|sext|trunc|shl|lshr|ashr|add|sub|mul|and|or|xor"
    r"|select|insertelement|extractelement|shufflevector|bitcast|inttoptr|ptrtoint|fneg|fadd|fsub|fmul"
    r"|uitofp|sitofp)\b"
)
# operations on 64 bits that are sums, without what they promise not to do
ADDRESS = re.compile(
    r"getelementptr ((?:inbounds |nuw |nusw )*)(i8|i16|i32|i64|ptr|\[\d+ x i8\]), ptr (.+), i64 (-?\w+|" + NAME + r")$"
)
SUM = re.compile(rf"(add|sub|shl|mul) ((?:nuw |nsw )*)i64 ({NAME}|-?\d+), ({NAME}|-?\d+)$")
SAME = re.compile(rf"(?:inttoptr i64|ptrtoint ptr) ({NAME}) to (?:ptr|i64)$")
WIDEN = re.compile(rf"zext ((?:nneg )?)i32 ({NAME}|-?\d+) to i64$")
HALF = re.compile(rf"trunc ((?:nuw |nsw )*)i64 ({NAME}) to i32$")
FIXED = re.compile(r"inttoptr \(i64 (\d+) to ptr\)$")
SIZES = {"i8": 1, "i16": 2, "i32": 4, "i64": 8, "ptr": 8}
ALL = (1 << 64) - 1
WIDE = "i64 noundef range(i64 0, 4294967296)"


class Wrong(Exception):
    pass


def need(ok: bool, what: str, *lines: str) -> None:
    if not ok:
        raise Wrong("\n    ".join([what, *(line.strip()[:400] for line in lines)]))


def split(line: str) -> tuple[str, str, list[str], str]:
    """A definition's or a call's line: what is before the function's name, the
    name, the arguments and the rest."""
    m = next((m for m in SYMBOL.finditer(line) if line[m.end() : m.end() + 1] == "("), None)
    need(m is not None, "no function in", line)
    args, depth, quoted, start = [], 0, False, m.end() + 1
    for i in range(m.end(), len(line)):
        c = line[i]
        if c == '"':
            quoted = not quoted
        elif quoted:
            continue
        elif c in "([{<":
            depth += 1
        elif c in ")]}>":
            depth -= 1
        if (c == "," and depth == 1) or depth == 0:
            if line[start:i].strip():
                args.append(line[start:i].strip())
            start = i + 1
        if depth == 0:
            return line[: m.start()], m[0], args, line[i + 1 :]
    raise Wrong("no end of the arguments in " + line)


class Terms:
    """Values by number: equal ones have the same number."""

    def __init__(self) -> None:
        self.numbers: dict[tuple, int] = {}
        self.keys: list[tuple] = []

    def number(self, *key) -> int:
        if key not in self.numbers:
            self.numbers[key] = len(self.keys)
            self.keys.append(key)
        return self.numbers[key]

    def parts(self, t: int) -> tuple[int, dict[int, int]]:
        key = self.keys[t]
        return (key[1], dict(key[2])) if key[0] == "sum" else (0, {t: 1})

    def sum(self, *summands: tuple[int, int]) -> int:
        """The sum of terms, each times a number."""
        at, total = 0, {}
        for t, times in summands:
            constant, terms = self.parts(t)
            at += constant * times
            for u, n in terms.items():
                total[u] = (total.get(u, 0) + n * times) & ALL
        rest = tuple(sorted((u, n) for u, n in total.items() if n))
        if at & ALL == 0 and len(rest) == 1 and rest[0][1] == 1:
            return rest[0][0]
        return self.number("sum", at & ALL, rest)

    def constant(self, n: int) -> int:
        return self.number("sum", n & ALL, ())

    def widened(self, t: int) -> int:
        return self.number("widened", t)


class Side:
    """One of the two versions of a function."""

    def __init__(self, lines: list[str], terms: Terms):
        self.terms = terms
        self.head = split(lines[0])
        self.blocks: list[list[str]] = [[]]
        self.labels: dict[str, int] = {}
        self.made: dict[str, str] = {}
        self.known: dict[str, int] = {}
        # what operations promise: each has to be promised before as well
        self.promises: set[tuple] = set()
        started = False
        for line in lines[1:-1]:
            if m := LABEL.match(line):
                if started:
                    self.blocks.append([])
                self.labels["%" + m[1]] = len(self.blocks) - 1
                started = True
                continue
            if not line.strip():
                continue
            started = True
            if line.startswith(("   ", "  ]")):
                self.blocks[-1][-1] += " " + line.strip()
                continue
            m = DEFINITION.match(line)
            if m and PURE.match(m[2]):
                self.made[m[1]] = m[2]
            else:
                self.blocks[-1].append(line)

    def value(self, text: str) -> int:
        """The term of an operand of 64 bits."""
        if text[0] == "%":
            return self.term(text)
        if m := FIXED.match(text):
            return self.terms.constant(int(m[1]))
        if re.fullmatch(r"-?\d+", text):
            return self.terms.constant(int(text))
        return self.terms.number("text", text)

    def term(self, name: str) -> int:
        if name not in self.known:
            need(name in self.made, "not defined: " + name)
            # a value does not depend on itself but through a phi
            self.known[name] = -1
            self.known[name] = self.compute(self.made[name])
        need(self.known[name] >= 0, "depends on itself: " + name)
        return self.known[name]

    def compute(self, op: str) -> int:
        t = self.terms
        promise, r = "", -1
        if m := ADDRESS.match(op):
            size = SIZES.get(m[2]) or int(m[2][1:].split()[0])
            promise = m[1]
            r = t.sum((self.value(m[3]), 1), (self.value(m[4]), size))
        elif m := SUM.match(op):
            a, b = self.value(m[3]), self.value(m[4])
            promise = m[2]
            if m[1] in ("add", "sub"):
                r = t.sum((a, 1), (b, 1 if m[1] == "add" else -1))
            elif m[4][0] != "%":
                r = t.sum((a, int(m[4]) if m[1] == "mul" else 1 << int(m[4])))
        elif m := SAME.match(op):
            r = self.value(m[1])
        elif m := WIDEN.match(op):
            promise = m[1]
            r = t.widened(self.value(m[2])) if m[2][0] == "%" else t.constant(int(m[2]) & 0xFFFFFFFF)
        elif m := HALF.match(op):
            whole = self.value(m[2])
            key = t.keys[whole]
            promise = m[1]
            r = key[1] if key[0] == "widened" else t.number("half", whole)
        if r < 0:
            return t.number("text", self.text(op))
        if promise:
            self.promises.add((op.split()[0], promise, r))
        return r

    def text(self, line: str) -> str:
        """The line with its operands' terms for their names."""

        def term(m: re.Match) -> str:
            if m[2] is None:
                return m[0]
            if m[1]:
                need(m[2] in self.labels, "no such block: " + m[2])
                return f"block {self.labels[m[2]]}"
            return f"<{self.term(m[2])}>"

        return TOKEN.sub(term, line)

    def phi(self, op: str) -> tuple[str, list[tuple[str, int]]]:
        """A phi's type, and its values with the blocks they come from."""
        # a first block without a label is named by its number
        kind = op.split(" [ ")[0].removeprefix("phi ")
        found = INCOMING.findall(op)
        need(all(b in self.labels or b not in self.known and b not in self.made for _, b in found), "no such block", op)
        return kind, [(v, self.labels.get(b, 0)) for v, b in found]


Changed = dict[str, set[int]]


def heads(old: list[str], new: list[str]) -> Changed:
    """The functions with arguments of 64 bits instead of 32."""
    changed: Changed = {}
    for a, b in zip(old, new):
        if a != b:
            _, name, was, _ = split(a)
            _, _, now, _ = split(b)
            changed[name] = {i for i, (x, y) in enumerate(zip(was, now)) if x.startswith("i32 ") and y.startswith("i64 ")}
    return changed


def check_function(old: list[str], new: list[str], changed: Changed) -> None:
    terms = Terms()
    a, b = Side(old, terms), Side(new, terms)
    name = a.head[1]
    need(a.head[0] == b.head[0] and name == b.head[1] and a.head[3] == b.head[3], "another function", old[0], new[0])
    need(len(a.head[2]) == len(b.head[2]), "other arguments", old[0], new[0])
    for i, (x, y) in enumerate(zip(a.head[2], b.head[2])):
        t = terms.number("argument", i)
        before, _, v = x.rpartition(" ")
        after, _, w = y.rpartition(" ")
        a.known[v] = t
        if i in changed.get(name, ()):
            # what was promised about it may be lost
            need(after == WIDE, "another type", y)
            b.known[w] = terms.widened(t)
        else:
            need(before == after, "another argument", x, y)
            b.known[w] = t
    need(len(a.blocks) == len(b.blocks), "other blocks", old[0])
    # first what stands for what
    for n, (p, q) in enumerate(zip(a.blocks, b.blocks)):
        need(len(p) == len(q), f"other steps in block {n}", old[0])
        for i, (x, y) in enumerate(zip(p, q)):
            d, e = DEFINITION.match(x), DEFINITION.match(y)
            need((d is None) == (e is None), "another step", x, y)
            if d:
                t = terms.number("step", n, i)
                a.known[d[1]] = t
                b.known[e[1]] = terms.widened(t) if d[2].startswith("phi i32 ") and e[2].startswith("phi i64 ") else t
    for p, q in zip(a.blocks, b.blocks):
        for x, y in zip(p, q):
            check_step(a, b, x, y, changed)
    for op, promise, t in b.promises:
        need((op, promise, t) in a.promises or any(o == op and u == t and set(promise.split()) <= set(f.split())
             for o, f, u in a.promises), f"{op} promises {promise}")


def check_step(a: Side, b: Side, x: str, y: str, changed: Changed) -> None:
    d, e = DEFINITION.match(x), DEFINITION.match(y)
    p, q = (d[2], e[2]) if d else (x, y)
    if p.startswith("phi "):
        need(q.startswith("phi "), "another step", x, y)
        (s, was), (t, now) = a.phi(p), b.phi(q)
        wider = (s, t) == ("i32", "i64")
        need((s == t or wider) and len(was) == len(now), "another phi", x, y)
        for (v, i), (w, j) in zip(was, now):
            need(i == j and (same_wide(a, b, v, w) if wider else a.text(v) == b.text(w)), f"another value: {v}, {w}", x, y)
        return
    if "@" in p and "call " in p and changed:
        names = [s for s in SYMBOL.findall(q) if s in changed]
        if names:
            before, name, was, rest = split(p)
            after, other, now, end = split(q)
            need([name] == names and name == other and "asm " not in q, "not a plain call", y)
            need(a.text(before) == b.text(after) and a.text(rest) == b.text(end) and len(was) == len(now), "another call", x, y)
            for i, (v, w) in enumerate(zip(was, now)):
                if i in changed[name]:
                    need(w.rpartition(" ")[0] in ("i64", WIDE) and v.startswith("i32 "), "another type", v, w)
                    need(same_wide(a, b, v.split()[-1], w.split()[-1]), "another value", v, w, y)
                else:
                    need(a.text(v) == b.text(w), "another value", v, w, y)
            return
    need(a.text(p) == b.text(q), "another step", x, y)
    need(not any(s in changed for s in SYMBOL.findall(q)), "used by its address", y)


def same_wide(a: Side, b: Side, v: str, w: str) -> bool:
    """Whether w is the 32-bit v with zeros above."""
    if v in ("undef", "poison"):
        return w in (v, "0")
    if w[0] != "%":
        return v[0] != "%" and int(v) & 0xFFFFFFFF == int(w)
    wide = b.term(w)
    return wide == (a.terms.widened(a.term(v)) if v[0] == "%" else a.terms.constant(int(v) & 0xFFFFFFFF))


def functions(path: str) -> tuple[list[str], list[list[str]]]:
    """The lines outside of functions, and the functions' lines."""
    outside, inside, function = [], [], None
    with open(path) as src:
        for line in src.read().split("\n"):
            if function is None and line.startswith("define "):
                function = []
            if function is None:
                if line.strip():
                    outside.append(line)
                continue
            function.append(line)
            if line == "}":
                inside.append(function)
                function = None
    return outside, inside


def main() -> int:
    sys.setrecursionlimit(100_000)
    (rest, old), (other, new) = functions(sys.argv[1]), functions(sys.argv[2])
    wrong = 0
    try:
        need(rest == other, "something outside of the functions differs")
        need(len(old) == len(new), "another number of functions")
        changed = heads([f[0] for f in old], [f[0] for f in new])
        for line in rest:
            if line[0] != "!":
                need(not any(s in changed for s in SYMBOL.findall(line)), "used by its address", line)
        for f, g in zip(old, new):
            if f != g or changed:
                try:
                    check_function(f, g, changed)
                except Wrong as e:
                    wrong += 1
                    print(f"check_rewrite: {split(f[0])[1][:200]}\n  {e}", file=sys.stderr)
    except Wrong as e:
        wrong += 1
        print(f"check_rewrite: {e}", file=sys.stderr)
    if wrong:
        print(f"check_rewrite: {wrong} differences between {sys.argv[1]} and {sys.argv[2]}", file=sys.stderr)
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
