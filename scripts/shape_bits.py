#!/usr/bin/env python3
"""The places that tell the shapes of a half of a binder line apart.

run512 (lojok/run512.mojo) picks the shape of each half of a lam or forallE
line by a few of the 64 bits that say which of its bytes come after '9'.
`_bits_of` in lojok/lines.mojo has these places for each kind of half and
each number of digits of the line's own id. This script checks them, or
searches for new ones when the form of a line or the tables change:

    scripts/shape_bits.py            check the places in lojok/lines.mojo
    scripts/shape_bits.py --search   find places, and print them as _bits_of has them

Two shapes are told apart if at one of the places both are known and differ.
Past its end, and past the first bytes of what follows it, a half is not
known, and its shape is entered for every value of such a bit, so few of
these keep the tables small.
"""

import math
import random
import re
import sys
from pathlib import Path

INFO = ["default", "implicit", "strictImplicit", "instImplicit"]
KINDS = ["lam head", "forallE head", "lam rest", "forallE rest"]


def halves(kind, w):
    """The texts of all halves of one kind for ids of w digits, each with the
    start of what follows it. A digit stands for any number of its length."""
    out = []
    if kind < 2:
        for i in INFO:
            for b in range(1, w + 1):
                if kind == 0:
                    # a lam line is read from its id on
                    h = "0" * w + ',"lam":{"binderInfo":"' + i + '","body":' + "0" * b
                else:
                    h = '{"forallE":{"binderInfo":"' + i + '","body":' + "0" * b
                # the other half must tell where the number ends
                if len(h) + 3 <= 64:
                    out.append((h, ',"name":0'))
    else:
        # a name of 9 digits is only read where ids have 9
        for m in range(1, 10 if w == 9 else 9):
            for t in range(1, w + 1):
                h = ',"name":' + "0" * m + ',"type":' + "0" * t
                h += "}}\n" if kind == 2 else '},"ie":' + "0" * w + "}\n"
                if len(h) <= 64:
                    out.append((h, '{"'))
    return out


def pattern(half):
    text, after = half
    p = [1 if c > "9" else 0 for c in text + after][:64]
    return p + [None] * (64 - len(p))


def conflicts(pats, places):
    keys = [tuple(p[i] for i in places) for p in pats]
    n = 0
    for i, a in enumerate(keys):
        for b in keys[i + 1 :]:
            if all(x is None or y is None or x == y for x, y in zip(a, b)):
                n += 1
    return n


def entries(pats, places):
    """How many places of the table the shapes take."""
    return sum(2 ** sum(1 for i in places if p[i] is None) for p in pats)


def anneal(pats, k, steps=4000):
    cand = [i for i in range(6, 64) if len({p[i] for p in pats} - {None}) > 1]
    k = min(k, len(cand))
    places = random.sample(cand, k)
    c = conflicts(pats, places)
    best = (c, sorted(places))
    heat = 2.0
    for _ in range(steps):
        if c == 0:
            break
        i = random.randrange(k)
        q = random.choice(cand)
        if q in places:
            continue
        new = places[:i] + [q] + places[i + 1 :]
        d = conflicts(pats, new)
        if d <= c or random.random() < math.exp((c - d) / heat):
            places, c = new, d
            if c < best[0]:
                best = (c, sorted(places))
        heat = max(0.05, heat * 0.999)
    return best


def committed():
    src = (Path(__file__).resolve().parent.parent / "lojok" / "lines.mojo").read_text()
    body = src[src.index("def _bits_of") :]
    body = body[body.index("= [") : body.index("return bits")]
    bits = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", body)]
    assert len(bits) == 32, len(bits)
    return bits


def main():
    search = "--search" in sys.argv[1:]
    random.seed(3)
    bits = [] if search else committed()
    bad = 0
    for kind in range(4):
        for w in range(2, 10):
            pats = [pattern(h) for h in halves(kind, w)]
            if search:
                found = None
                for k in range(3, 13):
                    for _ in range(3):
                        found = anneal(pats, k)
                        if found[0] == 0:
                            break
                    if found[0] == 0:
                        break
                places = found[1]
                bits.append(sum(1 << i for i in places))
            else:
                places = [i for i in range(6, 64) if bits[8 * kind + w - 2] >> i & 1]
            c = conflicts(pats, places)
            bad += c
            print(
                f"{KINDS[kind]:13} ids of {w}: {len(pats):3} shapes, {len(places):2} places, "
                f"{entries(pats, places):4} entries, {c} alike"
            )
    if search:
        for i in range(0, 32, 4):
            print("        " + ", ".join(hex(b) for b in bits[i : i + 4]) + ",")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
