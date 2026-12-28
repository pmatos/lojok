"""Write files that compare universe levels: random levels over three
parameters, next to altered ones that are always equal (or never larger), or
that fail to be so for a few values of the parameters only.

    scripts/gen_level_tests.py tests/levels"""
import itertools, random

from export_file import File, block

PARAMS = "uvw"
VALUES = [dict(zip(PARAMS, x)) for x in itertools.product(range(5), repeat=3)]
WRONG = 40
rnd = random.Random(1)


def level(depth):
    if depth == 0 or rnd.random() < 0.2:
        return rnd.choice([0, 1, 2, "u", "v", "w"])
    kind = rnd.choice(["succ", "max", "max", "imax", "imax"])
    return (kind,) + tuple(level(depth - 1) for _ in range(1 if kind == "succ" else 2))


def altered(l):
    if rnd.random() < 0.25 or not isinstance(l, tuple):
        return rnd.choice([level(1), ("succ", l), ("max", l, level(1)), ("imax", level(1), l), ("imax", l, level(1))])
    l = list(l)
    i = rnd.randrange(1, len(l))
    l[i] = altered(l[i])
    if len(l) == 3 and rnd.random() < 0.15:
        l[1], l[2] = l[2], l[1]
    return tuple(l)


def value(l, values):
    if isinstance(l, int):
        return l
    if isinstance(l, str):
        return values[l]
    if l[0] == "succ":
        return value(l[1], values) + 1
    a, b = value(l[1], values), value(l[2], values)
    return 0 if l[0] == "imax" and b == 0 else max(a, b)


def put(f, l):
    if isinstance(l, int):
        return f.lit(l)
    if isinstance(l, str):
        return f.param(l)
    return f.put("il", {l[0]: put(f, l[1]) if l[0] == "succ" else [put(f, l[1]), put(f, l[2])]})


def equal(f, n, a, b):
    """A statement about Sort a, used for Sort b."""
    params = [f.param(p) for p in PARAMS]
    f.axiom("P%d" % n, f.pi(f.sort(put(f, ("succ", a))), f.sort(0)), PARAMS)
    P = f.const("P%d" % n, *params)
    f.axiom("h%d" % n, f.app(P, f.sort(put(f, a))), PARAMS)
    f.define("t%d" % n, f.app(P, f.sort(put(f, b))), f.const("h%d" % n, *params), PARAMS)


def fits(f, n, a, b):
    """A type in Sort (b + 1) with a field of type Sort a."""
    T = f.const("T%d" % n, *[f.param(p) for p in PARAMS])
    mk = f.pi(f.sort(put(f, a)), T)
    block(f, [("T%d" % n, f.sort(put(f, ("succ", b))), [("T%d.mk" % n, mk, 1)])], ps=PARAMS)


def pairs(holds):
    """Pairs for which holds is true everywhere, and pairs for which it is
    false for at most a tenth of the values."""
    right, wrong = [], []
    while len(right) < 100 or len(wrong) < WRONG:
        a = level(3)
        b = altered(a)
        misses = sum(not holds(value(a, v), value(b, v)) for v in VALUES)
        if a != b and misses == 0:
            right.append((a, b))
        elif 0 < misses <= len(VALUES) // 10:
            wrong.append((a, b))
    return right[:100], wrong[:WRONG]


for name, add, holds in (("equal", equal, lambda x, y: x == y), ("fits", fits, lambda x, y: x <= y)):
    right, wrong = pairs(holds)
    f = File()
    for n, (a, b) in enumerate(right):
        add(f, n, a, b)
    f.save(name, True, "100 pairs of levels")
    for n, (a, b) in enumerate(wrong):
        f = File()
        add(f, 0, a, b)
        f.save("%s_%02d_wrong" % (name, n), False, "%s and %s" % (a, b))


def chain(us, v):
    for u in reversed(us):
        v = ("imax", u, v)
    return v


def largest(us):
    r = us[0]
    for u in us[1:]:
        r = ("max", r, u)
    return r


# chains of 100 arrows from as many universes, whose cost must not double with
# every arrow: the levels, whether they are equal, and whether the first one is
# never larger
us = ["u%d" % i for i in range(100)]
one_more = us[:50] + [("succ", us[50])] + us[51:]
to_max = chain(us[:50], ("max", chain(us[50:], "v"), "w"))
both = ("max", ("imax", largest(us), "v"), ("imax", largest(us[:50]), "w"))
CHAINS = [
    ("chain", chain(us, "v"), ("imax", largest(us), "v"), True, True),
    ("chain_back", ("imax", largest(us), "v"), chain(us, "v"), True, True),
    ("chain_reversed", chain(us, "v"), chain(us[::-1], "v"), True, True),
    ("chain_max", to_max, ("max", both, "w"), True, True),
    ("chain_smaller", chain(us, "v"), ("max", largest(us), "v"), False, True),
    ("chain_larger", ("max", largest(us), "v"), chain(us, "v"), False, False),
    ("chain_last", chain(us, "v"), ("imax", largest(us[:99]), "v"), False, False),
    ("chain_first", chain(us, "v"), ("imax", largest(us[1:]), "v"), False, False),
    ("chain_succ", chain(one_more, "v"), ("imax", largest(us), "v"), False, False),
    ("chain_end", chain(us, "v"), ("imax", largest(us), "w"), False, False),
]
PARAMS = us + ["v", "w"]
for name, a, b, same, below in CHAINS:
    for kind, add, ok in (("equal", equal, same), ("fits", fits, below)):
        f = File()
        add(f, 0, a, b)
        f.save("%s_%s%s" % (kind, name, "" if ok else "_wrong"), ok)
