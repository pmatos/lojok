"""Write small declaration files that repeat a term or a constant where one
part of a cache key differs."""
from export_file import File, block, copied


# Two constants with the same universe arguments, whose parameter lists differ
# in one name. The type of the second one must use its own names.
for n in range(1, 5):
    for i in range(n):
        names = ["u%d" % j for j in range(n)]
        other = names[:i] + ["v"] + names[i + 1:]
        for bad in (False, True):
            f = File()
            f.axiom("A", f.sort(f.param(names[i])), names)
            f.axiom("B", f.sort(f.param("v")), other)
            ones = [f.lit(1)] * n
            one = f.sort(f.lit(1))
            f.define("first", one, f.const("A", *ones))
            if bad:
                f.define("second", f.sort(f.param("v")), f.const("B", *ones), ["v"])
            else:
                f.define("second", one, f.const("B", *ones))
            f.save("params_%d_%d%s" % (n, i, "_wrong" if bad else ""), not bad)

# Two constants with the same universe parameters in another order, applied to
# the same levels. Each must put them for its own order.
for n in range(2, 6):
    names = ["u%d" % j for j in range(n)]
    for i in range(n - 1):
        other = names[:i] + [names[i + 1], names[i]] + names[i + 2:]
        for bad in (False, True):
            f = File()
            f.axiom("A", f.sort(f.param(names[i])), names)
            f.axiom("B", f.sort(f.param(names[i])), other)
            levels = [f.lit(j + 1) for j in range(n)]
            f.define("first", f.sort(levels[i]), f.const("A", *levels))
            f.define("second", f.sort(levels[i if bad else i + 1]), f.const("B", *levels))
            f.save("params_order_%d_%d%s" % (n, i, "_wrong" if bad else ""), not bad)

# The same term in two declarations, which names all universe parameters of the
# first one. The second one has them in another order, or one more, or lacks
# one, or has another one in its place. The term is a constant with all of
# them, or a type with a sort for each.
for n in (1, 2, 4, 5):
    names = ["u%d" % j for j in range(n)]
    lists = {"reversed": names[::-1], "more": ["w"] + names, "last": names[1:] + ["w", names[0]]}
    for i in range(n):
        lists["lacks_%d_wrong" % i] = names[:i] + names[i + 1:]
        lists["other_%d_wrong" % i] = names[:i] + ["w"] + names[i + 1:]
    for sorts in (False, True):
        for what, ps in lists.items():
            f = File()
            prop = f.sort(0)
            f.n("w")
            us = [f.param(u) for u in names]
            f.axiom("q", prop)
            q = f.const("q")
            if sorts:
                term = f.pi(*[f.sort(u) for u in us], q)
            else:
                f.axiom("P", f.pi(prop, prop, prop), names)
                term = f.app(f.const("P", *us), q, q)
            f.define("first", prop, f.pi(term, term), names)
            f.define("second", prop, f.pi(term, term, q), ps)
            f.save("params_%s_%d_%s" % ("sorts" if sorts else "const", n, what), not what.endswith("wrong"))

# The same head of an application in two declarations, of which only the first
# one has the universe parameter that it names.
for args in (1, 2):
    for ps in ((), ("v",), ("v", "w")):
        f = File()
        prop = f.sort(0)
        f.axiom("P", f.pi(*[prop] * (args + 1)), ["u"])
        f.axiom("q", prop)
        f.axiom("r", prop)
        P = f.const("P", f.param("u"))
        mk = lambda *a: f.app(P, *a)
        q, r = f.const("q"), f.const("r")
        f.define("first", prop, mk(*[q] * args), ["u"])
        f.define("second", prop, mk(*([q] * (args - 1) + [r])), ps)
        f.save("head_level_%d_%d_wrong" % (args, len(ps)), False)

# A term that names a universe parameter: its value depends on the level that
# the definition is used at, and it may be checked again only where that
# parameter is declared. With n variables, or an argument with none. Terms of
# more than 12 are remembered in another way than the others.
def level_terms(f, n):
    """Terms over the last n variables, of type A or, for a function, A -> A."""
    A, u = f.const("A"), f.param("u")
    if n == 0:
        C, a = f.const("C", u), f.const("a")
        return {
            "const": f.app(f.const("c"), C),
            "app": f.app(f.const("c"), f.app(f.const("H", u), a)),
            "second": f.app(f.const("d"), a, C),
            "lam": f.lam(A, f.app(f.const("d"), f.var(0), C)),
            "all": f.app(f.const("all"), f.pi(A, f.app(f.const("W"), C))),
        }
    xs = lambda up=0: [f.var(i + up) for i in range(n)]
    C = f.const("C", u)
    return {
        "app": f.app(C, *xs()),
        "nested": f.app(f.const("c"), f.app(C, *xs())),
        "let": f.let(A, f.app(C, *xs()), f.app(f.const("d"), f.var(0), f.var(n))),
        "beta": f.app(f.lam(A, f.app(C, *xs(1))), f.var(0)),
        "head": f.app(f.app(f.const("H", u), *xs()), f.var(0)),
        "lam": f.lam(A, f.app(C, *xs(1))),
        "all": f.app(f.const("all"), f.pi(A, f.app(f.const("W"), f.app(C, *xs(1))))),
    }


def level_start(n):
    f = File()
    prop = f.sort(0)
    f.axiom("A", f.sort(f.lit(1)))
    A = f.const("A")
    f.axiom("a", A)
    f.axiom("c", f.pi(A, A))
    f.axiom("d", f.pi(A, A, A))
    f.axiom("C", f.pi(*[A] * n, A), ["u"])
    f.axiom("H", f.pi(*[A] * n, A, A), ["u"])
    f.axiom("W", f.pi(A, prop))
    f.axiom("V", f.pi(f.pi(A, A), prop))
    f.axiom("all", f.pi(prop, A))
    return f


for n in (0, 1, 5, 13):
    for what in level_terms(level_start(n), n):
        for bad in (False, True):
            f = level_start(n)
            A = f.const("A")
            t = level_terms(f, n)[what]
            to, says = (f.pi(A, A), "V") if what == "lam" else (A, "W")
            f.define("g", f.pi(*[A] * n, to), f.lam(*[A] * n, t), ["u"])
            f.define("k", f.pi(*[A] * n, to), f.lam(*[A] * n, t), ["u"])
            used = lambda name, k: f.app(f.const(says), f.app(f.const(name, f.lit(k)), *[f.const("a")] * n))
            f.axiom("h", used("g", 1))
            f.define("t", used("k", 2 if bad else 1), f.const("h"))
            f.save("level_value_%s_%d%s" % (what, n, "_wrong" if bad else ""), not bad)
        for i, ps in enumerate((("u",), ("v", "u"), (), ("v",))):
            f = level_start(n)
            A = f.const("A")
            t = level_terms(f, n)[what]
            to = f.pi(A, A) if what == "lam" else A
            f.define("g", f.pi(*[A] * n, to), f.lam(*[A] * n, t), ["u"])
            f.define("k", f.pi(*[A] * n, to), f.lam(*[A] * n, t), ps)
            f.save("level_check_%s_%d_%d%s" % (what, n, i, "" if i < 2 else "_wrong"), i < 2)

# The same, but with so many other declarations of one parameter each between
# the two that the numbers of the two lists of parameters differ in high bits
# alone.
for bad in (False, True):
    f = level_start(5)
    A = f.const("A")
    t = level_terms(f, 5)["app"]
    to = f.pi(*[A] * 5, A)
    f.define("g", to, f.lam(*[A] * 5, t), ["u"])
    for i in range(2047):
        f.axiom("p%d" % i, f.sort(f.param("p%d" % i)), ["p%d" % i])
    f.define("k", to, f.lam(*[A] * 5, t), ["v"] if bad else ["v", "u"])
    f.save("level_check_many%s" % ("_wrong" if bad else ""), not bad)

# A chain of three arrows of which one part lives in a higher universe.
for i in range(-1, 4):
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    parts = [f.const("A")] * 4
    if i >= 0:
        parts[i] = f.sort(f.lit(1))
    f.define("T", f.sort(f.lit(1)), f.pi(*parts))
    f.save("arrows_low" if i < 0 else "arrows_%d_wrong" % i, i < 0)


def structure(f, name, fields):
    """A structure without parameters with the given closed field types."""
    n, k = f.n, len(fields)
    S, mk = f.const(name), f.const(name + ".mk")
    f1 = f.pi(*fields, S)
    motive = f.pi(S, f.sort(f.param("u")))
    app = f.app(mk, *[f.var(k - 1 - j) for j in range(k)])
    minor = f.pi(*fields, f.app(f.var(k), app))
    rec = f.pi(motive, minor, S, f.app(f.var(2), f.var(0)))
    rhs = f.lam(motive, minor, *fields, f.app(f.var(k), *[f.var(k - 1 - j) for j in range(k)]))
    f.decl({"inductive": {
        "ctors": [{"cidx": 0, "induct": n(name), "isUnsafe": False, "levelParams": [], "name": n(name + ".mk"),
                   "numFields": k, "numParams": 0, "type": f1}],
        "recs": [{"all": [n(name)], "isUnsafe": False, "k": False, "levelParams": [n("u")], "name": n(name + ".rec"),
                  "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 0,
                  "rules": [{"ctor": n(name + ".mk"), "nfields": k, "rhs": rhs}], "type": rec}],
        "types": [{"all": [n(name)], "ctors": [n(name + ".mk")], "hasEta": True, "hasLargeElim": True,
                   "hasProjections": True, "isImpredicative": False, "isK": False, "isRec": False, "isUnsafe": False,
                   "levelParams": [], "name": n(name), "numIndices": 0, "numNested": 0, "numParams": 0,
                   "type": f.sort(f.lit(1))}]}})
    return S, mk


# s against mk with the fields of s, some proofs exchanged for other proofs,
# and at most one other field exchanged for another value.
for shape in ("dp", "pd", "dpd", "pdp", "ddp"):
    for i in range(-1, len(shape)):
        if i >= 0 and shape[i] == "p":
            continue
        f = File()
        f.axiom("A", f.sort(f.lit(1)))
        f.axiom("p", f.sort(0))
        f.axiom("b", f.const("A"))
        f.axiom("h", f.const("p"))
        S, mk = structure(f, "S", [f.const("A" if c == "d" else "p") for c in shape])
        f.axiom("F", f.pi(S, f.sort(f.lit(1))))
        f.axiom("s", S)
        s = f.const("s")
        f.axiom("x", f.app(f.const("F"), s))
        fs = [f.const("h") if c == "p" else f.const("b") if j == i else f.proj("S", j, s) for j, c in enumerate(shape)]
        f.define("y", f.app(f.const("F"), f.app(mk, *fs)), f.const("x"))
        f.save("eta_%s%s" % (shape, "" if i < 0 else "_%d_wrong" % i), i < 0)

# A family over three variables, checked under the binders of its own type: the
# value is about variable i or a constant (3), the type about variable j.
for i in range(4):
    for j in range(3):
        f = File()
        A = f.sort(f.lit(1))
        f.axiom("A", A)
        A = f.const("A")
        f.axiom("a", A)
        f.axiom("F", f.pi(A, f.sort(f.lit(1))))
        F = f.const("F")
        f.axiom("g", f.pi(A, f.app(F, f.var(0))))
        v = f.app(f.const("g"), f.var(2 - i) if i < 3 else f.const("a"))
        f.define("T", f.pi(A, A, A, f.app(F, f.var(2 - j))), f.lam(A, A, A, v))
        f.save("binders_%d_%d%s" % (i, j, "" if i == j else "_wrong"), i == j)
        # the same as an argument
        f = File()
        f.axiom("A", f.sort(f.lit(1)))
        A = f.const("A")
        f.axiom("a", A)
        f.axiom("B", f.sort(f.lit(1)))
        f.axiom("F", f.pi(A, f.sort(f.lit(1))))
        F = f.const("F")
        f.axiom("g", f.pi(A, f.app(F, f.var(0))))
        v = f.app(f.const("g"), f.var(2 - i) if i < 3 else f.const("a"))
        f.axiom("H", f.pi(f.pi(A, A, A, f.app(F, f.var(2 - j))), f.const("B")))
        f.define("T", f.const("B"), f.app(f.const("H"), f.lam(A, A, A, v)))
        f.save("binders_arg_%d_%d%s" % (i, j, "" if i == j else "_wrong"), i == j)

# An argument that is a function whose domain is written like the expected
# one, but stands for another type: other variables, or another level.
for ok in (True, False):
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A = f.const("A")
    f.axiom("B", f.sort(f.lit(1)))
    B = f.const("B")
    f.axiom("a", A)
    f.axiom("b", B)
    f.axiom("F", f.pi(A, f.sort(f.lit(1))))
    for deep in (0, 1):
        g = copied(f)
        Fx, more = g.app(g.const("F"), g.var(deep)), [A] * deep
        g.axiom("H", g.pi(A, g.pi(*more, Fx, B), B))
        arg = g.lam(*more, Fx, g.const("b"))
        g.define("T", g.pi(A, B), g.lam(A, g.app(g.const("H"), g.var(0) if ok else g.const("a"), arg)))
        g.save("domain_variable_%d%s" % (deep, "" if ok else "_wrong"), ok)
        g = File()
        u = g.param("u")
        g.axiom("B", g.sort(g.lit(1)))
        B1 = g.const("B")
        g.axiom("b", B1)
        g.axiom("F", g.sort(g.lit(1)), ["u"])
        Fu, more = g.const("F", u), [B1] * deep
        g.axiom("H", g.pi(g.pi(*more, Fu, B1), B1), ["u"])
        g.define("T", B1, g.app(g.const("H", u if ok else g.lit(1)), g.lam(*more, Fu, g.const("b"))), ["u"])
        g.save("domain_level_%d%s" % (deep, "" if ok else "_wrong"), ok)

# The same type family at two universe levels with the same argument: an axiom,
# and an inductive type without constructors.
for ind in (False, True):
    for ok in (True, False):
        f = File()
        f.axiom("A", f.sort(f.lit(1)))
        A = f.const("A")
        f.axiom("a", A)
        t = f.pi(A, f.sort(f.lit(1)))
        if ind:
            F, name = f.const("F", f.param("u")), f.n("F")
            motive = f.pi(f.app(F, f.var(0)), f.sort(f.param("u_1")))
            rec = f.pi(A, motive, f.app(F, f.var(1)), f.app(f.var(1), f.var(0)))
            f.decl({"inductive": {
                "ctors": [],
                "recs": [{"all": [name], "isUnsafe": False, "k": False, "levelParams": [f.n("u_1"), f.n("u")],
                          "name": f.n("F.rec"), "numIndices": 0, "numMinors": 0, "numMotives": 1, "numParams": 1,
                          "rules": [], "type": rec}],
                "types": [{"all": [name], "ctors": [], "hasEta": False, "hasLargeElim": True, "hasProjections": False,
                           "isImpredicative": False, "isK": False, "isRec": False, "isUnsafe": False,
                           "levelParams": [f.n("u")], "name": name, "numIndices": 0, "numNested": 0, "numParams": 1,
                           "type": t}]}})
        else:
            f.axiom("F", t, ["u"])
        l = f.put("il", {"max": [f.lit(1), f.lit(1)]}) if ok else f.lit(2)
        f.axiom("x", f.app(f.const("F", f.lit(1)), f.const("a")))
        f.define("y", f.app(f.const("F", l), f.const("a")), f.const("x"))
        f.save("family_level_" + ("inductive" if ind else "axiom") + ("" if ok else "_wrong"), ok)

# An environment without the slots that a term does not read is remembered by
# those slots, as bits. The environment for a copy of an earlier term is
# remembered in the same table by the slots of both terms, or by both terms
# when one reads a slot past 31. Here such keys have equal bits.
def tree(f, slots, left=True):
    """A closed lambda over a term that reads the slots."""
    t = [f.var(s + 1) for s in slots]
    if left:
        r = f.app(f.const("g"), t[0], f.var(0))
        for x in t[1:]:
            r = f.app(f.const("g"), r, x)
    else:
        r = f.app(f.const("g"), f.var(0), t[-1])
        for x in reversed(t[:-1]):
            r = f.app(f.const("g"), x, r)
    return f.lam(f.const("A"), r)


def bits(m):
    return [i for i in range(64) if m >> i & 1]


def slots_start():
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A = f.const("A")
    f.axiom("g", f.pi(A, A, A))
    f.axiom("a", A)
    f.axiom("b", A)
    AA = f.pi(A, A)
    f.axiom("P", f.pi(AA, f.sort(0)))
    # K's own unfolding drops the terms that are only there to be evaluated
    f.define("K", f.pi(AA, AA, AA, AA), f.lam(AA, AA, AA, f.var(1)))
    return f


def slots_save(f, name, size, other, e, slot, unread):
    """D is e under `size` binders, evaluated after `other`. Two applications
    of it differ in one slot."""
    A, K = f.const("A"), f.const("K")
    AA = f.pi(A, A)
    f.define("D", f.pi(*[A] * size, AA), f.lam(*[A] * size, f.app(K, other, e, other)))
    for s, tag in (slot, "_wrong"), (unread, ""):
        g = copied(f)
        a, b, P, D = g.const("a"), g.const("b"), g.const("P"), g.const("D")
        args = [a] * size
        g.axiom("h", g.app(P, g.app(D, *args)))
        args[size - 1 - s] = b
        g.define("t", g.app(P, g.app(D, *args)), g.const("h"))
        g.save(name + tag, not tag)


for first, copy in ([0, 1, 2], [0, 1, 3]), ([0, 2, 5], [1, 2, 6]), ([0, 1, 2, 3], [0, 1, 2, 9]), ([0, 1, 28], [0, 1, 29]):
    # the slots of `other` are those of the copy, and those of the first term
    # 32 further in
    f = slots_start()
    r = tree(f, first)
    e = tree(f, copy)
    other = tree(f, copy + [32 + i for i in first], False)
    f.define("seed", f.pi(*[f.const("A")] * 63, f.pi(f.const("A"), f.const("A"))), f.lam(*[f.const("A")] * 63, r))
    only = [s for s in copy if s not in first][0]
    slots_save(f, "slots_pair_" + "_".join(map(str, first + copy)), 63, other, e, only, 50)

for first, copy in ([0, 1, 33], [0, 1, 35]), ([1, 2, 40], [1, 3, 40]):
    # the slots of `other` are the bits of the two terms' numbers
    f = slots_start()
    f.sort(f.lit(2))
    r = tree(f, first)
    e = tree(f, copy)
    key = bits(r << 32 | e)
    other = tree(f, key, False)
    f.define("seed", f.pi(*[f.const("A")] * 63, f.pi(f.const("A"), f.const("A"))), f.lam(*[f.const("A")] * 63, r))
    only = [s for s in copy if s not in first][0]
    slots_save(f, "slots_terms_" + "_".join(map(str, first + copy)), 63, other, e, only, [s for s in range(62) if s not in key + copy][-1])

for slots, more in ([0, 1, 2, 41, 50], [0, 1, 2, 45, 50]), ([3, 4, 33, 60], [3, 4, 34, 60]):
    # the same slots below 32
    f = slots_start()
    e = tree(f, slots)
    slots_save(f, "slots_high_%d_%d" % (slots[-2], more[-2]), 63, tree(f, more, False), e, slots[-2], 20)

for a, b, c in ([0, 1, 5], [0, 2, 5], [1, 3, 4]), ([0, 1, 2, 9], [0, 3, 4, 9], [1, 3, 5, 6]):
    # two copies with the same slots, of terms with other slots
    f = slots_start()
    r1, r2 = tree(f, a), tree(f, b, False)
    f.define("seed", f.pi(*[f.const("A")] * 64, f.const("A")), f.lam(*[f.const("A")] * 63, f.app(f.const("K"), r1, r2, r1)))
    slots_save(f, "slots_first_" + "_".join(map(str, a + b)), 63, tree(f, c), tree(f, c, False), c[1], 20)

def padded(f, slots, to):
    """tree(f, slots), after as many terms as make its number `to`."""
    x = f.const("A")
    while tree(copied(f), slots) < to:
        x = f.pi(f.const("A"), x)
    return tree(f, slots)


# the slots of one pair of terms are the bits of the numbers of another
f = slots_start()
r1 = padded(f, [7, 8, 9, 40], 0b1000011)
e1 = padded(f, [7, 8, 10, 40], 0b10000101)
r2, e2 = tree(f, bits(r1), False), tree(f, bits(e1), False)
f.define("seed", f.pi(*[f.const("A")] * 64, f.const("A")), f.lam(*[f.const("A")] * 63, f.app(f.const("K"), r1, r2, r1)))
slots_save(f, "slots_pair_terms", 63, e1, e2, 7, 20)

# The type of `(fun x => body) v` is the body's type with v for x. Two such
# types that differ in v, or in which binder x is.
for deep in (False, True):
    for bad in (False, True):
        f = File()
        f.axiom("A", f.sort(f.lit(1)))
        A = f.const("A")
        f.axiom("a", A)
        f.axiom("b", A)
        f.axiom("F", f.pi(*[A] * (1 + deep), f.sort(f.lit(1))))
        fam = lambda x: f.pi(A, f.app(f.const("F"), x(1), f.var(0))) if deep else f.app(f.const("F"), x(0))
        # k y x : F x
        f.axiom("k", f.pi(A, A, fam(lambda d: f.var(d))))
        a, b, k = f.const("a"), f.const("b"), f.const("k")
        beta = lambda v: f.app(f.lam(A, f.app(k, f.var(0), f.var(0))), v)
        f.define("first", fam(lambda d: a), beta(a))
        f.define("second", fam(lambda d: a if bad else b), beta(b))
        f.save("redex_value%s%s" % ("_env" if deep else "", "_wrong" if bad else ""), not bad)
        f = File()
        f.axiom("A", f.sort(f.lit(1)))
        A = f.const("A")
        f.axiom("a", A)
        f.axiom("F", f.pi(*[A] * (1 + deep), f.sort(f.lit(1))))
        f.axiom("k", f.pi(A, A, fam(lambda d: f.var(d))))
        a, k = f.const("a"), f.const("k")
        f.define("first", fam(lambda d: a), beta(a))
        f.define("second", f.pi(A, fam(lambda d: a if bad else f.var(d))), f.lam(A, f.app(f.lam(A, f.app(k, f.var(0), f.var(1))), a)))
        f.save("redex_binder%s%s" % ("_env" if deep else "", "_wrong" if bad else ""), not bad)


def binders(f, A, x, n):
    """n variables of which the last term reads the one outside them"""
    z = f.var(n)
    for _ in range(n):
        z = f.let(A, x, z)
    return z


# The type of a redex, where a's value takes the place of x in values and in
# environments. The numbers of the two overlap in one of the theorems, as in
# rule_numbers below.
def redex_numbers(theorems):
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A, prop = f.const("A"), f.sort(0)
    f.axiom("a", A)
    f.axiom("c", f.pi(A, A, A))
    f.axiom("F", f.pi(f.pi(A, A), A, A))
    f.axiom("P", f.pi(A, prop))
    f.axiom("p", prop)
    f.axiom("hp", f.const("p"))
    P, p, a, c, F = (f.const(x) for x in ("P", "p", "a", "c", "F"))
    f.axiom("mk", f.pi(A, f.app(P, f.var(0))))
    f.axiom("skip", f.pi(A, p, p))
    f.axiom("use", f.pi(A, f.app(P, f.var(0)), p, p))
    f.axiom("b", A)
    f.axiom("g", f.pi(A, A))
    xs = [a, f.const("b")]
    for _ in range(theorems):
        xs.append(f.app(f.const("g"), xs[-1]))

    def body(x, below):
        r = x
        for _ in range(6):
            r = f.app(F, f.lam(A, f.app(c, below, f.var(0))), f.app(c, r, f.app(F, f.lam(A, f.app(c, f.var(0), below)), r)))
        return r

    redex = f.app(f.lam(A, f.app(f.const("mk"), body(f.var(0), f.var(1)))), a)
    t = f.app(f.const("use"), body(a, a), redex, f.const("hp"))
    many = binders(f, A, a, 12)
    for j in range(theorems):
        v = t
        for x in xs[1 : j + 1]:
            v = f.app(f.const("skip"), f.let(A, x, many), v)
        f.define("t%d" % j, p, v)
    f.save("redex_numbers", True)


redex_numbers(40)


# A rule derived for a definition that is unfolded often. When it fires, the
# values and the environments of its right side share a memo by their numbers.
# The first theorems bind ever more variables before that, so that in one of
# them (with a session of its own, LOJOK_X_SESSION=6) the numbers of the two
# overlap.
def firing(name, theorems, bad=False):
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A, prop = f.const("A"), f.sort(0)
    f.axiom("a", A)
    f.axiom("g", f.pi(A, A))
    f.axiom("c", f.pi(A, A, A))
    f.axiom("F", f.pi(f.pi(A, A), A, A))
    f.axiom("P", f.pi(A, prop))
    f.axiom("p", prop)
    f.axiom("hp", f.const("p"))
    P, p = f.const("P"), f.const("p")
    f.axiom("mk", f.pi(A, f.app(P, f.var(0))))
    f.axiom("skip", f.pi(A, p, p))

    def body(x, below):
        """x and the same below one binder, in three closures"""
        r = x
        for _ in range(3):
            fun = f.lam(A, f.app(f.const("c"), below, f.var(0)))
            r = f.app(f.const("F"), fun, f.app(f.const("c"), r, f.app(f.const("F"), fun, r)))
            below = f.app(f.const("g"), below)
        return r

    f.define("d", f.pi(A, prop), f.lam(A, f.pi(f.app(P, body(f.var(0), f.var(1))), p, p)))
    f.axiom("hd", f.pi(A, f.app(f.const("d"), f.var(0))))
    xs = [f.const("a")]
    for _ in range(39):
        xs.append(f.app(f.const("g"), xs[-1]))

    def bound(n):
        return binders(f, A, xs[0], n)

    t = f.const("hp")
    for i, x in enumerate(xs):
        # the last use that the checker meets, which is after the rule is made
        y = xs[1] if bad and i == 0 else x
        t = f.app(f.const("hd"), x, f.app(f.const("mk"), body(y, y)), t)
    many, few = bound(370) if theorems > 1 else 0, bound(12)
    for j in range(theorems):
        v = t
        for x in xs[:j]:
            v = f.app(f.const("skip"), f.let(A, x, few), v)
        if many:
            v = f.app(f.const("skip"), f.let(A, xs[0], many), v)
        f.define("t%d" % j, p, v)
    f.save(name, not bad)


firing("rule_numbers", 40)
firing("rule", 1)
firing("rule_wrong", 1, True)


def firing_wide(n, bad=None):
    """A rule for a definition of n variables with binders that read them all.
    With `bad`, the last use has other values there."""
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A, prop = f.const("A"), f.sort(0)
    f.axiom("a", A)
    f.axiom("g", f.pi(A, A))
    f.axiom("C", f.pi(*[A] * (n + 1), A))
    f.axiom("F", f.pi(f.pi(A, A), A))
    f.axiom("P", f.pi(A, prop))
    f.axiom("p", prop)
    f.axiom("hp", f.const("p"))
    P, p, F, C = (f.const(x) for x in ("P", "p", "F", "C"))
    f.axiom("mk", f.pi(A, f.app(P, f.var(0))))
    body = lambda xs: f.app(F, f.lam(A, f.app(C, *xs, f.var(0))))
    f.define("d", f.pi(*[A] * n, prop), f.lam(*[A] * n, f.pi(f.app(P, body([f.var(n - i) for i in range(n)])), p, p)))
    f.axiom("hd", f.pi(*[A] * n, f.app(f.const("d"), *[f.var(n - 1 - i) for i in range(n)])))
    xs = [f.const("a")]
    for _ in range(39 + n):
        xs.append(f.app(f.const("g"), xs[-1]))
    t = f.const("hp")
    for i in range(40):
        args = xs[i : i + n]
        given = list(args)
        # the checker meets the uses from the last to the first, and the rule
        # after 32 of them
        if bad == "reversed" and i < 8:
            given.reverse()
        elif bad is not None and i == 0:
            given[bad] = args[bad - 1]
        t = f.app(f.const("hd"), *args, f.app(f.const("mk"), body(given)), t)
    f.define("t", p, t)
    f.save("rule_wide_%d%s" % (n, "" if bad is None else "_%s_wrong" % bad), bad is None)


for n in (2, 5, 15):
    firing_wide(n)
    for bad in ("reversed", *range(0, n, 1 if n < 15 else 7)):
        firing_wide(n, bad)


# The type of an open term with a universe parameter is remembered for the
# term, the values of its variables and the levels put for the parameters: the
# last two entries of a term. Here the term is the body of `fun x => ...` in W,
# and `m z` unfolds to the same function. W and Z are compared at a level and
# a value for z, in the order of `ways`. At level 0 the function is a proof
# and at level 1 it is not, so an entry of the other level would be wrong. In
# "older" that is the one before the last.
for kind in ("app", "proj"):
    for name, ways in (("last", ((0, "a"), (1, "a"))), ("older", ((0, "a"), (0, "b"), (1, "b"), (1, "a")))):
        f = File()
        f.recursors = True
        u, w = f.param("u"), f.param("w")
        f.axiom("A", f.sort(f.lit(1)))
        A = f.const("A")
        f.axiom("a", A)
        f.axiom("b", A)
        f.axiom("P", f.sort(u), ["u"])
        P = f.const("P", u)
        f.axiom("Q", f.pi(f.pi(A, P), f.sort(0)), ["u"])
        if kind == "proj":
            S = f.const("S", w)
            sort = f.sort(f.put("il", {"max": [f.lit(1), w]}))
            block(f, [("S", sort, [("S.mk", f.pi(f.const("P", w), S), 1)])], ps=("w",), hasEta=True, hasProjections=True)
        f.axiom("s", f.pi(A, A, f.const("S", u) if kind == "proj" else P), ["u"])
        body = f.app(f.const("s", u), f.var(1), f.var(0))
        if kind == "proj":
            body = f.proj("S", 0, body)
        fun = f.lam(A, body)
        f.define("m", f.pi(A, A, P), f.lam(A, fun), ["u"])
        Q = f.const("Q", u)
        f.define("W", f.pi(A, f.sort(0)), f.lam(A, f.app(Q, fun)), ["u"])
        f.define("Z", f.pi(A, f.sort(0)), f.lam(A, f.app(Q, f.app(f.const("m", u), f.var(0)))), ["u"])
        for i, (level, z) in enumerate(ways):
            W, Z = (f.app(f.const(c, f.lit(level)), f.const(z)) for c in "WZ")
            f.define("t%d" % i, f.pi(W, Z), f.lam(W, f.var(0)))
        f.save("type_level_%s_%s" % (kind, name), True)

# Argument lists of the same length that differ in the first or the last
# argument alone. F unfolds to that argument. There are enough of them for some
# to share a short hash (LOJOK_X_HASH).
for n in (4, 5, 8, 9):
    for place in ("first", "last"):
        for bad in (False, True):
            f = File()
            f.axiom("A", f.sort(f.lit(1)))
            A = f.const("A")
            f.axiom("a", A)
            f.axiom("p", f.sort(0))
            p = f.const("p")
            f.axiom("G", f.pi(A, f.sort(0)))
            body = f.app(f.const("G"), f.var(n - 1 if place == "first" else 0))
            f.define("F", f.pi(*[A] * n, f.sort(0)), f.lam(*[A] * n, body))
            args = [f.const("a")] * (n - 1)
            args.insert(0 if place == "first" else n - 1, f.var(0))
            f.axiom("h", f.pi(A, f.app(f.const("F"), *args)))
            f.axiom("use", f.pi(A, f.app(f.const("G"), f.var(0)), p, p))
            f.axiom("hp", p)
            t = f.const("hp")
            for i in range(100):
                f.axiom("c%d" % i, A)
            for i in range(100):
                x = f.const("c%d" % i)
                y = f.const("c98") if bad and i == 99 else x
                t = f.app(f.const("use"), x, f.app(f.const("h"), y), t)
            f.define("t", p, t)
            f.save("%s_argument_%d%s" % (place, n, "_wrong" if bad else ""), not bad)


# The value and the type of a term are remembered by the values of its
# variables, in order: of up to 12 variables as numbers next to each other, of
# more by comparing two environments. Here two uses of a term differ in one.
def reading(size, slots, i, kind, j=-1):
    """A term that reads the slots of `size` binders, used twice. The second
    use has another value for the i-th one, or none does with i < 0. With j,
    the second use has the values of the i-th and the j-th one swapped."""
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A, n = f.const("A"), len(slots)
    if kind == "value":
        f.axiom("a", A)
        f.axiom("b", A)
        f.axiom("C", f.pi(*[A] * n, A))
        f.axiom("P", f.pi(A, f.sort(0)))
        f.define("D", f.pi(*[A] * size, A), f.lam(*[A] * size, f.app(f.const("C"), *[f.var(s) for s in slots])))
        use = lambda xs: f.app(f.const("P"), f.app(f.const("D"), *xs))
        xs = [f.const("a")] * size
        if j >= 0:
            xs[size - 1 - slots[j]] = f.const("b")
        f.axiom("h", use(xs))
        if j >= 0:
            xs[size - 1 - slots[j]] = f.const("a")
        # a slot that is not read may differ
        xs[size - 1 - (slots[i] if i >= 0 else 1)] = f.const("b")
        f.define("t", use(xs), f.const("h"))
    else:
        f.axiom("F", f.pi(*[A] * n, f.sort(f.lit(1))))
        f.axiom("g", f.pi(*[A] * n, f.app(f.const("F"), *[f.var(n - 1 - j) for j in range(n)])))
        # slot 1 is not read, but for the second value of the i-th one
        first, second = [f.var(s) for s in slots], [f.var(1 if at == i else s) for at, s in enumerate(slots)]
        if j >= 0:
            second[i], second[j] = first[j], first[i]
        F, g = lambda xs: f.app(f.const("F"), *xs), lambda xs: f.app(f.const("g"), *xs)
        f.define("s", f.pi(*[A] * size, F(first)), f.lam(*[A] * size, g(first)))
        f.define("t", f.pi(*[A] * size, F(first)), f.lam(*[A] * size, g(second)))
    return f


dense = lambda n: [0] + list(range(2, n + 1))
# from each group of 16 slots
spread = [0, 2, 15, 16, 17, 31, 32, 47, 48, 60]
for name, size, slots, some in (
    ("5", 6, dense(5), (0, 3, 4)), ("12", 13, dense(12), range(12)), ("13", 14, dense(13), (0, 1, 2, 12)),
    ("17", 18, dense(17), (0, 15, 16)), ("spread", 62, spread, range(10)),
    ("spread_13", 62, [0, 2, 3, 4, 5, 6, 15, 16, 31, 32, 48, 59, 60], (0, 7, 11, 12)),
    # past the 63 variables that a mask has a bit for
    ("far", 80, [0, 2, 62, 63, 70], range(5))):
    for kind in ("value", "type"):
        for i in (-1, *(some if kind == "value" else list(some)[-2:])):
            reading(size, slots, i, kind).save("reads_%s_%s%s" % (kind, name, "" if i < 0 else "_%d_wrong" % i), i < 0)
# a value from one group of 16 slots in the place of one from another
for kind in ("value", "type"):
    for i, j in ((0, 3), (0, 6), (0, 8), (1, 4), (2, 5), (3, 6), (3, 8), (6, 8), (7, 9), (2, 3), (5, 6), (7, 8)):
        reading(62, spread, i, kind, j).save("reads_%s_spread_%d_%d_wrong" % (kind, i, j), False)
    # the same without AVX-512, where a group has 4 slots and a key 4 values
    for slots in ([4, 5, 8], [0, 4, 5, 8], [2, 4, 6, 9]):
        for i in range(len(slots)):
            for j in range(i + 1, len(slots)):
                name = "reads_%s_groups_%s" % (kind, "_".join(map(str, slots)))
                reading(12, slots, i, kind, j).save("%s_swap_%d_%d_wrong" % (name, i, j), False)


# Binders whose bodies differ but read the same values, so that they are made
# in the same environment. The first closure of an environment is found through
# it, the others by their hash. One argument in the type of `t` is another one
# than in its value.
def closures(name, lam, n):
    def make(given, swap):
        f = File()
        f.axiom("A", f.sort(f.lit(1)))
        A, prop = f.const("A"), f.sort(0)
        T = f.pi(A, prop) if lam else prop
        f.axiom("a", A)
        f.axiom("R", f.pi(A, A, A, A, prop))
        f.axiom("E", f.pi(*[T] * n, prop))
        f.axiom("mk", f.pi(*[T] * n, f.app(f.const("E"), *[f.var(n - 1 - i) for i in range(n)])))
        bind = f.lam if lam else f.pi

        def body(i):
            """y at place i among the values of another variable x"""
            return bind(A, f.app(f.const("R"), *[f.var(0 if j == i else 1) for j in range(4)]))

        ts = [body(i) for i in range(n)]
        want = list(ts)
        if swap is not None:
            want[swap] = ts[given]
        f.define("t", f.pi(A, f.app(f.const("E"), *want)), f.lam(A, f.app(f.const("mk"), *ts)))
        f.save(name + ("" if swap is None else "_%d_%d_wrong" % (given, swap)), swap is None)

    make(0, None)
    for given in range(n):
        for swap in range(n):
            if given != swap:
                make(given, swap)


closures("closure_pi", False, 3)
closures("closure_lam", True, 3)

# A function type and a function with the same body in the same environment:
# the body is a type in the one and gives the type of the function in the
# other. `first` is what makes the closure for the function first.
for first in (False, True):
    for bad in (False, True):
        f = File()
        f.axiom("A", f.sort(f.lit(1)))
        A, prop = f.const("A"), f.sort(0)
        f.axiom("R", f.pi(A, A, prop))
        f.axiom("p", prop)

        def body(depth):
            return f.app(f.const("R"), f.var(0), f.var(depth + 1))

        def let(depth, bad, rest):
            """a function of the variable depth binders out"""
            t = f.pi(A, body(depth)) if bad else f.pi(A, prop)
            return f.let(t, f.lam(A, body(depth)), rest)

        v = let(1 if first else 0, bad, f.const("p"))
        if first:
            v = let(0, False, v)
        f.define("t", f.pi(A, prop), f.lam(A, v))
        f.save("closure_typed%s%s" % ("_second" if first else "", "_wrong" if bad else ""), not bad)


# Two function types with the same codomain and other domains. The first type
# made with a codomain is found through it.
for name in ("closed", "open", "let", "level"):
    for bad in (False, True):
        f = File()
        one = f.sort(f.lit(1))
        for x in "ABC":
            f.axiom(x, one)
        A, B, C = (f.const(x) for x in "ABC")
        f.axiom("p", f.sort(0))
        f.axiom("F", f.pi(C, f.sort(0)))
        if name == "closed":
            to = lambda dom: f.pi(dom, f.const("p"))
        elif name == "open":
            to = lambda dom: f.pi(C, dom, f.app(f.const("F"), f.var(1)))
        elif name == "let":
            # the two domains are the same term under another environment
            to = lambda dom: f.let(one, dom, f.pi(f.var(0), f.const("p")))
        else:
            # and here under other levels
            f.axiom("L", one, ["u"])
            f.define("G", f.sort(0), f.pi(f.const("L", f.param("u")), f.const("p")), ["u"])
            to = lambda dom: f.const("G", f.lit(1 if dom == A else 2))
        f.axiom("h", to(A))
        f.define("t", to(B if bad else A), f.const("h"))
        f.save("domain_first_%s%s" % (name, "_wrong" if bad else ""), not bad)


# Environments of more than 16 values are in groups of 16. Here binders close
# over many variables, and one of the values that they read is another one in
# the second use.
def closing(kind, size, slots, i, j=-1, first=None):
    """The body of D is a binder that reads the slots of `size` more. In the
    second use of D the i-th of them has another value, or for i < 0 only one
    that is not read. With j, the i-th and the j-th value are swapped. With
    `first`, an earlier declaration has a copy that reads these slots."""
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A, prop, n = f.const("A"), f.sort(0), len(slots)
    lam = kind == "lam"
    to = A if lam else prop
    T = f.pi(A, A) if lam else prop
    f.axiom("a", A)
    f.axiom("b", A)
    f.axiom("C", f.pi(*[A] * (n + 1), to))
    f.axiom("P", f.pi(T, prop))
    term = lambda ss: (f.lam if lam else f.pi)(A, f.app(f.const("C"), *[f.var(s + 1) for s in ss], f.var(0)))
    if first:
        f.define("seed", f.pi(*[A] * size, T), f.lam(*[A] * size, term(first)))
    f.define("D", f.pi(*[A] * size, T), f.lam(*[A] * size, term(slots)))
    use = lambda xs: f.app(f.const("P"), f.app(f.const("D"), *xs))
    xs = [f.const("a")] * size
    if j >= 0:
        xs[size - 1 - slots[j]] = f.const("b")
    f.axiom("h", use(xs))
    if j >= 0:
        xs[size - 1 - slots[j]] = f.const("a")
    unread = [s for s in range(size) if s not in slots][-1]
    xs[size - 1 - (slots[i] if i >= 0 else unread)] = f.const("b")
    f.define("t", use(xs), f.const("h"))
    return f


def opening(kind, size, slots, wrong, own=False):
    """A function or a function type with the slots of `size` binders in its
    environment gets an argument. `wrong` has the slots that are claimed. With
    `own`, the type claims its own variable instead of the argument."""
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A, n = f.const("A"), len(slots)
    f.axiom("c", A)
    f.axiom("d", A)
    c, d = f.const("c"), f.const("d")
    at = lambda name, ss, k, *more: f.app(f.const(name), *[f.var(s + k) for s in ss], *more)
    if kind == "apply":
        f.axiom("C", f.pi(*[A] * (n + 2), A))
        f.axiom("Q", f.pi(A, f.sort(0)))
        f.axiom("mk", f.pi(A, f.app(f.const("Q"), f.var(0))))
        fun = f.lam(A, A, at("C", slots, 2, f.var(1), f.var(0)))
        got = f.app(f.lam(f.pi(A, A, A), f.app(f.var(0), c, d)), fun)
        f.define("t", f.pi(*[A] * size, f.app(f.const("Q"), got)), f.lam(*[A] * size, f.app(f.const("mk"), at("C", wrong, 0, c, d))))
    elif kind == "walk":
        # h c d for a variable h of a function type
        f.axiom("F", f.pi(*[A] * (n + 2), f.sort(0)))
        H = f.pi(A, A, at("F", slots, 2, f.var(1), f.var(0)))
        f.define("t", f.pi(*[A] * size, H, at("F", wrong, 1, c, d)), f.lam(*[A] * size, H, f.app(f.var(0), c, d)))
    else:
        # (fun x => k x ...) c, with x first or last among the arguments of k,
        # and in redex_old with constants for the others
        f.axiom("F", f.pi(*[A] * (n + 2), f.sort(f.lit(1))))
        f.axiom("k", f.pi(*[A] * (n + 1), f.pi(A, f.app(f.const("F"), *[f.var(n + 1 - i) for i in range(n + 2)]))))
        put = lambda x, xs: [*xs, x] if kind == "redex_last" else [x, *xs]
        at = lambda ss: [d if kind == "redex_old" else f.var(s + 1) for s in ss]
        value = f.app(f.lam(A, f.app(f.const("k"), *put(f.var(0), at(slots)))), c)
        # the variables, or c, that the type has under its own binder
        claim = f.app(f.const("F"), *put(f.var(0) if own else c, at(wrong)), f.var(0))
        f.define("t", f.pi(*[A] * size, f.pi(A, claim)), f.lam(*[A] * size, value))
    return f


wide = {
    "16": (17, list(range(16))), "17": (18, list(range(17))), "gaps": (20, [0, 3, 15, 16, 18]),
    "dense": (36, list(range(34))), "33": (40, [2, 16, 31, 32, 33, 38]), "50": (62, spread),
    "far": (90, [0, 5, 17, 40, 62, 63, 64, 79, 80, 88])}
for kind in ("lam", "pi"):
    for name, (size, slots) in wide.items():
        some = range(len(slots)) if len(slots) < 11 else [i for i in (0, 1, 14, 15, 16, 17, 31, 32, 33) if i < len(slots)]
        for i in (-1, *some):
            closing(kind, size, slots, i).save("wide_%s_%s%s" % (kind, name, "" if i < 0 else "_%d_wrong" % i), i < 0)
    for i, j in ((0, 3), (1, 4), (2, 5), (3, 6), (3, 8), (6, 8), (7, 9)):
        closing(kind, 62, spread, i, j).save("wide_%s_50_%d_%d_wrong" % (kind, i, j), False)
    # after a copy that reads other slots: both near, or one or both not
    for first, slots in (([0, 1, 5], [0, 2, 5]), ([0, 1, 2], [3, 4, 5]), ([0, 1, 2], [0, 17, 20]), ([0, 17, 20], [0, 1, 2]),
                         ([1, 18, 40], [2, 18, 33]), ([1, 20, 33], [3, 22, 35])):
        for i in range(-1, 3):
            name = "wide_%s_copy_%s_%s" % (kind, "_".join(map(str, first)), "_".join(map(str, slots)))
            closing(kind, 45, slots, i, first=first).save(name + ("" if i < 0 else "_%d_wrong" % i), i < 0)
for kind in ("apply", "walk", "redex_first", "redex_last", "redex_old"):
    for name, n in (("15", 15), ("16", 16), ("17", 17), ("31", 31), ("33", 33)):
        size, slots = n + 2, list(range(n))
        opening(kind, size, slots, slots).save("wide_%s_%s" % (kind, name), True)
        if kind[:5] == "redex":
            opening(kind, size, slots, slots, True).save("wide_%s_%s_own_wrong" % (kind, name), False)
        for i in sorted({0, 1, 13, 14, 15, 16, n - 1}):
            if i < n and kind != "redex_old":
                wrong = slots[:i] + [n] + slots[i + 1:]
                opening(kind, size, slots, wrong).save("wide_%s_%s_%d_wrong" % (kind, name, i), False)


def copying(kind, size, first, slots, wrong):
    """Two binders in one environment, the second a copy of the first that
    reads other slots of the `size` binders. `wrong` has the slots that the
    type claims for it."""
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A, prop, n = f.const("A"), f.sort(0), len(slots)
    lam = kind == "lam"
    T = f.pi(A, A) if lam else prop
    f.axiom("C", f.pi(*[A] * (n + 1), A if lam else prop))
    f.axiom("E", f.pi(T, T, prop))
    f.axiom("mk", f.pi(T, T, f.app(f.const("E"), f.var(1), f.var(0))))
    term = lambda ss: (f.lam if lam else f.pi)(A, f.app(f.const("C"), *[f.var(s + 1) for s in ss], f.var(0)))
    f.define("t", f.pi(*[A] * size, f.app(f.const("E"), term(first), term(wrong))),
             f.lam(*[A] * size, f.app(f.const("mk"), term(first), term(slots))))
    return f


for kind in ("lam", "pi"):
    for size, first, slots, other in ((6, [0, 1, 5], [0, 2, 5], 3), (6, [0, 2, 5], [0, 1, 5], 3), (24, [0, 1, 5], [0, 17, 20], 18),
                                      (24, [0, 17, 20], [0, 1, 2], 3), (45, [1, 18, 40], [2, 18, 33], 34),
                                      (44, list(range(20)), list(range(1, 21)), 30), (44, list(range(4, 40, 2)), list(range(5, 41, 2)), 4),
                                      (90, [1, 64, 80], [2, 66, 81], 82)):
        name = "wide_%s_env_%d_%s" % (kind, size, "_".join(map(str, [*first[:3], *slots[:3]])))
        copying(kind, size, first, slots, slots).save(name, True)
        for i in range(len(slots)):
            if i < 3 or i > 14:
                copying(kind, size, first, slots, slots[:i] + [other] + slots[i + 1:]).save("%s_%d_wrong" % (name, i), False)
    # more than 12 variables, in groups that read different places
    for name, size, slots in (("20", 20, [*range(4, 14), 16, 17, 18]), ("60", 60, [*range(6, 12), 17, *range(36, 46), 50, 55]),
                              ("80", 80, [*range(6, 12), 20, 21, *range(66, 76)])):
        closing(kind, size, slots, -1).save("wide_%s_groups_%s" % (kind, name), True)
        for i in range(len(slots)):
            closing(kind, size, slots, i).save("wide_%s_groups_%s_%d_wrong" % (kind, name, slots[i]), False)
    # Copies of 13 variables or more. The claimed binder is one as well, and
    # has other values only in slots that the first one doesn't read.
    for size, no, first, slots, wrong in ((18, (12,), (5, 9), (3, 9), (3, 5)), (18, (12,), (3, 5), (5, 9), (3, 9)), (18, (), (13, 14), (4, 14), (4, 13)),
                                          (22, (1, 2), (6, 18), (4, 18), (4, 6)), (22, (1, 2), (4, 6), (6, 18), (4, 18)),
                                          (40, range(8, 24), (30, 35), (3, 35), (3, 30)), (40, range(8, 24), (3, 30), (30, 35), (3, 35)),
                                          (62, range(14, 45), (3, 5), (5, 50), (3, 50)), (62, range(12, 45), (50, 58), (47, 58), (47, 50))):
        read = [[i for i in range(size - 2) if i not in no and i not in out] for out in (first, slots, wrong)]
        name = "wide_%s_env_%d_without_%d_%d_%d_%d" % (kind, size, *first, *slots)
        copying(kind, size, read[0], read[1], read[1]).save(name, True)
        copying(kind, size, *read).save(name + "_wrong", False)
        # the same as the body of a function, whose type is known when it is
        # evaluated
        name = name.replace("env", "body")
        closing(kind, size, read[1], -1, first=read[0]).save(name, True)
        for i, s in enumerate(read[1]):
            if s in first:
                closing(kind, size, read[1], i, first=read[0]).save("%s_%d_wrong" % (name, s), False)


# A field of a structure that a definition of n variables makes, evaluated
# without the other field. The wrong claims have two of the values swapped.
def field(n, swap=None, lets=False):
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A, prop, S = f.const("A"), f.sort(0), None
    block(f, [("S", f.sort(f.lit(1)), [("S.mk", f.pi(A, A, f.const("S")), 2)])], hasEta=True, hasProjections=True)
    S = f.const("S")
    f.axiom("C", f.pi(*[A] * n, A))
    f.axiom("P", f.pi(A, prop))
    f.axiom("mk", f.pi(A, f.app(f.const("P"), f.var(0))))
    xs = [f.const("x%d" % i) for i in range(n)]
    for i in range(n):
        f.axiom("x%d" % i, A)
    C = lambda ys: f.app(f.const("C"), *ys)
    k = 1 if lets else 0
    made = f.app(f.const("S.mk"), f.var(n - 1 + k), C([f.var(n - 1 - i + k) for i in range(n)]))
    f.define("s", f.pi(*[A] * n, S), f.lam(*[A] * n, f.let(A, f.var(0), made) if lets else made))
    ys = list(xs)
    if swap:
        i, j = swap
        ys[i], ys[j] = xs[j], xs[i]
    f.define("t", f.app(f.const("P"), f.proj("S", 1, f.app(f.const("s"), *xs))), f.app(f.const("mk"), C(ys)))
    f.save("field_%d%s%s" % (n, "_let" if lets else "", "_%d_%d_wrong" % swap if swap else ""), not swap)


for lets in (False, True):
    for n in (2, 3, 13, 18):
        field(n, None, lets)
        for swap in {(0, 1), (0, n - 1), (n - 2, n - 1)}:
            field(n, swap, lets)


# The type of a value, an application that a let has given a name. It is made
# from the arguments and the function's type. A wrong claim has the argument
# before the right one, in one place or in all, or one from another place.
def valued(n, wrong=None):
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A = f.const("A")
    xs = [f.const("x%d" % i) for i in range(n)]
    for i in range(n):
        f.axiom("x%d" % i, A)
    f.axiom("F", f.pi(*[A] * n, f.sort(f.lit(1))))
    F = lambda ys: f.app(f.const("F"), *ys)
    f.axiom("h", f.pi(*[A] * n, F([f.var(n - 1 - i) for i in range(n)])))
    ys = list(xs)
    if wrong == "all":
        ys = xs[:1] + xs[:-1]
    elif wrong:
        ys[wrong[0]] = xs[wrong[1]]
    f.define("t", F(ys), f.let(F(xs), f.app(f.const("h"), *xs), f.var(0)))
    f.save("value_type_%d%s" % (n, "_all_wrong" if wrong == "all" else "_%d_%d_wrong" % wrong if wrong else ""), not wrong)


for n in (2, 3, 16, 19):
    valued(n)
    valued(n, "all")
    for wrong in sorted({(1, 0), (0, 1), (n - 1, n - 2), (n - 1, 0), (0, n - 1), (n // 2, n // 2 - 1)}):
        valued(n, wrong)


# Many environments that get the same value added, each of them as the second
# one. An environment and a value are found by a short hash with
# LOJOK_X_HASH=6, which the last environment shares with one of the others.
for bad in (False, True):
    f = File()
    f.axiom("A", f.sort(f.lit(1)))
    A, prop = f.const("A"), f.sort(0)
    for x in ["a", "b", "c", "d"] + ["c%d" % i for i in range(200)]:
        f.axiom(x, A)
    a, b, c, d = (f.const(x) for x in "abcd")
    f.axiom("p", prop)
    f.axiom("hp", f.const("p"))
    p = f.const("p")
    f.axiom("F", f.pi(A, A, f.sort(f.lit(1))))
    F = lambda x, y: f.app(f.const("F"), x, y)
    f.axiom("h", f.pi(A, A, A, F(f.var(2), f.var(0))))
    f.axiom("use", f.pi(A, F(f.var(0), d), F(f.var(1), c), p, p))
    f.axiom("keep", f.pi(p, p, p))

    def added(z, y, claim):
        """y and z, and then two values more, one after the other"""
        two = [f.let(A, w, f.app(f.const("h"), f.var(1), f.var(2), f.var(0))) for w in (d, c)]
        first = two[0] if claim == z else f.app(f.const("h"), claim, claim, d)
        use = f.app(f.const("use"), claim, first, two[1], f.const("hp"))
        if claim != z:
            # the first value after y and z in any case
            use = f.app(f.const("use"), z, two[0], f.app(f.const("h"), z, z, c), use)
        return f.app(f.const("keep"), f.let(A, y, f.let(A, z, use)))

    # the last use is the innermost one
    t = f.app(added(b, c, a if bad else b), f.const("hp"))
    for i in range(200):
        t = f.app(added(a, f.const("c%d" % i), a), t)
    f.define("t", p, t)
    f.save("push_second" + ("_wrong" if bad else ""), not bad)
