"""Write small files that ask the kernel to tell two terms apart, or to notice
that a term it has seen before is wrong here, and the ones next to them where
the two are equal."""
from export_file import File, block, copied

STRUCTURE = dict(hasEta=True, hasProjections=True)


def start(recursors=False):
    f = File()
    f.recursors = recursors
    f.type = f.sort(f.lit(1))
    f.axiom("A", f.type)
    f.A = f.const("A")
    for x in "ab":
        f.axiom(x, f.A)
    f.a, f.b = f.const("a"), f.const("b")
    f.axiom("g", f.pi(f.A, f.A))
    f.axiom("p", f.sort(0))
    f.p = f.const("p")
    f.axiom("q", f.pi(f.A, f.sort(0)))
    for x in ("h1", "h2"):
        f.axiom(x, f.p)
    for x in ("q1", "q2"):
        f.axiom(x, f.pi(f.A, f.app(f.const("q"), f.var(0))))
    return f


def equal(f, l, r, ty=None):
    """End f with a proof about l given for the same about r."""
    ty = f.A if ty is None else ty
    f.axiom("P", f.pi(ty, f.sort(0)))
    f.axiom("h", f.app(f.const("P"), l))
    f.define("t", f.app(f.const("P"), r), f.const("h"))


def implies(f, l, r):
    """End f with a proof that what holds for l holds for r. It names both
    sides, as replay adds a recursor only for a declaration that names a
    part of its block."""
    P = f.const("P")
    f.axiom("P", f.pi(f.A, f.sort(0)))
    f.define("t", f.pi(f.app(P, l), f.app(P, r)), f.lam(f.app(P, l), f.var(0)))


def save(f, name, ok, why=""):
    f.save(name if ok else name + "_wrong", ok, "" if ok else why)


# A term with the universe parameter u, then the same term in a declaration
# without that parameter.
f0 = start()
f0.axiom("k", f0.A, ["u"])
f0.axiom("K", f0.pi(f0.A, f0.A), ["u"])
f0.axiom("H", f0.pi(f0.A, f0.p), ["u"])
f0.axiom("H2", f0.pi(f0.A, f0.p))
f0.axiom("Q", f0.pi(f0.pi(f0.A, f0.p), f0.sort(0)))
f0.axiom("F", f0.pi(f0.pi(f0.A, f0.A), f0.A))
u = f0.param("u")
f0.axiom("X", f0.sort(u), ["u"])
A, a = f0.A, f0.a
terms = {
    "const": (f0.const("k", u), A),
    "head": (f0.app(f0.const("K", u), a), A),
    "arg": (f0.app(f0.const("g"), f0.const("k", u)), A),
    "lam": (f0.lam(A, f0.app(f0.const("K", u), f0.var(0))), f0.pi(A, A)),
    "lam_arg": (f0.app(f0.const("F"), f0.lam(A, f0.app(f0.const("K", u), f0.var(0)))), A),
    "redex": (f0.app(f0.lam(f0.sort(u), a), f0.const("X", u)), A),
    "pi": (f0.pi(f0.p, f0.pi(f0.sort(u), f0.p)), f0.sort(0)),
    "let": (f0.let(A, f0.const("k", u), f0.var(0)), A),
}
for shape, (e, ty) in terms.items():
    for place in ("value", "binder", "domain"):
        for other in ((), ("v",), ("u",)):
            f = copied(f0)
            v, t = e, ty
            if place == "binder":
                v, t = f.lam(A, e), f.pi(A, ty)
            if place == "domain":
                # e as a part of the type
                f.axiom("P", f.pi(ty, f.sort(0)))
                v, t = f.app(f.const("P"), e), f.sort(0)
            f.define("first", t, v, ["u"])
            f.define("second", t, v, other)
            if other != ("u",) or place == "value":
                save(f, "level_%s_%s_%s" % (shape, place, "_".join(other) or "none"), other == ("u",),
                     "the second declaration does not have the parameter u")
# the term's type was inferred, without a check, to compare two proofs
for other in ((), ("u",)):
    f = copied(f0)
    Q, lam = f.const("Q"), f.lam(A, f.app(f.const("H", u), f.var(0)))
    f.define("first", f.pi(f.app(Q, lam), f.app(Q, f.const("H2"))), f.lam(f.app(Q, lam), f.var(0)), ["u"])
    f.define("second", f.pi(A, f.p), lam, other)
    save(f, "level_proof_%s" % ("_".join(other) or "none"), other == ("u",), "the second declaration does not have the parameter u")

# More arguments or enclosing variables than a word of the masks has bits
N = 70


def args(f, n=N, **at):
    return [at.get("x%d" % j, f.a) for j in range(n)]


for j in (0, 31, 32, 61, 62, 63, 64, 69):
    diff = {"x%d" % j: "b"}
    for kind in ("axiom", "reads", "ignores", "closure", "closure_ignores"):
        f = start()
        ty = f.pi(*[f.A] * (N + 1))
        f.axiom("c", ty)
        x = [f.var(N - 1 - i) for i in range(N)]
        if kind == "axiom":
            c = f.const("c")
        elif kind in ("reads", "ignores"):
            f.define("d", ty, f.lam(*[f.A] * N, f.app(f.const("g"), x[j] if kind == "reads" else x[(j + 1) % N])))
            c = f.const("d")
        else:
            f.axiom("F", f.pi(f.pi(f.A, f.A), f.A))
            y = [f.var(N - i) for i in range(N)]
            if kind == "closure_ignores":
                y[j] = f.a
            f.define("d", ty, f.lam(*[f.A] * N, f.app(f.const("F"), f.lam(f.A, f.app(f.const("c"), *y[:-1], f.var(0)) if j < N - 1 else f.app(f.const("c"), *y)))))
            c = f.const("d")
        same = "ignores" in kind
        equal(f, f.app(c, *args(f)), f.app(c, *args(f, **{"x%d" % j: f.b})))
        save(f, "wide_%s_%d" % (kind, j), same, "argument %d of %d differs" % (j, N))
    # the last argument is a proof about argument j
    for ok in (True, False):
        f = start()
        q = f.const("q")
        f.axiom("c", f.pi(*[f.A] * N, f.app(q, f.var(N - 1 - j)), f.A))
        l = args(f)
        r = l if ok else args(f, **{"x%d" % j: f.b})
        equal(f, f.app(f.const("c"), *l, f.app(f.const("q1"), l[j])), f.app(f.const("c"), *r, f.app(f.const("q2"), r[j])))
        save(f, "wide_proof_%d" % j, ok, "argument %d of %d differs" % (j, N))

# Variables of many enclosing binders
DEEP = 300
for i, j in ((0, 1), (7, 8), (8, 9), (15, 16), (0, 255), (254, 255), (255, 256), (256, 257), (0, 256), (1, 257), (256, 299), (299, 299), (3, 3)):
    f = start()
    doms = [f.A] * DEEP
    q = f.const("q")
    f.define("t", f.pi(*doms, f.app(q, f.var(DEEP - 1 - i)), f.app(q, f.var(DEEP - j))),
             f.lam(*doms, f.app(q, f.var(DEEP - 1 - i)), f.var(0)))
    save(f, "deep_%d_%d" % (i, j), i == j, "the proof is about another variable")


# Recursors on something that is not a constructor
def family(sort, field=None, recursors=False):
    """E x y with E.refl x : E x x, in the given sort."""
    f = start(recursors)
    s = f.type if sort == "type" else f.sort(0)
    E = f.const("E")
    doms = [f.A] + ([field(f)] if field else [])
    n = len(doms) - 1
    x = f.var(n)
    block(f, [("E", f.pi(f.A, f.A, s), [("E.refl", f.pi(*doms, f.app(E, x, x)), n)])], 1,
          indices={"E": 1}, isK=sort != "type" and not n)
    motive = lambda x: f.lam(f.A, f.app(E, x, f.var(0)), f.A)
    minor = f.lam(field(f), f.b) if n else f.b
    f.rec = lambda x, y, h: f.app(f.const("E.rec", f.lit(1)), x, motive(x), minor, y, h)
    f.E = E
    return f


for name, sort, field, y, ok, why in (
    ("k", "prop", None, "a", True, ""),
    ("k_unfold", "prop", None, "a2", True, ""),
    ("k_index", "prop", None, "b", False, "the major premise is not of the type of E.refl"),
    ("k_type", "type", None, "a", False, "E is not a proposition"),
    ("k_field", "prop", lambda f: f.p, "a", False, "E.refl has a field, so E only eliminates into Prop"),
):
    for written in (False, True):
        f = family(sort, field, written)
        f.define("a2", f.A, f.a)
        x = f.const(y)
        f.axiom("e", f.app(f.E, f.a, x))
        implies(f, f.rec(f.a, x, f.const("e")), f.b)
        save(f, name + "_written" * written, ok, why)

# Whether a major premise is a proof is remembered for each recursor.
f = family("prop", recursors=True)
block(f, [("N", f.type, [("N.z", f.const("N"), 0)])])
f.axiom("e", f.app(f.E, f.a, f.a))
f.axiom("r", f.pi(f.A, f.A, f.A))
rec = f.app(f.const("N.rec", f.lit(1)), f.lam(f.const("N"), f.A), f.a, f.const("N.z"))
implies(f, f.app(f.const("r"), rec, f.rec(f.a, f.a, f.const("e"))), f.app(f.const("r"), f.a, f.b))
save(f, "k_and_type", True)


def one(f, name, ctors, sort=None, params=0, **flags):
    block(f, [(name, f.type if sort is None else sort, ctors)], params, **flags)


def stuck(name, ok, why, build):
    """build(f) declares T and gives the minor premises, the major premise s :
    T is an axiom, and the recursor has to give the right side."""
    for written in (False, True):
        f = start(written)
        minors, right = build(f)
        T = f.const("T")
        f.axiom("s", T)
        s = f.const("s")
        implies(f, f.app(f.const("T.rec", f.lit(1)), f.lam(T, f.A), *minors, s), right(s))
        save(f, name + "_written" * written, ok, why)


def structure(f, **flags):
    one(f, "T", [("T.mk", f.pi(f.A, f.A, f.const("T")), 2)], **flags)
    return [f.lam(f.A, f.A, f.app(f.const("g"), f.var(1)))]


stuck("eta_rec", True, "", lambda f: (structure(f, **STRUCTURE), lambda s: f.app(f.const("g"), f.proj("T", 0, s))))
stuck("eta_rec_field", False, "the other field", lambda f: (structure(f, **STRUCTURE), lambda s: f.app(f.const("g"), f.proj("T", 1, s))))
stuck("eta_rec_value", False, "the field is not a", lambda f: (structure(f, **STRUCTURE), lambda s: f.app(f.const("g"), f.a)))


def recursive(f):
    T = f.const("T")
    one(f, "T", [("T.mk", f.pi(f.pi(f.A, T), T), 1)], isRec=True)
    return [f.lam(f.pi(f.A, T), f.pi(f.A, f.A), f.b)], lambda s: f.b


def two(f):
    T = f.const("T")
    one(f, "T", [("T.x", T, 0), ("T.y", T, 0)])
    return [f.b, f.b], lambda s: f.b


def proposition(f):
    T = f.const("T")
    one(f, "T", [("T.mk", f.pi(f.p, T), 1)], sort=f.sort(0), **STRUCTURE)
    return [f.lam(f.p, f.b)], lambda s: f.b


stuck("eta_rec_recursive", False, "a recursive type has no eta", recursive)
stuck("eta_rec_two", False, "a type with two constructors has no eta", two)
stuck("eta_rec_prop", True, "", proposition)

f = start(True)
V = f.const("T")
block(f, [("T", f.pi(f.A, f.type), [("T.mk", f.pi(f.A, f.app(V, f.var(0))), 1)])], indices={"T": 1})
f.axiom("s", f.app(V, f.a))
implies(f, f.app(f.const("T.rec", f.lit(1)), f.lam(f.A, f.app(V, f.var(0)), f.A), f.lam(f.A, f.b), f.a, f.const("s")), f.b)
save(f, "eta_rec_index", False, "a family with an index has no eta")


# Structures and types with one element
def compare(name, ok, why, build):
    f = start()
    equal(f, *build(f))
    save(f, name, ok, why)


def data(f):
    """T.mk x (h : q x)"""
    T = f.const("T")
    one(f, "T", [("T.mk", f.pi(f.A, f.app(f.const("q"), f.var(0)), T), 2)], **STRUCTURE)
    for x in ("s", "s2"):
        f.axiom(x, T)
    f.mk = lambda x, h="q1": f.app(f.const("T.mk"), x, f.app(f.const(h), x))
    f.s, f.s2, f.T = f.const("s"), f.const("s2"), T
    return f


compare("ctor_proof", True, "", lambda f: (data(f).mk(f.a), f.mk(f.a, "q2"), f.T))
compare("ctor_field", False, "the first fields differ", lambda f: (data(f).mk(f.a), f.mk(f.b), f.T))
compare("eta", True, "", lambda f: (data(f).s, f.mk(f.proj("T", 0, f.s)), f.T))
compare("eta_other", False, "the field is another structure's", lambda f: (data(f).s, f.mk(f.proj("T", 0, f.s2)), f.T))
compare("eta_flipped", False, "the field is another structure's", lambda f: (data(f).mk(f.proj("T", 0, f.s2)), f.s, f.T))
compare("proj_struct", False, "the structures differ", lambda f: (data(f).proj("T", 0, f.s), f.proj("T", 0, f.s2)))
compare("proj_eta", True, "", lambda f: (data(f).proj("T", 0, f.mk(f.a)), f.a))


def elements(build, sort=None, **flags):
    def go(f):
        T = f.const("T")
        one(f, "T", build(f, T), sort and sort(f), **flags)
        f.axiom("s", T)
        f.axiom("s2", T)
        return f.const("s"), f.const("s2"), T
    return go


compare("unit", True, "", elements(lambda f, T: [("T.mk", T, 0)], **STRUCTURE))
compare("unit_no_eta", False, "T is declared without eta", elements(lambda f, T: [("T.mk", T, 0)]))
compare("unit_proof", True, "", elements(lambda f, T: [("T.mk", f.pi(f.p, T), 1)], **STRUCTURE))
compare("unit_data", False, "T has a field", elements(lambda f, T: [("T.mk", f.pi(f.A, T), 1)], **STRUCTURE))
compare("unit_empty", False, "T has no constructor", elements(lambda f, T: []))
compare("unit_two", False, "T has two constructors", elements(lambda f, T: [("T.x", T, 0), ("T.y", T, 0)]))

# Parts of a term that a shortcut might leave out
for name, term, ty in (
    ("binder_type", lambda f, x: f.pi(f.app(f.const("D"), x), f.A), lambda f: f.type),
    ("lambda_body", lambda f, x: f.lam(f.A, x), lambda f: f.pi(f.A, f.A)),
    ("variable_arg", lambda f, x: f.lam(f.pi(f.A, f.A), f.app(f.var(0), x)), lambda f: f.pi(f.pi(f.A, f.A), f.A)),
):
    f = start()
    f.axiom("D", f.pi(f.A, f.type))
    ty = ty(f)
    equal(f, term(f, f.a), term(f, f.b), ty)
    save(f, name, False, "a and b differ")

for name, level in (("levels", 0), ("levels", 1)):
    # an opaque hint makes the kernel compare the arguments first
    f = start()
    u = f.param("u")
    f.axiom("K", f.pi(f.A, f.A), ["u"])
    f.define("d", f.pi(f.A, f.A), f.lam(f.A, f.app(f.const("K", u), f.var(0))), ["u"], hints={"regular": 1})
    equal(f, f.app(f.const("d", f.lit(1)), f.a), f.app(f.const("d", f.lit(level)), f.a))
    save(f, name, level == 1, "the levels of d differ")


def functions(f):
    """T with two functions as fields"""
    f.fun = f.pi(f.A, f.A)
    one(f, "T", [("T.mk", f.pi(f.fun, f.fun, f.const("T")), 2)], **STRUCTURE)
    for x in ("s", "s2"):
        f.axiom(x, f.const("T"))
    f.of = lambda i, x, *args: f.app(f.proj("T", i, f.const(x)), *args)
    return f


compare("proj_index", False, "the fields differ", lambda f: (functions(f).of(0, "s"), f.of(1, "s"), f.fun))
compare("proj_index_app", False, "the fields differ", lambda f: (functions(f).of(0, "s", f.a), f.of(1, "s", f.a)))
compare("proj_struct_app", False, "the structures differ", lambda f: (functions(f).of(0, "s", f.a), f.of(0, "s2", f.a)))
compare("proj_arg", False, "the arguments differ", lambda f: (functions(f).of(0, "s", f.a), f.of(0, "s", f.b)))
compare("proj_applied", False, "one side has one more application", lambda f: (functions(f).of(0, "s", f.of(0, "s", f.a)), f.of(0, "s", f.a)))
compare("fun_eta", True, "", lambda f: (f.const("g"), f.lam(f.A, f.app(f.const("g"), f.var(0))), f.pi(f.A, f.A)))
compare("fun_eta_const", False, "the function ignores its argument", lambda f: (f.const("g"), f.lam(f.A, f.app(f.const("g"), f.a)), f.pi(f.A, f.A)))
compare("fun_eta_twice", False, "g is applied twice", lambda f: (f.const("g"), f.lam(f.A, f.app(f.const("g"), f.app(f.const("g"), f.var(0)))), f.pi(f.A, f.A)))

for ok in (True, False):
    f = start()
    F = f.pi(f.A, f.A)
    f.axiom("P", f.pi(f.A, f.sort(0)))
    use = lambda v: f.app(f.const("P"), f.app(f.var(v), f.a))
    f.define("t", f.pi(F, F, use(0), use(1 if ok else 2)), f.lam(F, F, use(0), f.var(0)))
    save(f, "local_head", ok, "two functions that are variables")

# Types with one element, by their fields
for name, field, ok in (
    ("unit", lambda f: f.const("U"), True), ("function", lambda f: f.pi(f.A, f.const("U")), True),
    ("proof", lambda f: f.pi(f.A, f.p), True), ("prop", lambda f: f.sort(0), False),
    ("data_function", lambda f: f.pi(f.const("U"), f.A), False), ("local", lambda f: f.var(0), False),
):
    f = start()
    one(f, "U", [("U.mk", f.const("U"), 0)], **STRUCTURE)
    big = f.sort(f.lit(2 if name in ("prop", "local") else 1))
    fields = ([f.type] if name == "local" else []) + [field(f)]
    T = f.const("T")
    one(f, "T", [("T.mk", f.pi(*fields, T), len(fields))], sort=big, **STRUCTURE)
    f.axiom("s", T)
    f.axiom("s2", T)
    f.axiom("P", f.pi(T, f.sort(0)))
    f.define("t", f.pi(f.app(f.const("P"), f.const("s")), f.app(f.const("P"), f.const("s2"))), f.lam(f.app(f.const("P"), f.const("s")), f.var(0)))
    save(f, "unit_field_" + name, ok, "the field has more than one value")
for name, param, ok in (("proof", lambda f: (f.sort(0), f.p), True), ("data", lambda f: (f.type, f.A), False)):
    f = start()
    sort, arg = param(f)
    T = f.const("T")
    one(f, "T", [("T.mk", f.pi(sort, f.var(0), f.app(T, f.var(1))), 1)], sort=f.pi(sort, f.type), params=1, **STRUCTURE)
    for x in ("s", "s2"):
        f.axiom(x, f.app(T, arg))
    equal(f, f.const("s"), f.const("s2"), f.app(T, arg))
    save(f, "unit_param_" + name, ok, "the field has more than one value")
compare("unit_functions", True, "", lambda f: (
    elements(lambda f, T: [("T.mk", T, 0)], **STRUCTURE)(f), f.axiom("F", f.pi(f.A, f.const("T"))), f.axiom("G", f.pi(f.A, f.const("T"))),
    (f.const("F"), f.const("G"), f.pi(f.A, f.const("T"))))[-1])

# The type of one term under different values of its variables
f0 = start()
Prop = f0.sort(0)
f0.axiom("Both", f0.pi(Prop, Prop, Prop))
f0.axiom("both", f0.pi(Prop, Prop, f0.var(1), f0.var(1), f0.app(f0.const("Both"), f0.var(3), f0.var(2))))
block(f0, [("S", f0.pi(f0.A, f0.type), [("S.mk", f0.pi(f0.A, f0.app(f0.const("q"), f0.var(0)), f0.app(f0.const("S"), f0.var(1))), 1)])], 1, **STRUCTURE)
f0.axiom("s", f0.pi(f0.A, f0.app(f0.const("S"), f0.var(0))))
q1, z = f0.const("q1"), f0.var(0)
for name, e in (
    ("app", f0.app(q1, z)), ("proj", f0.proj("S", 0, f0.app(f0.const("s"), z))),
    ("redex", f0.app(f0.lam(f0.A, f0.app(q1, z)), z)),
    ("lambda", f0.app(f0.lam(f0.app(f0.const("q"), z), z), f0.app(q1, z))),
    ("let", f0.let(f0.app(f0.const("q"), z), f0.app(q1, z), z)),
):
    for bind in ("let", "apply", "under"):
        for ok in (True, False):
            f = copied(f0)
            q = lambda x: f.app(f.const("q"), x)
            use = (lambda x: f.let(f.A, x, e)) if bind == "let" else (lambda x: f.app(f.lam(f.A, e), x))
            r = f.a if not ok else f.b
            if bind == "under":
                # the values are variables of enclosing binders of the same type
                x, y = f.var(1), f.var(0)
                f.axiom("R", f.pi(f.A, f.A, f.sort(0)))
                r = y if ok else x
                f.define("t", f.pi(f.A, f.A, f.app(f.const("Both"), q(x), q(r))),
                         f.lam(f.A, f.A, f.app(f.const("both"), q(x), q(r), use(x), use(y))))
            else:
                f.define("t", f.app(f.const("Both"), q(f.a), q(r)), f.app(f.const("both"), q(f.a), q(r), use(f.a), use(f.b)))
            save(f, "value_%s_%s" % (name, bind), ok, "the second proof is about another value")

# Terms without a type
f0 = start()
block(f0, [("T", f0.type, [("T.x", f0.pi(f0.A, f0.const("T")), 1), ("T.y", f0.pi(f0.A, f0.const("T")), 1)])])
block(f0, [("S", f0.type, [("S.mk", f0.pi(f0.A, f0.const("S")), 1)])], **STRUCTURE)
block(f0, [("N", f0.type, [("N.mk", f0.pi(f0.A, f0.const("N")), 1)])])
block(f0, [("V", f0.pi(f0.A, f0.type), [("V.mk", f0.pi(f0.A, f0.app(f0.const("V"), f0.a)), 1)])], indices={"V": 1})
for x, ty in (("t", f0.const("T")), ("s", f0.const("S")), ("n", f0.const("N")), ("v", f0.app(f0.const("V"), f0.a))):
    f0.axiom(x, ty)
for name, term, ok, why in (
    ("struct", lambda f: f.proj("S", 0, f.const("s")), True, ""),
    ("two", lambda f: f.proj("T", 0, f.const("t")), False, "the type has two constructors"),
    ("flag", lambda f: f.proj("N", 0, f.const("n")), False, "the type is declared without projections"),
    ("index", lambda f: f.proj("V", 0, f.const("v")), False, "the type has an index"),
    ("axiom", lambda f: f.proj("A", 0, f.a), False, "the type is an axiom"),
    ("sort", lambda f: f.proj("S", 0, f.A), False, "a type has no fields"),
    ("function", lambda f: f.proj("S", 0, f.const("S.mk")), False, "a function has no fields"),
    ("name", lambda f: f.proj("N", 0, f.const("s")), False, "the projection names another type"),
    ("past", lambda f: f.proj("S", 1, f.const("s")), False, "there is no such field"),
):
    f = copied(f0)
    f.define("d", f.A, term(f))
    save(f, "typed_proj_" + name, ok, why)
for name, term, ok, why in (
    ("let", lambda f: f.let(f.A, f.b, f.a), True, ""),
    ("let_value", lambda f: f.let(f.A, f.const("h1"), f.a), False, "the value of x has another type"),
    ("let_type", lambda f: f.let(f.a, f.b, f.a), False, "a is not a type"),
    ("let_body", lambda f: f.let(f.A, f.b, f.app(f.a, f.b)), False, "a is not a function"),
    ("lambda_type", lambda f: f.app(f.lam(f.a, f.b), f.a), False, "a is not a type"),
    ("lambda_body", lambda f: f.app(f.lam(f.A, f.app(f.a, f.b)), f.a), False, "a is not a function"),
    ("unused_arg", lambda f: f.app(f.lam(f.A, f.a), f.const("h1")), False, "the argument has another type"),
    ("arg", lambda f: f.app(f.const("g"), f.const("h1")), False, "the argument has another type"),
    ("arg_lambda", lambda f: f.app(f.lam(f.pi(f.A, f.A), f.a), f.lam(f.p, f.a)), False, "the function takes something else"),
    ("arg_lambda_body", lambda f: f.app(f.lam(f.pi(f.A, f.A), f.a), f.lam(f.A, f.const("h1"))), False, "the function gives something else"),
    ("arg_lambda_two", lambda f: f.app(f.lam(f.pi(f.A, f.p, f.A), f.a), f.lam(f.A, f.A, f.a)), False, "the function takes something else"),
    ("arg_lambda_long", lambda f: f.app(f.lam(f.pi(f.A, f.A), f.a), f.lam(f.A, f.A, f.a)), False, "the function takes too much"),
    ("arg_lambda_short", lambda f: f.app(f.lam(f.pi(f.A, f.A, f.A), f.a), f.lam(f.A, f.a)), False, "the function takes too little"),
):
    f = copied(f0)
    f.define("d", f.A, term(f))
    save(f, "typed_" + name, ok, why)

# Terms inside a term of up to four variables, which the fast engine evaluates
# from the values of those variables: a definition applied to constants, given
# for what it unfolds to.
f0 = start()
f0.AA = f0.pi(f0.A, f0.A)
f0.axiom("K", f0.pi(f0.A, f0.A, f0.A))
f0.axiom("K4", f0.pi(f0.A, f0.A, f0.A, f0.A, f0.A))
f0.axiom("F", f0.pi(f0.AA, f0.A))
f0.axiom("E", f0.pi(f0.A, f0.type))
f0.axiom("R", f0.pi(f0.type, f0.A))
f0.axiom("s", f0.AA)
f0.axiom("t0", f0.AA)
block(f0, [("S", f0.type, [("S.mk", f0.pi(f0.A, f0.A, f0.const("S")), 2)])], **STRUCTURE)
f0.axiom("m", f0.pi(f0.A, f0.A, f0.const("S")))
f0.axiom("k", f0.AA, ["u"])
f0.axiom("kf", f0.pi(f0.AA, f0.A), ["u"])


def inside(name, types, body, right, wrong):
    """Definition d of `body` over variables of the given types. right and
    wrong are the arguments of d and the term that it is claimed to be."""
    for ok, (args, term) in ((True, right), (False, wrong)):
        f = copied(f0)
        ts = [t(f) for t in types]
        f.define("d", f.pi(*ts, f.A), f.lam(*ts, body(f)))
        equal(f, f.app(f.const("d"), *[f.const(x) for x in args]), term(f))
        save(f, "inside_" + name, ok, "the values of two variables are exchanged")


A, AA = (lambda f: f.A), (lambda f: f.AA)
g = lambda f, x: f.app(f.const("g"), x)
K = lambda f, x, y: f.app(f.const("K"), x, y)
inside("argument", [A, A], lambda f: g(f, K(f, f.var(1), f.var(0))),
       ("ab", lambda f: g(f, K(f, f.a, f.b))), ("ab", lambda f: g(f, K(f, f.b, f.a))))
inside("twice", [A, A], lambda f: K(f, g(f, f.var(0)), g(f, K(f, f.var(0), f.var(1)))),
       ("ab", lambda f: K(f, g(f, f.b), g(f, K(f, f.b, f.a)))), ("ab", lambda f: K(f, g(f, f.a), g(f, K(f, f.b, f.a)))))
inside("head", [AA, AA, A], lambda f: g(f, f.app(f.var(2), f.app(f.var(1), f.var(0)))),
       (("s", "t0", "a"), lambda f: g(f, f.app(f.const("s"), f.app(f.const("t0"), f.a)))),
       (("s", "t0", "a"), lambda f: g(f, f.app(f.const("t0"), f.app(f.const("s"), f.a)))))
inside("lambda", [A, A], lambda f: f.app(f.const("F"), f.lam(f.A, K(f, f.var(2), K(f, f.var(0), f.var(1))))),
       ("ab", lambda f: f.app(f.const("F"), f.lam(f.A, K(f, f.a, K(f, f.var(0), f.b))))),
       ("ab", lambda f: f.app(f.const("F"), f.lam(f.A, K(f, f.b, K(f, f.var(0), f.a))))))
E = lambda f, x: f.app(f.const("E"), x)
inside("pi", [A, A], lambda f: f.app(f.const("R"), f.pi(E(f, f.var(1)), E(f, f.var(1)))),
       ("ab", lambda f: f.app(f.const("R"), f.pi(E(f, f.a), E(f, f.b)))),
       ("ab", lambda f: f.app(f.const("R"), f.pi(E(f, f.b), E(f, f.a)))))
inside("domain", [A, A], lambda f: f.app(f.const("R"), f.pi(E(f, f.app(f.const("K"), f.var(1), f.var(0))), f.A)),
       ("ab", lambda f: f.app(f.const("R"), f.pi(E(f, K(f, f.a, f.b)), f.A))),
       ("ab", lambda f: f.app(f.const("R"), f.pi(E(f, K(f, f.b, f.a)), f.A))))
inside("proj", [A, A], lambda f: g(f, f.proj("S", 0, f.app(f.const("m"), f.var(1), f.var(0)))),
       ("ab", lambda f: g(f, f.proj("S", 0, f.app(f.const("m"), f.a, f.b)))),
       ("ab", lambda f: g(f, f.proj("S", 0, f.app(f.const("m"), f.b, f.a)))))
inside("field", [A, A], lambda f: g(f, f.proj("S", 1, f.app(f.const("S.mk"), f.var(1), f.var(0)))),
       ("ab", lambda f: g(f, f.b)), ("ab", lambda f: g(f, f.a)))
inside("let", [A, A], lambda f: g(f, f.let(f.A, K(f, f.var(1), f.var(0)), K(f, f.var(0), f.var(1)))),
       ("ab", lambda f: g(f, K(f, K(f, f.a, f.b), f.b))), ("ab", lambda f: g(f, K(f, K(f, f.a, f.b), f.a))))
inside("four", [A, A, A, A], lambda f: g(f, f.app(f.const("K4"), f.var(3), f.var(2), f.var(1), f.var(0))),
       ("abab", lambda f: g(f, f.app(f.const("K4"), f.a, f.b, f.a, f.b))),
       ("abab", lambda f: g(f, f.app(f.const("K4"), f.a, f.b, f.a, f.a))))

inside("second", [A, A], lambda f: K(f, g(f, f.var(1)), g(f, f.var(0))),
       ("ab", lambda f: K(f, g(f, f.a), g(f, f.b))), ("ab", lambda f: K(f, g(f, f.b), g(f, f.b))))
inside("heads", [AA, AA], lambda f: g(f, f.app(f.var(1), f.app(f.var(0), f.a))),
       (("s", "t0"), lambda f: g(f, f.app(f.const("s"), f.app(f.const("t0"), f.a)))),
       (("s", "t0"), lambda f: g(f, f.app(f.const("t0"), f.app(f.const("t0"), f.a)))))
S = lambda f: f.const("S")
f0.axiom("s1", S(f0))
f0.axiom("s2", S(f0))
f0.axiom("KS", f0.pi(f0.A, S(f0), f0.A))
inside("proj_variable", [S, S], lambda f: g(f, f.app(f.const("KS"), f.proj("S", 0, f.var(1)), f.var(0))),
       (("s1", "s2"), lambda f: g(f, f.app(f.const("KS"), f.proj("S", 0, f.const("s1")), f.const("s2")))),
       (("s1", "s2"), lambda f: g(f, f.app(f.const("KS"), f.proj("S", 0, f.const("s2")), f.const("s2")))))
f0.axiom("B1", f0.type)
f0.axiom("B2", f0.type)
T = lambda f: f.type
inside("domain_variable", [T, T], lambda f: f.app(f.const("R"), f.pi(f.var(1), f.var(1))),
       (("B1", "B2"), lambda f: f.app(f.const("R"), f.pi(f.const("B1"), f.const("B2")))),
       (("B1", "B2"), lambda f: f.app(f.const("R"), f.pi(f.const("B2"), f.const("B2")))))

# The same term at two universe levels: d.{1} a and d.{2} a are not equal.
for name, body in (
    ("argument", lambda f, k, kf, x: g(f, f.app(k, x))),
    ("deep", lambda f, k, kf, x: g(f, g(f, f.app(k, g(f, x))))),
    ("lambda", lambda f, k, kf, x: g(f, f.app(f.const("F"), f.lam(f.A, K(f, f.var(1), f.app(k, f.var(0))))))),
    ("constant", lambda f, k, kf, x: g(f, K(f, x, f.app(kf, k)))),
):
    for ok in (True, False):
        f = copied(f0)
        f.define("d", f.AA, f.lam(f.A, body(f, f.const("k", f.param("u")), f.const("kf", f.param("u")), f.var(0))), ["u"])
        one, two = (f.app(f.const("d", f.lit(l)), f.a) for l in (1, 2))
        if ok:
            # an unfolded copy
            f.define("e", f.AA, f.lam(f.A, body(f, f.const("k", f.lit(1)), f.const("kf", f.lit(1)), f.var(0))))
            two = f.app(f.const("e"), f.a)
        equal(f, one, two)
        save(f, "inside_level_" + name, ok, "one level stands for another")

# One term with other values for one of its four variables at a time, so that
# the entries of a cache meet in the verify build, where the term alone chooses
# the slot.
f = copied(f0)
f.define("d", f.pi(*[f.A] * 4, f.A), f.lam(*[f.A] * 4, g(f, f.app(f.const("K4"), f.var(3), f.var(2), f.var(1), f.var(0)))))
f.axiom("P", f.pi(f.A, f.A, f.sort(0)))
for i in range(9):
    vs = [f.b if j == i // 2 and i % 2 else f.a for j in range(4)]
    left, right = f.app(f.const("d"), *vs), g(f, f.app(f.const("K4"), *vs))
    f.axiom("given%d" % i, f.app(f.const("P"), left, f.a))
    f.define("then%d" % i, f.app(f.const("P"), right, f.a), f.const("given%d" % i))
save(f, "inside_many", True, "")

# Copies of a few arguments: the last one must not get lost.
for n in (4, 5, 8, 9):
    f = start(recursors=True)
    f.axiom("N", f.pi(*[f.A] * (n + 1), f.A))
    args = [f.a] * (n - 1) + [f.b]
    for ok in (True, False):
        g1 = copied(f)
        left = g1.app(g1.lam(g1.pi(g1.A, g1.A), g1.app(g1.var(0), g1.a)), g1.app(g1.const("N"), *args))
        equal(g1, left, g1.app(g1.const("N"), *(args if ok else [g1.a] * n), g1.a))
        save(g1, "append_%d" % n, ok, "the last argument of a partial application")
        # a motive and n - 1 minor premises
        g2 = copied(f)
        E = g2.const("E")
        block(g2, [("E", g2.type, [("E.c%d" % i, E, 0) for i in range(n - 1)])])
        rec = g2.app(g2.const("E.rec", g2.lit(1)), g2.lam(E, g2.A), *[g2.a] * (n - 2), g2.b, g2.const("E.c%d" % (n - 2)))
        equal(g2, rec, g2.b if ok else g2.a)
        save(g2, "minor_%d" % n, ok, "the last minor premise")

# d.{u1, .., un} is k at one of its levels: another level must not stand for it.
for n in (2, 3, 5):
    for i in (0, n - 1):
        for shape in ("plain", "succ", "list"):
            f0 = start()
            names = ["u%d" % j for j in range(n)]
            many = shape == "list"
            f0.axiom("k", f0.A, names if many else ["u"])
            us = [f0.param(x) for x in names]
            at = lambda f, l: [f.put("il", {"succ": l})] if shape == "succ" else [l]
            # the list has them the other way round
            f0.define("d", f0.A, f0.const("k", *(reversed(us) if many else at(f0, us[i]))), names)
            for ok in (True, False):
                f = copied(f0)
                levels = [f.lit(j + 1) for j in range(n)]
                got = f.const("d", *levels)
                if many:
                    want = list(reversed(levels))
                    if not ok:
                        want[i] = levels[i]
                else:
                    want = at(f, levels[i if ok else n - 1 - i])
                equal(f, got, f.const("k", *want))
                save(f, "level_%s_%d_%d" % (shape, n, i), ok, "another level of the list")
