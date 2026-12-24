"""Write small files with inductive types and quotients that break one rule of
the kernel each, and the well-formed ones next to them. Most leave out the
recursors, which replay then does not compare, so that nothing but the rule in
question can reject the file."""
from export_file import File, block


def start():
    f = File()
    f.type = f.sort(f.lit(1))
    for x in "AB":
        f.axiom(x, f.type)
    f.A, f.B = f.const("A"), f.const("B")
    f.axiom("a", f.A)
    f.a = f.const("a")
    return f


def pair(name, why, build):
    """build(f, ok) for the well-formed file and the broken one."""
    for ok in (True, False):
        f = start()
        build(f, ok)
        f.save(name + ("" if ok else "_wrong"), ok, "" if ok else why)


@lambda g: pair("mutual_params", "two types of a block with different parameters", g)
def _(f, ok):
    block(f, [("S", f.pi(f.A, f.type), []), ("T", f.pi(f.A if ok else f.B, f.type), [])], 1)


@lambda g: pair("mutual_param_count", "the second type of a block has no parameter", g)
def _(f, ok):
    block(f, [("S", f.pi(f.A, f.type), []), ("T", f.pi(f.A, f.type) if ok else f.type, [])], 1)


@lambda g: pair("mutual_universe", "two types of a block in different universes", g)
def _(f, ok):
    block(f, [("S", f.type, []), ("T", f.type if ok else f.sort(f.lit(2)), [])])


@lambda g: pair("param_count", "a type with fewer parameters than it says", g)
def _(f, ok):
    block(f, [("T", f.pi(f.A, f.type) if ok else f.type, [])], 1)


@lambda g: pair("ctor_result_param", "a constructor whose type has another parameter", g)
def _(f, ok):
    T = f.const("T")
    block(f, [("T", f.pi(f.A, f.type), [("T.c", f.pi(f.A, f.app(T, f.var(0) if ok else f.a)), 0)])], 1)


@lambda g: pair("ctor_param_type", "a constructor with a parameter of another type", g)
def _(f, ok):
    T = f.const("T")
    f.define("A2", f.type, f.A)
    P = f.const("A2") if ok else f.B
    block(f, [("T", f.pi(f.A, f.type), [("T.c", f.pi(P, f.app(T, f.var(0))), 0)])], 1)


@lambda g: pair("ctor_result_other", "a constructor that makes another type of its block", g)
def _(f, ok):
    S, T = f.const("S"), f.const("T")
    block(f, [("S", f.type, [("S.c", S if ok else T, 0)]), ("T", f.type, [("T.c", T, 0)])])


@lambda g: pair("ctor_twice", "a type that lists a constructor twice", g)
def _(f, ok):
    T = f.const("T")
    c = ("T.c", T, 0)
    block(f, [("T", f.type, [c] if ok else [c, c])])


@lambda g: pair("ctor_index_occurrence", "a type that is an index of itself", g)
def _(f, ok):
    # T : (Type -> Type) with T T' for T' = T A
    T = f.const("T")
    inner = f.app(T, f.A)
    two = f.sort(f.lit(2))
    block(f, [("T", f.pi(f.type, f.type), [("T.c", f.app(T, f.A if ok else inner), 0)])], indices={"T": 1})


@lambda g: pair("negative", "a type to the left of an arrow in its own field", g)
def _(f, ok):
    T = f.const("T")
    dom = f.A if ok else T
    block(f, [("T", f.type, [("T.c", f.pi(f.pi(dom, T), T), 1)])], isRec=True)


@lambda g: pair("negative_unfold", "a type to the left of an arrow behind a definition", g)
def _(f, ok):
    T = f.const("T")
    f.define("F", f.pi(f.type, f.type), f.lam(f.type, f.pi(f.A, f.var(1)) if ok else f.pi(f.var(0), f.A)))
    block(f, [("T", f.type, [("T.c", f.pi(f.app(f.const("F"), T), T), 1)])], isRec=True)


@lambda g: pair("under_axiom", "a type below a constant that does not unfold", g)
def _(f, ok):
    T = f.const("T")
    FF = f.pi(f.type, f.type)
    f.define("F", FF, f.lam(f.type, f.var(0))) if ok else f.axiom("F", FF)
    block(f, [("T", f.type, [("T.c", f.pi(f.app(f.const("F"), T), T), 1)])], isRec=True)


def box(f, name="I", n=1):
    """I (X1 .. Xn : Type) with one constructor that takes an X1."""
    I = f.const(name)
    ty = f.pi(*[f.type] * n, f.type)
    xs = [f.var(n - i) for i in range(n)]
    block(f, [(name, ty, [(name + ".mk", f.pi(*[f.type] * n, f.var(n - 1), f.app(I, *xs)), 1)])], n)
    return I


@lambda g: pair("nested_local", "a nested type with a field in its parameter", g)
def _(f, ok):
    I, T = box(f), f.const("T")
    if ok:
        c = f.pi(f.A, f.app(I, f.app(T, f.var(0))), f.app(T, f.var(1)))
        block(f, [("T", f.pi(f.A, f.type), [("T.c", c, 1)])], 1, nested=1, isRec=True)
    else:
        c = f.pi(f.A, f.app(I, f.app(T, f.var(0))), f.app(T, f.var(1)))
        block(f, [("T", f.pi(f.A, f.type), [("T.c", c, 2)])], 0, nested=1, isRec=True, indices={"T": 1})


@lambda g: pair("nested_partial", "a nested type without its last parameter", g)
def _(f, ok):
    I, T = box(f, n=2), f.const("T")
    f.axiom("H", f.pi(f.pi(f.type, f.type), f.type))
    field = f.app(I, T, f.A) if ok else f.app(f.const("H"), f.app(I, T))
    block(f, [("T", f.type, [("T.c", f.pi(field, T), 1)])], nested=1 if ok else 0, isRec=True)


@lambda g: pair("nested_negative", "a negative occurrence in the constructor of a nested type", g)
def _(f, ok):
    I, T = f.const("I"), f.const("T")
    field = f.pi(f.A, f.var(1)) if ok else f.pi(f.var(0), f.A)
    block(f, [("I", f.pi(f.type, f.type), [("I.mk", f.pi(f.type, field, f.app(I, f.var(1))), 1)])], 1)
    block(f, [("T", f.type, [("T.c", f.pi(f.app(I, T), T), 1)])], nested=1, isRec=True)


@lambda g: pair("nested_index", "a nested type with an occurrence in its index", g)
def _(f, ok):
    I, T = f.const("I"), f.const("T")
    block(f, [("I", f.pi(f.type, f.type, f.type), [("I.mk", f.pi(f.type, f.var(0), f.app(I, f.var(1), f.A)), 1)])],
          1, indices={"I": 1})
    block(f, [("T", f.type, [("T.c", f.pi(f.app(I, T, f.A if ok else T), T), 1)])], nested=1, isRec=True)


@lambda g: pair("nested_count", "a nested type counted wrong", g)
def _(f, ok):
    I, T = box(f), f.const("T")
    block(f, [("T", f.type, [("T.c", f.pi(f.app(I, T), T), 1)])], nested=1 if ok else 0, isRec=True)


@lambda g: pair("nested_name_type", "the prefix _nested in the type of a type", g)
def _(f, ok):
    x = "other.X" if ok else "_nested.X"
    f.axiom(x, f.type)
    block(f, [("T", f.pi(f.const(x), f.type), [])], indices={"T": 1})


@lambda g: pair("nested_name_ctor", "the prefix _nested in the type of a constructor", g)
def _(f, ok):
    x = "other.X" if ok else "_nested.X"
    f.axiom(x, f.type)
    block(f, [("T", f.type, [("T.c", f.pi(f.const(x), f.const("T")), 1)])])


@lambda g: pair("nested_name_proj", "the prefix _nested in a projection", g)
def _(f, ok):
    S = "other.S" if ok else "_nested.S"
    C = f.const(S)
    f.axiom("P", f.pi(f.A, f.type))
    block(f, [(S, f.type, [(S + ".mk", f.pi(f.A, C), 1)])], hasEta=True, hasProjections=True)
    f.axiom("s", C)
    field = f.app(f.const("P"), f.proj(S, 0, f.const("s")))
    block(f, [("T", f.type, [("T.c", f.pi(field, f.const("T")), 1)])])


# Lean ignores a block without a type
f = start()
block(f, [])
f.save("empty_block", True)


@lambda g: pair("field_universe", "a field in a higher universe", g)
def _(f, ok):
    T = f.const("T")
    block(f, [("T", f.type, [("T.c", f.pi(f.A if ok else f.type, T), 1)])])


@lambda g: pair("field_universe_param", "a field that is in a higher universe for some level", g)
def _(f, ok):
    u = f.param("u")
    su = f.put("il", {"succ": u})
    T = f.const("T", u)
    block(f, [("T", f.sort(su), [("T.c", f.pi(f.sort(u if ok else su), T), 1)])], ps=("u",))


@lambda g: pair("large_elim", "elimination into Type from a proposition with two constructors", g)
def _(f, ok):
    T = f.const("T")
    block(f, [("T", f.sort(0), [("T.c", T, 0), ("T.d", T, 0)])], hasLargeElim=not ok, isImpredicative=True)


def eq_block(f, bad=""):
    """Eq, or something else with that name."""
    u = f.param("u")
    Su = f.sort(u)
    Eq = f.const("Eq", *([] if bad == "levels" else [u]))
    if bad == "levels":
        Su = f.type
    prop = f.type if bad == "sort" else f.sort(0)
    ty = f.pi(Su, f.var(0), f.var(1), prop)
    refl = ("Eq.refl", f.pi(Su, f.var(0), f.app(Eq, f.var(1), f.var(0), f.var(0))), 0)
    ctors = [refl]
    if bad == "ctors":
        ctors.append(("Eq.other", refl[1], 0))
    if bad == "none":
        ctors = []
    flags = dict(isK=len(ctors) == 1 and bad != "sort", isImpredicative=bad == "ctors",
                 hasLargeElim=len(ctors) < 2 or bad == "sort", indices={"Eq": 1})
    params = 2
    if bad == "refl":
        # any two elements are equal
        ctors = [("Eq.refl", f.pi(Su, f.var(0), f.var(1), f.app(Eq, f.var(2), f.var(1), f.var(0))), 1)]
        flags.update(isK=False, isImpredicative=True, hasLargeElim=False)
    if bad == "axiom":
        f.axiom("Eq", ty, ["u"])
        return
    block(f, [("Eq", ty, ctors)], params, ps=() if bad == "levels" else ("u",), **flags)


def quot(f, v="v", only=None):
    u, w = f.param("u"), f.param("v")
    Su, Sv = f.sort(u), f.sort(w)
    one = f.lit(1)
    Qs = f.sort(f.put("il", {"max": [one, u]}))
    rel = lambda i: f.pi(f.var(i), f.var(i + 1), f.sort(0))
    Q = f.const("Quot", u)
    ty = {
        "type": ("Quot", f.pi(Su, rel(0), Qs), ["u"]),
        "ctor": ("Quot.mk", f.pi(Su, rel(0), f.var(1), f.app(Q, f.var(2), f.var(1))), ["u"]),
    }
    mk = f.const("Quot.mk", u)
    # A r B f h q
    sound = f.pi(f.var(3), f.var(4), f.app(f.var(4), f.var(1), f.var(0)),
                 f.app(f.const("Eq", w), f.var(4), f.app(f.var(3), f.var(2)), f.app(f.var(3), f.var(1))))
    ty["lift"] = ("Quot.lift", f.pi(Su, rel(0), Sv, f.pi(f.var(2), f.var(1)), sound, f.app(Q, f.var(4), f.var(3)), f.var(3)),
                  ["u", "v"])
    motive = f.pi(f.app(Q, f.var(1), f.var(0)), f.sort(0))
    each = f.pi(f.var(2), f.app(f.var(1), f.app(mk, f.var(3), f.var(2), f.var(0))))
    ty["ind"] = ("Quot.ind", f.pi(Su, rel(0), motive, each, f.app(Q, f.var(3), f.var(2)), f.app(f.var(2), f.var(0))), ["u"])
    for k, (name, t, ps) in ty.items():
        if only is None or k in only:
            f.decl({"quot": {"kind": k, "levelParams": [f.n(p) for p in ps], "name": f.n(name), "type": t}})


for bad, why in (
    ("", ""), ("axiom", "is an axiom"), ("levels", "has no universe parameter"), ("sort", "is not a proposition"),
    ("none", "has no constructor"), ("ctors", "has two constructors"), ("refl", "relates all elements"),
):
    f = start()
    eq_block(f, bad)
    quot(f)
    f.save("quot_eq" + (bad and "_%s_wrong" % bad), not bad, why and "quotients over an Eq that " + why)
    f = start()
    eq_block(f, bad)
    quot(f, only=["type"])
    f.save("quot_eq_type" + (bad and "_%s_wrong" % bad), not bad, why and "quotients over an Eq that " + why)
f = start()
quot(f, only=["type"])
f.save("quot_no_eq_wrong", False, "quotients without Eq")
