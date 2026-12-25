"""Write small files with inductive types and their recursors, where one place
of the recursor or of the type is wrong, and the right ones next to them. They
are about the forms of types that programs rarely use.

    scripts/gen_recursor_tests.py tests/recursors"""
from export_file import File, block, replaced


def start():
    f = File()
    f.recursors = True
    f.type = f.sort(f.lit(1))
    for x in "AB":
        f.axiom(x, f.type)
    f.A, f.B = f.const("A"), f.const("B")
    for x in "ab":
        f.axiom(x, f.A)
    f.a, f.b = f.const("a"), f.const("b")
    # another name of A
    f.define("A2", f.type, f.A)
    f.A2 = f.const("A2")
    f.axiom("P", f.pi(f.A, f.type))
    f.P = f.const("P")
    return f


def case(name, build, **wrong):
    """build(f, change, what) writes the block and lets change alter the
    recursors, or what the block itself. wrong has, for each broken file, why
    it is wrong and a function of f and the recursors, or None if what says it
    all."""
    f = start()
    build(f, None, "")
    f.save(name, True)
    for what, (why, change) in wrong.items():
        f = start()
        build(f, change and (lambda recs: change(f, recs)), what)
        f.save(name + "_" + what, False, why)


def in_type(old, new, only=None, rec=0):
    """Put new for old in the type of a recursor."""
    def change(f, recs):
        recs[rec]["type"] = replaced(f, recs[rec]["type"], old(f), new(f), only)
    return change


def in_rule(old, new, only=None, rec=0, rule=0):
    def change(f, recs):
        r = recs[rec]["rules"][rule]
        r["rhs"] = replaced(f, r["rhs"], old(f), new(f), only)
    return change


def in_minor(old, new, only=None):
    """Put new for old in the types of the parameters, motives and minor
    premises, which every recursor and every rule begins with."""
    def change(f, recs):
        for r in recs:
            r["type"] = replaced(f, r["type"], old(f), new(f), only)
            for x in r["rules"]:
                x["rhs"] = replaced(f, x["rhs"], old(f), new(f), only)
    return change


def field(rec, key, value):
    def change(f, recs):
        recs[rec][key] = value
    return change


A, A2, B = (lambda f: f.A), (lambda f: f.A2), (lambda f: f.B)


def var(i):
    return lambda f: f.var(i)


def const(s, *us):
    return lambda f: f.const(s, *[u(f) for u in us])


# ----------------------------------------------------------------------
# a field whose type has something rare in it


def fields(make, extra=lambda f: None):
    """T with one constructor, which has a field of type P of make(f)."""
    def build(f, change, what):
        extra(f)
        block(f, [("T", f.type, [("T.c", f.pi(f.app(f.P, make(f)), f.const("T")), 1)])], change=change)
    return build


def pair_type(f):
    S = f.const("S")
    block(f, [("S", f.type, [("S.mk", f.pi(f.A, f.A, S), 2)])], hasEta=True, hasProjections=True)
    f.axiom("s", S)


def proj(i):
    return lambda f: f.proj("S", i, f.const("s"))


case("field_proj", fields(proj(0), pair_type),
     type=("the minor premise has the other projection", in_minor(proj(0), proj(1), 0)),
     rule=("the rule has the other projection", in_rule(proj(0), proj(1), 1)))


def nat_type(f):
    N = f.const("Nat")
    block(f, [("Nat", f.type, [("Nat.zero", N, 0), ("Nat.succ", f.pi(N, N), 1)])], isRec=True)
    f.axiom("of", f.pi(N, f.A))


def of(k):
    return lambda f: f.app(f.const("of"), f.nat(k))


case("field_literal", fields(of(3), nat_type),
     type=("the minor premise has another number", in_minor(of(3), of(4), 0)),
     rule=("the rule has another number", in_rule(of(3), of(4), 1)))


def let(nondep):
    return lambda f: f.let(f.A, f.a, f.var(0), nondep)


case("field_let", fields(let(False)),
     type=("the minor premise has a let with another value", in_minor(let(False), lambda f: f.let(f.A, f.b, f.var(0)), 0)),
     let_type=("the minor premise has a let with another type", in_minor(let(False), lambda f: f.let(f.A2, f.a, f.var(0)), 0)),
     body=("the minor premise has a let with another body", in_minor(let(False), lambda f: f.let(f.A, f.a, f.a), 0)),
     nondep=("the minor premise has a have for a let", in_minor(let(False), let(True), 0)))


# ----------------------------------------------------------------------
# annotations in the type of a parameter


def annotated(param):
    """T with a parameter or a field of type outParam A, which the recursor
    has as A. In the broken file outParam A is B."""
    def build(f, change, what):
        u = f.param("u")
        value = f.lam(f.sort(u), f.B if what else f.var(0))
        f.define("outParam", f.pi(f.sort(u), f.type if what else f.sort(u)), value, ps=("u",))
        raw = f.app(f.const("outParam", f.lit(1)), f.A)

        def plain(recs):
            for r in recs:
                r["type"] = replaced(f, r["type"], raw, f.A)
                for x in r["rules"]:
                    x["rhs"] = replaced(f, x["rhs"], raw, f.A)

        T = f.const("T")
        if param:
            block(f, [("T", f.pi(raw, f.type), [("T.c", f.pi(raw, f.app(T, f.var(0))), 0)])], 1, change=plain)
        else:
            block(f, [("T", f.type, [("T.c", f.pi(raw, T), 1)])], change=plain)
    return build


case("annotated_param", annotated(True), other=("outParam is not what Lean has", None))
case("annotated_field", annotated(False), other=("outParam is not what Lean has", None))


# ----------------------------------------------------------------------
# many fields


def many(f, change, what):
    """T with 100 fields, the last of which is no type in the broken file."""
    T = f.const("T")
    block(f, [("T", f.type, [("T.c", f.pi(*[f.A] * 99, f.app(f.P, f.B if what else f.var(0)), T), 100)])])


case("many_fields", many, type=("the last of 100 fields has a type error", None))


# ----------------------------------------------------------------------
# which fields are recursive


def occurrence(f, change, what):
    """T : Type -> Type with a field that is a T whose index is a T"""
    T = f.const("T")
    inner = f.app(T, f.app(T, f.A)) if what else f.app(T, f.pi(f.A, f.A))
    block(f, [("T", f.pi(f.type, f.type), [("T.c", f.pi(inner, f.app(T, f.A)), 1)])], isRec=True, indices={"T": 1})


case("index_occurrence", occurrence, type=("the type is in its own index", None))


def levels(f, change, what):
    u = f.param("u")
    T = f.const("T", u)
    l = {"": u, "type": f.lit(0), "form": f.put("il", {"max": [u, u]})}[what]
    block(f, [("T", f.type, [("T.n", T, 0), ("T.c", f.pi(f.const("T", l), T), 1)])], ps=("u",), isRec=True)


case("level_occurrence", levels, type=("a field has the type with other levels", None),
     form=("a field has the type with levels in another form", None))


def positive(f, change, what):
    """T with a field (A -> T), or (T -> A) -> T, or (T -> T)"""
    T = f.const("T")
    dom = {"": f.A, "negative": T, "twice": f.pi(T, f.A)}[what]
    block(f, [("T", f.type, [("T.c", f.pi(f.pi(dom, T), T), 1)])], isRec=True)


case("positive", positive, negative=("the type is to the left of an arrow, and the recursor fits", None),
     twice=("the type is to the left of two arrows, and the recursor fits", None))


def reflexive(f, change, what):
    """W : A -> Type, with a field (x : A) -> P x -> W x"""
    W = f.const("W")
    field = f.pi(f.A, f.app(f.P, f.var(0)), f.app(W, f.var(1)))
    block(f, [("W", f.pi(f.A, f.type), [("W.c", f.pi(f.A, field, field, f.app(W, f.var(2))), 3)])],
          isRec=True, indices={"W": 1}, change=change)


# The minor premise has x, f, g, and then the hypotheses `(x : A) -> (y : P x)
# -> C x (f x y)` and the same for g.
def applied(i):
    return lambda f: f.app(f.var(i), f.var(1), f.var(0))


# A stands in the type of the motive, then in the minor premise as the type of
# x, twice in fields and twice in hypotheses. The rule has all that before its
# own fields and the two hypotheses.
case("reflexive", reflexive,
     hyp_type=("a hypothesis has an argument of a type that is only equal", in_minor(A, A2, 4)),
     hyp_field=("the second hypothesis is about the first field", in_minor(applied(3), applied(4), 1)),
     hyp_order=("the hypotheses are about the fields in the other order", in_minor(applied(3), applied(2), 0)),
     field_type=("a field has an argument of a type that is only equal", in_minor(A, A2, 2)),
     rule_field=("a field in the rule has a type that is only equal", in_rule(A, A2, 6)),
     rule_hyp_type=("a hypothesis in the rule has an argument of a type that is only equal", in_rule(A, A2, 9)),
     rule_hyp_field=("the rule uses the first field twice", in_rule(applied(2), applied(3))))


# ----------------------------------------------------------------------
# constructors that are easy to mix up


def twins(f, change, what):
    """T with two constructors of the same type, and a third recursive one"""
    T = f.const("T")
    block(f, [("T", f.type, [("T.c", f.pi(f.A, T), 1), ("T.d", f.pi(f.A, T), 1), ("T.e", f.pi(T, T, T), 2)])],
          isRec=True, change=change)


def swapped(old, new):
    """Swap two terms everywhere in the types of the recursors."""
    def change(f, recs):
        x, y, z = old(f), new(f), f.var(99)
        for r in recs:
            r["type"] = replaced(f, replaced(f, replaced(f, r["type"], x, z), y, x), z, y)
    return change


def swap_rules(f, recs):
    a, b = recs[0]["rules"][:2]
    a["rhs"], b["rhs"] = b["rhs"], a["rhs"]


case("twins", twins,
     minor=("the minor premises stand in the other order", swapped(const("T.c"), const("T.d"))),
     same_minor=("two minor premises are about one constructor", in_minor(const("T.d"), const("T.c"))),
     same_minor_type=("two minor premises in the recursor's type are about one constructor", in_type(const("T.d"), const("T.c"))),
     rules=("the rules' values are swapped", swap_rules),
     hyp=("the second hypothesis in the rule is about the first field", in_rule(var(0), var(1), -1, rule=2)))


def universes(f, change, what):
    """T.{u} with a recursive field"""
    T = f.const("T", f.param("u"))
    block(f, [("T", f.sort(f.put("il", {"succ": f.param("u")})), [("T.n", T, 0), ("T.c", f.pi(T, T), 1)])],
          ps=("u",), isRec=True, change=change)


def rec_at(*us):
    return const("T.rec", *us)


elim, own = (lambda f: f.param("u_1")), (lambda f: f.param("u"))
case("universes", universes,
     rule_levels=("the rule uses the recursor at other levels", in_rule(rec_at(elim, own), rec_at(own, elim), rule=1)),
     rule_elim=("the rule uses the recursor at a level of its own", in_rule(rec_at(elim, own), rec_at(own, own), rule=1)),
     param_order=("the recursor's level parameters stand in the other order",
                  lambda f, recs: recs[0]["levelParams"].reverse()))


# ----------------------------------------------------------------------
# mutual types


def mutual(f, change, what):
    """Even and Odd over a parameter, with A in a field"""
    E, O = f.const("E"), f.const("O")
    e = lambda i: f.app(E, f.var(i))
    o = lambda i: f.app(O, f.var(i))
    block(f, [("E", f.pi(f.type, f.type), [("E.z", f.pi(f.type, e(0)), 0), ("E.s", f.pi(f.type, f.A, o(1), e(2)), 2)]),
              ("O", f.pi(f.type, f.type), [("O.s", f.pi(f.type, f.A, e(1), o(2)), 2)])], 1, isRec=True, change=change)


case("mutual", mutual,
     prefix=("a minor premise in the second recursor has a type that is only equal", in_type(A, A2, 0, rec=1)),
     prefix_first=("a minor premise in the first recursor has a type that is only equal", in_minor(A, A2, 0)),
     rule_prefix=("a minor premise in the second type's rule has a type that is only equal", in_rule(A, A2, 0, rec=1)),
     rule_field=("a field in the second type's rule has a type that is only equal", in_rule(A, A2, 2, rec=1)),
     recs_swapped=("the recursors stand in the other order, with each other's names",
                   lambda f, recs: (lambda a, b: (a.update(name=b["name"]), b.update(name=a["name"])))(recs[0], dict(recs[1]))),
     one_motive=("the second recursor says it has one motive", field(1, "numMotives", 1)),
     minors=("the second recursor says it has two minor premises", field(1, "numMinors", 2)),
     all=("the second recursor lists the types in the other order", lambda f, recs: recs[1]["all"].reverse()))


def alike(f, change, what):
    """Two types with the same constructors"""
    S, T = f.const("S"), f.const("T")
    block(f, [("S", f.type, [("S.c", f.pi(S, T, S), 2)]), ("T", f.type, [("T.c", f.pi(S, T, T), 2)])], isRec=True, change=change)


case("alike", alike,
     rule_rec=("a hypothesis in the rule uses the other type's recursor", in_rule(const("S.rec", lambda f: f.param("u")), const("T.rec", lambda f: f.param("u")))),
     motives=("the motives stand in the other order", swapped(const("S"), const("T"))))


def mutual_flags(f, change, what):
    """Two types, of which one says something else about the block"""
    S, T = f.const("S"), f.const("T")
    other = {"": {}, "elim": {"hasLargeElim": False}, "k": {"isK": True}, "prop": {"isImpredicative": True}}[what]
    block(f, [("S", f.type, [("S.c", S, 0)]), ("T", f.type, [("T.c", T, 0)])], own={"T": other})


case("mutual_flags", mutual_flags,
     elim=("the second type does not eliminate into every sort, but its recursor does", None),
     k=("the second type says it is K", None), prop=("the second type says it is in Prop", None))


def mutual_universe(f, change, what):
    S, T = f.const("S"), f.const("T")
    block(f, [("S", f.type, [("S.c", S, 0)]), ("T", f.sort(f.lit(2)) if what else f.type, [("T.c", T, 0)])])


case("mutual_universe", mutual_universe, type=("the second type is in a higher universe", None))


# ----------------------------------------------------------------------
# propositions


def with_proof(f, change, what):
    """T : Prop with a proof as its field"""
    T = f.const("T")
    f.axiom("p", f.sort(0))
    block(f, [("T", f.sort(0), [("T.c", f.pi(f.const("p"), T), 1)])], isImpredicative=what != "k", hasLargeElim=what == "k",
          isK=what == "k")


case("proof_field", with_proof, k=("a proposition with a field says it is K", None))


def k_type(f, change, what):
    """E : A -> Prop with one constructor, E a"""
    E = f.const("E")
    block(f, [("E", f.pi(f.A, f.sort(0)), [("E.c", f.app(E, f.a), 0)] + [("E.d", f.app(E, f.b), 0)] * (what == "two"))],
          isK=True, indices={"E": 1}, change=change)


case("k_index", k_type,
     index=("the minor premise has another index", in_minor(lambda f: f.a, lambda f: f.b)),
     flag=("the recursor does not say that it is K", field(0, "k", False)),
     two=("a K type with two constructors", None))


def small_mutual(f, change, what):
    """Two propositions that name each other"""
    S, T = f.const("S"), f.const("T")
    large = what == "large"
    block(f, [("S", f.sort(0), [("S.n", S, 0), ("S.c", f.pi(T, S), 1)]), ("T", f.sort(0), [("T.c", f.pi(S, T), 1)])],
          isRec=True, isImpredicative=not large, hasLargeElim=large, change=change)


case("small_mutual", small_mutual,
     large=("two propositions eliminate into every sort", None),
     level=("a motive goes to Type", in_minor(lambda f: f.sort(0), lambda f: f.type)))


# ----------------------------------------------------------------------
# generated constants that the export lacks


def nested(f, field):
    """Box and E, a type with a Box of itself and the given field."""
    Box, E, u = f.const("Box"), f.const("E"), f.param("u")
    v = f.var
    block(f, [("Box", f.pi(f.type, f.type), [("Box.mk", f.pi(f.type, v(0), f.app(Box, v(1))), 1)])], params=1)
    of = f.app(Box, E)
    head = [f.pi(E, f.sort(u)), f.pi(of, f.sort(u)),
            f.pi(field, of, f.app(v(2), v(0)), f.app(v(4), f.app(f.const("E.mk"), v(2), v(1)))),
            f.pi(E, f.app(v(3), v(0)), f.app(v(3), f.app(f.const("Box.mk"), E, v(1))))]
    rec, aux = f.const("E.rec", u), f.const("E.rec_1", u)
    rule = lambda c, *fields_use: {"ctor": f.n(c), "nfields": len(fields_use) - 1, "rhs": f.lam(*head, *fields_use)}

    def one(name, major, motive, *rules):
        return {"all": [f.n("E")], "isUnsafe": False, "k": False, "levelParams": [f.n("u")], "name": f.n(name),
                "numIndices": 0, "numMinors": 2, "numMotives": 2, "numParams": 0, "rules": list(rules),
                "type": f.pi(*head, major, f.app(v(motive), v(0)))}

    call = lambda r, depth, x: f.app(r, v(depth - 1), v(depth - 2), v(depth - 3), v(depth - 4), x)
    f.recs = [one("E.rec", E, 4, rule("E.mk", field, of, f.app(v(3), v(1), v(0), call(aux, 6, v(0))))),
              one("E.rec_1", of, 3, rule("Box.mk", E, f.app(v(1), v(0), call(rec, 5, v(0)))))]
    f.recursors = False
    return [("E", f.type, [("E.mk", f.pi(field, of, E), 2)])]


def lost(name, ok, why, change, early=False):
    """The block of nested with changed recursors, as the last of the file and
    before another declaration. With early, the recursor that the export lacks
    is one of an earlier type, and a field of the block names it."""
    for last in (True, False):
        f = start()
        field = f.A
        if early:
            T = f.const("T")
            block(f, [("T", f.type, [("T.c", T, 0)])], change=lambda recs: recs.clear())
            field = f.app(f.const("T.rec", f.lit(2)), f.lam(T, f.type), f.A, f.const("T.c"))
        types = nested(f, field)
        change(f, f.recs)
        block(f, types, nested=1, isRec=True, change=lambda recs: recs.extend(f.recs))
        if not last:
            f.axiom("z", f.A)
        f.save(name + ("" if last else "_then"), ok, why)


def renamed(f, recs):
    recs[0]["name"] = f.n("E.other")


lost("nested", True, "", lambda f, recs: None)
lost("nested_lost", True, "the export lacks E.rec, which a rule of E.rec_1 names", lambda f, recs: recs.pop(0))
lost("nested_lost_aux", True, "the export lacks E.rec_1, which a rule of E.rec names", lambda f, recs: recs.pop(1))
lost("nested_renamed", False, "E.rec has another name, and a rule of E.rec_1 names it", renamed)
lost("nested_early", True, "the export lacks T.rec, which the rules name", lambda f, recs: None, early=True)
