"""The ways in which scripts/hunt.py makes new files out of old ones. Each net
takes a random generator and the seeds and returns the bytes of a file, or None
if this try gave nothing. No net knows the right verdict: Lean's checker says it.

same     the same content written differently, reordered, renamed, or joined
record   one field, flag, name or kind of a declaration changed
term     a term replaced by an equal one, or by one that is nearly right
convert  a claim that two terms are equal, one made from the other
text     a line changed as text, whether or not it is still a record"""
import json
import time

from hunt_model import CHILDREN, Model, Style, Unreadable, map_decl, write

# Names that a checker treats specially. A new meaning for one of them is an
# interesting change, but not one to make by accident.
BUILTIN = {"Nat", "Bool", "Eq", "Quot", "String", "Char", "List", "ByteArray", "Array", "UInt8", "Fin", "BitVec",
           "optParam", "autoParam", "outParam", "semiOutParam", "dontcare", "And", "True", "False"}
SPECIAL = ["Nat", "Nat.zero", "Nat.succ", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.mod", "Nat.div",
           "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "Nat.log2",
           "Bool", "Bool.true", "Bool.false", "Eq", "Eq.refl", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "String",
           "String.ofList", "List", "Char", "Char.ofNat", "optParam", "outParam", "ByteArray", "UInt8.ofNat", "dontcare"]


class Terms:
    """What the nets need to know about the terms of a model."""

    def __init__(self, m):
        self.m, self.rows, self.put = m, m.terms.rows, m.terms.put
        self.known = m.declared()
        self.free_memo = {}

    def free(self, e):
        """One more than the largest free variable."""
        memo, rows, todo = self.free_memo, self.rows, [e]
        while todo:
            x = todo[-1]
            if x in memo:
                todo.pop()
                continue
            r = rows[x]
            kids = CHILDREN.get(r[0], ())
            missing = [r[p] for p, _ in kids if r[p] not in memo]
            if missing:
                todo += missing
                continue
            memo[x] = r[1] + 1 if r[0] == "bvar" else max((max(memo[r[p]] - b, 0) for p, b in kids), default=0)
            todo.pop()
        return memo[e]

    def rebuild(self, e, f, depth=0):
        """e with f(child, depth) for each child."""
        r = self.rows[e]
        kids = CHILDREN.get(r[0])
        if not kids:
            return e
        new = list(r)
        for p, b in kids:
            new[p] = f(r[p], depth + b)
        return e if tuple(new) == r else self.put(tuple(new))

    def walk(self, e, leaf):
        """e with leaf(term, depth) wherever that is not None."""
        memo = {}

        def go(x, d):
            if (x, d) not in memo:
                y = leaf(x, d)
                memo[x, d] = self.rebuild(x, go, d) if y is None else y
            return memo[x, d]
        return go(e, 0)

    def lift(self, e, by, above=0):
        if by == 0 or self.free(e) <= above:
            return e

        def leaf(x, d):
            if self.free(x) <= above + d:
                return x
            if self.rows[x][0] == "bvar":
                return self.m.var(self.rows[x][1] + by)
        return self.walk(e, leaf)

    def put_in(self, e, args):
        """e with its innermost variables replaced: args[-1] for variable 0."""
        n = len(args)

        def leaf(x, d):
            if self.free(x) <= d:
                return x
            if self.rows[x][0] == "bvar":
                i = self.rows[x][1] - d
                return self.lift(args[n - 1 - i], d) if i < n else self.m.var(self.rows[x][1] - n)
        return self.walk(e, leaf) if n else e

    def level_in(self, l, by):
        r = self.m.levels.rows[l]
        if r[0] == "param":
            return by.get(r[1], l)
        return self.m.levels.put((r[0], *(self.level_in(x, by) for x in r[1:]))) if len(r) > 1 else l

    def with_levels(self, e, params, us):
        by = dict(zip(params, us))
        if not by:
            return e

        def leaf(x, d):
            r = self.rows[x]
            if r[0] == "const":
                return self.put(("const", r[1], tuple(self.level_in(u, by) for u in r[2])))
            if r[0] == "sort":
                return self.put(("sort", self.level_in(r[1], by)))
        return self.walk(e, leaf)

    def beta(self, f, args):
        k = 0
        while k < len(args) and self.rows[f][0] == "lam":
            f, k = self.rows[f][4], k + 1
        return self.m.app(self.put_in(f, args[:k]), *args[k:])

    def unfold(self, e, opaque=False):
        """e with the definition at its head unfolded, or None."""
        h, args = self.m.spine(e)
        r = self.rows[h]
        if r[0] != "const":
            return None
        kind, d = self.known.get(r[1], ("", None))
        if kind not in ("def", "thm") + ("opaque",) * opaque or len(d["levelParams"]) != len(r[2]):
            return None
        return self.beta(self.with_levels(d["value"], d["levelParams"], r[2]), args)

    def step(self, e):
        """One step of computation at the head of e, or None."""
        r = self.rows[e]
        if r[0] == "letE":
            return self.put_in(r[4], [r[3]])
        if r[0] == "mdata":
            return r[1]
        if r[0] == "proj":
            h, args = self.m.spine(r[3])
            c = self.rows[h]
            if c[0] == "const":
                kind, d = self.known.get(c[1], ("", None))
                if kind == "ctors" and d["numParams"] + r[2] < len(args):
                    return args[d["numParams"] + r[2]]
            return None
        h, args = self.m.spine(e)
        c = self.rows[h]
        if args and c[0] == "lam":
            return self.beta(h, args)
        if args and c[0] in ("letE", "mdata", "proj"):
            s = self.step(h)
            return None if s is None else self.m.app(s, *args)
        if c[0] == "const":
            kind, d = self.known.get(c[1], ("", None))
            if kind == "recs":
                at = d["numParams"] + d["numMotives"] + d["numMinors"]
                major = at + d["numIndices"]
                if major < len(args) and len(c[2]) == len(d["levelParams"]):
                    ch, cargs = self.m.spine(args[major])
                    for rule in d["rules"]:
                        if self.rows[ch][:2] == ("const", rule["ctor"]) and len(cargs) >= rule["nfields"]:
                            fields = cargs[len(cargs) - rule["nfields"]:]
                            return self.beta(self.with_levels(rule["rhs"], d["levelParams"], c[2]), args[:at] + fields + args[major + 1:])
        return self.unfold(e)

    def head_pi(self, t):
        for _ in range(20):
            if t is None or self.rows[t][0] in ("forallE", "sort"):
                return t
            t = self.step(t)
        return None

    def infer(self, e, ctx, fuel=60):
        """The type of e below binders of the types ctx, unchecked, or None."""
        r = self.rows[e]
        k = r[0]
        if fuel == 0:
            return None
        if k == "bvar":
            return self.lift(ctx[-1 - r[1]], r[1] + 1) if r[1] < len(ctx) else None
        if k == "sort":
            return self.m.sort(self.m.levels.put(("succ", r[1])))
        if k == "const":
            _, d = self.known.get(r[1], ("", None))
            return self.with_levels(d["type"], d["levelParams"], r[2]) if d and len(d["levelParams"]) == len(r[2]) else None
        if k == "app":
            h, args = self.m.spine(e)
            t, used = self.infer(h, ctx, fuel - 1), []
            for a in args:
                if t is not None and self.rows[t][0] != "forallE":
                    t, used = self.head_pi(self.put_in(t, used)), []
                if t is None or self.rows[t][0] != "forallE":
                    return None
                t = self.rows[t][4]
                used.append(a)
            return self.put_in(t, used)
        if k == "lam":
            b = self.infer(r[4], ctx + [r[3]], fuel - 1)
            return None if b is None else self.put(("forallE", r[1], r[2], r[3], b))
        if k == "forallE":
            a, b = self.level_of(r[3], ctx, fuel - 1), self.level_of(r[4], ctx + [r[3]], fuel - 1)
            return None if a is None or b is None else self.m.sort(self.m.levels.put(("imax", a, b)))
        if k == "letE":
            return self.infer(self.put_in(r[4], [r[3]]), ctx, fuel - 1)
        if k == "mdata":
            return self.infer(r[1], ctx, fuel - 1)
        if k == "proj":
            t = self.infer(r[3], ctx, fuel - 1)
            for _ in range(20):
                if t is None:
                    return None
                h, args = self.m.spine(t)
                if self.rows[h][:2] == ("const", r[1]):
                    break
                t = self.step(t)
            else:
                return None
            kind, d = self.known.get(r[1], ("", None))
            if r[2] > 50:
                return None
            c = self.known.get(d["ctors"][0], ("", None))[1] if kind == "types" and len(d["ctors"]) == 1 else None
            if c is None or len(c["levelParams"]) != len(self.rows[h][2]):
                return None
            t = self.with_levels(c["type"], c["levelParams"], self.rows[h][2])
            for a in args[:c["numParams"]] + [self.put(("proj", r[1], i, r[3])) for i in range(r[2])]:
                if self.rows[t][0] != "forallE":
                    return None
                t = self.put_in(self.rows[t][4], [a])
            return self.rows[t][3] if self.rows[t][0] == "forallE" else None
        return self.m.const(self.m.name({"natVal": "Nat", "strVal": "String"}.get(k, "ByteArray")))

    def level_of(self, t, ctx, fuel=60):
        s = self.head_pi(self.infer(t, ctx, fuel))
        return self.rows[s][1] if s is not None and self.rows[s][0] == "sort" else None

    def places(self, e, limit=400):
        """Subterms with the types of the binders above them and the way there."""
        out, todo = [], [(e, (), ())]
        while todo and len(out) < limit:
            x, ctx, way = todo.pop()
            out.append((x, ctx, way))
            r = self.rows[x]
            for p, b in CHILDREN.get(r[0], ()):
                todo.append((r[p], ctx + ((r[2] if r[0] == "letE" else r[3],) if b else ()), way + (p,)))
        return out

    def put_at(self, e, way, new):
        if not way:
            return new
        r = list(self.rows[e])
        r[way[0]] = self.put_at(r[way[0]], way[1:], new)
        return self.put(tuple(r))


def level_same(t, l, rng):
    """A level equal to l."""
    put, r = t.m.levels.put, t.m.levels.rows[l]
    way = rng.randrange(6)
    if way == 0:
        return put(("max", l, l))
    if way == 1:
        return put(("max", 0, l))
    if way == 2 and r[0] == "succ":
        return put(("imax", rng.choice((0, r[1], l)), l))
    if way == 3 and r[0] == "succ" and t.m.levels.rows[r[1]][0] == "max":
        _, a, b = t.m.levels.rows[r[1]]
        return put(("max", put(("succ", a)), put(("succ", b))))
    if way == 4 and r[0] in ("max", "imax"):
        return put(("max", r[2], r[1])) if r[0] == "max" else put(("max", l, r[2]))
    return put(("imax", 0, l))


def level_other(t, l, rng, params):
    put, r = t.m.levels.put, t.m.levels.rows[l]
    ways = [put(("succ", l)), 0, put(("imax", l, 0)), put(("succ", 0)), *r[1:] * (r[0] != "param")]
    if r[0] in ("max", "imax"):
        ways += [put(("imax" if r[0] == "max" else "max", *r[1:])), put((r[0], r[2], r[1]))]
    ways += [put(("param", p)) for p in params]
    return rng.choice(ways)


def equal(t, e, ctx, rng, fresh):
    """A term that should be equal to e, or None. fresh(type, ctx) gives a new
    constant of a type."""
    m, rows, r = t.m, t.rows, t.rows[e]
    way = rng.choice(("beta", "let", "eta", "step", "step", "unfold", "literal", "level", "level", "mdata", "struct", "proof", "proof",
                      "inside", "uneta", "id"))
    if way == "step":
        return t.step(e)
    if way == "unfold":
        return t.unfold(e, opaque=rng.random() < .1)
    if way in ("beta", "let", "inside"):
        # e with one of its subterms taken out
        x, xctx, w = rng.choice(t.places(e, 60))
        n = len(xctx)
        if any(rows[y][0] == "bvar" and 0 <= rows[y][1] - len(c) < n for y, c, _ in t.places(x)):
            return None
        x0 = t.lift(x, -n)
        ty = t.infer(x0, list(ctx))
        if ty is None:
            return None
        if way == "inside" and w:
            return t.put_at(e, w, m.app(m.lam(t.lift(ty, len(xctx)), m.var(0)), x))
        body = t.put_at(t.lift(e, 1), w, m.var(len(xctx)))
        return m.let(ty, x0, body) if way == "let" else m.app(m.lam(ty, body), x0)
    if way == "eta":
        ty = t.head_pi(t.infer(e, list(ctx)))
        if ty is None or rows[ty][0] != "forallE":
            return None
        return m.lam(rows[ty][3], m.app(t.lift(e, 1), m.var(0)))
    if way == "uneta":
        if r[0] == "lam" and rows[r[4]][0] == "app" and rows[rows[r[4]][2]] == ("bvar", 0):
            f = rows[r[4]][1]
            if not any(rows[y] == ("bvar", len(c)) for y, c, _ in t.places(f)):
                return t.lift(f, -1)
        return None
    if way == "literal":
        succ, zero = m.name("Nat.succ"), m.name("Nat.zero")
        if r[0] == "natVal" and r[1].isdigit():
            return m.app(m.const(succ), t.put(("natVal", str(int(r[1]) - 1)))) if int(r[1]) else m.const(zero)
        if r == ("const", zero, ()):
            return t.put(("natVal", "0"))
        if r[0] == "app" and rows[r[1]] == ("const", succ, ()) and rows[r[2]][0] == "natVal":
            return t.put(("natVal", str(int(rows[r[2]][1]) + 1)))
        return None
    if way == "level":
        if r[0] == "sort":
            return m.sort(level_same(t, r[1], rng))
        if r[0] == "const" and r[2]:
            i = rng.randrange(len(r[2]))
            return t.put(("const", r[1], r[2][:i] + (level_same(t, r[2][i], rng),) + r[2][i + 1:]))
        return None
    if way == "mdata":
        return t.put(("mdata", e))
    ty = t.infer(e, list(ctx))
    if ty is None:
        return None
    if way == "id":
        return m.app(m.lam(ty, m.var(0)), e)
    if way == "proof":
        # equal if the type is a proposition or has one element
        return fresh(ty, ctx)
    # a structure from its parts
    h, args = m.spine(ty)
    kind, d = t.known.get(rows[h][1], ("", None)) if rows[h][0] == "const" else ("", None)
    if kind != "types" or len(d["ctors"]) != 1:
        return None
    c = t.known.get(d["ctors"][0], ("", None))[1]
    if c is None:
        return None
    return m.app(m.const(c["name"], rows[h][2]), *args[:c["numParams"]],
                 *(t.put(("proj", rows[h][1], i, e)) for i in range(min(c["numFields"], 50))))


def one_of(t, places, rng):
    """One of these places. Kinds of terms count alike half of the time, as
    projections, literals and the like are rare."""
    if rng.random() < .5:
        kind = rng.choice(sorted({t.rows[p[0]][0] for p in places}))
        places = [p for p in places if t.rows[p[0]][0] == kind]
    return rng.choice(places)


def unequal(t, e, ctx, rng, params, pool):
    """A term that looks like e, or None."""
    m, r, k = t.m, t.rows[e], t.rows[e][0]
    if rng.random() < .15:
        return t.lift(rng.choice(pool), 0)
    if k == "bvar":
        return m.var(max(0, rng.choice((r[1] - 1, r[1] + 1, rng.randrange(len(ctx) + 1)))))
    if k == "sort":
        return m.sort(level_other(t, r[1], rng, params))
    if k == "const":
        if r[2] and rng.random() < .5:
            i = rng.randrange(len(r[2]))
            return t.put((k, r[1], r[2][:i] + (level_other(t, r[2][i], rng, params),) + r[2][i + 1:]))
        same = [n for n, (_, d) in t.known.items() if len(d["levelParams"]) == len(r[2]) and n != r[1]]
        return t.put((k, rng.choice(same), r[2])) if same else None
    if k == "app":
        h, args = m.spine(e)
        i, j = rng.randrange(len(args)), rng.randrange(len(args))
        way = rng.randrange(5)
        if way == 0:
            args[i] = args[j]
        elif way == 1:
            args[i], args[j] = args[j], args[i]
        elif way == 2:
            args.pop()
        elif way == 3:
            args[i] = rng.choice(pool)
        else:
            args.append(args[i])
        return m.app(h, *args)
    if k in ("lam", "forallE"):
        way = rng.randrange(4)
        if way == 0:
            return t.put((("forallE" if k == "lam" else "lam"), *r[1:]))
        if way == 1:
            return t.put((*r[:3], rng.choice(pool), r[4]))
        if way == 2:
            return r[4]
        inner = t.rows[r[4]]
        return t.put((*r[:3], inner[3], t.put((*inner[:3], r[3], inner[4])))) if inner[0] == k else None
    if k == "letE":
        return rng.choice((t.put((*r[:3], rng.choice(pool), *r[4:])), t.put((*r[:2], rng.choice(pool), *r[3:])), r[4]))
    if k == "proj":
        if rng.random() < .3:
            return t.put((k, rng.choice([n for n, (kind, _) in t.known.items() if kind == "types"] or [r[1]]), *r[2:]))
        return t.put((k, r[1], max(0, r[2] + rng.choice((-1, 1))), r[3]))
    if k == "natVal" and r[1].isdigit():
        return t.put((k, str(max(0, int(r[1]) + rng.choice((-1, 1, 1 << 32, 1 << 64))))))
    if k == "strVal":
        return t.put((k, rng.choice((r[1] + "a", r[1][:-1], r[1][::-1]))))
    return None


def builtin(m):
    """The declared constants with a special name, and all that they use."""
    known, rows = m.declared(), m.terms.rows
    out = {n for n in known if m.show_name(n).split(".")[0] in BUILTIN}
    todo, seen = list(out), set()
    while todo:
        kind, d = known[todo.pop()]
        terms = [d[k] for k in ("type", "value") if k in d] + [r["rhs"] for r in d.get("rules", ())]
        near = [*d.get("ctors", ()), *d.get("all", ()), *([d["induct"]] if "induct" in d else ())]
        while terms:
            e = terms.pop()
            if e in seen:
                continue
            seen.add(e)
            r = rows[e]
            if r[0] in ("const", "proj"):
                near.append(r[1])
            terms += [r[p] for p, _ in CHILDREN.get(r[0], ())]
        for n in near:
            if n in known and n not in out:
                out.add(n)
                todo.append(n)
    return out


def uses_later(m):
    """Whether a declaration refers to a later one."""
    rows, later, seen = m.terms.rows, set(m.declared()), set()
    for kind, d in m.decls:
        later -= set(only(m, kind, d).declared())
        todo = [t[k] for t, k in only(m, kind, d).slots()]
        while todo:
            e = todo.pop()
            if e not in seen:
                seen.add(e)
                if rows[e][0] in ("const", "proj") and rows[e][1] in later:
                    return True
                todo += [rows[e][p] for p, _ in CHILDREN.get(rows[e][0], ())]
    return False


def only(m, kind, d):
    one = Model()
    one.names, one.levels, one.terms, one.decls = m.names, m.levels, m.terms, [(kind, d)]
    return one


def own_slots(m, rng):
    """The places of terms outside of the built-in types, as a rule."""
    if rng.random() < .05:
        return m.slots()
    keep, fixed = Model(), builtin(m)
    keep.decls = [(k, d) for k, d in m.decls if (d["types"][0] if k == "inductive" and d["types"] else d).get("name") not in fixed]
    return keep.slots()


class Fresh:
    """New axioms, put before the declaration at hand."""

    def __init__(self, t, at, params, depth=0):
        self.t, self.at, self.params = t, at, params
        self.count = 0

    def __call__(self, ty, ctx):
        t, m = self.t, self.t.m
        for b in reversed(ctx):
            ty = m.pi(b, ty)
        n = m.names.put(("num", m.name("Hunt"), len(m.names.rows)))
        m.decls.insert(self.at, ("axiom", {"name": n, "levelParams": list(self.params), "type": ty, "isUnsafe": False}))
        self.at += 1
        self.count += 1
        us = [m.levels.put(("param", p)) for p in self.params]
        return m.app(m.const(n, us), *(m.var(i) for i in reversed(range(len(ctx)))))


def place_of(m, record):
    """The position of the declaration that has this record."""
    def has(d):
        return d is record or any(has(x) for v in d.values() if isinstance(v, list) for x in v if isinstance(x, dict))
    return next(i for i, (_, d) in enumerate(m.decls) if has(d))


def params_of(m, i):
    k, d = m.decls[i]
    return d["types"][0]["levelParams"] if k == "inductive" and d["types"] else d.get("levelParams", [])


def net_term(rng, seeds):
    m = seeds.model(rng)
    if m is None:
        return None
    t, slots = Terms(m), own_slots(m, rng)
    if not slots:
        return None
    done = 0
    wrong = rng.random() < .5
    for turn in range(12):
        d, key = rng.choice(slots)
        at = place_of(m, d)
        params = params_of(m, at)
        ps = t.places(d[key])
        x, ctx, way = one_of(t, ps, rng)
        if wrong and done == 0:
            new = unequal(t, x, ctx, rng, params, [p[0] for p in ps])
        else:
            new = equal(t, x, ctx, rng, Fresh(t, at, params))
        if new is not None and new != x:
            d[key] = t.put_at(d[key], way, new)
            done += 1
            if done == rng.choice((1, 2, 3)):
                break
    return write(m, Style(rng) if rng.random() < .1 else None) if done else None


def named(t, x, ty, ctx, rng, fresh):
    """x becomes the body of a new constant that takes the variables around
    it, needed or not. The constant with two lists of arguments, or with one
    and x itself: what is equal depends on its kind and on what x uses."""
    m, args = t.m, [t.m.var(i) for i in reversed(range(len(ctx)))]
    body, result, around = x, ty, list(ctx)
    if rng.random() < .5 or not ctx:
        body, result, around = t.lift(x, 1), t.lift(ty, 1), around + [ty]
        args.append(x)
    for b in reversed(around):
        body, result = m.lam(b, body), m.pi(b, result)
    n = m.names.put(("num", m.name("Hunt"), len(m.names.rows)))
    rec = {"name": n, "levelParams": list(fresh.params), "type": result, "value": body, "all": [n]}
    if rng.random() < .4:
        m.decls.append(("opaque", {**rec, "isUnsafe": False}))
    else:
        m.decls.append(("def", {**rec, "hints": rng.choice(("abbrev", "opaque", {"regular": rng.choice((0, 1, 5))})), "safety": "safe"}))
    t.known = m.declared()
    f = m.const(n, [m.levels.put(("param", p)) for p in fresh.params])
    l = m.app(f, *args)
    if rng.random() < .3:
        return l, x
    for i in range(len(args)):
        if rng.random() < .5:
            a = t.infer(args[i], list(ctx))
            if a is not None:
                args[i] = fresh(a, ctx)
    return l, m.app(f, *args)


def net_convert(rng, seeds):
    m = seeds.model(rng)
    if m is None:
        return None
    t, slots = Terms(m), own_slots(m, rng)
    if not slots:
        return None
    # the kind of a constant decides what it is equal to
    if rng.random() < .3:
        kinds = [d for _, d in m.decls if "value" in d]
        if kinds:
            d = rng.choice(kinds)
            change_kind(m, m.decls.index(next(x for x in m.decls if x[1] is d)), rng)
            t = Terms(m)
            slots = own_slots(m, rng) or m.slots()
    prop, made = m.sort(0), 0
    count = rng.choice((1, 1, 2, 4, 6))
    for turn in range(40):
        if made == count:
            break
        d, key = rng.choice(slots)
        params = params_of(m, place_of(m, d))
        ps = t.places(d[key])
        x, ctx, _ = one_of(t, ps, rng)
        if t.free(x) > len(ctx) or len(ctx) > 6:
            continue
        ty = t.infer(x, list(ctx))
        if ty is None:
            continue
        fresh = Fresh(t, len(m.decls), params)
        # x again with other arguments, or as it is, and then both sides changed
        l = r = x
        if rng.random() < .25:
            l, r = named(t, x, ty, ctx, rng, fresh)
        elif rng.random() < .3:
            h, args = m.spine(x)
            for i in range(len(args)):
                if rng.random() < .5:
                    a = t.infer(args[i], list(ctx))
                    if a is not None and not (t.rows[a][0] == "sort"):
                        args[i] = fresh(a, ctx)
            r = m.app(h, *args)
        for _ in range(rng.choice((1, 2, 3, 5))):
            side = rng.random() < .5
            e = l if side else r
            y, c, way = one_of(t, t.places(e, 100), rng)
            new = equal(t, y, list(ctx) + list(c), rng, fresh)
            if new is not None:
                e = t.put_at(e, way, new)
                l, r = (e, r) if side else (l, e)
        if made == count - 1 and rng.random() < .4:
            y, c, way = one_of(t, t.places(r, 100), rng)
            new = unequal(t, y, list(ctx) + list(c), rng, params, [p[0] for p in ps])
            if new is not None:
                r = t.put_at(r, way, new)
        if l == r:
            continue
        sort = t.rows[ty]
        if sort[0] == "sort" and rng.random() < .5:
            claim, proof = m.pi(l, t.lift(r, 1)), m.lam(l, m.var(0))
        else:
            P = m.var(0)
            a, b = m.app(P, t.lift(l, 1)), m.app(P, t.lift(r, 1))
            f = m.pi(ty, prop)
            claim, proof = m.pi(f, m.pi(a, t.lift(b, 1))), m.lam(f, m.lam(a, m.var(0)))
        for b in reversed(ctx):
            claim, proof = m.pi(b, claim), m.lam(b, proof)
        n = m.names.put(("num", m.name("Claim"), len(m.names.rows)))
        rec = {"name": n, "levelParams": list(params), "type": claim, "value": proof}
        if rng.random() < .8:
            m.decls.append(("def", {**rec, "hints": "abbrev", "safety": "safe", "all": [n]}))
        else:
            m.decls.append(("thm", {**rec, "all": [n]}))
        t.known = m.declared()
        made += 1
    return write(m) if made else None


def change_kind(m, i, rng):
    """Make a definition a theorem, an opaque constant, an axiom, and so on."""
    kind, d = m.decls[i]
    base = {k: d[k] for k in ("name", "levelParams", "type")}
    value = {"value": d["value"], "all": d.get("all", [d["name"]])} if "value" in d else None
    new = rng.choice([k for k in ("def", "thm", "opaque", "opaque", "axiom") if value or k == "axiom"])
    if new == "def":
        base.update(value, hints=rng.choice(("abbrev", "opaque", {"regular": 0}, {"regular": rng.randrange(9)})),
                    safety=rng.choice(("safe", "safe", "safe", "unsafe", "partial")))
    elif new != "axiom":
        base.update(value)
    if new in ("opaque", "axiom"):
        base["isUnsafe"] = rng.random() < .1
    m.decls[i] = (new, base)


def leave_order(m, rng):
    """Mark a constructor of a safe type unsafe. In format 3.1 its meaning is
    the same, but lojok then follows Lean's own order through the file."""
    blocks = [d for kind, d in m.decls if kind == "inductive" and d["ctors"]]
    if blocks and "'3.1" in str(m.meta):
        rng.choice(rng.choice(blocks)["ctors"])["isUnsafe"] = True


def leaves(o, way=()):
    """Every field of a record that is no record itself, with the way there."""
    for k, v in o.items():
        if isinstance(v, list) and v and isinstance(v[0], dict):
            yield way + (k,), v
            for i, x in enumerate(v):
                yield from leaves(x, way + (k, i))
        else:
            yield way + (k,), v


def net_record(rng, seeds):
    m = seeds.model(rng)
    if m is None:
        return None
    for _ in range(rng.choice((1, 1, 1, 2))):
        if not m.decls:
            break
        i = rng.randrange(len(m.decls))
        blocks = [j for j, (kind, _) in enumerate(m.decls) if kind == "inductive"]
        if blocks and rng.random() < .3:
            i = rng.choice(blocks)
        kind, d = m.decls[i]
        first = d["types"][0] if kind == "inductive" and d["types"] else d
        if first.get("name") in builtin(m) and rng.random() < .95:
            continue
        way = rng.randrange(12)
        used = list(m.declared())
        if way == 0:
            if rng.random() < .3:
                del m.decls[i]
        elif way == 1:
            m.decls.insert(rng.randrange(len(m.decls) + 1), (kind, map_decl(d, lambda x: x, lambda x: x)))
        elif way == 2:
            j = rng.randrange(len(m.decls))
            m.decls[i], m.decls[j] = m.decls[j], m.decls[i]
        elif way == 3 and "type" in d:
            change_kind(m, i, rng)
        elif way == 4:
            rename(m, rng.choice(used), rng.choice([0, m.name(rng.choice(SPECIAL)), rng.choice(used), m.name("Other")]), d if rng.random() < .5 else None)
        else:
            fields = list(leaves(d))
            if rng.random() < .7:
                # the parts of a block and the keys of a part count alike
                for at in (0, -1):
                    kinds = sorted({str(f[0][at]) for f in fields})
                    kind = rng.choice(kinds)
                    fields = [f for f in fields if str(f[0][at]) == kind]
            w, v = rng.choice(fields)
            o = d
            for k in w[:-1]:
                o = o[k]
            if v or not isinstance(v, list) or w[-1] in ("all", "levelParams") or (len(w) == 3 and w[-1] == "ctors"):
                o[w[-1]] = other_value(m, w[-1], v, rng, used)
    return write(m, Style(rng) if rng.random() < .1 else None) if m.decls else None


def other_value(m, key, v, rng, used):
    fresh = m.name("Other")
    if key in ("name", "induct", "ctor"):
        return rng.choice([0, fresh, *rng.choices(used, k=3), rng.randrange(len(m.names.rows))])
    if key in ("type", "value", "rhs"):
        d, k = rng.choice(m.slots())
        return rng.choice((d[k], rng.randrange(len(m.terms.rows))))
    if isinstance(v, bool):
        return not v
    if isinstance(v, int):
        return rng.choice((v + 1, max(0, v - 1), v + 1, max(0, v - 1), 0, 1 << 32, (1 << 32) + v, 1 << 64))
    if isinstance(v, list):
        v = list(v)
        way = rng.randrange(4)
        if v and way == 0:
            v.pop(rng.randrange(len(v)))
        elif len(v) > 1 and way == 1:
            i, j = rng.sample(range(len(v)), 2)
            v[i], v[j] = v[j], v[i]
        elif v and way == 2:
            v.insert(rng.randrange(len(v) + 1), rng.choice(v))
        elif not v or not isinstance(v[0], dict):
            v = v[:-1 if v and rng.random() < .5 else None] + [rng.choice([fresh, 0, *rng.choices(used, k=2)])]
        return v
    if key == "hints":
        return rng.choice(("abbrev", "opaque", {"regular": rng.choice((0, 1, 5, 1 << 31))}))
    if key == "safety":
        return rng.choice(("safe", "unsafe", "partial"))
    if key == "kind":
        return rng.choice(("type", "ctor", "lift", "ind"))
    return v


def rename(m, old, new, only=None):
    """The constant old gets the name new, everywhere or in one record."""
    n = lambda x: new if x == old else x
    if only is not None:
        for i, (k, d) in enumerate(m.decls):
            if d is only:
                m.decls[i] = (k, map_decl(d, lambda x: x, n))
        return
    rename_all(m, n)


def own_names(m):
    """Take their names from the operations that Lean's kernel computes by
    name. False if there are none."""
    ops = {m.name(s) for s in SPECIAL if s.startswith("Nat.") and s not in ("Nat.zero", "Nat.succ")} | {m.name("ByteArray.size")}
    ops &= set(m.declared())
    to = {n: m.names.put(("str", n, "own")) for n in ops}
    if to:
        rename_all(m, lambda n: to.get(n, n))
    return bool(to)


def rename_all(m, n):
    t = Terms(m)
    memo = {}

    def term(e):
        todo = [e]
        while todo:
            x = todo[-1]
            if x in memo:
                todo.pop()
                continue
            r = m.terms.rows[x]
            missing = [r[p] for p, _ in CHILDREN.get(r[0], ()) if r[p] not in memo]
            if missing:
                todo += missing
                continue
            if r[0] in ("const", "proj"):
                r = (r[0], n(r[1]), *r[2:])
            r = list(r)
            for p, _ in CHILDREN.get(r[0], ()):
                r[p] = memo[r[p]]
            memo[x] = t.put(tuple(r))
            todo.pop()
        return memo[e]
    m.decls = [(k, map_decl(d, term, n)) for k, d in m.decls]


def fresh_names(m, rng, keep_builtin=True):
    """New names for all constants. The recursor of a type keeps its place
    below the type, and constructors theirs."""
    table = m.names
    made = {}
    known = m.declared()
    heads = {n for n, (k, _) in known.items() if k not in ("ctors", "recs")}
    fixed = builtin(m) if keep_builtin else set()
    heads -= fixed
    anonymous = rng.choice(sorted(heads)) if heads and rng.random() < .3 else None

    def new(n):
        if n in made:
            return made[n]
        r = table.rows[n]
        if n in heads:
            if n == anonymous:
                x = 0
            else:
                pre = rng.choice((0, 0, m.name("a"), m.name("Nat"), table.put(("num", 0, rng.randrange(3)))))
                s = rng.choice(("N", "é", "x y", "«»", "rec", "", "𝔸", "a.b", "\n", "_private", "0"))
                x = table.put(("str", pre, "%s%d" % (s, n))) if rng.random() < .8 else table.put(("num", pre, 1000 + n))
        elif r[0] == "anonymous" or n in fixed:
            x = n
        else:
            p = new(r[1])
            x = table.put((r[0], p, r[2])) if p != r[1] else n
        made[n] = x
        return x
    names = {n: new(n) for n in known}
    if len(set(names.values())) == len(names):
        rename_all(m, lambda n: names.get(n, n))


def net_same(rng, seeds):
    m = seeds.model(rng)
    if m is None:
        return None
    if rng.random() < .3:
        # a second file after the first, or between its declarations
        o = seeds.model(rng)
        if o is None or o.meta["format"] != m.meta["format"]:
            return None
        fresh_names(o, rng)
        m = joined(m, o, rng)
    if rng.random() < .4:
        fresh_names(m, rng)
    way = rng.random()
    if way < .15:
        rng.shuffle(m.decls)
    elif way < .3:
        i = rng.randrange(len(m.decls))
        m.decls.insert(rng.randrange(len(m.decls)), m.decls.pop(i))
    return write(m, Style(rng))


def joined(a, b, rng):
    """Both files in one, with one copy of what they share."""
    names, levels, terms = {}, {}, {}

    def name(i):
        if i not in names:
            r = b.names.rows[i]
            names[i] = a.names.put(r if len(r) == 1 else (r[0], name(r[1]), r[2]))
        return names[i]

    def level(i):
        if i not in levels:
            r = b.levels.rows[i]
            levels[i] = a.levels.put((r[0], name(r[1])) if r[0] == "param" else (r[0], *(level(x) for x in r[1:])))
        return levels[i]
    for i, r in enumerate(b.terms.rows):
        r = list(r)
        if r[0] in ("const", "lam", "forallE", "letE", "proj"):
            r[1] = name(r[1])
        if r[0] == "const":
            r[2] = tuple(level(u) for u in r[2])
        if r[0] == "sort":
            r[1] = level(r[1])
        for p, _ in CHILDREN.get(r[0], ()):
            if r[p] not in terms:
                return a
            r[p] = terms[r[p]]
        terms[i] = a.terms.put(tuple(r))
    have = set(a.declared())
    more = []
    for k, d in b.decls:
        d = map_decl(d, terms.__getitem__, name)
        own = [x["name"] for part in ("types", "ctors", "recs") for x in d[part]] if k == "inductive" else [d["name"]]
        if not have.intersection(own):
            more.append((k, d))
    if rng.random() < .5:
        a.decls += more
    else:
        out, x, y = [], a.decls[::-1], more[::-1]
        while x or y:
            out.append((x if x and (not y or rng.random() < .5) else y).pop())
        a.decls = out
    return a


VALUES = ["null", "-1", "1.5", "{}", "[]", "true", "false", '"1"', "1.0", "1e0", "0", "1", "2", "4294967296", "18446744073709551616", '"x"', '"safe"',
          '"3.2.0"', '"3.1.0"', '["x"]', "[0]", "[1,1]", "01", "-0", '""']
BITS = ['"', "\\", ",", ":", "{", "}", "[", "]", " ", "\n", "\t", "\r\n", "\x00", "0", "\\u0000", "\ufeff", "é", "\\n", "-", "e1"]


def net_text(rng, seeds):
    text = seeds.text(rng)
    if text is None or len(text) > 60000:
        return None
    lines = text.decode(errors="surrogateescape").split("\n")
    for _ in range(rng.choice((1, 1, 2))):
        i = 0 if rng.random() < .1 else rng.randrange(len(lines))
        l = lines[i]
        way = rng.randrange(9)
        if way == 0:
            del lines[i]
            if not lines:
                return None
        elif way == 1:
            lines.insert(rng.randrange(len(lines) + 1), l)
        elif way == 2:
            j = min(len(lines) - 1, i + rng.randrange(1, 4))
            lines[i], lines[j] = lines[j], lines[i]
        elif way == 3 and l:
            p = rng.randrange(len(l))
            lines[i] = l[:p] + rng.choice(BITS + [""]) + l[p + rng.randrange(2):]
        else:
            try:
                o = json.loads(l)
                spots = []

                def walk(x):
                    for k in (x if isinstance(x, dict) else range(len(x))):
                        spots.append((x, k))
                        if isinstance(x[k], (dict, list)):
                            walk(x[k])
                if not isinstance(o, (dict, list)):
                    continue
                walk(o)
                x, k = rng.choice(spots)
            except (ValueError, IndexError, TypeError):
                continue
            put = Style(rng) if rng.random() < .5 else Style()
            if way == 4:
                x[k] = "@@"
                lines[i] = put.text(o).replace('"@@"', rng.choice(VALUES))
                continue
            if way == 5 and isinstance(x, dict):
                x["zz" if rng.random() < .5 else k + " "] = x[k] if rng.random() < .5 else x.pop(k)
            elif way == 6 and isinstance(x, dict):
                del x[k]
            elif isinstance(x[k], int) and not isinstance(x[k], bool):
                x[k] = max(0, x[k] + rng.choice((-1, 1, 1 << 32)))
            else:
                put = Style(rng)
            lines[i] = put.text(o)
    try:
        return "\n".join(lines).encode(errors="surrogateescape")
    except UnicodeEncodeError:
        return None


NETS = {"same": net_same, "record": net_record, "term": net_term, "convert": net_convert, "text": net_text}


def cut(m, still, seconds):
    """The smallest model with the same outcome that dropping declarations and
    replacing terms by their parts finds in time. still(model) runs the
    checkers."""
    end = time.monotonic() + seconds

    def tries(new):
        try:
            return bool(new.decls) and still(new)
        except (Unreadable, KeyError, IndexError):
            return False
    size = len(m.decls)
    while size:
        i = len(m.decls)
        while i > 0 and time.monotonic() < end:
            new = m.copy()
            del new.decls[max(0, i - size):i]
            if tries(new):
                m = new
            i -= size
        size //= 2
    again = True
    while again:
        again = False
        for s in range(len(m.slots())):
            t = Terms(m)
            d, k = m.slots()[s]
            for x, ctx, way in t.places(d[k], 120):
                if time.monotonic() > end:
                    return m
                r = m.terms.rows[x]
                for p, b in CHILDREN.get(r[0], ()):
                    if b and t.free(r[p]):
                        continue
                    new = m.copy()
                    nd, nk = new.slots()[s]
                    nd[nk] = Terms(new).put_at(nd[nk], way, r[p])
                    if tries(new):
                        m, again = new, True
                        break
                else:
                    continue
                break
    return m
