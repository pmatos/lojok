"""Write small declaration files that repeat a term or a constant where one
part of a cache key differs."""
import json, os, sys

OUT = sys.argv[1]
META = {"meta": {"exporter": {"name": "lean4export", "version": "3.2.0"}, "format": {"version": "3.2.0"},
                 "lean": {"githash": "4b0b4e960f459d46bcc702df65fcda065cba602f", "version": "4.38.0-rc1"}}}


class File:
    def __init__(self):
        self.lines = [json.dumps(META, separators=(",", ":"))]
        self.seen = {}
        self.count = {"in": 1, "il": 1, "ie": 0}

    def put(self, kind, body):
        key = (kind, json.dumps(body, sort_keys=True))
        if key not in self.seen:
            self.seen[key] = self.count[kind]
            self.count[kind] += 1
            self.lines.append(json.dumps({kind: self.seen[key], **body}, separators=(",", ":"), sort_keys=True))
        return self.seen[key]

    def n(self, s):
        i = 0
        for part in s.split("."):
            i = self.put("in", {"str": {"pre": i, "str": part}})
        return i

    def lit(self, k):
        i = 0
        for _ in range(k):
            i = self.put("il", {"succ": i})
        return i

    def param(self, s): return self.put("il", {"param": self.n(s)})
    def sort(self, l): return self.put("ie", {"sort": l})
    def const(self, s, *us): return self.put("ie", {"const": {"name": self.n(s), "us": list(us)}})
    def var(self, i): return self.put("ie", {"bvar": i})
    def proj(self, s, i, e): return self.put("ie", {"proj": {"idx": i, "struct": e, "typeName": self.n(s)}})

    def app(self, f, *args):
        for a in args:
            f = self.put("ie", {"app": {"arg": a, "fn": f}})
        return f

    def _bind(self, k, t, b, x="x"):
        return self.put("ie", {k: {"binderInfo": "default", "body": b, "name": self.n(x), "type": t}})

    def pi(self, *ts):
        r = ts[-1]
        for t in reversed(ts[:-1]):
            r = self._bind("forallE", t, r)
        return r

    def lam(self, *ts):
        r = ts[-1]
        for t in reversed(ts[:-1]):
            r = self._bind("lam", t, r)
        return r

    def decl(self, body): self.lines.append(json.dumps(body, separators=(",", ":"), sort_keys=True))

    def axiom(self, s, t, ps=()):
        self.decl({"axiom": {"isUnsafe": False, "levelParams": [self.n(p) for p in ps], "name": self.n(s), "type": t}})

    def define(self, s, t, v, ps=()):
        self.decl({"def": {"all": [self.n(s)], "hints": "abbrev", "levelParams": [self.n(p) for p in ps],
                           "name": self.n(s), "safety": "safe", "type": t, "value": v}})

    def save(self, name, ok):
        open(os.path.join(OUT, name + ".ndjson"), "w").write("\n".join(self.lines) + "\n")
        open(os.path.join(OUT, name + ".yaml"), "w").write("outcome: %s\n" % ("accept" if ok else "reject"))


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
        g = File()
        g.__dict__ = {k: (v.copy() if hasattr(v, "copy") else v) for k, v in f.__dict__.items()}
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
