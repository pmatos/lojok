"""Write small declaration files in export format 3.2 term by term, into the
directory given on the command line."""
import json, pathlib, sys

META = {"meta": {"exporter": {"name": "lean4export", "version": "3.2.0"}, "format": {"version": "3.2.0"},
                 "lean": {"githash": "4b0b4e960f459d46bcc702df65fcda065cba602f", "version": "4.38.0-rc1"}}}


class File:
    recursors = False
    """Whether block() writes the recursor of a type. Without it the checker
    has to add its own, and lojok's fast engine leaves the declarations that
    use it to the reference engine."""

    def __init__(self):
        self.nodes = {}
        self.lines = [json.dumps(META, separators=(",", ":"))]
        self.seen = {}
        self.count = {"in": 1, "il": 1, "ie": 0}

    def put(self, kind, body):
        key = (kind, json.dumps(body, sort_keys=True))
        if key not in self.seen:
            self.seen[key] = self.count[kind]
            self.count[kind] += 1
            self.lines.append(json.dumps({kind: self.seen[key], **body}, separators=(",", ":"), sort_keys=True))
            if kind == "ie":
                self.nodes[self.seen[key]] = body
        return self.seen[key]

    def n(self, s):
        if isinstance(s, int):
            return s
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

    def let(self, t, v, b):
        return self.put("ie", {"letE": {"body": b, "name": self.n("x"), "nondep": False, "type": t, "value": v}})

    def decl(self, body): self.lines.append(json.dumps(body, separators=(",", ":"), sort_keys=True))

    def axiom(self, s, t, ps=()):
        self.decl({"axiom": {"isUnsafe": False, "levelParams": [self.n(p) for p in ps], "name": self.n(s), "type": t}})

    def define(self, s, t, v, ps=(), hints="abbrev"):
        self.decl({"def": {"all": [self.n(s)], "hints": hints, "levelParams": [self.n(p) for p in ps],
                           "name": self.n(s), "safety": "safe", "type": t, "value": v}})

    def save(self, name, ok, why=""):
        path = pathlib.Path(sys.argv[1], name + ".ndjson")
        path.write_text("\n".join(self.lines) + "\n")
        path.with_suffix(".yaml").write_text("outcome: %s\n%s" % ("accept" if ok else "reject", why and "# %s\n" % why))


def copied(f):
    g = File()
    g.__dict__ = {k: (v.copy() if hasattr(v, "copy") else v) for k, v in f.__dict__.items()}
    return g


INDUCTIVE = dict(hasEta=False, hasLargeElim=True, hasProjections=False, isImpredicative=False, isK=False, isRec=False)


def moved(f, e, places, depth, inner=0):
    """e, with the variable that is bound i-th from the outside put at depth
    places[i], for a term below depth binders."""
    (kind, x), = f.nodes[e].items()
    if kind == "bvar":
        return e if x < inner else f.var(depth + inner - 1 - places[len(places) - 1 - (x - inner)])
    if kind == "app":
        return f.app(moved(f, x["fn"], places, depth, inner), moved(f, x["arg"], places, depth, inner))
    if kind in ("forallE", "lam"):
        make = f.pi if kind == "forallE" else f.lam
        return make(moved(f, x["type"], places, depth, inner), moved(f, x["body"], places, depth, inner + 1))
    if kind == "proj":
        return f.proj(x["typeName"], x["idx"], moved(f, x["struct"], places, depth, inner))
    assert kind in ("sort", "const"), kind
    return e


def binders(f, e):
    """The types of the binders of a Pi type, and what is below them."""
    types = []
    while "forallE" in f.nodes[e]:
        types.append(f.nodes[e]["forallE"]["type"])
        e = f.nodes[e]["forallE"]["body"]
    return types, e


def spine(f, e):
    args = []
    while "app" in f.nodes[e]:
        args.insert(0, f.nodes[e]["app"]["arg"])
        e = f.nodes[e]["app"]["fn"]
    return e, args


def recursor(f, name, ty, ctors, params, ps, is_k):
    """The recursor of an inductive type that is neither mutual nor nested and
    eliminates into every sort."""
    levels = [f.param(p) for p in ps]
    T = f.const(name, *levels)
    outer, _ = binders(f, ty)
    P, C = params, params + 1 + len(ctors)
    I = len(outer) - P
    own = list(range(P))
    var = lambda place, depth: f.var(depth - 1 - place)
    at = lambda places, depth: [var(p, depth) for p in places]

    def indices(depth, first):
        """The types of the indices, which start at the given place."""
        return [moved(f, outer[P + i], own + list(range(first, first + i)), depth + i) for i in range(I)]

    motive = f.pi(*indices(P, P), f.app(T, *at(own + list(range(P, P + I)), P + I)), f.sort(f.param("u")))
    head = [moved(f, t, own[:i], i) for i, t in enumerate(outer[:P])] + [motive]
    minors, rules = [], []
    rec = f.const(name + ".rec", f.param("u"), *levels)
    for j, (c, cty, _) in enumerate(ctors):
        doms, result = binders(f, cty)
        doms = doms[P:]

        def parts(D):
            """The fields and what the constructor gives, below D binders."""
            places = own + list(range(D, D + len(doms)))
            fields = [moved(f, t, places[: P + k], D + k) for k, t in enumerate(doms)]
            calls = []
            for k, t in enumerate(doms):
                args, below = binders(f, t)
                h, given = spine(f, below)
                if h == T:
                    calls.append((k, places[: P + k], args, given[P:]))
            return places, fields, calls

        def call(depth, k, places, args, given, make, head, D):
            """head applied to the indices and the recursive field k, for all
            of the field's arguments."""
            depth_in = depth + len(args)
            inner = places + list(range(depth, depth_in))
            ts = [moved(f, t, inner[: len(places) + i], depth + i) for i, t in enumerate(args)]
            field = f.app(var(D + k, depth_in), *at(range(depth, depth_in), depth_in))
            return make(*ts, f.app(head(depth_in), *[moved(f, g, inner, depth_in) for g in given], field))

        D = P + 1 + j
        places, fields, calls = parts(D)
        for r, (k, pl, args, given) in enumerate(calls):
            fields.append(call(D + len(doms) + r, k, pl, args, given, f.pi, lambda d: var(P, d), D))
        depth = D + len(fields)
        _, given = spine(f, result)
        whole = f.app(f.const(c, *levels), *at(places, depth))
        minors.append(f.pi(*fields, f.app(var(P, depth), *[moved(f, g, places, depth) for g in given[P:]], whole)))
        places, fields, calls = parts(C)
        depth = C + len(doms)
        use = f.app(var(P + 1 + j, depth), *at(range(C, depth), depth),
                    *[call(depth, k, pl, args, given, f.lam, lambda d: f.app(rec, *at(range(C), d)), C) for k, pl, args, given in calls])
        rules.append((c, len(doms), fields, use))
    major = f.app(T, *at(own + list(range(C, C + I)), C + I))
    end = C + I + 1
    rec_type = f.pi(*head, *minors, *indices(C, C), major, f.app(var(P, end), *at(range(C, end), end)))
    return {
        "all": [f.n(name)], "isUnsafe": False, "k": is_k, "levelParams": [f.n("u")] + [f.n(p) for p in ps],
        "name": f.n(name + ".rec"), "numIndices": I, "numMinors": len(ctors), "numMotives": 1, "numParams": P,
        "rules": [{"ctor": f.n(c), "nfields": n, "rhs": f.lam(*head, *minors, *fields, use)} for c, n, fields, use in rules],
        "type": rec_type}


def block(f, types, params=0, ps=(), nested=0, **flags):
    """types: (name, type, constructors), constructors: (name, type, number of
    fields), indices: by type name."""
    indices = flags.pop("indices", {})
    recs = []
    if f.recursors:
        (name, ty, ctors), = types
        recs = [recursor(f, name, ty, ctors, params, ps, flags.get("isK", False))]
    names = [f.n(t[0]) for t in types]
    ps = [f.n(p) for p in ps]
    common = {"isUnsafe": False, "levelParams": ps, "numParams": params}
    f.decl({"inductive": {
        "ctors": [{**common, "cidx": i, "induct": n, "name": f.n(c), "numFields": k, "type": ty}
                  for n, t in zip(names, types) for i, (c, ty, k) in enumerate(t[2])],
        "recs": recs,
        "types": [{**common, **INDUCTIVE, **flags, "all": names, "ctors": [f.n(c[0]) for c in t[2]], "name": n,
                   "numIndices": indices.get(t[0], 0), "numNested": nested, "type": t[1]}
                  for n, t in zip(names, types)]}})
