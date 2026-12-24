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

    def let(self, t, v, b, nondep=False):
        return self.put("ie", {"letE": {"body": b, "name": self.n("x"), "nondep": nondep, "type": t, "value": v}})

    def nat(self, k): return self.put("ie", {"natVal": str(k)})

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
    if kind == "letE":
        return f.let(moved(f, x["type"], places, depth, inner), moved(f, x["value"], places, depth, inner),
                     moved(f, x["body"], places, depth, inner + 1), x["nondep"])
    assert kind in ("sort", "const", "natVal", "strVal"), kind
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


def recursors(f, types, params, ps, is_k, large):
    """The recursors of the types of a block that is not nested. They
    eliminate into every sort, or only into Prop."""
    levels = [f.param(p) for p in ps]
    u = "u" if "u" not in ps else "u_1"
    names = [f.const(t[0], *levels) for t in types]
    ids = [f.n(t[0]) for t in types]
    ctors = [(i, *c) for i, t in enumerate(types) for c in t[2]]
    P, M = params, params + len(types)
    C = M + len(ctors)
    outers = [binders(f, t[1])[0] for t in types]
    own = list(range(P))
    var = lambda place, depth: f.var(depth - 1 - place)
    at = lambda places, depth: [var(p, depth) for p in places]

    def indices(i, depth):
        """The types of the indices of type i, which start at place depth."""
        return [moved(f, t, own + list(range(depth, depth + k)), depth + k) for k, t in enumerate(outers[i][P:])]

    def major(i, depth):
        I = len(outers[i]) - P
        return f.app(names[i], *at(own + list(range(depth, depth + I)), depth + I))

    motives = [f.pi(*indices(i, P + i), major(i, P + i), f.sort(f.param(u) if large else 0)) for i in range(len(types))]
    head = [moved(f, t, own[:i], i) for i, t in enumerate(outers[0][:P])] + motives
    minors, rules = [], []
    recs = [f.const(t[0] + ".rec", *[f.param(u)] * large, *levels) for t in types]
    for j, (ind, c, cty, _) in enumerate(ctors):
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
                name = f.nodes[h].get("const", {}).get("name")
                if name in ids:
                    calls.append((ids.index(name), k, places[: P + k], args, given[P:]))
            return places, fields, calls

        def call(depth, k, places, args, given, make, head, D):
            """head applied to the indices and the recursive field k, for all
            of the field's arguments."""
            depth_in = depth + len(args)
            inner = places + list(range(depth, depth_in))
            ts = [moved(f, t, inner[: len(places) + i], depth + i) for i, t in enumerate(args)]
            field = f.app(var(D + k, depth_in), *at(range(depth, depth_in), depth_in))
            return make(*ts, f.app(head(depth_in), *[moved(f, g, inner, depth_in) for g in given], field))

        D = M + j
        places, fields, calls = parts(D)
        for r, (i, k, pl, args, given) in enumerate(calls):
            fields.append(call(D + len(doms) + r, k, pl, args, given, f.pi, lambda d: var(P + i, d), D))
        depth = D + len(fields)
        _, given = spine(f, result)
        whole = f.app(f.const(c, *levels), *at(places, depth))
        minors.append(f.pi(*fields, f.app(var(P + ind, depth), *[moved(f, g, places, depth) for g in given[P:]], whole)))
        places, fields, calls = parts(C)
        depth = C + len(doms)
        use = f.app(var(M + j, depth), *at(range(C, depth), depth),
                    *[call(depth, k, pl, args, given, f.lam, lambda d: f.app(recs[i], *at(range(C), d)), C)
                      for i, k, pl, args, given in calls])
        rules.append((ind, c, len(doms), fields, use))
    out = []
    for i, (name, _, _) in enumerate(types):
        end = C + len(outers[i]) - P + 1
        rec_type = f.pi(*head, *minors, *indices(i, C), major(i, C), f.app(var(P + i, end), *at(range(C, end), end)))
        out.append({
            "all": list(ids), "isUnsafe": False, "k": is_k,
            "levelParams": [f.n(u)] * large + [f.n(p) for p in ps], "name": f.n(name + ".rec"),
            "numIndices": end - C - 1, "numMinors": len(ctors), "numMotives": len(types), "numParams": P,
            "rules": [{"ctor": f.n(c), "nfields": n, "rhs": f.lam(*head, *minors, *fields, use)}
                      for ind, c, n, fields, use in rules if ind == i and large],
            "type": rec_type})
    return out


PARTS = ("fn", "type", "value", "struct", "arg", "body")


def parts_of(f, e):
    (_, x), = f.nodes[e].items()
    return [k for k in PARTS if k in x] if isinstance(x, dict) else []


def occurrences(f, e, old):
    return 1 if e == old else sum(occurrences(f, x[k], old) for x in f.nodes[e].values() for k in parts_of(f, e))


def replaced(f, e, old, new, only=None):
    """e with the term new wherever old stands, or only at one occurrence,
    counted from 0 in the order of reading, or from -1 at the end."""
    seen = -1
    if only is not None and only < 0:
        only += occurrences(f, e, old)

    def go(e):
        nonlocal seen
        if e == old:
            seen += 1
            if only in (None, seen):
                return new
        (kind, x), = f.nodes[e].items()
        y = {k: go(x[k]) for k in parts_of(f, e)}
        return e if all(x[k] == y[k] for k in y) else f.put("ie", {kind: {**x, **y}})

    r = go(e)
    assert r != e, "the term is not there"
    return r


def block(f, types, params=0, ps=(), nested=0, change=None, **flags):
    """types: (name, type, constructors), constructors: (name, type, number of
    fields), indices: by type name, own: other flags by type name. change is
    called with the recursors before they are written."""
    indices, own = flags.pop("indices", {}), flags.pop("own", {})
    recs = []
    if f.recursors:
        recs = recursors(f, types, params, ps, flags.get("isK", False), flags.get("hasLargeElim", True))
    if change:
        change(recs)
    names = [f.n(t[0]) for t in types]
    ps = [f.n(p) for p in ps]
    common = {"isUnsafe": False, "levelParams": ps, "numParams": params}
    f.decl({"inductive": {
        "ctors": [{**common, "cidx": i, "induct": n, "name": f.n(c), "numFields": k, "type": ty}
                  for n, t in zip(names, types) for i, (c, ty, k) in enumerate(t[2])],
        "recs": recs,
        "types": [{**common, **INDUCTIVE, **flags, **own.get(t[0], {}), "all": names, "ctors": [f.n(c[0]) for c in t[2]], "name": n,
                   "numIndices": indices.get(t[0], 0), "numNested": nested, "type": t[1]}
                  for n, t in zip(names, types)]}})
