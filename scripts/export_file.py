"""Write small declaration files in export format 3.2 term by term, into the
directory given on the command line."""
import json, pathlib, sys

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


def block(f, types, params=0, ps=(), nested=0, **flags):
    """types: (name, type, constructors), constructors: (name, type, number of
    fields), indices: by type name."""
    indices = flags.pop("indices", {})
    names = [f.n(t[0]) for t in types]
    ps = [f.n(p) for p in ps]
    common = {"isUnsafe": False, "levelParams": ps, "numParams": params}
    f.decl({"inductive": {
        "ctors": [{**common, "cidx": i, "induct": n, "name": f.n(c), "numFields": k, "type": ty}
                  for n, t in zip(names, types) for i, (c, ty, k) in enumerate(t[2])],
        "recs": [],
        "types": [{**common, **INDUCTIVE, **flags, "all": names, "ctors": [f.n(c[0]) for c in t[2]], "name": n,
                   "numIndices": indices.get(t[0], 0), "numNested": nested, "type": t[1]}
                  for n, t in zip(names, types)]}})
