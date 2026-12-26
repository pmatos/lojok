"""An export file as tables of names, levels and terms that can be changed and
written again. Used by scripts/hunt.py.

Terms are tuples of ids into one table without duplicates:
    (bvar, i) (sort, l) (const, n, us) (app, f, a) (lam|forallE, n, info, t, b)
    (letE, n, t, v, b, nondep) (proj, n, i, s) (mdata, e) and literals."""
import json


class Unreadable(Exception):
    """Not a file this model can hold, such as one with damaged lines."""


NAME_KEYS = {"name", "induct", "ctor"}
NAME_LISTS = {"all", "levelParams"}
TERM_KEYS = {"type", "value", "rhs"}
KINDS = ("axiom", "def", "thm", "opaque", "quot", "inductive")
# where the terms are in each kind, and whether they are below one more binder
CHILDREN = {"app": ((1, 0), (2, 0)), "lam": ((3, 0), (4, 1)), "forallE": ((3, 0), (4, 1)),
            "letE": ((2, 0), (3, 0), (4, 1)), "proj": ((3, 0),), "mdata": ((1, 0),)}


class Table:
    def __init__(self, *first):
        self.rows, self.ids = list(first), {r: i for i, r in enumerate(first)}

    def put(self, row):
        i = self.ids.get(row)
        if i is None:
            i = self.ids[row] = len(self.rows)
            self.rows.append(row)
        return i

    def copy(self):
        t = Table()
        t.rows, t.ids = self.rows[:], self.ids.copy()
        return t


def map_decl(d, term, name):
    """A copy of a declaration's record, with term and name applied to every
    id of a term or a name in it."""
    out = {}
    for k, v in d.items():
        if k in TERM_KEYS:
            out[k] = term(v)
        elif k in NAME_KEYS:
            out[k] = name(v)
        elif k in NAME_LISTS or (k == "ctors" and v and not isinstance(v[0], dict)):
            out[k] = [name(x) for x in v]
        elif isinstance(v, list):
            out[k] = [map_decl(x, term, name) for x in v]
        else:
            out[k] = dict(v) if isinstance(v, dict) else v
    return out


class Model:
    def __init__(self):
        self.meta = None
        self.names, self.levels, self.terms = Table(("anonymous",)), Table(("zero",)), Table()
        self.decls = []     # (kind, record)

    def copy(self):
        m = Model()
        m.meta = self.meta
        m.names, m.levels, m.terms = self.names.copy(), self.levels.copy(), self.terms.copy()
        m.decls = [(k, map_decl(d, lambda x: x, lambda x: x)) for k, d in self.decls]
        return m

    # building
    def name(self, dotted):
        i = 0
        for part in dotted.split("."):
            i = self.names.put(("str", i, part))
        return i

    def const(self, n, us=()): return self.terms.put(("const", n, tuple(us)))
    def var(self, i): return self.terms.put(("bvar", i))
    def sort(self, l): return self.terms.put(("sort", l))
    def lam(self, t, b): return self.terms.put(("lam", self.name("x"), "default", t, b))
    def pi(self, t, b): return self.terms.put(("forallE", self.name("x"), "default", t, b))
    def let(self, t, v, b): return self.terms.put(("letE", self.name("x"), t, v, b, False))

    def app(self, f, *args):
        for a in args:
            f = self.terms.put(("app", f, a))
        return f

    def spine(self, e):
        args = []
        while self.terms.rows[e][0] == "app":
            _, e, a = self.terms.rows[e]
            args.append(a)
        return e, args[::-1]

    def show_name(self, n):
        parts = []
        while n:
            _, n, part = self.names.rows[n]
            parts.append(str(part))
        return ".".join(reversed(parts))

    def declared(self):
        """Every declared name with the kind and record that declare it."""
        out = {}
        for kind, d in self.decls:
            if kind == "inductive":
                for part in ("types", "ctors", "recs"):
                    for x in d[part]:
                        out.setdefault(x["name"], (part, x))
            else:
                out.setdefault(d["name"], (kind, d))
        return out

    def slots(self):
        """Every place of a declaration that holds a term: (record, key)."""
        out = []

        def walk(d):
            for k, v in d.items():
                if k in TERM_KEYS:
                    out.append((d, k))
                elif isinstance(v, list) and v and isinstance(v[0], dict):
                    for x in v:
                        walk(x)
        for _, d in self.decls:
            walk(d)
        return out


CONSTANT = {"name": int, "levelParams": int, "type": int}
FIELDS = {
    "axiom": {**CONSTANT, "isUnsafe": bool}, "quot": {**CONSTANT, "kind": str}, "thm": {**CONSTANT, "value": int, "all": int},
    "def": {**CONSTANT, "value": int, "all": int, "safety": str}, "opaque": {**CONSTANT, "value": int, "all": int, "isUnsafe": bool},
    "types": {**CONSTANT, "all": int, "ctors": int, "numParams": int, "numIndices": int, "numNested": int, "isRec": bool, "isUnsafe": bool},
    "ctors": {**CONSTANT, "induct": int, "cidx": int, "numParams": int, "numFields": int, "isUnsafe": bool},
    "recs": {**CONSTANT, "all": int, "numParams": int, "numIndices": int, "numMotives": int, "numMinors": int, "k": bool, "isUnsafe": bool},
    "rules": {"ctor": int, "nfields": int, "rhs": int}}


def whole(kind, d):
    """Whether a record has every field, each of the right kind."""
    if kind == "inductive":
        return all(isinstance(d.get(p), list) and all(isinstance(x, dict) and whole(p, x) for x in d[p]) for p in ("types", "ctors", "recs"))
    if kind == "recs" and not (isinstance(d.get("rules"), list) and all(isinstance(x, dict) and whole("rules", x) for x in d["rules"])):
        return False
    for k, t in FIELDS[kind].items():
        v = d.get(k)
        if k in NAME_LISTS or (k == "ctors" and kind == "types"):
            if not isinstance(v, list) or any(type(x) is not int for x in v):
                return False
        elif type(v) is not t:
            return False
    return True


def whole_term(r):
    if r[0] in ("lam", "forallE"):
        return isinstance(r[2], str)
    if r[0] == "natVal":
        return isinstance(r[1], str) and r[1].isdigit()
    return r[0] not in ("bvar", "proj") or type(r[-1] if r[0] == "bvar" else r[2]) is int


def _ids(o, n):
    if type(o) is not int or not 0 <= o < n:
        raise Unreadable("id")
    return o


def parse(text):
    """The model of a file, given as bytes."""
    m = Model()
    names, levels, terms = [0], {0: 0}, {}
    try:
        lines = [json.loads(l) for l in text.decode().split("\n") if l.strip()]
        m.meta = lines[0]["meta"]

        def term(i): return terms[_ids(i, 1 << 40)]
        def level(i): return levels[_ids(i, 1 << 40)]
        def name(i): return names[_ids(i, len(names))]
        for o in lines[1:]:
            if "ie" in o:
                (kind, x), = ((k, v) for k, v in o.items() if k != "ie")
                if kind == "app":
                    row = (kind, term(x["fn"]), term(x["arg"]))
                elif kind in ("lam", "forallE"):
                    row = (kind, name(x["name"]), x["binderInfo"], term(x["type"]), term(x["body"]))
                elif kind == "letE":
                    row = (kind, name(x["name"]), term(x["type"]), term(x["value"]), term(x["body"]), x["nondep"])
                elif kind == "const":
                    row = (kind, name(x["name"]), tuple(level(u) for u in x["us"]))
                elif kind == "sort":
                    row = (kind, level(x))
                elif kind == "proj":
                    row = (kind, name(x["typeName"]), x["idx"], term(x["struct"]))
                elif kind == "mdata":
                    row = (kind, term(x["expr"]))
                elif kind in ("bvar", "natVal", "strVal"):
                    row = (kind, x)
                elif kind == "byteArrayVal":
                    row = (kind, json.dumps(x))
                else:
                    raise Unreadable(kind)
                terms[o["ie"]] = m.terms.put(row)
            elif "in" in o:
                if o["in"] != len(names):
                    raise Unreadable("sparse names")
                s = o.get("str")
                names.append(m.names.put(("str", name(s["pre"]), s["str"]) if s else ("num", name(o["num"]["pre"]), o["num"]["i"])))
            elif "il" in o:
                (kind, x), = ((k, v) for k, v in o.items() if k != "il")
                if kind == "param":
                    row = (kind, name(x))
                elif kind == "succ":
                    row = (kind, level(x))
                elif kind in ("max", "imax"):
                    row = (kind, level(x[0]), level(x[1]))
                else:
                    raise Unreadable(kind)
                levels[o["il"]] = m.levels.put(row)
            else:
                (kind, d), = o.items()
                if kind not in KINDS:
                    raise Unreadable(kind)
                m.decls.append((kind, map_decl(d, term, name)))
        m.meta["format"]["version"]
        if not all(whole(k, d) for k, d in m.decls) or not all(whole_term(r) for r in m.terms.rows):
            raise Unreadable("a damaged field")
    except (ValueError, KeyError, TypeError, IndexError, AttributeError, RecursionError) as e:
        raise Unreadable(repr(e)) from e
    if not m.decls:
        raise Unreadable("no declarations")
    return m


class Style:
    """How a model is written. The plain style is that of Lean's exporter;
    with an rng the same content is written in another way: other ids, keys in
    another order, blanks, escapes, terms that are not shared."""

    def __init__(self, rng=None):
        self.rng = rng
        pick = (lambda p: rng.random() < p) if rng else (lambda p: False)
        self.keys, self.blanks, self.escapes = pick(.5), pick(.5), pick(.5)
        self.copies = rng.choice((0, 0, .1, .5)) if rng else 0
        self.early = pick(.3)
        self.no_end = pick(.1)

    def string(self, s):
        if not self.escapes:
            return json.dumps(s, ensure_ascii=False)
        out = []
        for c in s:
            r = self.rng.random()
            if r < .3 or c in '"\\' or ord(c) < 32:
                u = c.encode("utf-16-be", "surrogatepass")
                out += [("\\u%02x%02x" if r < .15 else "\\u%02X%02X") % (u[i], u[i + 1]) for i in range(0, len(u), 2)]
            else:
                out.append("\\/" if c == "/" and r < .6 else c)
        return '"%s"' % "".join(out)

    def blank(self):
        return self.rng.choice(("", "", " ", "  ", "\t", "\r")) if self.blanks else ""

    def text(self, o):
        if self.rng is None:
            return json.dumps(o, separators=(",", ":"), ensure_ascii=False)
        b = self.blank
        if isinstance(o, dict):
            items = list(o.items())
            if self.keys:
                self.rng.shuffle(items)
            return b() + "{" + ",".join(b() + self.string(k) + b() + ":" + self.text(v) for k, v in items) + b() + "}" + b()
        if isinstance(o, list):
            return b() + "[" + ",".join(self.text(x) for x in o) + b() + "]" + b()
        if isinstance(o, str):
            return b() + self.string(o) + b()
        return b() + json.dumps(o) + b()


def write(m, style=None):
    """The file of a model, as bytes. Ids are given out as they are needed."""
    style = style or Style()
    rng = style.rng
    lines = [style.text({"meta": m.meta})]
    tables = {"in": (m.names.rows, {0: 0}, [1]), "il": (m.levels.rows, {0: 0}, [1]), "ie": (m.terms.rows, {}, [0])}

    def needs(kind, row):
        if kind == "in":
            return [("in", row[1])]
        if kind == "il":
            return [("in", row[1])] if row[0] == "param" else [("il", x) for x in row[1:]]
        k = row[0]
        if k == "const":
            return [("in", row[1])] + [("il", u) for u in row[2]]
        if k == "sort":
            return [("il", row[1])]
        out = [("in", row[1])] if k in ("lam", "forallE", "letE", "proj") else []
        return out + [("ie", row[p]) for p, _ in CHILDREN.get(k, ())]

    def record(kind, row, at):
        k = row[0]
        n, l, e = (lambda i: at("in", i)), (lambda i: at("il", i)), (lambda i: at("ie", i))
        if kind == "in":
            return {k: {"pre": n(row[1]), "str" if k == "str" else "i": row[2]}}
        if kind == "il":
            return {k: n(row[1]) if k == "param" else l(row[1]) if k == "succ" else [l(row[1]), l(row[2])]}
        if k == "app":
            return {k: {"fn": e(row[1]), "arg": e(row[2])}}
        if k in ("lam", "forallE"):
            return {k: {"name": n(row[1]), "binderInfo": row[2], "type": e(row[3]), "body": e(row[4])}}
        if k == "letE":
            return {k: {"name": n(row[1]), "type": e(row[2]), "value": e(row[3]), "body": e(row[4]), "nondep": row[5]}}
        if k == "const":
            return {k: {"name": n(row[1]), "us": [l(u) for u in row[2]]}}
        if k == "sort":
            return {k: l(row[1])}
        if k == "proj":
            return {k: {"typeName": n(row[1]), "idx": row[2], "struct": e(row[3])}}
        if k == "mdata":
            return {k: {"expr": e(row[1]), "data": {}}}
        return {k: json.loads(row[1]) if k == "byteArrayVal" else row[1]}

    def at(kind, i):
        return tables[kind][1][i]

    def put(kind, i):
        rows, ids, count = tables[kind]
        lines.append(style.text({kind: count[0], **record(kind, rows[i], at)}))
        ids[i] = count[0]
        count[0] += 1

    def want(kind, i):
        todo = [(kind, i)]
        while todo:
            k, x = todo[-1]
            if x in tables[k][1]:
                todo.pop()
                continue
            missing = [r for r in needs(k, tables[k][0][x]) if r[1] not in tables[r[0]][1]]
            if missing:
                if rng:
                    rng.shuffle(missing)
                todo += missing
                continue
            put(k, x)
            todo.pop()
        # once more under a new id
        if style.copies and i and rng.random() < style.copies:
            put(kind, i)

    def visit(d):
        map_decl(d, lambda e: want("ie", e), lambda n: want("in", n))

    if style.early:
        for _, d in m.decls:
            visit(d)
    for kind, d in m.decls:
        visit(d)
        lines.append(style.text({kind: map_decl(d, lambda e: at("ie", e), lambda n: at("in", n))}))
    try:
        return ("\n".join(lines) + ("" if style.no_end else "\n")).encode()
    except UnicodeEncodeError as e:
        raise Unreadable("half a character") from e
