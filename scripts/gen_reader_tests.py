"""Write small export files with one damaged line each: a field that is missing
or of another kind, or text that is no JSON.

    scripts/gen_reader_tests.py [--all] DIR

With --all it writes some thousands, with every wrong value for every field,
and no expected outcomes: compare those with leanchecker (scripts/diff_oracle.py)."""
import json, pathlib, sys

EVERYTHING = "--all" in sys.argv
if EVERYTHING:
    sys.argv.remove("--all")
from export_file import File, block

OUT = pathlib.Path(sys.argv[1])

f = File()
u = f.param("u")
f.type = f.sort(f.lit(1))
f.axiom("A", f.type)
A = f.const("A")
f.axiom("a", A)
m = f.put("il", {"max": [u, f.lit(1)]})
f.axiom("X", f.pi(f.sort(f.put("il", {"imax": [u, m]})), f.sort(m)), ["u"])
f.put("in", {"num": {"pre": f.n("a"), "i": 7}})
f.define("d", A, f.let(A, f.const("a"), f.var(0)))
f.define("e", f.pi(A, A), f.lam(A, f.var(0)), hints={"regular": 3})
block(f, [("S", f.type, [("S.mk", f.pi(A, f.const("S")), 1)])], hasEta=True, hasProjections=True)
f.axiom("s", f.const("S"))
f.define("pr", A, f.proj("S", 0, f.const("s")))
f.axiom("p", f.sort(0))
f.axiom("hp", f.const("p"))
for kind, name, ty, value, more in (("thm", "t", f.const("p"), f.const("hp"), {}), ("opaque", "o", A, f.const("a"), {"isUnsafe": False})):
    f.decl({kind: {"all": [f.n(name)], "levelParams": [], "name": f.n(name), "type": ty, "value": value, **more}})
# E : Prop with one constructor, and its recursor
E, c, one = f.const("E"), f.const("E.mk"), f.sort(f.param("u"))
motive = f.pi(E, one)
first = f.app(f.var(0), c)
rec_type = f.pi(motive, first, E, f.app(f.var(2), f.var(0)))
block(f, [("E", f.sort(0), [("E.mk", E, 0)])], isK=True)
body = json.loads(f.lines[-1])["inductive"]
body["recs"] = [{"all": [f.n("E")], "isUnsafe": False, "k": True, "levelParams": [f.n("u")], "name": f.n("E.rec"),
                 "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 0, "type": rec_type,
                 "rules": [{"ctor": f.n("E.mk"), "nfields": 0, "rhs": f.lam(motive, first, f.var(0))}]}]
f.lines = [l for l in f.lines if not l.startswith('{"inductive"') or '"isK":false' in l]
f.decl({"inductive": body})

lines = f.lines
used = set()


def emit(name, i, line, ok=False, why=""):
    """The file with line in place of line i."""
    name = "".join(ch if ch.isalnum() else "_" for ch in name)
    while name in used:
        name += "_"
    used.add(name)
    path = OUT / (name + ".ndjson")
    path.write_bytes(("\n".join(lines[:i] + [line] + lines[i + 1:]) + "\n").encode())
    if not EVERYTHING:
        path.with_suffix(".yaml").write_text("outcome: %s\n# %s\n" % ("accept" if ok else "reject", ascii(why)[1:-1].rstrip()))


def paths(o, p=()):
    for k in o if isinstance(o, dict) else range(len(o)) if isinstance(o, list) else ():
        yield p + (k,)
        yield from paths(o[k], p + (k,))


VALUES = [None, "null", "-1", "1.5", "{}", "[true]"]
MORE = ["true", '"1"', "1.0", "1e0", "18446744073709551617", "4294967297", "[]", "[1]", "999", '"x"', "false", "0", '["x"]', "[-1]", "01"]

emit("whole", 0, lines[0], True, "nothing is wrong")
seen = set()
for i, line in enumerate(lines[1:], 1):
    o = json.loads(line)
    for p in paths(o):
        shape = tuple("0" if isinstance(k, int) else k for k in p) + tuple(k for k in o if k not in p)
        if shape in seen:
            continue
        seen.add(shape)
        turn = len(seen) % len(VALUES)
        for v in VALUES + MORE if EVERYTHING else [VALUES[turn] if turn or isinstance(p[-1], str) else "null"]:
            c = json.loads(line)
            t = c
            for k in p[:-1]:
                t = t[k]
            if v is None:
                del t[p[-1]]
            else:
                t[p[-1]] = "@"
            text = json.dumps(c, separators=(",", ":")).replace('"@"', v or "")
            what = "_".join(k for k in shape)
            emit("field_%s_%s" % (what, v if EVERYTHING else ""), i, text, False, "%s %s" % (".".join(map(str, p)), "is " + v if v else "is missing"))

BAD = ['"a\\qb"', '"\\u12"', '"\\u12G4"', '"a\x01b"', '"\\"', '"abc', "-", "-a", "1.", "1.x", "1e", "1e+", "01", "00", "+1", ".5", "1x", "[1",
       "[1 2]", "[1,]", "[,1]", "[", '{"a"}', '{"a" 1}', '{"a":}', "{a:1}", '{"a":1,}', '{"a":1 "b":2}', '{"a":1,"a":2}', "tru", "nul",
       "True", "NaN", "1e100001", '"\\ud800"', "", "1]", "1}", "'a'", "1/**/", '"a\tb"', '{"a":1', '"\\x41"', "[1}", "{1]"]
ENDS = ['"', '"\\', '"\\u12', "-", "1.", "1e", "1e-", "[", "[1", "[1,", "{", '{"a', '{"a"', '{"a":', '{"a":1', '{"a":1,', "tr"]
kinds = {"meta": 0, "axiom": max(i for i, l in enumerate(lines) if '"axiom"' in l), "expr": max(i for i, l in enumerate(lines) if '"app"' in l),
         "inductive": max(i for i, l in enumerate(lines) if '"inductive"' in l)}
for kind, i in kinds.items():
    line = lines[i]
    at = line.rindex("}}") if "}}" in line else len(line) - 1
    for n, v in enumerate(BAD):
        # Lean's reader takes repeated keys inside the header
        if kind in ("axiom", "meta") or EVERYTHING:
            emit("json_%s_%d" % (kind, n), i, line[:at] + ',"zz":' + v + line[at:], kind == "meta" and v == '{"a":1,"a":2}', "zz is " + v)
    for n, v in enumerate(ENDS):
        if kind == "axiom" or EVERYTHING:
            emit("json_end_%s_%d" % (kind, n), i, line[:at] + ',"zz":' + v, False, "the line ends in " + v)
    for n, v in enumerate((" x", "}", "{}", ",", ' {"a":1}', "\x00", '"')):
        if n < 2 or EVERYTHING:
            emit("json_after_%s_%d" % (kind, n), i, line + v, False, "there is more after the record")
for n, (i, a, b) in enumerate((
    (0, '{"meta"', '{"zz":1,"meta"'), (kinds["expr"], '{"', '{"zz":1,"'), (kinds["inductive"], '"ctors":[{', '"ctors":{"x":[{'),
    (kinds["inductive"], '"ctors":[{', '"ctors":1,"zz":[{'), (kinds["inductive"], '"types":[{', '"types":1,"zz":[{'),
    (kinds["inductive"], '"recs":[{', '"recs":1,"zz":[{'), (kinds["inductive"], '"rules":[{', '"rules":1,"zz":[{'),
    (min(i for i, l in enumerate(lines) if '"max"' in l), '"max":[', '"max":[0,'), (min(i for i, l in enumerate(lines) if '"imax"' in l), '"imax":[', '"imax":[0,'),
)):
    assert a in lines[i]
    emit("other_%d" % n, i, lines[i].replace(a, b, 1), False, "%s became %s" % (a, b))
for n, v in enumerate(("[]", "1", '"meta"', "null", "{}")):
    emit("first_line_%d" % n, 0, v, False, "the first line has no meta")
    if EVERYTHING or n < 3:
        emit("line_%d" % n, 3, v, False, "a line that is no record")
# Lean decodes the version and the keys that lead to it like any other string.
VERSION = '"format":{"version":"3.2.0"}'
assert VERSION in lines[0]
for n, v in enumerate((
    '"format":{"version":"\\u0033.2.0"}', '"format":{"version":"3\\u002e2.\\u0030"}', '"form\\u0061t":{"\\u0076ersion":"3.2.0"}',
)):
    emit("version_%d" % n, 0, lines[0].replace(VERSION, v), True, "the header has %s" % v)
