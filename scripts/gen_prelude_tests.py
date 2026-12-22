#!/usr/bin/env python3
"""Write tests/prelude: exports whose own prelude is, or is not, Lean's.

    scripts/gen_prelude_tests.py

Each forged_* file is a proof of False that the official kernel accepts,
because it computes the operation or literal natively although the export
defines it differently. Needs the elan toolchains v4.36.0 (export format 3.1)
and v4.38.0-rc1 (3.2).
"""

import json
import math
import pathlib
import subprocess

OUT = pathlib.Path(__file__).resolve().parent.parent / "tests" / "prelude"
TOOLCHAINS = {"31": "v4.36.0", "32": "v4.38.0-rc1"}
OPS = "add sub mul pow gcd mod div beq ble land lor xor shiftLeft shiftRight".split()
FLAGS_32 = ("isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim")


def export(fmt, *names):
    cmd = ["elan", "run", f"leanprover/lean4:{TOOLCHAINS[fmt]}", "leanexport", "Init", "--", *names]
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout.splitlines()


class Export:
    """An export being extended. Expressions are Python values: an int is a
    de Bruijn index, anything else comes from the methods below."""

    def __init__(self, fmt, lines):
        self.fmt = fmt
        self.lines = list(lines)
        self.names, self.levels, self.exprs = {"": 0}, {0: 0}, {}
        by_id, self.n_expr = {0: ""}, 0
        for line in lines:
            r = json.loads(line)
            if "in" in r:
                part = r["str"] if "str" in r else r["num"]
                s = str(part.get("str", part.get("i")))
                by_id[r["in"]] = f"{by_id[part['pre']]}.{s}".lstrip(".")
                self.names[by_id[r["in"]]] = r["in"]
            elif "il" in r:
                self.levels[("old", r["il"])] = r["il"]
                if r.get("succ") == 0:
                    self.levels[1] = r["il"]
            elif "ie" in r:
                self.n_expr = max(self.n_expr, r["ie"] + 1)

    def emit(self, **r):
        self.lines.append(json.dumps(r, separators=(",", ":"), ensure_ascii=False))

    def name(self, s):
        if s not in self.names:
            pre, _, last = s.rpartition(".")
            pre = self.name(pre)
            self.names[s] = len(self.names)
            self.emit(**{"in": self.names[s], "str": {"pre": pre, "str": last}})
        return self.names[s]

    def level(self, n):
        """The numeral n, or a parameter."""
        if n not in self.levels:
            if isinstance(n, str):
                r = {"param": self.name(n)}
            elif isinstance(n, tuple):
                r = {"succ": self.level(n[1])}
            else:
                r = {"succ": self.level(n - 1)}
            self.levels[n] = len(self.levels)
            self.emit(il=self.levels[n], **r)
        return self.levels[n]

    def expr(self, e):
        if e in self.exprs:
            return self.exprs[e]
        k = "bvar" if isinstance(e, int) else e[0]
        if k == "bvar":
            r = e
        elif k == "sort":
            r = self.level(e[1])
        elif k == "const":
            r = {"name": self.name(e[1]), "us": [self.level(u) for u in e[2]]}
        elif k == "app":
            r = {"fn": self.expr(e[1]), "arg": self.expr(e[2])}
        elif k in ("lam", "forallE"):
            r = {"name": self.name("x"), "type": self.expr(e[1]), "body": self.expr(e[2]), "binderInfo": "default"}
        elif k == "proj":
            r = {"typeName": self.name(e[1]), "idx": e[2], "struct": self.expr(e[3])}
        else:
            r = e[1]
        i = self.exprs[e] = self.n_expr
        self.n_expr += 1
        self.emit(ie=i, **{k: r})
        return i

    def define(self, name, ty, value, kind="def"):
        r = {"name": self.name(name), "levelParams": [], "type": self.expr(ty), "value": self.expr(value)}
        if kind == "def":
            r |= {"hints": {"regular": 1}, "safety": "safe"}
        self.emit(**{kind: r | {"all": [r["name"]]}})

    def axiom(self, name, ty):
        self.emit(axiom={"name": self.name(name), "levelParams": [], "type": self.expr(ty), "isUnsafe": False})

    def inductive(self, name, ctors, rec=False, eta=False):
        """A type in `Type` without parameters. ctors: (name, type, fields)."""
        ids = [self.name(c) for c, _, _ in ctors]
        t = {
            "name": self.name(name), "levelParams": [], "type": self.expr(sort(1)), "numParams": 0, "numIndices": 0,
            "all": [self.name(name)], "ctors": ids, "numNested": 0, "isRec": rec, "isUnsafe": False,
        }
        if self.fmt == "31":
            t["isReflexive"] = False
        else:
            t |= {f: False for f in FLAGS_32} | {"hasProjections": eta, "hasEta": eta, "hasLargeElim": True}
        cs = [
            {"name": i, "levelParams": [], "type": self.expr(ty), "induct": t["name"], "cidx": k, "numParams": 0,
             "numFields": n, "isUnsafe": False}
            for k, (i, (_, ty, n)) in enumerate(zip(ids, ctors))
        ]
        self.emit(inductive={"types": [t], "ctors": cs, "recs": []})

    def save(self, name, outcome, why):
        path = OUT / f"{name}_{self.fmt}.ndjson"
        path.write_text("\n".join(self.lines) + "\n")
        path.with_suffix(".yaml").write_text(f"outcome: {outcome}\n# {why}\n")


def sort(n):
    return ("sort", n)


def const(n, *us):
    return ("const", n, us)


def app(f, *xs):
    for x in xs:
        f = ("app", f, x)
    return f


def lam(*tys_body):
    e = tys_body[-1]
    for t in reversed(tys_body[:-1]):
        e = ("lam", t, e)
    return e


def pi(*tys_body):
    e = tys_body[-1]
    for t in reversed(tys_body[:-1]):
        e = ("forallE", t, e)
    return e


def lit(n):
    return ("natVal", str(n))


def text(s):
    return ("strVal", s)


NAT, BOOL, PROP = const("Nat"), const("Bool"), sort(0)
TRUE, FALSE, INTRO = const("True"), const("False"), const("True.intro")
BASE = ["Nat", "Bool", "Eq", "True", "False"]


def eq(ty, a, b):
    return app(const("Eq", 1), ty, a, b)


def refl(ty, a):
    return app(const("Eq.refl", 1), ty, a)


def nat_is(zero, succ):
    """A predicate on Nat: one proposition for zero, one for successors."""
    return lam(NAT, app(const("Nat.rec", 1), lam(NAT, PROP), zero, lam(NAT, PROP, succ), 0))


def bool_is(false, true):
    return lam(BOOL, app(const("Bool.rec", 1), lam(BOOL, PROP), false, true, 0))


def prove_false(x, ty, native_true, term, value, h):
    """False from h : term = value, where native_true holds of what the
    kernel computes for term, but not of value."""
    motive = lam(ty, eq(ty, term, 0), app(native_true, 1))
    x.define("bad", FALSE, app(const("Eq.rec", 0, 1), ty, term, motive, INTRO, value, h), "thm")


def forged_op(fmt, op):
    x = Export(fmt, export(fmt, *BASE))
    ty = BOOL if op in ("beq", "ble") else NAT
    if ty == BOOL:
        value, a, b, test = const("Bool.false"), 7, 7, bool_is(FALSE, TRUE)
    elif op == "sub":
        value, a, b, test = app(const("Nat.succ"), const("Nat.zero")), 7, 7, nat_is(TRUE, FALSE)
    else:
        a, b = (7, 1) if op in ("shiftLeft", "shiftRight", "pow") else (7, 9) if op == "mod" else (7, 7)
        if op == "xor":
            b = 2
        value, test = const("Nat.zero"), nat_is(FALSE, TRUE)
    f = const(f"Nat.{op}")
    x.define(f"Nat.{op}", pi(NAT, NAT, ty), lam(NAT, NAT, value))
    x.define("unfolded", pi(NAT, NAT, eq(ty, app(f, 1, 0), value)), lam(NAT, NAT, refl(ty, value)), "thm")
    term = app(f, lit(a), lit(b))
    prove_false(x, ty, test, term, value, app(const("unfolded"), lit(a), lit(b)))
    x.save(f"forged_{op}", "reject", f"False from a Nat.{op} that ignores its arguments")


def renumbered(lines, at, extra):
    """lines with `extra` expression ids freed from id `at` on."""
    def go(r, key=None):
        if isinstance(r, dict):
            return {k: go(v, k) for k, v in r.items()}
        if isinstance(r, list):
            return [go(v, key if key == "rules" else None) for v in r]
        if key in ("ie", "fn", "arg", "type", "body", "value", "struct", "rhs") and isinstance(r, int):
            return r + extra if r >= at else r
        return r
    return [json.dumps(go(json.loads(l)), separators=(",", ":"), ensure_ascii=False) for l in lines]


def forged_pred(fmt):
    """Lean's own Nat.sub over a Nat.pred that is the identity."""
    lines = export(fmt, *BASE, "Nat.sub")
    pred = next(json.loads(l)["in"] for l in lines if '"str":"pred"' in l)
    at = next(i for i, l in enumerate(lines) if '"def"' in l and json.loads(l)["def"]["name"] == pred)
    x = Export(fmt, lines[:at])
    n0 = x.n_expr
    value = x.expr(lam(NAT, 0))
    r = json.loads(lines[at])
    r["def"]["value"] = value
    head = x.lines + [json.dumps(r, separators=(",", ":"))]
    x = Export(fmt, head + renumbered(lines[at + 1:], n0, x.n_expr - n0))
    one = app(const("Nat.succ"), const("Nat.zero"))
    sub = const("Nat.sub")
    x.define("unfolded", pi(NAT, eq(NAT, app(sub, 0, one), 0)), lam(NAT, refl(NAT, 0)), "thm")
    prove_false(x, NAT, nat_is(TRUE, FALSE), app(sub, lit(1), lit(1)), lit(1), app(const("unfolded"), lit(1)))
    x.save("forged_pred", "reject", "False from Lean's own Nat.sub over a Nat.pred that is the identity")


def own_add(fmt):
    """Addition by recursion on the first argument is still addition."""
    for name, n, outcome in ("own_add", 5, "accept"), ("own_add_wrong", 6, "reject"):
        x = Export(fmt, export(fmt, *BASE))
        step = lam(NAT, NAT, app(const("Nat.succ"), 0))
        x.define("Nat.add", pi(NAT, NAT, NAT), lam(NAT, NAT, app(const("Nat.rec", 1), lam(NAT, NAT), 0, step, 1)))
        x.define("t", eq(NAT, app(const("Nat.add"), lit(2), lit(3)), lit(n)), refl(NAT, lit(n)), "thm")
        x.save(name, outcome, f"2 + 3 = {n} with an addition that is not Lean's, but is one")


def native_ops(fmt):
    """Numerals far beyond unfolding: every operation must be native."""
    x = Export(fmt, export(fmt, *BASE, *(f"Nat.{op}" for op in OPS)))
    a, b, k = 3**90 + 12345, 2**100 + 987, 77
    want = {
        "add": a + b, "sub": a - b, "mul": a * b, "gcd": math.gcd(a, b), "mod": a % b, "div": a // b,
        "land": a & b, "lor": a | b, "xor": a ^ b, "pow": a**k, "shiftLeft": a << k, "shiftRight": a >> k,
    }
    for op in OPS:
        arg = lit(k if op in ("pow", "shiftLeft", "shiftRight") else b)
        t = app(const(f"Nat.{op}"), lit(a), arg)
        if op in ("beq", "ble"):
            x.define(f"t_{op}", eq(BOOL, t, const("Bool.false")), refl(BOOL, const("Bool.false")), "thm")
        else:
            x.define(f"t_{op}", eq(NAT, t, lit(want[op])), refl(NAT, lit(want[op])), "thm")
    x.save("native_ops", "accept", "every operation on large numerals, with Lean's own definitions")


def nat_shapes(fmt):
    succ = ("Nat.succ", pi(NAT, NAT), 1)
    zero = ("Nat.zero", NAT, 0)
    for name, ctors, why in (
        ("nat_third_ctor", [zero, succ, ("Nat.more", NAT, 0)], "a Nat with a third constructor"),
        ("nat_binary_succ", [zero, ("Nat.succ", pi(NAT, NAT, NAT), 2)], "a Nat whose succ takes two arguments"),
    ):
        x = Export(fmt, export(fmt, "True")[:1])
        x.inductive("Nat", ctors, rec=True)
        x.define("n", NAT, lit(1))
        x.save(name, "reject", f"a numeral of {why}")
    # without a literal such a type is as good as any other
    x = Export(fmt, export(fmt, "True")[:1])
    x.inductive("Nat", [zero, succ, ("Nat.more", NAT, 0)], rec=True)
    x.define("n", NAT, app(const("Nat.succ"), const("Nat.zero")))
    x.save("nat_no_literal", "accept", "a Nat with a third constructor and no numeral")


def forged_annotation(fmt):
    """The kernel drops `optParam` from the type of a constructor's field, as
    if it were the identity. Here `optParam (Only 0) _` is `Only 5`, for types
    `Only k` of the numbers equal to k."""
    x = Export(fmt, export(fmt, *BASE, "Subtype"))

    def only(k):
        return app(const("Subtype", 1), NAT, lam(NAT, eq(NAT, 0, lit(k))))

    def fst(e):
        return ("proj", "Subtype", 0, e)

    def member(k):
        return app(const("Subtype.mk", 1), NAT, lam(NAT, eq(NAT, 0, lit(k))), lit(k), refl(NAT, lit(k)))

    x.define("optParam", pi(sort(1), 0, sort(1)), lam(sort(1), 0, only(5)))
    field = app(const("optParam"), only(0), member(0))
    box = const("Box")
    x.inductive("Box", [("Box.mk", pi(field, box), 1)], eta=True)
    x.define("get", pi(box, NAT), lam(box, app(const("Box.rec", 1), lam(box, NAT), lam(only(0), fst(0)), 0)))
    zero = pi(box, eq(NAT, app(const("get"), 0), lit(0)))
    motive = lam(box, eq(NAT, app(const("get"), 0), lit(0)))
    x.define("get_zero", zero, lam(box, app(const("Box.rec", 0), motive, lam(only(0), ("proj", "Subtype", 1, 0)), 0)), "thm")
    five = app(const("Box.mk"), member(5))
    prove_false(x, NAT, nat_is(FALSE, TRUE), app(const("get"), five), lit(0), app(const("get_zero"), five))
    x.save("optparam_not_id", "reject", "False from an optParam that is not the identity")


CHAR, STRING, BYTES, BYTE = const("Char"), const("String"), const("ByteArray"), const("UInt8")
CHARS = app(const("List", 0), CHAR)


def with_strings(fmt):
    x = Export(fmt, export(fmt, *BASE, "List", "Array"))
    x.axiom("Char", sort(1))
    x.axiom("Char.ofNat", pi(NAT, CHAR))
    return x


def strings(fmt):
    x = with_strings(fmt)
    x.axiom("String", sort(1))
    x.define("s", STRING, text("a"))
    x.save("str_no_oflist", "reject", "a string literal without String.ofList")
    x = with_strings(fmt)
    x.axiom("String", sort(1))
    x.axiom("String.ofList", pi(NAT, STRING))
    x.define("s", STRING, text("a"))
    x.save("str_oflist_type", "reject", "a string literal whose String.ofList takes a Nat")
    x = with_strings(fmt)
    x.axiom("String", sort(1))
    x.axiom("String.ofList", pi(CHARS, STRING))
    x.define("s", STRING, text("a"))
    x.save("str_opaque", "accept", "a string literal stands for an application of any String.ofList")
    # a constant String.ofList makes all literals equal, but none false
    x = with_strings(fmt)
    x.inductive("String", [("String.mk", STRING, 0), ("String.other", STRING, 0)])
    x.define("String.ofList", pi(CHARS, STRING), lam(CHARS, const("String.mk")))
    is_other = lam(STRING, app(const("String.rec", 1), lam(STRING, PROP), FALSE, TRUE, 0))
    x.define("s", app(is_other, text("a")), INTRO, "thm")
    x.save("str_const_oflist", "reject", "a literal is String.mk here, not String.other")


def list_app(name, *args):
    return app(const(name, 0), *args)


def with_bytes(fmt):
    x = with_strings(fmt)
    x.axiom("UInt8", sort(1))
    x.axiom("UInt8.ofNat", pi(NAT, BYTE))
    x.inductive("ByteArray", [("ByteArray.mk", pi(app(const("Array", 0), BYTE), BYTES), 1)], eta=True)
    return x


EMPTY = app(const("ByteArray.mk"), list_app("Array.mk", BYTE, list_app("List.nil", BYTE)))


def bytes_attacks():
    fmt = "32"
    # `"a".1` is a byte array literal to the 4.38 kernel
    x = with_bytes(fmt)
    is_empty = eq(BYTES, 0, EMPTY)
    x.inductive("String", [("String.mk", pi(BYTES, is_empty, STRING), 2)], eta=True)
    x.define("String.ofList", pi(CHARS, STRING), lam(CHARS, app(const("String.mk"), EMPTY, refl(BYTES, EMPTY))))
    data = ("proj", "Array", 0, ("proj", "ByteArray", 0, 0))
    byte_list = app(const("List", 0), BYTE)
    not_empty = lam(
        BYTES,
        app(const("List.rec", 1, 0), BYTE, lam(byte_list, PROP), FALSE, lam(BYTE, byte_list, PROP, TRUE), data),
    )
    a = text("a")
    prove_false(x, BYTES, not_empty, ("proj", "String", 0, a), EMPTY, ("proj", "String", 1, a))
    x.save("forged_oflist", "reject", "False from a String that can only be empty")

    seven = ("byteArrayVal", "07")
    x = with_bytes(fmt)
    x.define("ByteArray.size", pi(BYTES, NAT), lam(BYTES, const("Nat.zero")))
    f = const("ByteArray.size")
    x.define("unfolded", pi(BYTES, eq(NAT, app(f, 0), const("Nat.zero"))), lam(BYTES, refl(NAT, const("Nat.zero"))), "thm")
    prove_false(x, NAT, nat_is(FALSE, TRUE), app(f, seven), const("Nat.zero"), app(const("unfolded"), seven))
    x.save("forged_bytes_size", "reject", "False from a ByteArray.size that is always 0")

    x = with_bytes(fmt)
    f = const("ByteArray.getAsNat!")
    zero = const("Nat.zero")
    x.define("ByteArray.getAsNat!", pi(BYTES, NAT, NAT), lam(BYTES, NAT, zero))
    x.define("unfolded", pi(BYTES, NAT, eq(NAT, app(f, 1, 0), zero)), lam(BYTES, NAT, refl(NAT, zero)), "thm")
    prove_false(x, NAT, nat_is(FALSE, TRUE), app(f, seven, lit(0)), zero, app(const("unfolded"), seven, lit(0)))
    x.save("forged_bytes_get", "reject", "False from a ByteArray.getAsNat! that is always 0")

    x = with_strings(fmt)
    x.axiom("ByteArray", sort(1))
    x.define("b", BYTES, seven)
    x.save("bytes_axiom", "reject", "a byte array literal of an axiom type")


def main():
    OUT.mkdir(exist_ok=True)
    for fmt in TOOLCHAINS:
        for op in OPS:
            forged_op(fmt, op)
        forged_pred(fmt)
        own_add(fmt)
        native_ops(fmt)
        nat_shapes(fmt)
        forged_annotation(fmt)
        strings(fmt)
    bytes_attacks()
    print(f"{len(list(OUT.glob('*.ndjson')))} tests in {OUT}")


if __name__ == "__main__":
    main()
