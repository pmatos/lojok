"""Checks lojok's arithmetic on natural numbers against given results.

    check FILE      lines `op a b result` in hex; written by scripts/test_nat.py
"""

from std.sys import argv, exit

from lojok.nat import (
    nat_add, nat_cmp, nat_div, nat_gcd, nat_land, nat_lor, nat_mod, nat_mul, nat_pow, nat_shl, nat_shr, nat_small,
    nat_sub, nat_xor, op_wide, op_word,
)

comptime OPS = "+-*^g%/=l&|x<>"
"""The operations in the order of op_word's numbers."""


def op_number(op: UInt8) -> UInt32:
    var ops = OPS.as_bytes()
    for i in range(len(ops)):
        if ops[i] == op:
            return UInt32(i)
    return 99


def wide(v: List[UInt64]) -> UInt128:
    var r = UInt128(0)
    for i in range(len(v)):
        r |= v[i].cast[DType.uint128]() << UInt128(64 * i)
    return r


def parse(s: Span[UInt8, _]) -> List[UInt64]:
    var v = List[UInt64](length=(len(s) + 15) // 16, fill=0)
    for i in range(len(s)):
        var c = UInt64(s[len(s) - 1 - i])
        v[i // 16] |= (c - 48 if c < 58 else c - 87) << UInt64(4 * (i % 16))
    while len(v) > 0 and v[len(v) - 1] == 0:
        _ = v.pop()
    return v^


def main() raises:
    var text: List[UInt8]
    with open(String(argv()[1]), "r") as f:
        text = f.read_bytes()
    var lines = 0
    var wrong = 0
    var words = 0
    var wides = 0
    var at = 0
    while at < len(text):
        var ends = List[Int]()
        var i = at
        while text[i] != 10:
            if text[i] == 32:
                ends.append(i)
            i += 1
        lines += 1
        var op = text[at]
        var a = parse(Span(text)[ends[0] + 1 : ends[1]])
        var b = parse(Span(text)[ends[1] + 1 : ends[2]])
        var want = parse(Span(text)[ends[2] + 1 : i])
        var got: List[UInt64]
        if op == UInt8(ord("*")):
            got = nat_mul(a, b)
        elif op == UInt8(ord("/")):
            got = nat_div(a, b)
        elif op == UInt8(ord("%")):
            got = nat_mod(a, b)
        elif op == UInt8(ord("g")):
            got = nat_gcd(a, b)
        elif op == UInt8(ord("+")):
            got = nat_add(a, b)
        elif op == UInt8(ord("-")):
            got = nat_sub(a, b)
        elif op == UInt8(ord("&")):
            got = nat_land(a, b)
        elif op == UInt8(ord("|")):
            got = nat_lor(a, b)
        elif op == UInt8(ord("x")):
            got = nat_xor(a, b)
        elif op == UInt8(ord("<")):
            got = nat_shl(a, b[0] if len(b) > 0 else 0)
        elif op == UInt8(ord(">")):
            got = nat_shr(a, b)
        elif op == UInt8(ord("=")):
            got = nat_small(UInt64(1) if nat_cmp(a, b) == 0 else 0)
        elif op == UInt8(ord("l")):
            got = nat_small(UInt64(1) if nat_cmp(a, b) <= 0 else 0)
        else:
            got = nat_pow(a, b[0] if len(b) > 0 else 0)
        var ok = nat_cmp(got, want) == 0
        # The versions for one and two limbs may leave an operation to the
        # general code, but not when it is known to be theirs.
        var fits = len(want) <= 1
        if len(a) <= 1 and len(b) <= 1:
            var r = UInt64(0)
            var done = op_word(op_number(op), a[0] if len(a) > 0 else 0, b[0] if len(b) > 0 else 0, r)
            words += 1 if done else 0
            ok = ok and done == fits and (not done or UInt128(r) == wide(want))
        if len(a) <= 2 and len(b) <= 2:
            var r = UInt128(0)
            if op_wide(op_number(op), wide(a), wide(b), r):
                wides += 1
                ok = ok and len(want) <= 2 and r == wide(want)
        if not ok:
            wrong += 1
            if wrong <= 10:
                print("wrong: line", lines, "op", chr(Int(op)), "limbs", len(a), len(b))
        at = i + 1
    print(lines - wrong, "of", lines, "results are right,", words, "also in one register and", wides, "in two")
    if wrong > 0 or lines == 0:
        exit(1)
