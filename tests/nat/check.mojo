"""Checks lojok's arithmetic on natural numbers against given results.

    check FILE      lines `op a b result` in hex; written by scripts/test_nat.py
"""

from std.sys import argv, exit

from lojok.nat import nat_add, nat_cmp, nat_div, nat_gcd, nat_mod, nat_mul, nat_pow, nat_sub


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
        else:
            got = nat_pow(a, b[0] if len(b) > 0 else 0)
        if nat_cmp(got, want) != 0:
            wrong += 1
            if wrong <= 10:
                print("wrong: line", lines, "op", chr(Int(op)), "limbs", len(a), len(b))
        at = i + 1
    print(lines - wrong, "of", lines, "results are right")
    if wrong > 0 or lines == 0:
        exit(1)
