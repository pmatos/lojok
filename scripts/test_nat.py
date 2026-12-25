#!/usr/bin/env python3
"""Check lojok's arithmetic on natural numbers against Python's.

    scripts/test_nat.py [--seed N] [--rounds N]

A wrong digit in lojok/nat.mojo, lojok/bignum.mojo or lojok/transform.mojo
can make lojok accept a wrong proof. Random numbers rarely reach the carries and quotient
corrections where such code goes wrong, so most of the operands here are
built from limbs at the ends of their range, and most dividends are a
multiple of the divisor give or take a little. Sizes surround the thresholds
between algorithms. The numbers depend only on the seed.
"""

import argparse
import itertools
import math
import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
B = 1 << 64
ENDS = [0, 1, 2, B - 1, B - 2, B >> 1, (B >> 1) - 1, (B >> 1) + 1, (1 << 32) - 1, 1 << 32, B - (1 << 32)]
SMALL = [1, 1, 2, 2, 2, 3, 3, 4, 5, 6, 7, 8, 9, 13, 17]
# Around each threshold in bignum.mojo, and transform sizes with their
# three-quarter steps.
MEDIUM = [31, 32, 33, 63, 64, 65, 87, 88, 89, 96, 97, 111, 112, 113, 127, 128, 129, 130, 192, 193, 255, 256, 257, 300]
LARGE = [512, 700, 1025, 1536, 3000, 4100, 9000]


def number(rng, n):
    """A number of n limbs."""
    kind = rng.randrange(7)
    if kind == 0:
        limbs = [rng.randrange(B) for _ in range(n)]
    elif kind == 1:
        limbs = [rng.choice((0, B - 1)) for _ in range(n)]
    elif kind == 2:
        limbs = [B - 1] * n
    elif kind == 3:
        limbs = [rng.choice(ENDS) for _ in range(n)]
    elif kind == 4:
        limbs = [0] * (n - 1) + [rng.choice(ENDS[1:])]
    elif kind == 5:  # long runs
        limbs = []
        while len(limbs) < n:
            limbs += [rng.choice(ENDS)] * rng.randint(1, max(1, n // 3))
    else:
        limbs = [rng.choice(ENDS) if rng.random() < 0.8 else rng.randrange(B) for _ in range(n)]
    limbs = limbs[:n]
    limbs[-1] = limbs[-1] or rng.choice(ENDS[1:])
    return int.from_bytes(b"".join(x.to_bytes(8, "little") for x in limbs), "little")


def divisions(rng, a, b):
    yield a, b
    yield a * b, b
    yield a * b - 1, b
    yield a * b + b - 1, b
    yield a * b + rng.randrange(b), b
    # The leading limbs of the dividend equal the divisor's.
    k = 64 * rng.randint(1, max(1, a.bit_length() // 64))
    yield (b << k) - 1, b
    yield max((b << k) - number(rng, 1), 0), b
    yield ((b >> (b.bit_length() // 2)) << (b.bit_length() // 2 + k)) - 1, b


def sums(rng, rounds):
    """Additions and subtractions, many with a carry through every limb."""
    for _ in range(rounds * 500):
        a, b = number(rng, rng.choice(SMALL)), number(rng, rng.choice(SMALL))
        top = 1 << 64 * rng.randint(1, 17)
        for x, y in ((a, b), (b, a), (a, 0), (0, a), (a, a), (a, a + 1), (a + 1, a), (top - 1, a), (a, max(top - a, 0)), (a, max(top - a - 1, 0))):
            yield "+", x, y, x + y
            yield "-", x, y, max(x - y, 0)
            yield "-", x + y, y, x
    # A carry or borrow that stops at each limb in turn, with limbs above it
    # that are only copied.
    for n in range(1, 45):
        for k in range(n + 1):
            b = number(rng, rng.randint(1, min(3, n)))
            low = 1 << 64 * k
            high = number(rng, n - k) if k < n else 0
            for x, y in ((high * low + low - 1, b), (high * low + low - 1, 1), (high * low + max(low - b, 0), b)):
                yield "+", x, y, x + y
                yield "-", x + y, y, x
            yield "-", high * low, 1, max(high * low - 1, 0)
            yield "-", high * low, b, max(high * low - b, 0)


def bits(rng, rounds):
    """Bitwise operations, shifts and comparisons."""
    for _ in range(rounds * 1500):
        n = rng.choice(SMALL)
        a, b = number(rng, n), number(rng, rng.choice((n, n, rng.choice(SMALL))))
        ones = (1 << rng.randint(0, 64 * 18)) - 1
        for x, y in ((a, b), (a, ones), (ones, b), (a, 0), (0, b), (a, a), (a, a + 1), (a + 1, a), (0, 0)):
            yield "&", x, y, x & y
            yield "|", x, y, x | y
            yield "x", x, y, x ^ y
            yield "=", x, y, int(x == y)
            yield "l", x, y, int(x <= y)
        k = rng.choice((0, 1, 63, 64, 65, 127, 128, 129, rng.randint(0, 1300), a.bit_length(), max(a.bit_length() - 1, 0)))
        for x in (a, 0, 1, ones):
            yield "<", x, k, x << k
            yield ">", x, k, x >> k
            yield ">", x << k, k, x
        yield ">", a, B + 1, 0


def small(rng, rounds):
    """What fits one or two registers, around the ends of their range."""
    ops = {
        "+": lambda x, y: x + y, "-": lambda x, y: max(x - y, 0), "*": lambda x, y: x * y,
        "/": lambda x, y: x // y if y else 0, "%": lambda x, y: x % y if y else x, "g": math.gcd,
        "&": lambda x, y: x & y, "|": lambda x, y: x | y, "x": lambda x, y: x ^ y,
        "=": lambda x, y: int(x == y), "l": lambda x, y: int(x <= y),
    }
    ends = sorted({0} | {max((1 << k) + d, 0) for k in (0, 1, 31, 32, 33, 63, 64, 65, 96, 127, 128) for d in (-1, 0, 1)})
    values = ends + [rng.randrange(1 << rng.randint(1, 128)) for _ in range(rounds * 20)]
    for x, y in itertools.product(values, repeat=2):
        for op, f in ops.items():
            yield op, x, y, f(x, y)
    for x in values:
        for k in range(0, 131):
            yield "<", x, k, x << k
            yield ">", x, k, x >> k
    for x in range(0, 40):
        for k in range(0, 70):
            yield "^", x, k, x**k


def cases(rng, rounds):
    def pair(sizes):
        return number(rng, rng.choice(sizes)), number(rng, rng.choice(sizes))

    for sizes, count, gcds in ((SMALL, 300, True), (SMALL + MEDIUM, 8, True), (MEDIUM, 8, True), (LARGE, 4, False)):
        for _ in range(rounds * count):
            a, b = pair(sizes)
            yield "*", a, b, a * b
            yield "*", b, a, a * b
            yield "^", a, 2, a * a
            yield "*", a, a, a * a
            for x, y in divisions(rng, a, b):
                yield "/", x, y, x // y
                yield "%", x, y, x % y
            if gcds:
                c = number(rng, rng.choice(SMALL))
                yield "g", a, b, math.gcd(a, b)
                yield "g", a * c, b * c, math.gcd(a, b) * c
                # Quotients of one: the slowest case, and the largest cofactors.
                x, y = a, a + max(b % a, 1)
                yield "g", x, y, math.gcd(x, y)
                k = rng.randint(1, max(1, 400 * 64 // a.bit_length()))
                yield "^", a, k, a**k
                small = rng.choice((2, 3, 6, 7, 10, 12, 1 << 20, 3 << 40, B - 1))
                k = rng.randint(0, 3000)
                yield "^", small, k, small**k
    for a in (0, 1):
        for b in (0, 1, 5, B, B * B - 1):
            yield "*", a, b, a * b
            yield "g", a, b, math.gcd(a, b)
            yield "/", a, b, a // b if b else 0
            yield "%", a, b, a % b if b else a
            yield "/", b, a, b // a if a else 0
            yield "^", b, a, b**a
    fib = [1, 1]
    while fib[-1].bit_length() < 64 * 40:
        fib.append(fib[-1] + fib[-2])
    for i in range(50, len(fib), 7):
        yield "g", fib[i], fib[i - 1], 1
    yield "*", (1 << 64 * 40000) - 1, (1 << 64 * 30000) - 1, ((1 << 64 * 40000) - 1) * ((1 << 64 * 30000) - 1)
    # The largest product of one transform, and one whose coefficients would be
    # too large for the three primes.
    for n, m in ((1 << 20, 1 << 20), (3 << 19, 3 << 19)):
        x, y = (1 << 64 * n) - 1, (1 << 64 * m) - 1
        yield "*", x, y, (1 << 64 * (n + m)) - (1 << 64 * n) - (1 << 64 * m) + 1
        yield "^", x, 2, (1 << 128 * n) - (1 << (64 * n + 1)) + 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--rounds", type=int, default=2)
    args = ap.parse_args()
    checker = ROOT / "build" / "check_nat"
    subprocess.run([ROOT / "scripts" / "build.sh", checker, "tests/nat/check.mojo"], check=True)
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
        for op, a, b, r in itertools.chain(
            cases(random.Random(args.seed), args.rounds), sums(random.Random(args.seed), args.rounds),
            bits(random.Random(args.seed), args.rounds), small(random.Random(args.seed), args.rounds),
        ):
            f.write(f"{op} {a:x} {b:x} {r:x}\n")
        f.flush()
        sys.exit(subprocess.run([checker, f.name]).returncode)


if __name__ == "__main__":
    main()
