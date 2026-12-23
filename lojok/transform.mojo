"""Products of large numbers by number-theoretic transforms.

The 64-bit limbs are the coefficients of two polynomials. Their product is
computed modulo three primes below 2^49.5, whose product exceeds every
coefficient, and carried into limbs.

Residues are whole numbers in Float64 vectors. The error of a rounded
product is itself a Float64, given exactly by a fused multiply-add, so
`_Mod.mul` is exact: it returns some whole number congruent to a * w, and
which one does not matter as long as all values stay below 2^53. Each
function states the bounds it needs and keeps, in multiples of the prime.
With |w| <= 1/2, |mul(a, w)| <= 1/2 + 0.133 |a|: the quotient is off by
three roundings of at most |a| 2^48.5 each, and by 1/2 for its own.

The transform follows the factorisation x^2m - c^2 = (x^m - c)(x^m + c) from
x^n - 1 down to polynomials of one vector, which are multiplied directly.
Block s of any level is a residue modulo x^2m - c(s)^2, and splits with the
factor c(s), whatever the level; c(0) = 1, and c(s + 2^i) = c(s) r_i, where
r_i has order 2^(i+2).
"""

from std.math import round
from std.memory import Layout, alloc, bitcast, dealloc
from std.sys import simd_width_of

comptime W = simd_width_of[DType.float64]()
comptime V = SIMD[DType.float64, W]
comptime Limbs = Pointer[UInt64, MutUntrackedOrigin]
comptime Reals = Pointer[Float64, MutUntrackedOrigin]

comptime P1 = UInt64(796131453829121)
comptime P2 = UInt64(796131399303169)
comptime P3 = UInt64(796131235725313)
"""Primes with 2^22 dividing p - 1."""
comptime ROOT_BITS = 22
comptime MAX_PRODUCT = 1 << 21
"""Limbs of the largest product. The smaller factor then has at most 2^20
limbs, and p1 p2 p3 > 2^20 (2^64 - 1)^2."""
comptime TWO_32 = Float64(1 << 32)
comptime TWO_52 = Float64(1 << 52)
comptime IN_CACHE = 12
"""Transforms of more than 2^IN_CACHE residues recurse."""


def _mul_mod(a: UInt64, b: UInt64, p: UInt64) -> UInt64:
    """a * b mod p for a, b < p < 2^50, by doubling. For constants only."""
    var r = UInt64(0)
    for i in range(49, -1, -1):
        r = (r << 1) % p
        if (b >> UInt64(i)) & 1:
            r = (r + a) % p
    return r


def _pow_mod(a: UInt64, k: UInt64, p: UInt64) -> UInt64:
    var r = UInt64(1)
    for i in range(49, -1, -1):
        r = _mul_mod(r, r, p)
        if (k >> UInt64(i)) & 1:
            r = _mul_mod(r, a, p)
    return r


def _balanced(a: UInt64, p: UInt64) -> Float64:
    return Float64(Int(a) - Int(p)) if a > p // 2 else Float64(Int(a))


def _inverse(a: UInt64, p: UInt64) -> Float64:
    """1 / a modulo p, in balanced form."""
    return _balanced(_pow_mod(a % p, p - 2, p), p)


def _roots(p: UInt64, inverse: Bool) -> Array[Float64, ROOT_BITS - 1]:
    """r_i of order 2^(i+2), with r_(i+1)^2 = r_i, or their inverses."""
    # Any quadratic non-residue gives a root of order 2^ROOT_BITS.
    var g = UInt64(2)
    while _pow_mod(g, (p - 1) // 2, p) == 1:
        g += 1
    var r = _pow_mod(g, (p - 1) >> ROOT_BITS, p)
    if inverse:
        r = _pow_mod(r, p - 2, p)
    var out = Array[Float64, ROOT_BITS - 1](fill=0)
    for i in range(ROOT_BITS - 2, -1, -1):
        out[i] = _balanced(r, p)
        r = _mul_mod(r, r, p)
    return out^


struct _Mod[PRIME: UInt64]:
    comptime P = Float64(Int(Self.PRIME))
    comptime INV = 1.0 / Self.P
    comptime I = _roots(Self.PRIME, False)[0]
    comptime I_INVERSE = _roots(Self.PRIME, True)[0]
    comptime HALF = _inverse(2, Self.PRIME)

    @staticmethod
    @inline(.always)
    def reduce[n: SIMDLength, //](a: SIMD[DType.float64, n]) -> SIMD[DType.float64, n]:
        """a modulo P, at most 1/2 P and a rounding error in size."""
        return (-round(a * Self.INV)).fma(Self.P, a)

    @staticmethod
    @inline(.always)
    def mul[n: SIMDLength, //](a: SIMD[DType.float64, n], w: SIMD[DType.float64, n]) -> SIMD[DType.float64, n]:
        """a * w modulo P, for |a| < 9 P and |w| <= P / 2 or the reverse."""
        var h = a * w
        var l = a.fma(w, -h)
        return (-round(h * Self.INV)).fma(Self.P, h) + l

    @staticmethod
    @inline(.always)
    def canonical(a: V) -> V:
        """a modulo P, in [0, P)."""
        var r = Self.reduce(a)
        return r.lt(0).select(r + Self.P, r)


@inline(.always)
def _at(x: Reals, i: Int) -> V:
    return x.unsafe_offset(i).unsafe_load[width=W]()


@inline(.always)
def _put(x: Reals, i: Int, v: V):
    x.unsafe_offset(i).unsafe_store(v)


def _table[P: UInt64, inverse: Bool](t: Reals, bits: Int):
    """t[0..2^bits) = c(s), or 1 / c(s)."""
    var roots = materialize[_roots(P, inverse)]()
    t[] = 1
    for i in range(bits):
        var n = 1 << i
        var hi = t.unsafe_offset(n)
        if n < W:
            for j in range(n):
                hi[unsafe_offset=j] = _Mod[P].mul(t[unsafe_offset=j], roots[i])
        else:
            var r = V(roots[i])
            for j in range(0, n, W):
                _put(hi, j, _Mod[P].mul(_at(t, j), r))


# Forward: in and out |x| <= 2.2 P. A radix-4 step costs one reduction.


@inline(.always)
def _split_4[P: UInt64](x: Reals, q: Int, c: Reals, s: Int):
    """Block s, of 4q residues, into blocks 4s .. 4s + 3."""
    comptime M = _Mod[P]
    var c1 = V(c[unsafe_offset=s])
    var c2 = V(c[unsafe_offset=2 * s])
    var c3 = V(c[unsafe_offset=2 * s + 1])
    var x1 = x.unsafe_offset(q)
    var x2 = x.unsafe_offset(2 * q)
    var x3 = x.unsafe_offset(3 * q)
    for i in range(0, q, W):
        var a0 = M.reduce(_at(x, i))
        var a1 = _at(x1, i)
        var a2 = M.mul(_at(x2, i), c1)
        var a3 = M.mul(_at(x3, i), c1)
        var b0 = a0 + a2
        var b1 = M.mul(a1 + a3, c2)  # |a1 + a3| <= 3
        var b2 = a0 - a2
        var b3 = M.mul(a1 - a3, c3)
        _put(x, i, b0 + b1)
        _put(x1, i, b0 - b1)
        _put(x2, i, b2 + b3)
        _put(x3, i, b2 - b3)


def _forward[P: UInt64](x: Reals, bits: Int, c: Reals, s: Int):
    """Splits block s, of 2^bits residues, down to blocks of W."""
    if bits > IN_CACHE:
        var q = 1 << (bits - 2)
        _split_4[P](x, q, c, s)
        for k in range(4):
            _forward[P](x.unsafe_offset(k * q), bits - 2, c, 4 * s + k)
        return
    var size = 1 << bits
    var first = s
    var blocks = 1
    while size >= 4 * W:
        for k in range(blocks):
            _split_4[P](x.unsafe_offset(k * size), size // 4, c, first + k)
        size //= 4
        blocks *= 4
        first *= 4
    if size == 2 * W:
        for k in range(blocks):
            var y = x.unsafe_offset(k * size)
            var a = _Mod[P].reduce(_at(y, 0))
            var b = _Mod[P].mul(_at(y, W), V(c[unsafe_offset=first + k]))
            _put(y, 0, a + b)
            _put(y, W, a - b)


# Backward: in and out |x| <= 2.14 P. Leaves out the factor 1/2 per level.


@inline(.always)
def _join_4[P: UInt64](x: Reals, q: Int, d: Reals, s: Int):
    """Undoes _split_4; d has the inverses."""
    comptime M = _Mod[P]
    var d1 = V(d[unsafe_offset=s])
    var d2 = V(d[unsafe_offset=2 * s])
    var d3 = V(d[unsafe_offset=2 * s + 1])
    var x1 = x.unsafe_offset(q)
    var x2 = x.unsafe_offset(2 * q)
    var x3 = x.unsafe_offset(3 * q)
    for i in range(0, q, W):
        var a0 = _at(x, i)
        var a1 = _at(x1, i)
        var a2 = _at(x2, i)
        var a3 = _at(x3, i)
        var b0 = a0 + a1
        var b1 = M.mul(a0 - a1, d2)
        var b2 = a2 + a3
        var b3 = M.mul(a2 - a3, d3)
        _put(x, i, M.reduce(b0 + b2))  # |b0 + b2| <= 8.6
        _put(x1, i, b1 + b3)
        _put(x2, i, M.mul(b0 - b2, d1))
        _put(x3, i, M.mul(b1 - b3, d1))


def _backward[P: UInt64](x: Reals, bits: Int, d: Reals, s: Int):
    """Undoes _forward, times 2 per level."""
    if bits > IN_CACHE:
        var q = 1 << (bits - 2)
        for k in range(4):
            _backward[P](x.unsafe_offset(k * q), bits - 2, d, 4 * s + k)
        _join_4[P](x, q, d, s)
        return
    var size = W
    var blocks = (1 << bits) // W
    var first = s * blocks
    if _levels(bits) & 1:
        size *= 2
        blocks //= 2
        first //= 2
        for k in range(blocks):
            var y = x.unsafe_offset(k * size)
            var a = _at(y, 0)
            var b = _at(y, W)
            _put(y, 0, a + b)
            _put(y, W, _Mod[P].mul(a - b, V(d[unsafe_offset=first + k])))
    while blocks > 1:
        size *= 4
        blocks //= 4
        first //= 4
        for k in range(blocks):
            _join_4[P](x.unsafe_offset(k * size), size // 4, d, first + k)


def _levels(bits: Int) -> Int:
    """How often a block of 2^bits residues splits."""
    var n = 0
    while (W << n) < (1 << bits):
        n += 1
    return n


def _multiply[P: UInt64](x: Reals, y: Reals, n: Int, c: Reals):
    """x = x * y on the leaves: block k is modulo x^W - t, where t is
    c(k / 2) for even k and -c(k / 2) for odd k. Leaves |x| <= 0.51 P."""
    comptime M = _Mod[P]
    for k in range(n // W):
        var t = c[unsafe_offset=k // 2]
        var a = M.reduce(_at(x, k * W))
        var b = M.reduce(_at(y, k * W))
        # x^i b modulo x^W - t is a window of t b, b.
        var wide = M.mul(b, V(-t if k & 1 else t)).join(b)
        var sum = V(0)
        comptime for i in range(W):
            sum += M.mul(wide.slice[W, offset=W - i](), V(a[i]))
        _put(x, k * W, M.reduce(sum))


def _load[P: UInt64](x: Reals, a: Limbs, an: Int, n: Int):
    """x[0..n) = the limbs of a modulo P, then zeros; |x| <= 0.51 P."""
    comptime LOW = SIMD[DType.uint64, W](0xFFFF_FFFF)
    # A whole number below 2^52 in the low bits of the Float64 2^52.
    comptime TAG = SIMD[DType.uint64, W](0x4330_0000_0000_0000)
    var i = 0
    while i + W <= an:
        var v = a.unsafe_offset(i).unsafe_load[width=W]()
        var hi = bitcast[DType.float64, W]((v >> 32) | TAG) - TWO_52
        var lo = bitcast[DType.float64, W]((v & LOW) | TAG) - TWO_52
        _put(x, i, _Mod[P].reduce(hi * TWO_32) + lo)
        i += W
    while i < an:
        var v = a[unsafe_offset=i]
        x[unsafe_offset=i] = _Mod[P].reduce(Float64(Int(v >> 32)) * TWO_32) + Float64(Int(v & 0xFFFF_FFFF))
        i += 1
    while i < n:
        x[unsafe_offset=i] = 0
        i += 1


def _split_3[P: UInt64](x: Reals, m: Int):
    """3m residues of a polynomial f to f mod x^2m - 1 and f mod x^m - i,
    which is block 2 of its level."""
    for j in range(0, m, W):
        var f0 = _at(x, j)
        var f1 = _at(x, j + m)
        var f2 = _at(x, j + 2 * m)
        _put(x, j, f0 + f2)
        _put(x, j + 2 * m, f0 - f2 + _Mod[P].mul(f1, V(_Mod[P].I)))


def _join_3[P: UInt64](x: Reals, m: Int):
    """Undoes _split_3: f = g + (x^2m - 1) h, where g is the first part, and
    modulo x^m - i that is g - 2h."""
    comptime M = _Mod[P]
    for j in range(0, m, W):
        var g0 = _at(x, j)
        var g1 = _at(x, j + m)
        var e = _at(x, j + 2 * m)
        var h = M.mul(g0 - e + M.mul(g1, V(M.I)), V(M.HALF))
        _put(x, j, g0 - h)
        _put(x, j + 2 * m, h)


def _convolve[P: UInt64](x: Reals, a: Limbs, an: Int, b: Limbs, bn: Int, bits: Int, three: Bool, w: Reals):
    """x[0..n) = the product's coefficients modulo P, |x| <= 1.2 P, where n
    is 2^bits, or 3/4 of it if `three`. The product has degree below n. b is
    not read if bn is 0: then the product is a * a. w has room for n + 2^bits
    residues."""
    var full = 1 << bits
    var n = full // 4 * 3 if three else full
    var y = w
    var c = w.unsafe_offset(n)
    var d = c.unsafe_offset(full // 2)
    var table = _levels(bits) - 1
    _table[P, False](c, table)
    _table[P, True](d, table)

    @inline(.always)
    def transform(f: Reals) {imm}:
        if three:
            _split_3[P](f, n // 3)
            _forward[P](f, bits - 1, c, 0)
            _forward[P](f.unsafe_offset(full // 2), bits - 2, c, 2)
        else:
            _forward[P](f, bits, c, 0)

    _load[P](x, a, an, n)
    transform(x)
    if bn > 0:
        _load[P](y, b, bn, n)
        transform(y)
        _multiply[P](x, y, n, c)
    else:
        _multiply[P](x, x, n, c)

    def scale(f: Reals, k: Int, levels: Int) {imm}:
        var s = Float64(1)
        for _ in range(levels):
            s = _Mod[P].mul(s, Float64(_Mod[P].HALF))
        for j in range(0, k, W):
            _put(f, j, _Mod[P].mul(_at(f, j), V(s)))

    if three:
        _backward[P](x, bits - 1, d, 0)
        _backward[P](x.unsafe_offset(full // 2), bits - 2, d, 2)
        scale(x, full // 2, _levels(bits - 1))
        scale(x.unsafe_offset(full // 2), full // 4, _levels(bits - 2))
        _join_3[P](x, n // 3)
    else:
        _backward[P](x, bits, d, 0)
        scale(x, n, _levels(bits))


def mul_transform(r: Limbs, a: Limbs, an: Int, b: Limbs, bn: Int):
    """r[0..an+bn) = a * b, or a[0..an) squared in r[0..2an) if bn is 0.
    The product has at most MAX_PRODUCT limbs. r does not overlap a or b."""
    var rn = an + (bn if bn > 0 else an)
    # Blocks of at least 4W residues, so that every split has whole vectors.
    var bits = 0
    while (1 << bits) < max(rn - 1, 16 * W):
        bits += 1
    var full = 1 << bits
    var three = rn - 1 <= full // 4 * 3
    var n = full // 4 * 3 if three else full
    var buf = alloc(Layout[Float64](length=4 * n + full))
    var x1 = Reals(unsafe_from_address=Int(buf.unsafe_ptr()))
    var x2 = x1.unsafe_offset(n)
    var x3 = x2.unsafe_offset(n)
    var w = x3.unsafe_offset(n)
    _convolve[P1](x1, a, an, b, bn, bits, three, w)
    _convolve[P2](x2, a, an, b, bn, bits, three, w)
    _convolve[P3](x3, a, an, b, bn, bits, three, w)
    # Garner: the coefficient is v1 + p1 (v2 + p2 v3), with each v below its
    # prime.
    comptime I12 = _inverse(P1, P2)
    comptime I13 = _inverse(P1, P3)
    comptime I23 = _inverse(P2, P3)
    comptime MASK = SIMD[DType.uint64, W]((1 << 52) - 1)
    var carry = UInt128(0)
    var i = 0
    while i < rn:
        var u1 = SIMD[DType.uint64, W](0)
        var u2 = SIMD[DType.uint64, W](0)
        var u3 = SIMD[DType.uint64, W](0)
        if i < n:
            var v1 = _Mod[P1].canonical(_at(x1, i))
            var v2 = _Mod[P2].canonical(_Mod[P2].mul(_at(x2, i) - v1, V(I12)))
            var v3 = _Mod[P3].mul(_at(x3, i) - v1, V(I13)) - v2
            v3 = _Mod[P3].canonical(_Mod[P3].mul(v3, V(I23)))
            u1 = bitcast[DType.uint64, W](v1 + TWO_52) & MASK
            u2 = bitcast[DType.uint64, W](v2 + TWO_52) & MASK
            u3 = bitcast[DType.uint64, W](v3 + TWO_52) & MASK
        for k in range(min(W, rn - i)):
            var t = _wide(u3[k], P2) + _u128(u2[k])  # below 2^99
            carry += _wide(_low(t), P1) + _u128(u1[k])
            r[unsafe_offset=i + k] = _low(carry)
            carry = (carry >> 64) + _wide(_low(t >> 64), P1)
        i += W
    dealloc(buf^)


@inline(.always)
def _u128(x: UInt64) -> UInt128:
    return x.cast[DType.uint128]()


@inline(.always)
def _wide(a: UInt64, b: UInt64) -> UInt128:
    return _u128(a) * _u128(b)


@inline(.always)
def _low(x: UInt128) -> UInt64:
    return x.cast[DType.uint64]()
