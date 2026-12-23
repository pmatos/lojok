"""Multiplication, division, gcd and powers of large natural numbers.

Numbers are little-endian 64-bit limbs. The functions on `Limbs` pointers
state the lengths they read and write; the ones on lists, at the end, are
the interface. They take and return values with no leading zero limb.

- Multiplication: schoolbook, then Karatsuba, then transform.mojo.
- Division: schoolbook with a 3-by-2 limb reciprocal (Moeller and Granlund,
  "Improved division by invariant integers"), then Burnikel and Ziegler's
  recursive division.
- Gcd: Lehmer's algorithm.

A wrong digit here can make lojok accept a wrong proof. scripts/test_nat.py
checks every branch against Python's integers.
"""

from std.bit import count_leading_zeros, count_trailing_zeros
from std.memory import Layout, alloc, dealloc

from lojok.transform import Limbs, MAX_PRODUCT, mul_transform

comptime ONES = ~UInt64(0)

comptime KARATSUBA_MUL = 32
comptime KARATSUBA_SQR = 112
"""Limbs from which one Karatsuba step beats the schoolbook method."""
comptime SQUARE = 8
"""Limbs from which a product of equal factors is computed as a square."""
comptime TRANSFORM_MUL = 88
comptime TRANSFORM_SQR = 112
"""Limbs of the smaller factor from which transforms win. Squares skip
Karatsuba, except those too large for one transform."""
comptime RECURSIVE_DIV = 128
"""Limbs of divisor and quotient from which recursive division is used."""


@inline(.always)
def _limbs(v: List[UInt64]) -> Limbs:
    return Limbs(unsafe_from_address=Int(v.unsafe_ptr()))


@inline(.always)
def _lo(x: UInt128) -> UInt64:
    return x.cast[DType.uint64]()


@inline(.always)
def _hi(x: UInt128) -> UInt64:
    return (x >> 64).cast[DType.uint64]()


@inline(.always)
def _u128(x: UInt64) -> UInt128:
    return x.cast[DType.uint128]()


@inline(.always)
def _pair(hi: UInt64, lo: UInt64) -> UInt128:
    return (_u128(hi) << 64) | _u128(lo)


# Linear-time operations


def _copy(r: Limbs, a: Limbs, n: Int):
    for i in range(n):
        r[unsafe_offset=i] = a[unsafe_offset=i]


def _zero(r: Limbs, n: Int):
    for i in range(n):
        r[unsafe_offset=i] = 0


def _cmp(a: Limbs, b: Limbs, n: Int) -> Int:
    var i = n
    while i > 0:
        i -= 1
        if a[unsafe_offset=i] != b[unsafe_offset=i]:
            return -1 if a[unsafe_offset=i] < b[unsafe_offset=i] else 1
    return 0


def _add_n(r: Limbs, a: Limbs, b: Limbs, n: Int) -> UInt64:
    """r[0..n) = a + b; returns the carry."""
    var c = UInt128(0)
    for i in range(n):
        c += _u128(a[unsafe_offset=i]) + _u128(b[unsafe_offset=i])
        r[unsafe_offset=i] = _lo(c)
        c >>= 64
    return _lo(c)


def _sub_n(r: Limbs, a: Limbs, b: Limbs, n: Int) -> UInt64:
    """r[0..n) = a - b; returns the borrow."""
    var c = UInt64(0)
    for i in range(n):
        var t = _u128(a[unsafe_offset=i]) - _u128(b[unsafe_offset=i]) - _u128(c)
        r[unsafe_offset=i] = _lo(t)
        c = _hi(t) & 1
    return c


def _add_1(r: Limbs, n: Int, b: UInt64) -> UInt64:
    """r[0..n) += b; returns the carry."""
    var c = b
    var i = 0
    while c != 0 and i < n:
        var s = r[unsafe_offset=i] + c
        c = 1 if s < c else 0
        r[unsafe_offset=i] = s
        i += 1
    return c


def _sub_1(r: Limbs, n: Int, b: UInt64) -> UInt64:
    """r[0..n) -= b; returns the borrow."""
    var c = b
    var i = 0
    while c != 0 and i < n:
        var x = r[unsafe_offset=i]
        r[unsafe_offset=i] = x - c
        c = 1 if x < c else 0
        i += 1
    return c


def _add_to(r: Limbs, rn: Int, a: Limbs, an: Int):
    """r[0..rn) += a[0..an), where an <= rn and the sum fits."""
    var c = _add_n(r, r, a, an)
    _ = _add_1(r.unsafe_offset(an), rn - an, c)


def _shl(r: Limbs, a: Limbs, n: Int, k: UInt64) -> UInt64:
    """r[0..n) = a << k for k < 64; returns the bits shifted out."""
    if k == 0:
        _copy(r, a, n)
        return 0
    var c = UInt64(0)
    for i in range(n):
        var x = a[unsafe_offset=i]
        r[unsafe_offset=i] = (x << k) | c
        c = x >> (64 - k)
    return c


def _shr(r: Limbs, a: Limbs, n: Int, k: UInt64):
    """r[0..n) = a >> k for k < 64. r may be a."""
    if k == 0:
        _copy(r, a, n)
        return
    for i in range(n - 1):
        r[unsafe_offset=i] = (a[unsafe_offset=i] >> k) | (a[unsafe_offset=i + 1] << (64 - k))
    r[unsafe_offset=n - 1] = a[unsafe_offset=n - 1] >> k


@inline(.always)
def _mul_1_step[op: Int](r: Limbs, a: Limbs, b: UInt64, i: Int, mut c: UInt64):
    var t = _u128(a[unsafe_offset=i]) * _u128(b) + _u128(c)
    comptime if op == 0:
        r[unsafe_offset=i] = _lo(t)
        c = _hi(t)
    elif op > 0:
        t += _u128(r[unsafe_offset=i])
        r[unsafe_offset=i] = _lo(t)
        c = _hi(t)
    else:
        var x = r[unsafe_offset=i]
        r[unsafe_offset=i] = x - _lo(t)
        c = _hi(t) + UInt64(Int(x < _lo(t)))


@inline(.always)
def _mul_1_loop[op: Int](r: Limbs, a: Limbs, n: Int, b: UInt64) -> UInt64:
    """r[0..n) = op * r + a * b, or r - a * b for op = -1; returns the limb
    due at r[n]."""
    var c = UInt64(0)
    var i = 0
    while i + 4 <= n:
        comptime for k in range(4):
            _mul_1_step[op](r, a, b, i + k, c)
        i += 4
    while i < n:
        _mul_1_step[op](r, a, b, i, c)
        i += 1
    return c


def _mul_1(r: Limbs, a: Limbs, n: Int, b: UInt64) -> UInt64:
    """r[0..n) = a * b; returns the high limb."""
    return _mul_1_loop[0](r, a, n, b)


def _addmul_1(r: Limbs, a: Limbs, n: Int, b: UInt64) -> UInt64:
    """r[0..n) += a * b; returns the high limb."""
    return _mul_1_loop[1](r, a, n, b)


def _submul_1(r: Limbs, a: Limbs, n: Int, b: UInt64) -> UInt64:
    """r[0..n) -= a * b; returns the limb still to be subtracted at n."""
    return _mul_1_loop[-1](r, a, n, b)


@inline(.always)
def _mul_2_step[add: Bool](
    r: Limbs, a: Limbs, b0: UInt64, b1: UInt64, i: Int, mut c0: UInt64, mut c1: UInt64
):
    var t = _u128(a[unsafe_offset=i]) * _u128(b0) + _u128(c0)
    comptime if add:
        t += _u128(r[unsafe_offset=i])
    c0 = _hi(t)
    var u = _u128(a[unsafe_offset=i - 1]) * _u128(b1) + _u128(_lo(t)) + _u128(c1)
    r[unsafe_offset=i] = _lo(u)
    c1 = _hi(u)


@inline(.always)
def _mul_2[add: Bool](r: Limbs, a: Limbs, n: Int, b0: UInt64, b1: UInt64):
    """r[0..n+2) = a * (b0 + b1 * 2^64), plus r[0..n) if `add`; n >= 1."""
    var t = _u128(a[]) * _u128(b0)
    comptime if add:
        t += _u128(r[])
    r[] = _lo(t)
    var c0 = _hi(t)
    var c1 = UInt64(0)
    var i = 1
    while i + 4 <= n:
        comptime for k in range(4):
            _mul_2_step[add](r, a, b0, b1, i + k, c0, c1)
        i += 4
    while i < n:
        _mul_2_step[add](r, a, b0, b1, i, c0, c1)
        i += 1
    t = _u128(a[unsafe_offset=n - 1]) * _u128(b1) + _u128(c0) + _u128(c1)
    r[unsafe_offset=n] = _lo(t)
    r[unsafe_offset=n + 1] = _hi(t)


# Multiplication. The product never overlaps a factor.


def _mul_school(r: Limbs, a: Limbs, an: Int, b: Limbs, bn: Int):
    """r[0..an+bn) = a * b, for an, bn >= 1."""
    var j: Int
    if bn & 1:
        r[unsafe_offset=an] = _mul_1(r, a, an, b[])
        j = 1
    else:
        _mul_2[False](r, a, an, b[], b[unsafe_offset=1])
        j = 2
    while j < bn:
        _mul_2[True](r.unsafe_offset(j), a, an, b[unsafe_offset=j], b[unsafe_offset=j + 1])
        j += 2


def _sqr_school(r: Limbs, a: Limbs, n: Int):
    """r[0..2n) = a * a, for n >= 1: each cross product once, doubled, plus
    the squares."""
    r[] = 0
    r[unsafe_offset=2 * n - 1] = 0
    if n > 1:
        r[unsafe_offset=n] = _mul_1(r.unsafe_offset(1), a.unsafe_offset(1), n - 1, a[])
        for i in range(1, n - 1):
            r[unsafe_offset=n + i] = _addmul_1(
                r.unsafe_offset(2 * i + 1), a.unsafe_offset(i + 1), n - 1 - i, a[unsafe_offset=i]
            )
    var top = UInt64(0)
    var c = UInt64(0)
    for i in range(n):
        var x = a[unsafe_offset=i]
        var lo = r[unsafe_offset=2 * i]
        var hi = r[unsafe_offset=2 * i + 1]
        var s = _u128(x) * _u128(x)
        var t = _u128((lo << 1) | top) + _u128(_lo(s)) + _u128(c)
        r[unsafe_offset=2 * i] = _lo(t)
        var u = _u128((hi << 1) | (lo >> 63)) + _u128(_hi(s)) + _u128(_hi(t))
        r[unsafe_offset=2 * i + 1] = _lo(u)
        c = _hi(u)
        top = hi >> 63


def _abs_diff(r: Limbs, a: Limbs, h: Int, l: Int) -> Bool:
    """r[0..h) = |a[0..h) - a[h..h+l)| for l = h or h - 1; returns whether
    the difference is negative."""
    var a1 = a.unsafe_offset(h)
    if (l == h or a[unsafe_offset=h - 1] == 0) and _cmp(a, a1, l) < 0:
        _ = _sub_n(r, a1, a, l)
        if l < h:
            r[unsafe_offset=l] = 0
        return True
    var b = _sub_n(r, a, a1, l)
    if l < h:
        r[unsafe_offset=l] = a[unsafe_offset=l] - b
    return False


def _karatsuba_scratch(n: Int) -> Int:
    return 4 * n + 256


def _mul_n[square: Bool](r: Limbs, a: Limbs, b: Limbs, n: Int, w: Limbs):
    """r[0..2n) = a * b for two factors of n limbs, or a * a if `square`.
    w has _karatsuba_scratch(n) limbs."""
    comptime LIMIT = KARATSUBA_SQR if square else KARATSUBA_MUL
    comptime TRANSFORM = TRANSFORM_SQR if square else TRANSFORM_MUL
    if n < LIMIT:
        comptime if square:
            _sqr_school(r, a, n)
        else:
            _mul_school(r, a, n, b, n)
        return
    if n >= TRANSFORM and 2 * n <= MAX_PRODUCT:
        mul_transform(r, a, n, b, 0 if square else n)
        return
    # a = a0 + a1 B^h: a0 b1 + a1 b0 = a0 b0 + a1 b1 - (a0 - a1)(b0 - b1).
    var l = n // 2
    var h = n - l
    var da = r
    var db = r
    var negative = _abs_diff(da, a, h, l)
    comptime if square:
        negative = False
    else:
        db = r.unsafe_offset(h)
        negative = _abs_diff(db, b, h, l) != negative
    _mul_n[square](w, da, db, h, w.unsafe_offset(2 * h))
    _mul_n[square](r, a, b, h, w.unsafe_offset(2 * h))
    var z2 = r.unsafe_offset(2 * h)
    _mul_n[square](z2, a.unsafe_offset(h), b.unsafe_offset(h), l, w.unsafe_offset(2 * h))
    # The middle term, 2h + 1 limbs.
    var m = w.unsafe_offset(2 * h)
    var c = _add_n(m, r, z2, 2 * l)
    if l < h:
        m[unsafe_offset=2 * l] = r[unsafe_offset=2 * l]
        m[unsafe_offset=2 * l + 1] = r[unsafe_offset=2 * l + 1]
        c = _add_1(m.unsafe_offset(2 * l), 2, c)
    if negative:
        c += _add_n(m, m, w, 2 * h)
    else:
        c -= _sub_n(m, m, w, 2 * h)
    m[unsafe_offset=2 * h] = c
    _add_to(r.unsafe_offset(h), 2 * n - h, m, 2 * h + 1)


def _mul(r: Limbs, a: Limbs, an: Int, b: Limbs, bn: Int):
    """r[0..an+bn) = a * b, for an >= bn >= 1."""
    if bn < KARATSUBA_MUL:
        _mul_school(r, a, an, b, bn)
        return
    if bn >= TRANSFORM_MUL and an <= 3 * bn and an + bn <= MAX_PRODUCT:
        mul_transform(r, a, an, b, bn)
        return
    var w = alloc(Layout[UInt64](length=_karatsuba_scratch(bn) + 2 * bn))
    var p = w.unsafe_ptr()
    var wp = Limbs(unsafe_from_address=Int(p))
    var t = wp.unsafe_offset(_karatsuba_scratch(bn))
    _mul_n[False](r, a, b, bn, wp)
    var i = bn
    while i < an:
        # r is complete up to limb i, and holds a[0..i) * b in i + bn limbs.
        var n = min(bn, an - i)
        if n == bn:
            _mul_n[False](t, a.unsafe_offset(i), b, bn, wp)
        else:
            _mul(t, b, bn, a.unsafe_offset(i), n)
        _zero(r.unsafe_offset(i + bn), n)
        _add_to(r.unsafe_offset(i), n + bn, t, n + bn)
        i += n
    dealloc(w^)


def _sqr(r: Limbs, a: Limbs, n: Int):
    """r[0..2n) = a * a, for n >= 1."""
    if n < KARATSUBA_SQR:
        _sqr_school(r, a, n)
        return
    var w = alloc(Layout[UInt64](length=_karatsuba_scratch(n)))
    _mul_n[True](r, a, a, n, Limbs(unsafe_from_address=Int(w.unsafe_ptr())))
    dealloc(w^)


# Division


def _div_2by1(u1: UInt64, u0: UInt64, d: UInt64) -> UInt64:
    """(u1 * 2^64 + u0) / d for u1 < d and d >= 2^63, in two steps of 32
    bits (Knuth's algorithm D)."""
    comptime M = UInt64(0xFFFF_FFFF)
    var dh = d >> 32
    var dl = d & M
    var hi = u1
    var q = UInt64(0)
    for i in range(2):
        var next = (u0 >> 32) if i == 0 else (u0 & M)
        var qh = hi // dh
        var rh = hi - qh * dh
        while qh > M or qh * dl > ((rh << 32) | next):
            qh -= 1
            rh += dh
            if rh > M:
                break
        hi = ((hi << 32) | next) - qh * d
        q = (q << 32) | qh
    return q


def _reciprocal(d: UInt64) -> UInt64:
    """(2^128 - 1) / d - 2^64 for d >= 2^63."""
    return _div_2by1(~d, ONES, d)


def _reciprocal_2(d1: UInt64, d0: UInt64) -> UInt64:
    """(2^192 - 1) / (d1 * 2^64 + d0) - 2^64 for d1 >= 2^63: algorithm 6 of
    Moeller and Granlund."""
    var v = _reciprocal(d1)
    var p = d1 * v + d0
    if p < d0:
        v -= 1
        if p >= d1:
            v -= 1
            p -= d1
        p -= d1
    var t = _u128(v) * _u128(d0)
    p += _hi(t)
    if p < _hi(t):
        v -= 1
        if _pair(p, _lo(t)) >= _pair(d1, d0):
            v -= 1
    return v


def _div_school(q: Limbs, u: Limbs, un: Int, d: Limbs, n: Int, inv: UInt64):
    """q[0..un-n) = u / d, leaving the remainder in u[0..n) and zeros above.
    n >= 2, d[n-1] >= 2^63, the top n limbs of u are below d, and
    inv = _reciprocal_2 of the top limbs of d."""
    var d1 = d[unsafe_offset=n - 1]
    var d0 = d[unsafe_offset=n - 2]
    var dd = _pair(d1, d0)
    var j = un - n
    while j > 0:
        j -= 1
        var w = u.unsafe_offset(j)
        var u2 = w[unsafe_offset=n]
        var u1 = w[unsafe_offset=n - 1]
        var qh = ONES
        if u2 != d1 or u1 != d0:
            # The three top limbs over the two of d: algorithm 5. qh is the
            # true quotient digit or one more.
            var t = _u128(inv) * _u128(u2) + _pair(u2, u1)
            qh = _hi(t)
            var r = _pair(u1 - qh * d1, w[unsafe_offset=n - 2]) - _u128(d0) * _u128(qh) - dd
            qh += 1
            if _hi(r) >= _lo(t):
                qh -= 1
                r += dd
            if r >= dd:
                qh += 1
        var b = _submul_1(w, d, n, qh)
        if u2 < b:
            qh -= 1
            _ = _add_n(w, w, d, n)
        w[unsafe_offset=n] = 0
        q[unsafe_offset=j] = qh


def _div_split(q: Limbs, u: Limbs, d: Limbs, n: Int, m: Int, inv: UInt64):
    """_div for a quotient of m < n limbs: divides by the top m limbs of d,
    then corrects for the others."""
    var cut = n - m
    var d1 = d.unsafe_offset(cut)
    var top = UInt64(0)  # the partial remainder's limb n
    if _cmp(u.unsafe_offset(n), d1, m) < 0:
        _div(q, u.unsafe_offset(cut), 2 * m, d1, m, inv)
    else:
        # The top parts are equal, and the quotient is at most 2^(64m) - 1.
        for i in range(m):
            q[unsafe_offset=i] = ONES
        top = _add_n(u.unsafe_offset(cut), u.unsafe_offset(cut), d1, m)
        _zero(u.unsafe_offset(n), m)
    var buf = alloc(Layout[UInt64](length=n))
    var w = Limbs(unsafe_from_address=Int(buf.unsafe_ptr()))
    if cut >= m:
        _mul(w, d, cut, q, m)
    else:
        _mul(w, q, m, d, cut)
    var borrow = _sub_n(u, u, w, n)
    # d is normalized, so this runs at most twice.
    while top < borrow:
        _ = _sub_1(q, m, 1)
        borrow -= _add_n(u, u, d, n)
    dealloc(buf^)


def _div(q: Limbs, u: Limbs, un: Int, d: Limbs, n: Int, inv: UInt64):
    """As _div_school, for any size."""
    var m = un - n
    if n < RECURSIVE_DIV or m < RECURSIVE_DIV:
        _div_school(q, u, un, d, n, inv)
    elif m > n:
        var k = m % n
        if k == 0:
            k = n
        while m > 0:
            m -= k
            _div(q.unsafe_offset(m), u.unsafe_offset(m), n + k, d, n, inv)
            k = n
    elif 2 * m > n:
        var h = m // 2
        _div_split(q.unsafe_offset(h), u.unsafe_offset(h), d, n, m - h, inv)
        _div_split(q, u, d, n, h, inv)
    else:
        _div_split(q, u, d, n, m, inv)


def _norm(mut v: List[UInt64]):
    """Drops leading zero limbs."""
    while len(v) > 0 and v[len(v) - 1] == 0:
        _ = v.pop()


def _divide(a: List[UInt64], b: List[UInt64], want_quotient: Bool) -> List[UInt64]:
    """a / b or a % b, for b of at least two limbs and len(a) >= len(b)."""
    var an = len(a)
    var n = len(b)
    var qn = an + 1 - n
    var shift = count_leading_zeros(b[n - 1])
    var buf = alloc(Layout[UInt64](length=an + 1 + n))
    var u = Limbs(unsafe_from_address=Int(buf.unsafe_ptr()))
    var d = u.unsafe_offset(an + 1)
    u[unsafe_offset=an] = _shl(u, _limbs(a), an, shift)
    _ = _shl(d, _limbs(b), n, shift)
    var inv = _reciprocal_2(d[unsafe_offset=n - 1], d[unsafe_offset=n - 2])
    var q = List[UInt64](unsafe_uninit_length=qn)
    _div(_limbs(q), u, an + 1, d, n, inv)
    if not want_quotient:
        q = List[UInt64](unsafe_uninit_length=n)
        _shr(_limbs(q), u, n, shift)
    dealloc(buf^)
    _norm(q)
    return q^


def _divide_1(a: List[UInt64], d: UInt64, want_quotient: Bool) -> List[UInt64]:
    """a / d or a % d, for d != 0 and a != 0."""
    var shift = count_leading_zeros(d)
    var dn = d << shift
    var inv = _reciprocal(dn)
    var n = len(a)
    var out = List[UInt64](unsafe_uninit_length=n if want_quotient else 1)
    var q = _limbs(out)
    var r = UInt64(0) if shift == 0 else a[n - 1] >> (64 - shift)
    var i = n
    while i > 0:
        i -= 1
        var u0 = a[i] << shift
        if shift != 0 and i > 0:
            u0 |= a[i - 1] >> (64 - shift)
        # Moeller and Granlund, algorithm 4.
        var t = _u128(inv) * _u128(r) + _pair(r, u0)
        var qh = _hi(t) + 1
        r = u0 - qh * dn
        if r > _lo(t):
            qh -= 1
            r += dn
        if r >= dn:
            qh += 1
            r -= dn
        if want_quotient:
            q[unsafe_offset=i] = qh
    if not want_quotient:
        q[] = r >> shift
    _norm(out)
    return out^


# Interface


def big_mul(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """a * b, for a, b != 0."""
    var out = List[UInt64](unsafe_uninit_length=len(a) + len(b))
    if len(a) == len(b) and len(a) >= SQUARE and _cmp(_limbs(a), _limbs(b), len(a)) == 0:
        _sqr(_limbs(out), _limbs(a), len(a))
    elif len(a) >= len(b):
        _mul(_limbs(out), _limbs(a), len(a), _limbs(b), len(b))
    else:
        _mul(_limbs(out), _limbs(b), len(b), _limbs(a), len(a))
    _norm(out)
    return out^


def big_div(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """a / b, for b != 0."""
    if len(a) < len(b):
        return List[UInt64]()
    if len(b) == 1:
        return _divide_1(a, b[0], True)
    return _divide(a, b, True)


def big_mod(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """a % b, for b != 0."""
    if len(a) < len(b):
        return a.copy()
    if len(b) == 1:
        return _divide_1(a, b[0], False)
    return _divide(a, b, False)


def gcd_1(a: UInt64, b: UInt64) -> UInt64:
    var x = a
    var y = b
    while y != 0:
        var t = x % y
        x = y
        y = t
    return x


def _combine(
    r: Limbs, w: Limbs, x: Limbs, y: Limbs, n: Int, p: UInt64, q: UInt64, s: UInt64, t: UInt64
) -> Bool:
    """r, w = p x - q y, t y - s x on n limbs, for p, q, s, t < 2^63.
    Returns whether both are in [0, 2^(64n))."""
    var c = Int64(0)
    var d = Int64(0)
    for i in range(n):
        var a = _u128(x[unsafe_offset=i])
        var b = _u128(y[unsafe_offset=i])
        var u = a * _u128(p) - b * _u128(q) + c.cast[DType.int128]().cast[DType.uint128]()
        var v = b * _u128(t) - a * _u128(s) + d.cast[DType.int128]().cast[DType.uint128]()
        r[unsafe_offset=i] = _lo(u)
        w[unsafe_offset=i] = _lo(v)
        c = _hi(u).cast[DType.int64]()
        d = _hi(v).cast[DType.int64]()
    return c == 0 and d == 0


struct _Steps(Copyable, TrivialRegisterPassable):
    """Steps of Euclid's algorithm as a matrix: after an even number of them
    the pair x, y is p x - q y, t y - s x, after an odd number both negated."""

    var p: UInt64
    var q: UInt64
    var s: UInt64
    var t: UInt64
    var even: Bool

    def __init__(out self, h0: UInt64, l0: UInt64):
        """The steps decided by h0 >= l0, below 2^63, for any pair in
        proportion to h, l with -1 < h - h0 < 2 and -1 < l - l0 < 2. The
        numbers p, q, s, t stay below 2^31."""
        self.p = 1
        self.q = 0
        self.s = 0
        self.t = 1
        self.even = True
        var h = h0
        var l = l0
        while True:
            # The pair now is within these distances of h, l. A step is
            # taken if both ends give the same quotient.
            var dh = 2 * (self.p + self.q)
            var dl = 2 * (self.s + self.t)
            if l <= dl or h <= dh:
                return
            var e = (h - dh) // (l + dl)
            if h + dh - e * (l - dl) >= l - dl:  # (h + dh) // (l - dl) > e
                return
            if e >> 31 != 0:
                return
            var s1 = self.p + e * self.s
            var t1 = self.q + e * self.t
            if (s1 | t1) >> 31 != 0:
                return
            var next = h - e * l
            h = l
            l = next
            self.p = self.s
            self.q = self.t
            self.s = s1
            self.t = t1
            self.even = not self.even

    def then(mut self, m: Self):
        """Adds the steps m. All numbers are then below 2^63."""
        var p = m.p * self.p + m.q * self.s
        var q = m.p * self.q + m.q * self.t
        var s = m.s * self.p + m.t * self.s
        self.t = m.s * self.q + m.t * self.t
        self.p = p
        self.q = q
        self.s = s
        self.even = self.even == m.even


def _lehmer(x: List[UInt64], y: List[UInt64], mut r: List[UInt64], mut w: List[UInt64]) -> Bool:
    """Several steps of Euclid's algorithm on x >= y of the same length n >= 2,
    chosen by their leading 128 bits: r, w = the new pair, r > w. False if
    those do not decide one step."""
    var n = len(x)
    var k = count_leading_zeros(x[n - 1])
    var h = _pair(x[n - 1], x[n - 2])
    var l = _pair(y[n - 1], y[n - 2])
    if k != 0:
        h <<= _u128(k)
        l <<= _u128(k)
        if n > 2:
            h |= _u128(x[n - 3] >> (64 - k))
            l |= _u128(y[n - 3] >> (64 - k))
    var m = _Steps(_hi(h) >> 1, _hi(l) >> 1)
    if m.q == 0:
        return False
    # The pair after those steps, off by less than 2^31.
    var h1 = h * _u128(m.p) - l * _u128(m.q)
    var l1 = l * _u128(m.t) - h * _u128(m.s)
    if not m.even:
        h1 = -h1
        l1 = -l1
    var bits = 128 - (count_leading_zeros(_hi(h1)) if _hi(h1) != 0 else UInt64(64))
    if bits >= 63 + 32 and l1 <= h1:
        var cut = _u128(bits - 63)
        m.then(_Steps(_lo(h1 >> cut), _lo(l1 >> cut)))
    r.resize(unsafe_uninit_length=n)
    w.resize(unsafe_uninit_length=n)
    if m.even:
        return _combine(_limbs(r), _limbs(w), _limbs(x), _limbs(y), n, m.p, m.q, m.s, m.t)
    return _combine(_limbs(r), _limbs(w), _limbs(y), _limbs(x), n, m.q, m.p, m.t, m.s)


def big_gcd(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """gcd(a, b). Each step of _lehmer replaces the pair by its image under
    an integer matrix of determinant 1 or -1. That keeps the gcd whichever
    such matrix it is; the leading limbs only choose one that shrinks the
    pair."""
    var x = a.copy() if nat_less(b, a) else b.copy()
    var y = b.copy() if nat_less(b, a) else a.copy()
    var r = List[UInt64](capacity=len(x))
    var w = List[UInt64](capacity=len(x))
    while len(y) > 1:
        if len(y) == len(x) and _lehmer(x, y, r, w):
            swap(x, r)
            swap(y, w)
            _norm(x)
            _norm(y)
        else:
            var m = big_mod(x, y)
            x = y^
            y = m^
    if len(y) == 0:
        return x^
    var m = big_mod(x, y)
    return [gcd_1(y[0], m[0] if len(m) > 0 else 0)]


def nat_less(a: List[UInt64], b: List[UInt64]) -> Bool:
    if len(a) != len(b):
        return len(a) < len(b)
    return _cmp(_limbs(a), _limbs(b), len(a)) < 0


def big_pow(base: List[UInt64], k: UInt64) -> List[UInt64]:
    """base^k, for base > 1 and k >= 1."""
    if len(base) == 1 and UInt64(64 - count_leading_zeros(base[0])) <= 64 // k:
        var x = base[0]
        for _ in range(Int(k) - 1):
            x *= base[0]
        return [x]
    # Split off the power of two: base = odd * 2^tz.
    var zeros = 0
    while base[zeros] == 0:
        zeros += 1
    var bits = count_trailing_zeros(base[zeros])
    var n = len(base) - zeros
    var odd = List[UInt64](unsafe_uninit_length=n)
    _shr(_limbs(odd), _limbs(base).unsafe_offset(zeros), n, bits)
    _norm(odd)
    n = len(odd)
    var top = n * 64 - Int(count_leading_zeros(odd[n - 1]))
    var tz = (UInt64(zeros) * 64 + bits) * k
    var low = Int(tz // 64)
    # Every intermediate power has at most top * k bits, and a product one
    # limb more than its value.
    var size = (top * Int(k) + 63) // 64 + 2 + n
    var x = List[UInt64](unsafe_uninit_length=size)
    var y = List[UInt64](unsafe_uninit_length=size)
    _copy(_limbs(x), _limbs(odd), n)
    var xn = n
    var i = 63 - Int(count_leading_zeros(k))
    if n == 1 and odd[0] == 1:
        i = 0
    while i > 0:
        i -= 1
        _sqr(_limbs(y), _limbs(x), xn)
        xn *= 2
        if y[xn - 1] == 0:
            xn -= 1
        swap(x, y)
        if (k >> UInt64(i)) & 1:
            if n == 1:
                y[xn] = _mul_1(_limbs(y), _limbs(x), xn, odd[0])
            elif xn >= n:
                _mul(_limbs(y), _limbs(x), xn, _limbs(odd), n)
            else:
                _mul(_limbs(y), _limbs(odd), n, _limbs(x), xn)
            xn += n
            if y[xn - 1] == 0:
                xn -= 1
            swap(x, y)
    var out = List[UInt64](unsafe_uninit_length=low + xn + 1)
    _zero(_limbs(out), low)
    out[low + xn] = _shl(_limbs(out).unsafe_offset(low), _limbs(x), xn, tz % 64)
    _ = x^  # _limbs does not keep it alive
    _norm(out)
    return out^
