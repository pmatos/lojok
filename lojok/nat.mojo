"""Nat literal arithmetic for the kernel's Nat extension (`reduce_nat` in
the official `type_checker.cpp`). Values are little-endian 64-bit limbs
with no leading zero limb; zero is the empty list. Single-limb and bitwise
operations are done here, the rest through libgmp.
"""

from std.ffi import external_call, c_int
from std.os import getenv

from lojok.level import SPtr
from lojok.store import E_NAT

comptime NAT_MAX_SIZE_DEFAULT = 128 * 1024 * 1024
"""LEAN_NAT_MAX_SIZE_DEFAULT: the largest numeral the kernel accepts, in
bytes as counted by `nat_size_bytes`."""


def nat_max_size() -> UInt64:
    """read_nat_size_env: LEAN_NAT_MAX_SIZE if it is a plain decimal
    number (strtoull, which also skips leading blanks and accepts a sign),
    else the default."""
    var v = getenv("LEAN_NAT_MAX_SIZE")
    if v.byte_length() == 0:
        return NAT_MAX_SIZE_DEFAULT
    var cs = v.copy()
    var end = Int(0)
    var r = external_call["strtoull", UInt64](cs.as_c_string_span().ptr(), Int(Pointer(to=end)), c_int(10))
    var start = Int(cs.unsafe_ptr())
    if end == start or end != start + cs.byte_length():
        return NAT_MAX_SIZE_DEFAULT
    return r


def nat_size_bytes(v: List[UInt64]) -> Int:
    """lean_nat_size_in_bytes: one word for a scalar (below 2^63), else the
    GMP limb count times 8. Both are 8 bytes per 64-bit limb, at least one."""
    return 8 * max(1, len(v))


def _norm(mut v: List[UInt64]):
    while len(v) > 0 and v[len(v) - 1] == 0:
        _ = v.pop()


def nat_small(x: UInt64) -> List[UInt64]:
    var v = List[UInt64]()
    if x != 0:
        v.append(x)
    return v^


def _mpz_set(z: Int, v: List[UInt64]):
    external_call["__gmpz_init", NoneType](z)
    if len(v) > 0:
        external_call["__gmpz_import", NoneType](z, len(v), c_int(-1), 8, c_int(0), 0, Int(v.unsafe_ptr()))


def _mpz_get(z: Int) -> List[UInt64]:
    var n = external_call["__gmpz_size", Int](z)
    var out = List[UInt64](length=n, fill=0)
    if n > 0:
        _ = external_call["__gmpz_export", Int](Int(out.unsafe_ptr()), 0, c_int(-1), 8, c_int(0), 0, z)
    _norm(out)
    return out^


def _gmp2[op: StaticString](a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """r = op(a, b) for a GMP function `void op(mpz_t r, mpz_t a, mpz_t b)`.
    The three mpz_t structs live in `buf`, which must outlive every call:
    Mojo may destroy a value right after its last use."""
    var buf = List[UInt64](length=6, fill=0)
    var p = Int(buf.unsafe_ptr())
    _mpz_set(p, a)
    _mpz_set(p + 16, b)
    external_call["__gmpz_init", NoneType](p + 32)
    external_call[op, NoneType](p + 32, p, p + 16)
    var out = _mpz_get(p + 32)
    for i in range(3):
        external_call["__gmpz_clear", NoneType](p + 16 * i)
    buf[0] = 0
    return out^


def nat_cmp(a: List[UInt64], b: List[UInt64]) -> Int:
    if len(a) != len(b):
        return -1 if len(a) < len(b) else 1
    var i = len(a)
    while i > 0:
        i -= 1
        if a[i] != b[i]:
            return -1 if a[i] < b[i] else 1
    return 0


def nat_add(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    var n = max(len(a), len(b))
    var out = List[UInt64](capacity=n + 1)
    var carry = UInt64(0)
    for i in range(n):
        var x = a[i] if i < len(a) else 0
        var y = b[i] if i < len(b) else 0
        var s = x + y
        var c1 = UInt64(1) if s < x else UInt64(0)
        var s2 = s + carry
        var c2 = UInt64(1) if s2 < s else UInt64(0)
        out.append(s2)
        carry = c1 + c2
    if carry != 0:
        out.append(carry)
    return out^


def nat_sub(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """Truncated subtraction: 0 when b > a."""
    if nat_cmp(a, b) <= 0:
        return List[UInt64]()
    var out = List[UInt64](capacity=len(a))
    var borrow = UInt64(0)
    for i in range(len(a)):
        var x = a[i]
        var y = b[i] if i < len(b) else 0
        var d = x - y
        var b1 = UInt64(1) if x < y else UInt64(0)
        var d2 = d - borrow
        var b2 = UInt64(1) if d < borrow else UInt64(0)
        out.append(d2)
        borrow = b1 + b2
    _norm(out)
    return out^


def nat_mul(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    if len(a) == 0 or len(b) == 0:
        return List[UInt64]()
    if len(a) == 1 and len(b) == 1 and a[0] <= 0xFFFF_FFFF and b[0] <= 0xFFFF_FFFF:
        return nat_small(a[0] * b[0])
    return _gmp2["__gmpz_mul"](a, b)


def nat_div(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """a / b, with a / 0 = 0."""
    if len(b) == 0:
        return List[UInt64]()
    if len(a) <= 1 and len(b) == 1:
        return nat_small((a[0] if len(a) == 1 else 0) // b[0])
    return _gmp2["__gmpz_tdiv_q"](a, b)


def nat_mod(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """a % b, with a % 0 = a."""
    if len(b) == 0:
        return a.copy()
    if len(a) <= 1 and len(b) == 1:
        return nat_small((a[0] if len(a) == 1 else 0) % b[0])
    return _gmp2["__gmpz_tdiv_r"](a, b)


def nat_gcd(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    if len(a) <= 1 and len(b) <= 1:
        var x = a[0] if len(a) == 1 else 0
        var y = b[0] if len(b) == 1 else 0
        while y != 0:
            var t = x % y
            x = y
            y = t
        return nat_small(x)
    return _gmp2["__gmpz_gcd"](a, b)


def nat_pow(base: List[UInt64], k: UInt64) -> List[UInt64]:
    if k == 0:
        return nat_small(1)
    if len(base) == 0:
        return List[UInt64]()
    if len(base) == 1 and base[0] == 1:
        return nat_small(1)
    var buf = List[UInt64](length=4, fill=0)
    var p = Int(buf.unsafe_ptr())
    _mpz_set(p, base)
    external_call["__gmpz_init", NoneType](p + 16)
    external_call["__gmpz_pow_ui", NoneType](p + 16, p, k)
    var out = _mpz_get(p + 16)
    external_call["__gmpz_clear", NoneType](p)
    external_call["__gmpz_clear", NoneType](p + 16)
    buf[0] = 0
    return out^


def nat_land(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    var n = min(len(a), len(b))
    var out = List[UInt64](capacity=n)
    for i in range(n):
        out.append(a[i] & b[i])
    _norm(out)
    return out^


def nat_lor(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    var n = max(len(a), len(b))
    var out = List[UInt64](capacity=n)
    for i in range(n):
        out.append((a[i] if i < len(a) else 0) | (b[i] if i < len(b) else 0))
    return out^


def nat_xor(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    var n = max(len(a), len(b))
    var out = List[UInt64](capacity=n)
    for i in range(n):
        out.append((a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0))
    _norm(out)
    return out^


def nat_shl(a: List[UInt64], k: UInt64) -> List[UInt64]:
    if len(a) == 0:
        return List[UInt64]()
    var limbs = Int(k // 64)
    var bits = k % 64
    var out = List[UInt64](length=limbs, fill=0)
    var carry = UInt64(0)
    for i in range(len(a)):
        if bits == 0:
            out.append(a[i])
        else:
            out.append((a[i] << bits) | carry)
            carry = a[i] >> (64 - bits)
    if carry != 0:
        out.append(carry)
    return out^


def nat_shr(a: List[UInt64], s: List[UInt64]) -> List[UInt64]:
    if len(s) > 1 or len(a) == 0:
        return List[UInt64]()
    var k = s[0] if len(s) == 1 else 0
    if k >= UInt64(64 * len(a)):
        return List[UInt64]()
    var limbs = Int(k // 64)
    var bits = k % 64
    var out = List[UInt64](capacity=len(a) - limbs)
    for i in range(limbs, len(a)):
        var lo = a[i] >> bits if bits != 0 else a[i]
        var hi = UInt64(0)
        if bits != 0 and i + 1 < len(a):
            hi = a[i + 1] << (64 - bits)
        out.append(lo | hi)
    _norm(out)
    return out^


def lit_limbs(s: SPtr, e: UInt32) -> List[UInt64]:
    """The value of a Nat literal node."""
    var x = s[].node(e)
    var out = List[UInt64]()
    if x.b == 0:
        if x.a != 0:
            out.append(UInt64(x.a))
        return out^
    var o = Int(s[].nat_off[Int(x.a)])
    var n = Int(s[].nat_len[Int(x.a)])
    for i in range(n):
        out.append(s[].nat_limbs[o + i])
    _norm(out)
    return out^


def mk_nat_lit(s: SPtr, var v: List[UInt64]) raises -> UInt32:
    """A Nat literal node, in the loader's encoding: values below 2^32
    inline, larger ones in the limb pool."""
    _norm(v)
    if len(v) == 0:
        return s[].add_node(E_NAT, 0, 0, 0)
    if len(v) == 1 and v[0] <= 0xFFFF_FFFF:
        return s[].add_node(E_NAT, UInt32(v[0]), 0, 0)
    var k = s[].nat_pool_add(v)
    return s[].add_node(E_NAT, k, 1, 0)
