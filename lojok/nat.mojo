"""Nat literal arithmetic for the kernel's Nat extension (`reduce_nat` in
the official `type_checker.cpp`). Values are little-endian 64-bit limbs
with no leading zero limb; zero is the empty list. Single-limb and bitwise
operations are done here, the rest in bignum.mojo.
"""

from std.os import getenv
from std.sys import CompilationTarget, llvm_intrinsic
from std.sys.intrinsics import _RegisterPackType

from lojok.bignum import _norm, big_div, big_gcd, big_mod, big_mul, big_pow, gcd_1
from lojok.level import SPtr
from lojok.store import E_NAT

comptime NAT_MAX_SIZE_DEFAULT = 128 * 1024 * 1024
"""LEAN_NAT_MAX_SIZE_DEFAULT: the largest numeral the kernel accepts, in
bytes as counted by `nat_size_bytes`."""


def nat_max_size() -> UInt64:
    """read_nat_size_env: LEAN_NAT_MAX_SIZE if C's strtoull reads all of it
    as a decimal number, else the default."""
    var r = parse_u64(getenv("LEAN_NAT_MAX_SIZE").as_bytes())
    return r.value() if r else NAT_MAX_SIZE_DEFAULT


def parse_u64(v: Span[UInt8, _]) -> Optional[UInt64]:
    """strtoull in base 10, or nothing if it stops before the end. It skips
    leading blanks, takes a sign and negates modulo 2^64, and returns
    2^64 - 1 for numbers that do not fit."""
    var i = 0
    while i < len(v) and (v[i] == 32 or 9 <= v[i] <= 13):
        i += 1
    var negative = i < len(v) and v[i] == 45
    if negative or (i < len(v) and v[i] == 43):
        i += 1
    if i == len(v):
        return None
    var r = UInt64(0)
    var fits = True
    while i < len(v):
        if not 48 <= v[i] <= 57:
            return None
        var d = UInt64(v[i] - 48)
        fits = fits and r <= (~UInt64(0) - d) // 10
        r = r * 10 + d
        i += 1
    if not fits:
        return ~UInt64(0)
    return -r if negative else r


def nat_size_bytes(v: List[UInt64]) -> Int:
    """lean_nat_size_in_bytes: one word for a scalar (below 2^63), else the
    GMP limb count times 8. Both are 8 bytes per 64-bit limb, at least one."""
    return 8 * max(1, len(v))


def nat_small(x: UInt64) -> List[UInt64]:
    var v = List[UInt64]()
    if x != 0:
        v.append(x)
    return v^


def nat_cmp(a: List[UInt64], b: List[UInt64]) -> Int:
    if len(a) != len(b):
        return -1 if len(a) < len(b) else 1
    var i = len(a)
    while i > 0:
        i -= 1
        if a[i] != b[i]:
            return -1 if a[i] < b[i] else 1
    return 0


@always_inline
def _add_carry(c: UInt8, x: UInt64, y: UInt64) -> Tuple[UInt8, UInt64]:
    """The carry and the low word of x + y + c, for c = 0 or 1."""
    comptime if CompilationTarget.is_x86():
        var r = llvm_intrinsic["llvm.x86.addcarry.64", _RegisterPackType[UInt8, UInt64]](c, x, y)
        return (r[0], r[1])
    else:
        var t = x + y
        var u = t + UInt64(c)
        return (UInt8(1) if t < x or u < t else UInt8(0), u)


@always_inline
def _sub_borrow(c: UInt8, x: UInt64, y: UInt64) -> Tuple[UInt8, UInt64]:
    """The borrow and the low word of x - y - c, for c = 0 or 1."""
    comptime if CompilationTarget.is_x86():
        var r = llvm_intrinsic["llvm.x86.subborrow.64", _RegisterPackType[UInt8, UInt64]](c, x, y)
        return (r[0], r[1])
    else:
        var t = x - y
        var u = t - UInt64(c)
        return (UInt8(1) if x < y or t < UInt64(c) else UInt8(0), u)


@always_inline
def _limb[sub: Bool](c: UInt8, x: UInt64, y: UInt64, mut to: UInt64) -> UInt8:
    comptime if sub:
        var t = _sub_borrow(c, x, y)
        to = t[1]
        return t[0]
    else:
        var t = _add_carry(c, x, y)
        to = t[1]
        return t[0]


@always_inline
def _add_or_sub[sub: Bool](a: List[UInt64], b: List[UInt64], mut out: List[UInt64]) -> Bool:
    """a + b or a - b in out, which has as many limbs as a and no fewer than
    b has. Returns whether something is carried or borrowed at the end."""
    var n = len(a)
    var m = len(b)
    var p = a.unsafe_ptr()
    var q = b.unsafe_ptr()
    var r = out.unsafe_ptr()
    var c = UInt8(0)
    var i = 0

    while i + 4 <= m:
        c = _limb[sub](c, p[unsafe_offset=i], q[unsafe_offset=i], r[unsafe_offset=i])
        c = _limb[sub](c, p[unsafe_offset=i + 1], q[unsafe_offset=i + 1], r[unsafe_offset=i + 1])
        c = _limb[sub](c, p[unsafe_offset=i + 2], q[unsafe_offset=i + 2], r[unsafe_offset=i + 2])
        c = _limb[sub](c, p[unsafe_offset=i + 3], q[unsafe_offset=i + 3], r[unsafe_offset=i + 3])
        i += 4
    while i < m:
        c = _limb[sub](c, p[unsafe_offset=i], q[unsafe_offset=i], r[unsafe_offset=i])
        i += 1
    while i < n and c != 0:
        c = _limb[sub](c, p[unsafe_offset=i], 0, r[unsafe_offset=i])
        i += 1
    while i < n:
        r[unsafe_offset=i] = p[unsafe_offset=i]
        i += 1
    return c != 0


def nat_add(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    if len(a) < len(b):
        return nat_add(b, a)
    var out = List[UInt64](capacity=len(a) + 1)
    out.resize(unsafe_uninit_length=len(a))
    if _add_or_sub[False](a, b, out):
        out.append(1)
    return out^


def nat_sub(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """Truncated subtraction: 0 when b > a."""
    if nat_cmp(a, b) <= 0:
        return List[UInt64]()
    var out = List[UInt64](unsafe_uninit_length=len(a))
    _ = _add_or_sub[True](a, b, out)
    _norm(out)
    return out^


def nat_mul(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    if len(a) == 0 or len(b) == 0:
        return List[UInt64]()
    if len(a) == 1 and len(b) == 1:
        var p = a[0].cast[DType.uint128]() * b[0].cast[DType.uint128]()
        var hi = (p >> 64).cast[DType.uint64]()
        if hi == 0:
            return nat_small(a[0] * b[0])
        return [a[0] * b[0], hi]
    return big_mul(a, b)


def nat_div(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """a / b, with a / 0 = 0."""
    if len(b) == 0:
        return List[UInt64]()
    if len(a) <= 1 and len(b) == 1:
        return nat_small((a[0] if len(a) == 1 else 0) // b[0])
    return big_div(a, b)


def nat_mod(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    """a % b, with a % 0 = a."""
    if len(b) == 0:
        return a.copy()
    if len(a) <= 1 and len(b) == 1:
        return nat_small((a[0] if len(a) == 1 else 0) % b[0])
    return big_mod(a, b)


def nat_gcd(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    if len(a) <= 1 and len(b) <= 1:
        return nat_small(gcd_1(a[0] if len(a) == 1 else 0, b[0] if len(b) == 1 else 0))
    return big_gcd(a, b)


def nat_pow(base: List[UInt64], k: UInt64) -> List[UInt64]:
    if k == 0:
        return nat_small(1)
    if len(base) == 0:
        return List[UInt64]()
    if len(base) == 1 and base[0] == 1:
        return nat_small(1)
    return big_pow(base, k)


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
