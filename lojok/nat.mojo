"""Nat literal arithmetic for the kernel's Nat extension (`reduce_nat` in
the official `type_checker.cpp`). Values are little-endian 64-bit limbs
with no leading zero limb; zero is the empty list. Single-limb and bitwise
operations are done here, the rest in bignum.mojo.
"""

from std.bit import pop_count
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
def copy_limbs(to: Pointer[UInt64, MutUntrackedOrigin], p: Pointer[UInt64, _], n: Int):
    """Copy n limbs from p to other memory."""
    var i = 0
    while i + 16 <= n:
        comptime for j in range(4):
            to.unsafe_offset(i + 4 * j).unsafe_store(p.unsafe_offset(i + 4 * j).unsafe_load[width=4]())
        i += 16
    while i < n:
        to[unsafe_offset=i] = p[unsafe_offset=i]
        i += 1


@always_inline
def same_limbs(p: Pointer[UInt64, _], q: Pointer[UInt64, _], n: Int) -> Bool:
    var i = 0
    while i + 8 <= n:
        var x = p.unsafe_offset(i).unsafe_load[width=4]() ^ q.unsafe_offset(i).unsafe_load[width=4]()
        var y = p.unsafe_offset(i + 4).unsafe_load[width=4]() ^ q.unsafe_offset(i + 4).unsafe_load[width=4]()
        if (x | y).reduce_or() != 0:
            return False
        i += 8
    while i < n:
        if p[unsafe_offset=i] != q[unsafe_offset=i]:
            return False
        i += 1
    return True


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
    if c != 0:
        # a carry goes through limbs of ones, a borrow through zeros
        comptime PASS = UInt64(0) if sub else ~UInt64(0)
        while i + 8 <= n:
            var x = p.unsafe_offset(i).unsafe_load[width=4]() ^ PASS
            var y = p.unsafe_offset(i + 4).unsafe_load[width=4]() ^ PASS
            if (x | y).reduce_or() != 0:
                break
            var to = SIMD[DType.uint64, 4](~PASS)
            r.unsafe_offset(i).unsafe_store(to)
            r.unsafe_offset(i + 4).unsafe_store(to)
            i += 8
        while i < n and c != 0:
            c = _limb[sub](c, p[unsafe_offset=i], 0, r[unsafe_offset=i])
            i += 1
    copy_limbs(Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=Int(r.unsafe_offset(i))), p.unsafe_offset(i), n - i)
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


@always_inline
def _bitwise[op: Int](a: List[UInt64], b: List[UInt64], n: Int, mut out: List[UInt64]):
    """out[0..n) = a & b, a | b or a ^ b for op = 0, 1, 2."""
    var p = a.unsafe_ptr()
    var q = b.unsafe_ptr()
    var r = out.unsafe_ptr()
    for i in range(n):
        comptime if op == 0:
            r[unsafe_offset=i] = p[unsafe_offset=i] & q[unsafe_offset=i]
        elif op == 1:
            r[unsafe_offset=i] = p[unsafe_offset=i] | q[unsafe_offset=i]
        else:
            r[unsafe_offset=i] = p[unsafe_offset=i] ^ q[unsafe_offset=i]


def nat_land(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    var n = min(len(a), len(b))
    var out = List[UInt64](unsafe_uninit_length=n)
    _bitwise[0](a, b, n, out)
    _norm(out)
    return out^


def nat_lor(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    if len(a) < len(b):
        return nat_lor(b, a)
    var out = a.copy()
    _bitwise[1](a, b, len(b), out)
    return out^


def nat_xor(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    if len(a) < len(b):
        return nat_xor(b, a)
    var out = a.copy()
    _bitwise[2](a, b, len(b), out)
    _norm(out)
    return out^


def nat_shl(a: List[UInt64], k: UInt64) -> List[UInt64]:
    var n = len(a)
    if n == 0:
        return List[UInt64]()
    var limbs = Int(k // 64)
    var bits = k % 64
    var out = List[UInt64](capacity=limbs + n + 1)
    out.resize(limbs, 0)
    out.resize(unsafe_uninit_length=limbs + n)
    var p = a.unsafe_ptr()
    var r = out.unsafe_ptr().unsafe_offset(limbs)
    if bits == 0:
        for i in range(n):
            r[unsafe_offset=i] = p[unsafe_offset=i]
        return out^
    r[] = p[] << bits
    for i in range(1, n):
        r[unsafe_offset=i] = (p[unsafe_offset=i] << bits) | (p[unsafe_offset=i - 1] >> (64 - bits))
    var top = p[unsafe_offset=n - 1] >> (64 - bits)
    if top != 0:
        out.append(top)
    return out^


def nat_shr(a: List[UInt64], s: List[UInt64]) -> List[UInt64]:
    if len(s) > 1 or len(a) == 0:
        return List[UInt64]()
    var k = s[0] if len(s) == 1 else 0
    if k >= UInt64(64 * len(a)):
        return List[UInt64]()
    var limbs = Int(k // 64)
    var bits = k % 64
    var n = len(a) - limbs
    var out = List[UInt64](unsafe_uninit_length=n)
    var p = a.unsafe_ptr().unsafe_offset(limbs)
    var r = out.unsafe_ptr()
    if bits == 0:
        for i in range(n):
            r[unsafe_offset=i] = p[unsafe_offset=i]
        return out^
    for i in range(n - 1):
        r[unsafe_offset=i] = (p[unsafe_offset=i] >> bits) | (p[unsafe_offset=i + 1] << (64 - bits))
    r[unsafe_offset=n - 1] = p[unsafe_offset=n - 1] >> bits
    _norm(out)
    return out^


# The operations of reduce_nat by number: Nat.add, sub, mul, pow, gcd, mod,
# div, beq, ble, land, lor, xor, shiftLeft and shiftRight, as listed by
# kernel.nat_op_names, then Nat.succ and the ones on byte arrays.
comptime OP_ADD: UInt32 = 0
comptime OP_SUB: UInt32 = 1
comptime OP_MUL: UInt32 = 2
comptime OP_POW: UInt32 = 3
comptime OP_GCD: UInt32 = 4
comptime OP_MOD: UInt32 = 5
comptime OP_DIV: UInt32 = 6
comptime OP_BEQ: UInt32 = 7
comptime OP_BLE: UInt32 = 8
comptime OP_LAND: UInt32 = 9
comptime OP_LOR: UInt32 = 10
comptime OP_XOR: UInt32 = 11
comptime OP_SHL: UInt32 = 12
comptime OP_SHR: UInt32 = 13
comptime OP_SUCC: UInt32 = 14
comptime OP_BYTES: UInt32 = 15

comptime NAT_MAX_FAST = UInt64(1024)
"""With a limit of at least so many bytes, no operation of op_word or op_wide
is one that the kernel refuses because of its size."""


@always_inline
def op_word(op: UInt32, x: UInt64, y: UInt64, mut r: UInt64) -> Bool:
    """r = operation op on x and y, 1 or 0 for a comparison. False if it is
    not one of the binary operations, if the result needs more than 64 bits,
    or if y is an exponent above 2^32, which the kernel refuses."""
    if op == OP_ADD:
        r = x + y
        return r >= x
    if op == OP_SUB:
        r = x - y if x > y else 0
    elif op == OP_MUL:
        var p = x.cast[DType.uint128]() * y.cast[DType.uint128]()
        r = p.cast[DType.uint64]()
        return (p >> 64) == 0
    elif op == OP_DIV:
        r = x // y if y != 0 else 0
    elif op == OP_MOD:
        r = x % y if y != 0 else x
    elif op == OP_BEQ:
        r = UInt64(1) if x == y else 0
    elif op == OP_BLE:
        r = UInt64(1) if x <= y else 0
    elif op == OP_LAND:
        r = x & y
    elif op == OP_LOR:
        r = x | y
    elif op == OP_XOR:
        r = x ^ y
    elif op == OP_SHL:
        if x == 0:
            r = 0
            return True
        if y >= 64:
            return False
        r = x << y
        return (r >> y) == x
    elif op == OP_SHR:
        r = x >> y if y < 64 else 0
    elif op == OP_GCD:
        r = gcd_1(x, y)
    elif op == OP_POW:
        return _pow_word(x, y, r)
    else:
        return False
    return True


@no_inline
def _pow_word(x: UInt64, y: UInt64, mut r: UInt64) -> Bool:
    if y > 0xFFFF_FFFF:
        return False
    if y == 0 or x <= 1:
        r = 1 if y == 0 else x
        return True
    if y >= 64:
        return False
    r = 1
    for _ in range(Int(y)):
        var p = r.cast[DType.uint128]() * x.cast[DType.uint128]()
        if (p >> 64) != 0:
            return False
        r = p.cast[DType.uint64]()
    return True


def op_wide(op: UInt32, x: UInt128, y: UInt128, mut r: UInt128) -> Bool:
    """op_word for 128 bits. Also False for powers, gcds, and divisions by
    anything but a power of two."""
    if op == OP_ADD:
        r = x + y
        return r >= x
    if op == OP_SUB:
        r = x - y if x > y else 0
    elif op == OP_MUL:
        r = x * y
        return (x >> 64) == 0 and (y >> 64) == 0
    elif op == OP_MOD or op == OP_DIV:
        if y == 0 or (y & (y - 1)) != 0:
            return False
        r = x & (y - 1) if op == OP_MOD else x >> UInt128(pop_count(y - 1))
    elif op == OP_BEQ:
        r = UInt128(1) if x == y else 0
    elif op == OP_BLE:
        r = UInt128(1) if x <= y else 0
    elif op == OP_LAND:
        r = x & y
    elif op == OP_LOR:
        r = x | y
    elif op == OP_XOR:
        r = x ^ y
    elif op == OP_SHL:
        if x == 0:
            r = 0
            return True
        if y >= 128:
            return False
        r = x << y
        return (r >> y) == x
    elif op == OP_SHR:
        r = x >> y if y < 128 else 0
    else:
        return False
    return True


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
