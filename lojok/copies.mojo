"""Copies among the loaded terms.

A term under other binders is written with other variable numbers, so an
export holds many nodes that are the same term up to numbering. Two nodes
are copies when they are equal up to an order-preserving renaming of their
loose variables, binder names and infos aside. `find_copies` gives every
node the first node that it is a copy of. A copy means what that node means
once each of its variables, in order, has the value that the copy reads
there, so the fast engine can work on the first node for both.

Diesis (github.com/michaelreaton/Diesis, Apache-2.0) names its loaded terms
like this. Only the idea is from there.
"""

from std.bit import pop_count
from std.sys import CompilationTarget
from std.sys._assembly import inlined_assembly

from lojok.io import reserve, release
from lojok.level import SPtr
from lojok.store import E_APP, E_BVAR, E_LAM, E_PI, E_PROJ, E_LET, MASK_WIDE, NONE, _LBR_SHIFT

comptime U32s = Pointer[UInt32, MutUntrackedOrigin]
comptime U64s = Pointer[UInt64, MutUntrackedOrigin]


@always_inline
def ranks(x: UInt64, m: UInt64) -> UInt64:
    """The bits of x at the places that are set in m, packed together: which
    of m's variables, counted in order, x reads. x must be a subset of m."""
    comptime if CompilationTarget._has_feature["bmi2"]():
        return inlined_assembly["pext $2, $1, $0", UInt64, constraints="=r,r,r", has_side_effect=False](x, m)
    else:
        var r: UInt64 = 0
        var bit: UInt64 = 1
        var rest = m
        while rest != 0:
            if (x & rest & (~rest + 1)) != 0:
                r |= bit
            bit <<= 1
            rest &= rest - 1
        return r


@always_inline
def _slot(pa: UInt64, pb: UInt64, k: UInt32) -> Int:
    """The first place to look for a node in a table of 2^k."""
    comptime if CompilationTarget._has_feature["sse4.2"]():
        var h = inlined_assembly["crc32q $1, $0", UInt64, constraints="=r,r,0", has_side_effect=False](pa, UInt64(0))
        h = inlined_assembly["crc32q $1, $0", UInt64, constraints="=r,r,0", has_side_effect=False](pb, h)
        return Int(UInt32(h) >> (32 - k))
    else:
        return Int((((pa * 0x9E3779B97F4A7C15) ^ pb) * 0xBF58476D1CE4E5B9) >> UInt64(64 - k))


# the kind of a node, in two bits of its first part that are free there: a
# node number is below 2^31 - 1, and so is a rank among at most 31 variables.
# An application has neither.
comptime _BINDER: UInt64 = 1 << 31
comptime _PROJ: UInt64 = 1 << 63


@no_inline
def find_copies(s: SPtr) raises:
    """Fill s.reps for the nodes there are, which must all be finished and
    have their masks."""
    var n = s[].count
    if n >= (1 << 31) - 1:
        raise Error("too many expressions")
    if s[].num_reps > 0:
        release(Int(s[].reps), s[].num_reps * 4)
    s[].num_reps = max(n, 1)
    s[].reps = U32s(unsafe_from_address=reserve(s[].num_reps * 4))
    var k = UInt32(10)
    while (1 << Int(k)) <= n:
        k += 1
    var size = 1 << Int(k)
    # an open-addressed table of the first nodes: both parts of the node,
    # which say all about it but its numbering, and its number. A part is an
    # operand's first node plus one, and the variables that the operand reads,
    # counted among the ones that the node reads.
    var tab = U64s(unsafe_from_address=reserve(24 * size))
    # for each node its first node plus one, in the high half
    var rep = U64s(unsafe_from_address=reserve(s[].num_reps * 8))
    var masks = s[].masks
    var words = s[].nodes.unsafe_bitcast[UInt64]()
    var bvar = UInt64(0)
    var i = 0
    while i < n:
        var m = masks[unsafe_offset=i]
        # the loader has merged equal closed nodes, the mask of a node that
        # reads past variable 62 is not exact, and a rank has 31 bits, one of
        # them for the variable of a binder
        if Int64(m) <= 0 or pop_count(m) > 30:
            rep[unsafe_offset=i] = UInt64(i + 1) << 32
            i += 1
            continue
        var w0 = words[unsafe_offset=2 * i]
        var a = Int(w0 >> 32)
        var kd = UInt32(w0) & 0xF
        var pa: UInt64
        var pb: UInt64
        if kd == E_APP:
            var b = Int(UInt32(words[unsafe_offset=2 * i + 1]))
            pa = rep[unsafe_offset=a] | ranks(masks[unsafe_offset=a], m)
            pb = rep[unsafe_offset=b] | ranks(masks[unsafe_offset=b], m)
        elif kd == E_LAM or kd == E_PI:
            var b = Int(UInt32(words[unsafe_offset=2 * i + 1]))
            pa = rep[unsafe_offset=a] | ranks(masks[unsafe_offset=a], m) | _BINDER | (w0 << 63)
            # the node's own variable is the body's first
            pb = rep[unsafe_offset=b] | ranks(masks[unsafe_offset=b], (m << 1) | 1)
        elif kd == E_PROJ:
            pa = rep[unsafe_offset=a] | ranks(masks[unsafe_offset=a], m) | _PROJ
            pb = words[unsafe_offset=2 * i + 1]
        else:
            var r = UInt64(i + 1) << 32
            if kd == E_BVAR:
                if bvar == 0:
                    bvar = r
                r = bvar
            rep[unsafe_offset=i] = r
            i += 1
            continue
        var j = _slot(pa, pb, k)
        while True:
            var o = tab[unsafe_offset=3 * j]
            if o == pa and tab[unsafe_offset=3 * j + 1] == pb:
                rep[unsafe_offset=i] = tab[unsafe_offset=3 * j + 2]
                break
            if o == 0:
                var r = UInt64(i + 1) << 32
                rep[unsafe_offset=i] = r
                tab[unsafe_offset=3 * j] = pa
                tab[unsafe_offset=3 * j + 1] = pb
                tab[unsafe_offset=3 * j + 2] = r
                break
            j = (j + 1) & (size - 1)
        i += 1
    var reps = s[].reps
    for i in range(n):
        reps[unsafe_offset=i] = UInt32(rep[unsafe_offset=i] >> 32) - 1
    release(Int(rep), s[].num_reps * 8)
    release(Int(tab), 24 * size)


# ----------------------------------------------------------------------
# the check of --verify-*


def verify_copies(s: SPtr) raises -> Int:
    """The number of nodes whose mask or representative is wrong, by the
    definitions and without `ranks` or the table. The operands of a node come
    before it, so a node may rely on what was found for them."""
    var bad = 0
    var map = List[UInt32](length=65, fill=NONE)
    for i in range(s[].count):
        if not _mask_ok(s, i):
            bad += 1
        var r = Int(s[].reps[unsafe_offset=i])
        if r != i and not _copy_ok(s, i, r, map):
            bad += 1
    return bad


def _reads(s: SPtr, e: UInt32, v: Int) -> Bool:
    return ((s[].masks[unsafe_offset=Int(e)] >> UInt64(v)) & 1) != 0


def _mask_ok(s: SPtr, i: Int) -> Bool:
    """Whether the mask of node i, if exact, follows from its operands."""
    var m = s[].masks[unsafe_offset=i]
    if (m & MASK_WIDE) != 0:
        return True
    var nd = s[].nodes[unsafe_offset=i]
    var kd = nd.info & 0xF
    if (nd.info >> _LBR_SHIFT) == 0:
        return m == 0
    if kd == E_BVAR:
        return nd.a < 63 and m == UInt64(1) << UInt64(nd.a)
    if kd != E_APP and kd != E_LAM and kd != E_PI and kd != E_PROJ and kd != E_LET:
        return m == 0
    for v in range(63):
        var want = _reads(s, nd.a, v)
        if kd == E_APP or kd == E_LET:
            want = want or _reads(s, nd.b, v)
        elif kd != E_PROJ:
            want = want or _reads(s, nd.b, v + 1)
        if kd == E_LET:
            want = want or _reads(s, nd.c, v + 1)
        if want != (((m >> UInt64(v)) & 1) != 0):
            return False
    return True


def _copy_ok(s: SPtr, i: Int, r: Int, mut map: List[UInt32]) -> Bool:
    """Whether node i is a copy of the earlier node r."""
    var m = s[].masks[unsafe_offset=i]
    var mr = s[].masks[unsafe_offset=r]
    if r > i or (m & MASK_WIDE) != 0 or (mr & MASK_WIDE) != 0 or Int(s[].reps[unsafe_offset=r]) != r:
        return False
    # map[v + 1] is what r calls i's variable v; the body of a binder calls
    # them one higher, and its own variable 0 in both
    var w = 0
    map[0] = 0
    for v in range(63):
        map[v + 1] = NONE
        if ((m >> UInt64(v)) & 1) != 0:
            while w < 63 and ((mr >> UInt64(w)) & 1) == 0:
                w += 1
            if w == 63:
                return False
            map[v + 1] = UInt32(w + 1)
            w += 1
    while w < 63:
        if ((mr >> UInt64(w)) & 1) != 0:
            return False
        w += 1
    var x = s[].nodes[unsafe_offset=i]
    var y = s[].nodes[unsafe_offset=r]
    var kd = x.info & 0xF
    if kd != (y.info & 0xF):
        return False
    if kd == E_BVAR:
        return True
    if not _operand_ok(s, x.a, y.a, map, 1):
        return False
    if kd == E_PROJ:
        return x.b == y.b and x.c == y.c
    if kd == E_APP:
        return _operand_ok(s, x.b, y.b, map, 1)
    return (kd == E_LAM or kd == E_PI) and _operand_ok(s, x.b, y.b, map, 0)


def _operand_ok(s: SPtr, x: UInt32, y: UInt32, map: List[UInt32], up: Int) -> Bool:
    """Whether the operands x and y are copies of one node and read the same
    variables. up is 0 for the body of a binder and 1 otherwise."""
    if s[].reps[unsafe_offset=Int(x)] != s[].reps[unsafe_offset=Int(y)]:
        return False
    if s[].masks[unsafe_offset=Int(x)] == 0 and s[].masks[unsafe_offset=Int(y)] == 0:
        return x == y
    var seen = 0
    for v in range(63):
        if _reads(s, x, v):
            var t = map[v + up]
            if t == NONE or not _reads(s, y, Int(t) - up):
                return False
            seen += 1
        if _reads(s, y, v):
            seen -= 1
    return seen == 0
