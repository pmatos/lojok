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

from std.bit import pop_count, rotate_bits_left
from std.sys import CompilationTarget
from std.sys._assembly import inlined_assembly

from lojok.io import release, release_pages, reserve
from lojok.level import SPtr
from lojok.store import node_ptr, Reps, E_APP, E_BVAR, E_LAM, E_PI, E_PROJ, E_LET, MASK_WIDE, NONE, _LBR_SHIFT

comptime U64s = Pointer[UInt64, MutUntrackedOrigin]
comptime _HUGE = 1 << 21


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


# the kind of a node, in two bits of its first part that are free there: a
# node number is below 2^31 - 1, and so is a rank among at most 31 variables.
# An application has neither.
comptime _BINDER: UInt64 = 1 << 31
comptime _PROJ: UInt64 = 1 << 63


def open_copies(s: SPtr, n: Int) raises:
    """Start on the copies among about n nodes."""
    close_copies(s)
    if s[].rep_bytes == 0:
        s[].rep_bytes = max(s[].cap, 1) * 8
        s[].rep_words = U64s(unsafe_from_address=reserve(s[].rep_bytes))
        s[].reps = Reps(s[].rep_words.unsafe_bitcast[UInt32]())
    var k = 10
    while (1 << k) <= n:
        k += 1
    s[].cp_tab = U64s(unsafe_from_address=reserve(24 << k))
    s[].cp_log2 = k
    s[].cp_done = 0


def close_copies(s: SPtr):
    if s[].cp_log2 > 0:
        release(Int(s[].cp_tab), 24 << s[].cp_log2)
        s[].cp_log2 = 0


struct CopyTable(TrivialRegisterPassable):
    """The open-addressed table of the first nodes, over Store.cp_tab. A place
    holds both parts of a node, which say all about it but its numbering, and
    its entry of Store.rep_words. A part is an operand's entry and the variables that
    the operand reads, counted among the ones that the node reads."""

    var places: Pointer[UInt8, MutUntrackedOrigin]
    """24 bytes for each place: the parts and the entry, 0 in a free one."""
    var mask: UInt64
    """The bits of 8 times the number of a place."""
    var room: Int
    """The table must grow before it holds this node."""

    @always_inline
    def __init__(out self, s: SPtr):
        self.places = s[].cp_tab.unsafe_bitcast[UInt8]()
        self.mask = (UInt64(8) << UInt64(s[].cp_log2)) - 8
        self.room = (1 << s[].cp_log2) - 110

    @always_inline
    def first(self, e: UInt64, pa: UInt64, pb: UInt64) -> UInt64:
        """The entry of Store.rep_words for the first node with these parts. It is e,
        the entry for a node other than 0, if there is none yet."""
        var h: UInt64
        comptime if CompilationTarget._has_feature["sse4.2"]():
            # crc32 starts from 32 bits: the first operand's node will do, as
            # the variables that it reads seldom make a difference. The
            # rotation brings it there without a copy of pa.
            h = inlined_assembly["crc32q $1, $0", UInt64, constraints="=r,r,0", has_side_effect=False](pb, rotate_bits_left[32](pa))
        else:
            h = (((pa * 0x9E3779B97F4A7C15) ^ pb) * 0xBF58476D1CE4E5B9) >> 24
        h &= self.mask
        while True:
            var t = self.places.unsafe_offset(3 * h).unsafe_bitcast[UInt64]()
            if t[unsafe_offset=0] == pa and t[unsafe_offset=1] == pb:
                return t[unsafe_offset=2]
            if t[unsafe_offset=2] == 0:
                t[unsafe_offset=0] = pa
                t[unsafe_offset=1] = pb
                t[unsafe_offset=2] = e
                return e
            h = (h + 8) & self.mask

    @always_inline
    def first_binder(self, e: UInt64, is_pi: Bool, pa: UInt64, pb: UInt64) -> UInt64:
        """`first` for a lambda or Pi e with type part pa and body part pb. Its
        own variable is the body's first."""
        return self.first(e, pa | _BINDER | UInt64(Int(is_pi)) << 63, pb)

    @always_inline
    def fill(self, reps: U64s, masks: U64s, words: U64s, i: Int):
        """Set entry i of Store.rep_words from Store.masks and Store.nodes."""
        var m = masks[unsafe_offset=i]
        var r = UInt64(i) << 32
        # The loader has merged equal closed nodes, the mask of a node that
        # reads past variable 62 is not exact, and a rank has 31 bits, one of
        # them for the variable of a binder. The table cannot hold node 0.
        if Int64(m) > 0 and pop_count(m) <= 30 and i > 0:
            var w0 = words[unsafe_offset=2 * i]
            var w1 = words[unsafe_offset=2 * i + 1]
            var a = Int(w0 >> 32)
            var b = Int(UInt32(w1))
            var kd = UInt32(w0) & 0xF
            if kd == E_APP:
                r = self.first(r, reps[unsafe_offset=a] | ranks(masks[unsafe_offset=a], m), reps[unsafe_offset=b] | ranks(masks[unsafe_offset=b], m))
            elif kd == E_LAM or kd == E_PI:
                r = self.first_binder(r, kd == E_PI, reps[unsafe_offset=a] | ranks(masks[unsafe_offset=a], m), reps[unsafe_offset=b] | ranks(masks[unsafe_offset=b], (m << 1) | 1))
            elif kd == E_PROJ:
                r = self.first(r, reps[unsafe_offset=a] | ranks(masks[unsafe_offset=a], m) | _PROJ, w1)
            elif kd == E_BVAR:
                r = self.first(r, _BINDER | _PROJ, 0xFFFF_FFFF_FFFF_FFFF)
        reps[unsafe_offset=i] = r


@no_inline
def add_copies(s: SPtr, n: Int) raises:
    """Fill s.rep_words for the nodes from cp_done up to n, which must be finished
    and have their masks."""
    if n >= (1 << 31) - 1:
        raise Error("too many expressions")
    if n >= (1 << s[].cp_log2):
        grow_copies(s, n)
        return
    var tab = CopyTable(s)
    for i in range(s[].cp_done, n):
        tab.fill(s[].rep_words, s[].masks, node_ptr().unsafe_bitcast[UInt64](), i)
    s[].cp_done = n


@no_inline
def grow_copies(s: SPtr, n: Int) raises:
    """Do again what was done, with a table for twice as many nodes as n."""
    open_copies(s, 2 * n)
    add_copies(s, n)


def find_copies(s: SPtr) raises:
    """Fill s.reps for the nodes there are, or finish that when the loader
    has begun it. To be called once."""
    var n = s[].count
    if s[].cp_log2 == 0:
        open_copies(s, n)
    add_copies(s, n)
    close_copies(s)
    _pack_reps(s, n)
    s[].num_reps = max(n, 1)


@no_inline
def _pack_reps(s: SPtr, n: Int):
    """Turn rep_words into reps. Entry i moves from byte 8 * i + 4 to byte
    4 * i, so going up never writes over one that is still to come."""
    var w = s[].reps.words
    var i = 0
    while i + 32 <= n:
        comptime for j in range(4):
            var x = s[].rep_words.unsafe_offset(i + 8 * j).unsafe_load[width=8]()
            w.unsafe_offset(i + 8 * j).unsafe_store((x >> 32).cast[DType.uint32]())
        i += 32
    while i < n:
        w[unsafe_offset=i] = w[unsafe_offset=2 * i + 1]
        i += 1
    # the other half is not needed any more
    var end = (n * 4 + _HUGE - 1) & ~(_HUGE - 1)
    if end < s[].rep_bytes:
        release_pages(Int(w) + end, s[].rep_bytes - end)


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
    var nd = node_ptr()[unsafe_offset=i]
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
    var x = node_ptr()[unsafe_offset=i]
    var y = node_ptr()[unsafe_offset=r]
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
