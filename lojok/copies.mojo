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

from std.bit import count_trailing_zeros, pop_count, rotate_bits_left
from std.sys import CompilationTarget
from std.sys._assembly import inlined_assembly

from lojok.io import release, release_pages, reserve
from lojok.level import SPtr
from lojok.store import node_ptr, NODE_STEP, FIRST_NODE, MAX_NODES, KIND_BITS, node_number, E_APP, E_BVAR, E_LAM, E_PI, E_PROJ, E_LET, MASK_WIDE, Masks, Reps, NONE, _LBR_SHIFT, COPIES_LOG2, PARTS_AT, copies_bytes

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


# the kind of a node, in two bits of its first part that are free there: a
# rank among at most 31 variables is below 2^31, and the second lowest bit of
# a node's id is 0. An application has neither.
comptime _LAM: UInt64 = 1 << 31
comptime _PI: UInt64 = 1 << 33
comptime _PROJ: UInt64 = _LAM | _PI


def open_copies(s: SPtr, n: Int) raises:
    """Start on the copies among about n nodes."""
    close_copies(s)
    var k = 10
    while (1 << k) <= n:
        k += 1
    if k > COPIES_LOG2:
        raise Error("too many expressions")
    s[].cp_tab = U64s(unsafe_from_address=reserve(copies_bytes(k)))
    s[].cp_log2 = k
    s[].cp_done = FIRST_NODE


def close_copies(s: SPtr):
    if s[].cp_log2 > 0:
        release(Int(s[].cp_tab), copies_bytes(s[].cp_log2))
        s[].cp_log2 = 0


@always_inline
def _marked[mark: UInt64](part: UInt64) -> UInt64:
    """part | mark, for one bit in one instruction."""
    comptime if CompilationTarget._has_feature["sse4.2"]():
        return inlined_assembly["btsq $2, $0", UInt64, constraints="=r,0,i,~{flags}", has_side_effect=False](part, count_trailing_zeros(mark))
    else:
        return part | mark


@always_inline
def new_node[by: Int](base: Int) -> UInt32:
    """base + by. LLVM would work it out in front of all its uses, where it
    takes a register from what runs more often."""
    comptime if by == 0 or not CompilationTarget.is_x86():
        return UInt32(base + by)
    else:
        comptime assert by == 4
        return inlined_assembly["leal 4(${1:q}), $0", UInt32, constraints="=r,r", has_side_effect=False](base)


comptime BEHIND = (
    CompilationTarget.has_avx512f()
    and CompilationTarget._has_feature["avx512vl"]()
    and CompilationTarget._has_feature["avx512vbmi"]()
    and CompilationTarget._has_feature["avx512bw"]()
    and CompilationTarget._has_feature["avx512dq"]()
    and CompilationTarget._has_feature["bmi2"]()
)
"""Whether a first node may have no place in the table: with the features
that run512 needs, by which the loader then reads (lines.RUN512)."""

comptime _LOOKS = 3
"""How many places of its own a node has in a table with NEAR."""


struct CopyTable[NEAR: Bool = False](TrivialRegisterPassable):
    """The open-addressed table of the first nodes, over Store.cp_tab. A place
    holds both parts of a node, which say all about it but its numbering, and
    the first node with these parts. A part is an operand's first node and the
    variables that the operand reads, counted among the ones that the node reads.
    The nodes lie at the start of the memory and the parts from PARTS_AT on, so
    that one index reaches both.

    With NEAR a node's first _LOOKS places follow from the later one of its
    operands' first nodes. The nodes of a term, and those of its copies, then
    have places as close to each other as in the file, mostly in the
    processor's cache already. Only where others have taken all of these, the
    search goes on at the place that the hash gives. As nothing ever leaves the
    table, a free place ends it either way."""

    var parts: Pointer[UInt8, MutUntrackedOrigin]
    var mask: UInt64
    """The bits of 4 times the number of a place."""

    @always_inline
    def __init__(out self, s: SPtr):
        self.parts = s[].cp_tab.unsafe_bitcast[UInt8]().unsafe_offset(PARTS_AT)
        self.mask = (UInt64(4) << UInt64(s[].cp_log2)) - 4

    def __init__(out self, memory: Int, log2: Int):
        """The table of 2^log2 places in copies_bytes(log2) at `memory`."""
        self.parts = {unsafe_from_address = memory + PARTS_AT}
        self.mask = (UInt64(4) << UInt64(log2)) - 4

    @always_inline
    def first[by: Int = 0](self, base: Int, pa: UInt64, pb: UInt64) -> UInt32:
        """The first node with these parts, which is base + by if there is none
        yet."""
        var h: UInt64
        comptime if Self.NEAR:
            h = (max(pa, pb) >> 32) & self.mask
            comptime for _ in range(_LOOKS):
                if self._holds(h, pa, pb):
                    return self._node(h)[]
                if self._node(h)[] == 0:
                    var e = new_node[by](base)
                    self._put(h, e, pa, pb)
                    return e
                h = (h + 4) & self.mask
        comptime if CompilationTarget._has_feature["sse4.2"]():
            # crc32 starts from 32 bits: the first operand's node will do, as
            # the variables that it reads seldom make a difference. The
            # rotation brings it there without a copy of pa.
            h = inlined_assembly["crc32q $1, $0", UInt64, constraints="=r,r,0", has_side_effect=False](pb, rotate_bits_left[32](pa))
        else:
            h = (((pa * 0x9E3779B97F4A7C15) ^ pb) * 0xBF58476D1CE4E5B9) >> 24
        h &= self.mask
        # The first place on its own: a loop from there would keep a copy of h.
        if self._holds(h, pa, pb):
            return self._node(h)[]
        # Each case puts the node by itself: behind both, the address of the
        # parts would take a register.
        if self._node(h)[] == 0:
            var e = new_node[by](base)
            comptime if BEHIND and not Self.NEAR:
                e = self._behind(e, pa, pb)
            self._put(h, e, pa, pb)
            return e
        while True:
            h = (h + 4) & self.mask
            if self._holds(h, pa, pb):
                return self._node(h)[]
            if self._node(h)[] == 0:
                var e = new_node[by](base)
                comptime if BEHIND and not Self.NEAR:
                    e = self._behind(e, pa, pb)
                self._put(h, e, pa, pb)
                return e

    @no_inline
    def _behind(self, e: UInt32, pa: UInt64, pb: UInt64) -> UInt32:
        """The first node with the parts of e, which have no place: run512
        gives none to a node that comes right after an operand which is its
        own first node, as no earlier node can be a copy of it. So a first
        node without a place lies right after the later one of the operands'
        first nodes, and that node is looked at here. Returns e if it is no
        copy."""
        var kind = pa & _PROJ
        if kind == _PROJ:
            return e
        var c = Int(max(pa & ~_PROJ, pb) >> 32) + NODE_STEP
        if c >= Int(e):
            return e
        var m = Masks()[unsafe_offset=c]
        if Int64(m) <= 0:
            return e
        var words = node_ptr().unsafe_offset(c).unsafe_bitcast[UInt64]()
        var w0 = words[unsafe_offset=0]
        var kd = UInt32(w0) & KIND_BITS
        var qa = _part(Int(w0 >> 32), m)
        var b = Int(UInt32(words[unsafe_offset=1]))
        var qb: UInt64
        if kind == 0:
            if kd != E_APP:
                return e
            qb = _part(b, m)
        else:
            if kd != UInt32(E_LAM if kind == _LAM else E_PI):
                return e
            qa |= kind
            qb = _part(b, (m << 1) | 1)
        if qa != pa or qb != pb:
            return e
        return Reps()[unsafe_offset=c]

    @always_inline
    def _put(self, h: UInt64, e: UInt32, pa: UInt64, pb: UInt64):
        var t = self.parts.unsafe_offset(4 * h).unsafe_bitcast[UInt64]()
        t[unsafe_offset=0] = pa
        t[unsafe_offset=1] = pb
        self._node(h)[] = e

    @always_inline
    def _holds(self, h: UInt64, pa: UInt64, pb: UInt64) -> Bool:
        """Whether the place h has these parts."""
        var t = self.parts.unsafe_offset(4 * h).unsafe_bitcast[UInt64]()
        return t[unsafe_offset=0] == pa and t[unsafe_offset=1] == pb

    @always_inline
    def _node(self, h: UInt64) -> Pointer[UInt32, MutUntrackedOrigin]:
        """The node at the place h, 0 for none."""
        return self.parts.unsafe_offset(Int(h)).unsafe_offset(-PARTS_AT).unsafe_bitcast[UInt32]()

    @always_inline
    def first_binder(self, e: Int, is_pi: Bool, pa: UInt64, pb: UInt64) -> UInt32:
        """`first` for a lambda or Pi e with type part pa and body part pb. Its
        own variable is the body's first."""
        return self.first(e, _marked[_PI](pa) if is_pi else _marked[_LAM](pa), pb)

    @always_inline
    def fill(self, i: Int):
        """Set the entry of node i in Store.reps."""
        comptime masks = Masks()
        comptime reps = Reps()
        var m = masks[unsafe_offset=i]
        var r = UInt32(i)
        # The loader has merged equal closed nodes, the mask of a node that
        # reads past variable 62 is not exact, and a rank has 31 bits, one of
        # them for the variable of a binder.
        if Int64(m) > 0 and pop_count(m) <= 30:
            var words = node_ptr().unsafe_offset(i).unsafe_bitcast[UInt64]()
            var w0 = words[unsafe_offset=0]
            var w1 = words[unsafe_offset=1]
            var a = Int(w0 >> 32)
            var b = Int(UInt32(w1))
            var kd = UInt32(w0) & KIND_BITS
            if kd == E_APP:
                r = self.first(i, _part(a, m), _part(b, m))
            elif kd == E_LAM or kd == E_PI:
                r = self.first_binder(i, kd == E_PI, _part(a, m), _part(b, (m << 1) | 1))
            elif kd == E_PROJ:
                r = self.first(i, _part(a, m) | _PROJ, w1)
            elif kd == E_BVAR:
                r = self.first(i, _PROJ, 0xFFFF_FFFF_FFFF_FFFF)
        reps[unsafe_offset=i] = r


@always_inline
def _part(e: Int, m: UInt64) -> UInt64:
    """The part for the operand e of a node, whose mask in the terms of e is
    m."""
    return UInt64(Reps()[unsafe_offset=e]) << 32 | ranks(Masks()[unsafe_offset=e], m)


@no_inline
def add_copies(s: SPtr, end: Int) raises:
    """Fill s.reps for the nodes from cp_done up to `end`, which must be
    finished and have their masks."""
    if node_number(end) > MAX_NODES:
        raise Error("too many expressions")
    if node_number(end) >= (1 << s[].cp_log2):
        grow_copies(s, end)
        return
    var tab = CopyTable(s)
    for i in range(s[].cp_done, end, NODE_STEP):
        tab.fill(i)
    s[].cp_done = end


@no_inline
def grow_copies(s: SPtr, end: Int) raises:
    """Do again what was done, with a table for twice as many nodes as there
    are up to `end`."""
    open_copies(s, 2 * (node_number(end)))
    add_copies(s, end)


def find_copies(s: SPtr) raises:
    """Fill s.reps for the nodes there are, or finish that when the loader
    has begun it. To be called once."""
    var end = s[].count
    if s[].cp_log2 == 0:
        open_copies(s, s[].num_exprs())
    add_copies(s, end)
    close_copies(s)
    s[].num_reps = end


# ----------------------------------------------------------------------
# the check of --verify-*


def verify_copies(s: SPtr) raises -> Int:
    """The number of nodes whose mask or representative is wrong, by the
    definitions and without `ranks` or the table. The operands of a node come
    before it, so a node may rely on what was found for them."""
    var bad = 0
    var map = List[UInt32](length=65, fill=NONE)
    for i in range(FIRST_NODE, s[].count, NODE_STEP):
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
    var kd = nd.info & KIND_BITS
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
    var kd = x.info & KIND_BITS
    if kd != (y.info & KIND_BITS):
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
