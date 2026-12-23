"""The search for copies on a thread of its own (-j N).

It finds what copies.find_copies finds, while other threads load the nodes
that come later and check the declarations that come earlier.
"""

from std.atomic import Atomic
from std.bit import pop_count
from std.memory import Allocation, Layout, alloc, dealloc
from std.sys import CompilationTarget
from std.sys._assembly import inlined_assembly
from std.sys.intrinsics import prefetch

from lojok.copies import U32s, U64s, _BINDER, _PROJ, ranks
from lojok.io import release, reserve
from lojok.level import SPtr
from lojok.store import E_APP, E_BVAR, E_LAM, E_PI, E_PROJ
from lojok.threads import Pool, nap_us

comptime MAX_COPIES = (1 << 31) - 1


@always_inline
def _place(pa: UInt64, pb: UInt64, size: UInt64) -> Int:
    """The first place to look for a node in a table of `size`, which is at
    most 2^32."""
    var h: UInt64
    comptime if CompilationTarget._has_feature["sse4.2"]():
        h = inlined_assembly["crc32q $1, $0", UInt64, constraints="=r,r,0", has_side_effect=False](pa, UInt64(0))
        h = inlined_assembly["crc32q $1, $0", UInt64, constraints="=r,r,0", has_side_effect=False](pb, h)
    else:
        h = (((pa * 0x9E3779B97F4A7C15) ^ pb) * 0xBF58476D1CE4E5B9) >> 32
    return Int((h * size) >> 32)


@fieldwise_init
struct _Key(TrivialRegisterPassable):
    """Both parts of a node."""

    var a: UInt64
    var b: UInt64


# the kinds that are looked up
comptime _LOOKED_UP: UInt32 = (1 << E_APP) | (1 << E_LAM) | (1 << E_PI) | (1 << E_PROJ)


@always_inline
def _is_unique(m: UInt64) -> Bool:
    """Whether a node with mask m is never taken for a copy: the loader has
    merged equal closed nodes, the mask of a node that reads past variable 62
    is not exact, and a rank has 31 bits, one of them for the variable of a
    binder."""
    return Int64(m) <= 0 or pop_count(m) > 30


@always_inline
def _first(reps: U32s, i: Int) -> UInt64:
    """The first node of node i plus one, in the high half."""
    return UInt64(reps[unsafe_offset=i] + 1) << 32


@always_inline
def _parts(words: U64s, masks: U64s, reps: U32s, i: Int, m: UInt64, w0: UInt64) -> _Key:
    """The parts of node i of a kind that is looked up. Its mask is m, its
    first word w0, and its operands are done."""
    var a = Int(w0 >> 32)
    var kd = UInt32(w0) & 0xF
    var w1 = words[unsafe_offset=2 * i + 1]
    var pa = _first(reps, a) | ranks(masks[unsafe_offset=a], m)
    if kd == E_PROJ:
        return _Key(pa | _PROJ, w1)
    var b = Int(UInt32(w1))
    if kd == E_APP:
        return _Key(pa, _first(reps, b) | ranks(masks[unsafe_offset=b], m))
    # the node's own variable is the body's first
    return _Key(
        pa | _BINDER | (w0 << 63),
        _first(reps, b) | ranks(masks[unsafe_offset=b], (m << 1) | 1),
    )


struct _Copies(Movable):
    """The search of find_copies, for nodes that arrive bit by bit. It runs
    more instructions in less time and memory: it loads what later nodes need
    into the processor's cache, and its table is smaller and fuller."""

    var size: Int
    var tab: U32s
    """An open-addressed table of the first nodes, five words for each: both
    parts of the node, which say all about it but its numbering, and its
    number plus one. A part is an operand's first node plus one, and the
    variables that the operand reads, counted among the ones that the node
    reads."""
    var used: Int
    var bvar: UInt32

    def __init__(out self, size: Int) raises:
        """The table has `size` places at first."""
        self.size = size
        self.tab = U32s(unsafe_from_address=reserve(_ENTRY * size))
        self.used = 0
        self.bvar = 0

    def __deinit__(deinit self):
        release(Int(self.tab), _ENTRY * self.size)

    @no_inline
    def _grow(mut self) raises:
        var old = self.tab
        var n = self.size
        self.size = min(n + (n >> 1) + 1, 1 << 32)
        self.tab = U32s(unsafe_from_address=reserve(_ENTRY * self.size))
        for i in range(n):
            var o = _Entry(old, i)
            if o.a() == 0:
                continue
            var j = _place(o.a(), o.b(), UInt64(self.size))
            while _Entry(self.tab, j).a() != 0:
                j += 1
                if j == self.size:
                    j = 0
            _Entry(self.tab, j).set(o.a(), o.b(), o.node())
        release(Int(old), _ENTRY * n)

    @no_inline
    def run(mut self, s: SPtr, e0: Int, e1: Int) raises:
        """Take the nodes [e0, e1), which must be finished and have their
        masks."""
        # an eighth of the places stays free, so that one is found fast
        while self.used + (e1 - e0) >= self.size - (self.size >> 3):
            self._grow()
        var tab = self.tab
        var reps = s[].reps
        var size = self.size
        var used = self.used
        var bvar = self.bvar
        var masks = s[].masks
        var words = s[].nodes.unsafe_bitcast[UInt64]()
        for i in range(e0, e1):
            # first what the operands have, then the place in the table
            comptime NEAR = 32
            comptime FAR = 72
            var g = i + FAR
            if g < e1:
                var a = Int(words[unsafe_offset=2 * g] >> 32)
                var b = Int(UInt32(words[unsafe_offset=2 * g + 1]))
                if a < g:
                    prefetch(reps.unsafe_offset(a))
                    prefetch(masks.unsafe_offset(a))
                if b < g:
                    prefetch(reps.unsafe_offset(b))
                    prefetch(masks.unsafe_offset(b))
            g = i + NEAR
            if g < e1:
                var w0 = words[unsafe_offset=2 * g]
                var m = masks[unsafe_offset=g]
                if (
                    not _is_unique(m)
                    and (_LOOKED_UP >> (UInt32(w0) & 0xF)) & 1 != 0
                    and Int(w0 >> 32) < i
                    and (Int(UInt32(words[unsafe_offset=2 * g + 1])) < i or (UInt32(w0) & 0xF) == E_PROJ)
                ):
                    var q = _parts(words, masks, reps, g, m, w0)
                    prefetch(tab.unsafe_offset(5 * _place(q.a, q.b, UInt64(size))))
            var first = UInt32(i + 1)
            var m = masks[unsafe_offset=i]
            var w0 = words[unsafe_offset=2 * i]
            if _is_unique(m):
                pass
            elif (_LOOKED_UP >> (UInt32(w0) & 0xF)) & 1 != 0:
                var q = _parts(words, masks, reps, i, m, w0)
                var j = _place(q.a, q.b, UInt64(size))
                while True:
                    var o = _Entry(tab, j)
                    var oa = o.a()
                    if oa == q.a and o.b() == q.b:
                        first = o.node()
                        break
                    if oa == 0:
                        o.set(q.a, q.b, first)
                        used += 1
                        break
                    j += 1
                    if j == size:
                        j = 0
            elif UInt32(w0) & 0xF == E_BVAR:
                if bvar == 0:
                    bvar = first
                first = bvar
            reps[unsafe_offset=i] = first - 1
        self.used = used
        self.bvar = bvar


comptime _ENTRY = 20


@fieldwise_init
struct _Entry(TrivialRegisterPassable):
    var tab: U32s
    var j: Int

    @always_inline
    def _word(self, at: Int) -> U64s:
        return self.tab.unsafe_offset(5 * self.j + at).unsafe_bitcast[UInt64]()

    @always_inline
    def a(self) -> UInt64:
        """0 in a free place."""
        return self._word(0).unsafe_load[alignment=4]()

    @always_inline
    def b(self) -> UInt64:
        return self._word(2).unsafe_load[alignment=4]()

    @always_inline
    def node(self) -> UInt32:
        return self.tab[unsafe_offset=5 * self.j + 4]

    @always_inline
    def set(self, a: UInt64, b: UInt64, node: UInt32):
        self._word(0).unsafe_store[alignment=4](a)
        self._word(2).unsafe_store[alignment=4](b)
        self.tab[unsafe_offset=5 * self.j + 4] = node


def reserve_reps(s: SPtr, n: Int) raises:
    """Make room in s.reps for n nodes."""
    if s[].num_reps > 0:
        release(Int(s[].reps), s[].num_reps * 4)
    s[].num_reps = max(n, 1)
    s[].reps = U32s(unsafe_from_address=reserve(s[].num_reps * 4))


comptime _MORE = 0
comptime _NO_MORE = 1
comptime _DROP = 2
comptime _SLICE = 1 << 19


# The words that the search shares with other threads. They are reached by
# address only: a method that takes `mut self` may keep the fields of self in
# registers and write them back, over what another thread has written.
comptime _GIVEN = 0
"""The nodes below this are finished."""
comptime _STATE = 1
comptime _DONE = 2
"""The nodes below this have their final entry in s.reps."""
comptime _FAILED = 3
comptime _STORE = 4
"""The address of the store."""
comptime _EXPECTED = 5
comptime _WORDS = 6


@always_inline
def _get(words: Int, at: Int) -> Int:
    return Int(Atomic[Int64].load(Pointer[Int64, MutUntrackedOrigin](unsafe_from_address=words + 8 * at)))


@always_inline
def _set(words: Int, at: Int, v: Int):
    Atomic[Int64].store(Pointer[Int64, MutUntrackedOrigin](unsafe_from_address=words + 8 * at), Int64(v))


struct CopySearch(Movable):
    """find_copies on a thread of its own, behind the threads that load the
    nodes and ahead of the ones that read s.reps. Whoever loads nodes first
    writes each node's own number to s.reps, which is always right: it only
    says that no copy is known. So a reader that comes too early loses time
    but nothing else."""

    var words: Allocation[Int64]
    var pool: Optional[Pool]

    def __init__(out self, s: SPtr):
        self.words = alloc(Layout[Int64](length=_WORDS))
        self.pool = None
        for i in range(_WORDS):
            _set(self.at(), i, 0)
        _set(self.at(), _STORE, Int(s))

    def __deinit__(deinit self):
        self.pool = None
        dealloc(self.words^)

    @always_inline
    def at(self) -> Int:
        return Int(self.words.unsafe_ptr())

    def done_at(self) -> Int:
        """The address of the number of nodes that have their final entry in
        s.reps."""
        return self.at() + 8 * _DONE

    def start(mut self, expected: Int) raises:
        _set(self.at(), _EXPECTED, expected)
        self.pool = Pool(1, 1, self.at(), _search)

    def give(self, n: Int):
        """The nodes below n are finished."""
        _set(self.at(), _GIVEN, n)

    def end(self, complete: Bool):
        """There are no more nodes, or, unless complete, the ones there are
        do not matter any more."""
        _set(self.at(), _STATE, _NO_MORE if complete else _DROP)

    def join(mut self) raises:
        """Wait until the search has ended, which needs end()."""
        if self.pool:
            self.pool.value().join()
            self.pool = None
        if _get(self.at(), _FAILED) != 0:
            raise Error("resource: cannot look for copies")


def _search(at: Int, t: Int):
    var s = SPtr(unsafe_from_address=_get(at, _STORE))
    try:
        # about half of the nodes are first ones
        var copies = _Copies(min((_get(at, _EXPECTED) >> 2) * 3 + 2 * _SLICE, 1 << 32))
        var e0 = 0
        while True:
            # in this order: no node is given after the state changes
            var state = _get(at, _STATE)
            var given = _get(at, _GIVEN)
            if state == _DROP:
                return
            if given == e0:
                if state == _NO_MORE:
                    return
                nap_us(50)
                continue
            if given >= MAX_COPIES:
                raise Error("too many expressions")
            var e1 = min(given, e0 + _SLICE)
            copies.run(s, e0, e1)
            _set(at, _DONE, e1)
            e0 = e1
    except:
        _set(at, _FAILED, 1)
        # let nobody wait for the rest
        _set(at, _DONE, Int.MAX)
