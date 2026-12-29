"""The term store.

Names, levels and level lists are hash-consed: each structure gets one dense
32-bit id, so ids compare by structure.

Expressions are not hash-consed. lean4export already shares structure (on
mathlib, 107M nodes for 112M lines), so a global table would cost memory and
serialise loading for little gain. Each exported expression becomes one node
whose id is its export id. Structural equality is therefore not id equality;
`hash` gives a quick inequality test.

A node is 16 bytes. `info` packs the kind (4 bits), flags (7 bits) and loose
bound-variable range (21 bits); `a`, `b`, `c` are operands (see the E_*
kinds). Binder names and binder info are not stored: the kernel never looks
at them. `hashes` holds a structural hash per node that does not depend on
id assignment. A node gets its own when hash() first asks (0 means not yet),
also while threads share the store. Few nodes ever do, so only the pages of
those take memory.
"""

from std.atomic import Atomic, Ordering
from std.sys.intrinsics import prefetch

from std.bit import byte_swap
from std.sys import CompilationTarget, size_of, exit
from std.memory import ArcPointer, bitcast

from lojok.io import BytePtr, reserve, reserve_at, release, release_pages, drop_pages, share, leave
from lojok.shared import lend, take_back, lock, unlock, u64_at
from lojok.memo import Memo

comptime NONE: UInt32 = 0xFFFF_FFFF

# ---- names ----
comptime N_ANON: UInt8 = 0
comptime N_STR: UInt8 = 1
comptime N_NUM: UInt8 = 2
comptime BIG_NUM: UInt64 = 1 << 63
"""Numeric name components from here up are stored by their digits."""

# ---- levels ----
comptime L_ZERO: UInt8 = 0
comptime L_SUCC: UInt8 = 1
comptime L_MAX: UInt8 = 2
comptime L_IMAX: UInt8 = 3
comptime L_PARAM: UInt8 = 4

# ---- expressions ----
# Bit 1 tells constants and applications from the others, and bit 2 the two
# binders.
comptime E_BVAR = 0
comptime E_SORT = 1
comptime E_CONST = 2
comptime E_APP = 3
comptime E_LAM = 4
comptime E_PI = 5
comptime E_LET = 8
comptime E_NAT = 9
comptime E_STR = 16
comptime E_PROJ = 17
comptime E_COPY = 24
# A free variable made by the type checker; `a` is its index in the
# checker's local context. Never in a loaded term.
comptime E_FVAR = 32
"""Transient: a node equal to node `a`, made by parallel loading for mdata.
finish() replaces it with a copy of node `a`."""
# A byte array literal; `a` indexes the pool that string literals use.
comptime E_BYTES = 25

comptime LIST_HASH: UInt64 = 0x4C4C4953
"""Where the hash of a list of levels starts."""

comptime F_LPARAM: UInt32 = 1
comptime F_FVAR: UInt32 = 2
comptime F_NONDEP: UInt32 = 4
"""Set on a `let` node whose `nondep` field is true. Unlike the other
flags it describes the node itself and does not propagate to parents."""
comptime F_INHERITED: UInt32 = F_LPARAM | F_FVAR

comptime NEAR = 16 if CompilationTarget.has_avx512f() else 4
"""How many values an environment of the fast engine holds itself."""

# a node's info: the kind in a byte that one instruction can test in memory,
# 4 flags, and one more than the greatest loose bound variable
comptime KIND_BITS: UInt32 = 0x7F
comptime NEAR_INFO: UInt32 = 0x80 if CompilationTarget.has_avx512f() else 0
"""In the byte of the kind, marks the bound variables below NEAR and nothing
else. So one test finds a variable whose value takes one load, which nearly all
are with AVX-512."""
comptime _FLAG_SHIFT = 8
comptime _LBR_SHIFT = 12
comptime _FLAG_BITS: UInt32 = 0xF
comptime _LBR_BITS = ~UInt32((1 << _LBR_SHIFT) - 1)
comptime NONDEP_INFO: UInt32 = F_NONDEP << _FLAG_SHIFT
comptime LPARAM_INFO: UInt32 = F_LPARAM << _FLAG_SHIFT
comptime USED_INFO: UInt32 = 4 << _FLAG_SHIFT
"""In a loaded application: another application has it as its function. One
more use makes it SHARED_INFO, and later ones are not counted."""
comptime SHARED_INFO: UInt32 = 8 << _FLAG_SHIFT
"""What is no application always has this flag, so one test finds the
applications whose uses still count."""
comptime MAX_LBR = (1 << 20) - 1
comptime MASK_WIDE: UInt64 = 1 << 63
comptime MASK_FAR: UInt64 = 0xFFF8 << 48
"""The mask of a variable from 63 up. It has more bits than MASK_WIDE so that a
mask of up to 12 bits is always exact."""


@always_inline
def is_head(kind: UInt8) -> Bool:
    """Whether it is a constant or an application."""
    return (kind & 2) != 0


@always_inline
def is_binder(kind: UInt8) -> Bool:
    """Whether it is a lambda or a Pi."""
    return (kind & 4) != 0


@always_inline
def binds(kind: UInt8) -> Bool:
    """Whether it is a lambda, a Pi or a let."""
    comptime assert E_LAM == 4 and E_PI == 5 and E_LET == 8 and E_APP < 4 and E_NAT > 8
    return kind - E_LAM <= E_LET - E_LAM


@always_inline
def mix(h: UInt64, v: UInt64) -> UInt64:
    var x = (h ^ v) * 0x9E3779B97F4A7C15
    return x ^ (x >> 29)


@always_inline
def _nz(h: UInt32) -> UInt32:
    """A computed hash is never 0, which marks one not computed yet."""
    return h if h != 0 else 1


def fold(h: UInt64) -> UInt32:
    var x = h ^ (h >> 32)
    x *= 0xD6E8FEB86659FD93
    return UInt32((x ^ (x >> 32)) & 0xFFFF_FFFF)


@fieldwise_init
struct ScratchMark(TrivialRegisterPassable):
    var count: Int
    var nat_n: Int
    var nat_limbs: Int
    var str_n: Int
    var str_bytes: Int


@fieldwise_init
struct Node(TrivialRegisterPassable):
    """One expression node.

    BVAR a=index; SORT a=level; CONST a=name b=level list; APP a=fn b=arg;
    LAM/PI a=type b=body; LET a=type b=value c=body; NAT a=value (b=0) or
    nat pool index (b=1); STR a=string pool index; PROJ a=struct b=type
    name c=field index."""

    var info: UInt32
    var a: UInt32
    var b: UInt32
    var c: UInt32


comptime NODES_AT = 0x3_B000_0000
"""Where the process's nodes start, above the only FastChecker of a process that
has one. An x86 address can hold a constant below 2^31, so with the ids below
reaching a node takes no pointer from memory."""
comptime NODE_BYTES = 32
"""What a node takes: a Node, its mask (Store.masks), its hash and the first
node that it is a copy of (Store.reps)."""
comptime NODE_STEP = NODE_BYTES // 8
comptime FIRST_NODE = (NODES_AT - 0x7000_0000) // 8 + 1
"""The ids of the nodes go on from here in steps of NODE_STEP. An address can hold an id times
8, so an id reaches its node in one instruction. As none is 0, the tables
keyed by nodes need no other mark for an empty place."""
comptime MAX_NODES = ((1 << 32) - FIRST_NODE) // NODE_STEP - 128


struct NodePart[T: TrivialRegisterPassable, AT: Int](TrivialRegisterPassable):
    """What every node has at byte AT, by the node's id."""

    @always_inline
    def __init__(out self):
        pass

    @always_inline
    def unsafe_offset(self, id: Int) -> Pointer[Self.T, MutUntrackedOrigin]:
        return Pointer[UInt8, MutUntrackedOrigin](
            unsafe_from_address=NODES_AT - 8 * FIRST_NODE + Self.AT
        ).unsafe_offset(8 * id).unsafe_bitcast[Self.T]()

    @always_inline
    def beyond[by: Int](self, id: Int) -> Pointer[Self.T, MutUntrackedOrigin]:
        """The same as unsafe_offset(id + by), with `by` in the address."""
        return NodePart[Self.T, Self.AT + 8 * by]().unsafe_offset(id)

    @always_inline
    def __getitem__(self, *, unsafe_offset: Int) -> ref[MutUntrackedOrigin] Self.T:
        return self.unsafe_offset(unsafe_offset)[]


@always_inline
def node_ptr() -> NodePart[Node, 0]:
    """The nodes of all stores of this process."""
    return {}


comptime Masks = NodePart[UInt64, 16]
comptime Hashes = NodePart[UInt32, 24]
comptime Reps = NodePart[UInt32, 28]


comptime COPIES_LOG2 = 29
"""The most places that the table of copies.mojo can have, as a power of 2."""
comptime PARTS_AT = 4 << COPIES_LOG2
"""Where its second part starts. An x86 address can hold this constant."""


def copies_bytes(log2: Int) -> Int:
    """The address space of that table with 2^log2 places: 4 bytes for each,
    and 16 more from PARTS_AT on."""
    return PARTS_AT + (16 << log2)


@always_inline
def node_id(number: Int) -> Int:
    """The id of the node of that number, counted from 0."""
    return number * NODE_STEP + FIRST_NODE


@always_inline
def node_number(id: Int) -> Int:
    comptime assert NODE_STEP == 4
    return (id - FIRST_NODE) >> 2


comptime SHARED_LEVELS = 1 << 24
"""The least room for levels and for level lists that processes share."""
comptime KEYS_AT = 0x8000_0000
"""In the place of the only checker of a process (FastChecker.claim), which is
made once the file is read."""
comptime KEYS_BYTES = 0x3800_0000


struct NodeKeys(TrivialRegisterPassable):
    """For each of the first nodes, by id, its key while the loader runs (see
    order.ItemKeys). As NODE_STEP is the size of a key, an id is an offset."""

    @always_inline
    def __init__(out self):
        comptime assert NODE_STEP == 4

    @always_inline
    def unsafe_offset(self, id: Int) -> Pointer[UInt32, MutUntrackedOrigin]:
        return Pointer[UInt8, MutUntrackedOrigin](
            unsafe_from_address=KEYS_AT - FIRST_NODE
        ).unsafe_offset(id).unsafe_bitcast[UInt32]()

    @always_inline
    def __getitem__(self, *, unsafe_offset: Int) -> ref[MutUntrackedOrigin] UInt32:
        return self.unsafe_offset(unsafe_offset)[]


@always_inline
def key_ptr() -> NodeKeys:
    return {}


@always_inline
def _word8(p: Pointer[UInt8, ImmUntrackedOrigin], i: Int) -> UInt64:
    """The 8 bytes of p from i on."""
    return bitcast[DType.uint64, 1](p.unsafe_offset(i).unsafe_load[width=8]())


struct NodeError(TrivialRegisterPassable):
    """Why a node could not be made. It fits a register, unlike an Error,
    which every level of a term traversal would copy."""

    comptime MEMORY: UInt32 = 0
    comptime CORRUPT: UInt32 = 1
    comptime BVARS: UInt32 = 2
    var why: UInt32

    def __init__(out self, why: UInt32):
        self.why = why

    def error(self) -> Error:
        if self.why == Self.MEMORY:
            return Error("resource: out of term memory")
        if self.why == Self.CORRUPT:
            return Error("corrupt expression node")
        return Error("too many bound variables")


struct IdTable(Copyable, Movable):
    """Open-addressing table of node ids, keyed by their stored hash."""

    var slots: List[UInt32]
    var mask: Int
    var count: Int

    def __init__(out self, capacity: Int):
        var cap = 1024
        while cap < capacity * 2:
            cap *= 2
        self.slots = List[UInt32](length=cap, fill=NONE)
        self.mask = cap - 1
        self.count = 0

    @always_inline
    def needs_grow(self) -> Bool:
        return not self.has_room(1)

    @always_inline
    def has_room(self, n: Int) -> Bool:
        """Whether n more fit."""
        return (self.count + n) * 2 <= self.mask + 1


@fieldwise_init
struct Name(TrivialRegisterPassable):
    var hash: UInt32
    var parent: UInt32
    var off: UInt32
    """For a string its place in Names.n_bytes, for a number its low half."""
    var len: UInt32
    """For a string its length, for a number its high half."""
    var kind: UInt8


@always_inline
def str_hash[room: Bool](parent: UInt32, p: BytePtr, n: Int) -> UInt32:
    """The hash of a name with the n bytes at p after one with that hash. With
    `room`, n is not 0 and 8 bytes can be read there even if it is less."""
    var h = mix(UInt64(parent), 1)
    var last = UInt64(0)
    if n >= 8:
        var i = 0
        while i + 8 <= n:
            h = mix(h, _word8(p, i))
            i += 8
        # the last 8 bytes, some of them again
        last = _word8(p, n - 8)
    elif room:
        last = byte_swap(_word8(p, 0)) >> UInt64(64 - 8 * n)
    else:
        for i in range(n):
            last = last << 8 | UInt64(p[unsafe_offset=i])
    return fold(mix(mix(h, last), UInt64(n)))


@always_inline
def num_hash(parent: UInt32, v: UInt64) -> UInt32:
    """The hash of a name with the number v after one with that hash."""
    return fold(mix(mix(UInt64(parent), 2), v))


struct Names(Copyable, Movable):
    """The name table. Stores made by Store.fork() share it, so it is frozen
    while they exist: a lookup that would add a name raises instead."""

    var recs: List[Name]
    var n_bytes: List[UInt8]
    var n_table: IdTable
    var frozen: Bool
    var big_nums: List[String]
    """Decimal digits of the numeric components from BIG_NUM up: num is
    BIG_NUM + their index here."""

    def __init__(out self, capacity: Int):
        self.recs = [Name(fold(mix(0, 0x4E414D45)), NONE, 0, 0, N_ANON)]
        self.n_bytes = List[UInt8]()
        self.n_table = IdTable(capacity)
        self.frozen = False
        self.big_nums = List[String]()

    @always_inline
    def add(mut self, name: Name) -> UInt32:
        """Add a new name, for which the table must have room, and return its
        id. NONE if there may be such a name already."""
        var slot = Int(name.hash) & self.n_table.mask
        while True:
            var id = self.n_table.slots.unsafe_get(slot)
            if id == NONE:
                break
            if self.recs.unsafe_get(Int(id)).hash == name.hash:
                return NONE
            slot = (slot + 1) & self.n_table.mask
        var id = UInt32(len(self.recs))
        self.n_table.slots.unsafe_set(slot, id)
        self.n_table.count += 1
        self.recs.append(name)
        return id

    @always_inline
    def put_bytes(mut self, p: BytePtr, n: Int) -> Bool:
        """Copy the n bytes at p, after which 31 more can be read, behind the
        end of n_bytes, unless it would get too long."""
        var at = len(self.n_bytes)
        if at + n + 32 > self.n_bytes.capacity():
            if at + n > 0xFFFF_FFFF:
                return False
            self._more_bytes(n + 32)
        var to = self.n_bytes.unsafe_ptr().unsafe_offset(at)
        var i = 0
        while True:
            to.unsafe_offset(i).unsafe_store(p.unsafe_offset(i).unsafe_load[width=32]())
            i += 32
            if i >= n:
                break
        return True

    @no_inline
    def _more_bytes(mut self, n: Int):
        self.n_bytes.reserve(2 * self.n_bytes.capacity() + n)

    @always_inline
    def num(self, id: Int) -> UInt64:
        """The number of a numeric component."""
        return UInt64(self.recs.unsafe_get(id).off) | (UInt64(self.recs.unsafe_get(id).len) << 32)

    def num_text(self, v: UInt64) -> String:
        """The decimal digits of numeric component v."""
        if v >= BIG_NUM:
            return self.big_nums[Int(v - BIG_NUM)]
        return String(v)

    def big_num(mut self, digits: String) -> UInt64:
        """The num of a component from BIG_NUM up (canonical digits)."""
        for i in range(len(self.big_nums)):
            if self.big_nums[i] == digits:
                return BIG_NUM + UInt64(i)
        self.big_nums.append(digits)
        return BIG_NUM + UInt64(len(self.big_nums) - 1)

    def fit_table(mut self):
        """Rebuild the hash table for the names there are: the loader sizes
        it for the whole file."""
        var t = IdTable(len(self.recs))
        for id in range(1, len(self.recs)):
            var slot = Int(self.recs.unsafe_get(id).hash) & t.mask
            while t.slots.unsafe_get(slot) != NONE:
                slot = (slot + 1) & t.mask
            t.slots.unsafe_set(slot, UInt32(id))
        t.count = len(self.recs) - 1
        self.n_table = t^


@always_inline
def put_loaded[kind: UInt32](
    nodes: NodePart[Node, 0], masks: Masks, e: Int, a: UInt64, b: UInt64
):
    """Store.set_node and Store.finish in one step for the loader's
    applications, lambdas and pis, whose operands are finished nodes below e.
    The hash of a fresh node is already 0."""
    comptime HI = _LBR_BITS
    var ia = nodes[unsafe_offset=Int(a)].info
    var ib = nodes[unsafe_offset=Int(b)].info
    var flags = (ia | ib) & (F_INHERITED << _FLAG_SHIFT)
    var mb = masks[unsafe_offset=Int(b)]
    var c = UInt64(0)
    comptime if kind == E_APP:
        c = 1
        if (ia & KIND_BITS) == E_APP:
            c += UInt64(nodes[unsafe_offset=Int(a)].c)
            if (ia & SHARED_INFO) == 0:
                nodes[unsafe_offset=Int(a)].info = ia + USED_INFO
    else:
        ib = ib - (1 << _LBR_SHIFT) if ib >= (1 << _LBR_SHIFT) else UInt32(0)
        mb = (mb >> 1) | (mb & MASK_WIDE)
    var lbr = max(ia, ib) & HI
    var m = masks[unsafe_offset=Int(a)] | mb
    comptime if kind != E_APP:
        if lbr == 0:
            m = 0
    masks[unsafe_offset=e] = m
    var w = nodes.unsafe_offset(e).unsafe_bitcast[UInt64]()
    w[unsafe_offset=0] = UInt64(kind | flags | lbr | (0 if kind == E_APP else SHARED_INFO)) | a << 32
    comptime if kind == E_APP:
        w[unsafe_offset=1] = b | c << 32
    else:
        w[unsafe_offset=1] = b


struct Store(Movable):
    # names, shared by the stores that fork() makes
    var nm: ArcPointer[Names]

    var v438: Bool
    """Check by the rules of the Lean 4.38 kernel, for exports in format
    3.2. Exports in format 3.1 get the rules of the 4.36 kernel. The loader
    sets it before it reads the first record."""

    # levels
    var l_kind: List[UInt8]
    var l_a: List[UInt32]
    var l_b: List[UInt32]
    var l_hash: List[UInt32]
    var l_has_param: List[Bool]
    var l_norm: List[UInt32]
    var verify_levels: Bool
    var level_mismatches: Int
    var l_table: IdTable

    # level lists; id 0 is the empty list
    var ll_off: List[UInt32]
    var ll_len: List[UInt32]
    var ll_hash: List[UInt32]
    var ll_items: List[UInt32]
    var ll_table: IdTable

    var sh: Int
    """0, or after share_levels the address of what the processes that share
    the levels and level lists keep for them: a lock, how many levels, level
    lists and items of lists there are, each in 8 bytes, and from byte 64 on
    the levels' table and then the lists', whose slots have an id or 0."""
    var sh_lmask: Int
    var sh_llmask: Int
    var sh_cap: Int
    """Room for levels, and as much for level lists; four times that for the
    lists' items."""
    var sh_own: List[Int]
    """What the level arrays had before share_levels (lojok.shared.lend)."""

    # expressions
    comptime hashes = Hashes()
    comptime masks = Masks()
    """Each loaded node's loose bound variables, as the fast engine reads
    them: bit i for index i below 63, bit 63 for every index from 63 up.
    finish() fills it while `loading` is set."""
    var loading: Bool
    """The loader makes the nodes. No node has a hash yet."""
    comptime reps = Reps()
    """For each loaded node the first one that it is a copy of. Filled once
    copies.find_copies has run."""
    var num_reps: Int
    """The end of the ids that have an entry there."""
    var cp_tab: Pointer[UInt64, MutUntrackedOrigin]
    """The table of copies.mojo, while it is open."""
    var cp_log2: Int
    """Its size, or 0 while there is none."""
    var cp_done: Int
    """The nodes below have their entry in reps."""
    var cap: Int
    """The end of the ids that have a place; the loader may fill them up to
    here."""
    var limit: Int
    """add_node fails at this id: the end of this store's scratch range."""
    var owns_nodes: Bool
    var count: Int
    """The id of the next node."""

    # hash-consing of scratch nodes; a slot is live only in the current
    # generation, so reset() empties the table in O(1)
    var sc_slots: List[UInt64]
    var sc_mask: Int
    var sc_gen: UInt64
    var sc_count: Int

    # memo tables of finished traversals, kept for reuse
    var memos: List[Memo]

    # literals
    var nat_off: List[UInt32]
    var nat_len: List[UInt32]
    var nat_limbs: List[UInt64]
    var str_off: List[UInt64]
    var str_len: List[UInt32]
    var str_bytes: List[UInt8]

    var metadata: Bool
    """The file has a term with metadata, which the loader dropped."""

    def __init__(out self, expr_capacity: Int, name_hint: Int = 0, nodes_ready: Bool = False) raises:
        self.nm = ArcPointer(Names(max((name_hint if name_hint > 0 else expr_capacity) // 32, 1024)))
        self.v438 = False
        self.l_kind = List[UInt8]()
        self.l_a = List[UInt32]()
        self.l_b = List[UInt32]()
        self.l_hash = List[UInt32]()
        self.l_has_param = List[Bool]()
        self.l_norm = List[UInt32]()
        self.verify_levels = False
        self.level_mismatches = 0
        self.l_table = IdTable(1024)
        self.ll_off = List[UInt32]()
        self.ll_len = List[UInt32]()
        self.ll_hash = List[UInt32]()
        self.ll_items = List[UInt32]()
        self.ll_table = IdTable(1024)
        self.sh = 0
        self.sh_lmask = 0
        self.sh_llmask = 0
        self.sh_cap = 0
        self.sh_own = List[Int]()
        self.cap = 0
        self.limit = 0
        self.owns_nodes = True
        self.count = 0
        self.loading = False
        self.num_reps = 0
        self.cp_tab = Pointer[UInt64, MutUntrackedOrigin].unsafe_dangling()
        self.cp_log2 = 0
        self.cp_done = FIRST_NODE
        self.sc_slots = List[UInt64](length=1 << 16, fill=0)
        self.sc_mask = (1 << 16) - 1
        self.sc_gen = 1
        self.sc_count = 0
        self.memos = List[Memo]()
        self.nat_off = List[UInt32]()
        self.nat_len = List[UInt32]()
        self.nat_limbs = List[UInt64]()
        self.str_off = List[UInt64]()
        self.str_len = List[UInt32]()
        self.str_bytes = List[UInt8]()
        self.metadata = False
        self.count = FIRST_NODE
        self.cap = node_id(expr_capacity)
        self.limit = self.cap
        if nodes_ready:
            release_pages(NODES_AT, expr_capacity * NODE_BYTES)
        else:
            reserve_at(NODES_AT, expr_capacity * NODE_BYTES)
        self.loading = True
        # name 0 is anonymous, level 0 is zero, level list 0 is empty
        self.l_kind.append(L_ZERO)
        self.l_a.append(NONE)
        self.l_b.append(NONE)
        self.l_hash.append(fold(mix(0, 0x4C564C30)))
        self.l_has_param.append(False)
        self.l_norm.append(0)
        self.ll_off.append(0)
        self.ll_len.append(0)
        self.ll_hash.append(fold(mix(0, LIST_HASH)))

    def __init__(out self, *, fork_of: Self, base: Int, size: Int, copy_names: Bool = False):
        """A store for one checker thread. It shares the name table and the
        nodes below `base`, copies the levels and literal pools, and makes its
        scratch nodes in [base, base + size), which no other store uses. With
        copy_names it gets its own copy of the names, so it may add some."""
        if copy_names:
            var names = fork_of.nm[].copy()
            names.frozen = False
            names.fit_table()
            self.nm = ArcPointer(names^)
        else:
            self.nm = fork_of.nm
        self.v438 = fork_of.v438
        self.l_kind = fork_of.l_kind.copy()
        self.l_a = fork_of.l_a.copy()
        self.l_b = fork_of.l_b.copy()
        self.l_hash = fork_of.l_hash.copy()
        self.l_has_param = fork_of.l_has_param.copy()
        self.l_norm = fork_of.l_norm.copy()
        self.verify_levels = fork_of.verify_levels
        self.level_mismatches = 0
        self.l_table = fork_of.l_table.copy()
        self.ll_off = fork_of.ll_off.copy()
        self.ll_len = fork_of.ll_len.copy()
        self.ll_hash = fork_of.ll_hash.copy()
        self.ll_items = fork_of.ll_items.copy()
        self.ll_table = fork_of.ll_table.copy()
        self.sh = 0
        self.sh_lmask = 0
        self.sh_llmask = 0
        self.sh_cap = 0
        self.sh_own = List[Int]()
        self.loading = False
        self.num_reps = fork_of.num_reps
        self.cp_tab = Pointer[UInt64, MutUntrackedOrigin].unsafe_dangling()
        self.cp_log2 = 0
        self.cp_done = FIRST_NODE
        self.cap = fork_of.cap
        self.limit = base + size
        self.owns_nodes = False
        self.count = base
        self.sc_slots = List[UInt64](length=1 << 16, fill=0)
        self.sc_mask = (1 << 16) - 1
        self.sc_gen = 1
        self.sc_count = 0
        self.memos = List[Memo]()
        self.nat_off = fork_of.nat_off.copy()
        self.nat_len = fork_of.nat_len.copy()
        self.nat_limbs = fork_of.nat_limbs.copy()
        self.str_off = fork_of.str_off.copy()
        self.str_len = fork_of.str_len.copy()
        self.str_bytes = fork_of.str_bytes.copy()
        self.metadata = fork_of.metadata

    def shrink_scratch_table(mut self, max_slots: Int):
        """Replace a hash-cons table that grew past max_slots by a small one.
        Only call this after reset(), when no slot is live."""
        if self.sc_mask + 1 > max_slots:
            self.sc_slots = List[UInt64](length=1 << 16, fill=0)
            self.sc_mask = (1 << 16) - 1
            self.sc_count = 0

    def drop_scratch_above(self, keep_to: Int, high: Int):
        """Return the pages of scratch nodes with ids in [keep_to, high) to
        the kernel. Only call this when no node there is live."""
        if high > keep_to:
            drop_pages(Int(node_ptr().unsafe_offset(keep_to)), (high - keep_to) // NODE_STEP * NODE_BYTES)

    # ------------------------------------------------------------------
    # names

    def num_names(self) -> Int:
        return len(self.nm[].recs)

    def name_str(mut self, parent: UInt32, p: BytePtr, off: Int, n: Int) raises -> UInt32:
        var q = p.unsafe_offset(off)
        var hash = str_hash[False](self.nm[].recs.unsafe_get(Int(parent)).hash, q, n)
        var t = Pointer(to=self.nm[].n_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            if (
                self.nm[].recs.unsafe_get(Int(id)).hash == hash
                and self.nm[].recs.unsafe_get(Int(id)).kind == N_STR
                and self.nm[].recs.unsafe_get(Int(id)).parent == parent
                and Int(self.nm[].recs.unsafe_get(Int(id)).len) == n
                and self._name_bytes_eq(id, p, off, n)
            ):
                return id
            slot = (slot + 1) & t[].mask
        if self.nm[].frozen:
            raise Error("internal: a new name while the name table is shared")
        if self.nm[].n_table.needs_grow():
            self._grow_names()
            return self.name_str(parent, p, off, n)
        var nid = UInt32(len(self.nm[].recs))
        if len(self.nm[].n_bytes) + n > 0xFFFF_FFFF:
            raise Error("name byte pool overflow")
        self.nm[].recs.append(Name(hash, parent, UInt32(len(self.nm[].n_bytes)), UInt32(n), N_STR))
        self.nm[].n_bytes.extend(Span(unsafe_ptr=q, length=n))
        t[].slots.unsafe_set(slot, nid)
        t[].count += 1
        return nid

    @always_inline
    def new_str(mut self, parent: UInt32, p: BytePtr, n: Int) raises -> UInt32:
        """name_str for the n bytes at p, after which 31 more can be read, made
        for names that are new."""
        ref nm = self.nm[]
        if n > 0 and not nm.frozen and nm.n_table.has_room(1):
            var hash = str_hash[True](nm.recs.unsafe_get(Int(parent)).hash, p, n)
            var off = len(nm.n_bytes)
            # they stay out of n_bytes if it is no new name
            if nm.put_bytes(p, n):
                var id = nm.add(Name(hash, parent, UInt32(off), UInt32(n), N_STR))
                if id != NONE:
                    nm.n_bytes.resize(unsafe_uninit_length=off + n)
                    return id
        return self.name_str(parent, p, 0, n)

    @always_inline
    def new_num(mut self, parent: UInt32, v: UInt64) raises -> UInt32:
        """name_num, made for names that are new."""
        ref nm = self.nm[]
        if not nm.frozen and nm.n_table.has_room(1):
            var hash = num_hash(nm.recs.unsafe_get(Int(parent)).hash, v)
            var id = nm.add(Name(hash, parent, UInt32(v & 0xFFFF_FFFF), UInt32(v >> 32), N_NUM))
            if id != NONE:
                return id
        return self.name_num(parent, v)

    def _name_bytes_eq(self, id: UInt32, p: BytePtr, off: Int, n: Int) -> Bool:
        var o = Int(self.nm[].recs.unsafe_get(Int(id)).off)
        for i in range(n):
            if self.nm[].n_bytes.unsafe_get(o + i) != p[unsafe_offset=off + i]:
                return False
        return True

    def name_num(mut self, parent: UInt32, v: UInt64) raises -> UInt32:
        var hash = num_hash(self.nm[].recs.unsafe_get(Int(parent)).hash, v)
        var t = Pointer(to=self.nm[].n_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            if (
                self.nm[].recs.unsafe_get(Int(id)).hash == hash
                and self.nm[].recs.unsafe_get(Int(id)).kind == N_NUM
                and self.nm[].recs.unsafe_get(Int(id)).parent == parent
                and self.nm[].num(Int(id)) == v
            ):
                return id
            slot = (slot + 1) & t[].mask
        if self.nm[].frozen:
            raise Error("internal: a new name while the name table is shared")
        if self.nm[].n_table.needs_grow():
            self._grow_names()
            return self.name_num(parent, v)
        var nid = UInt32(len(self.nm[].recs))
        self.nm[].recs.append(Name(hash, parent, UInt32(v & 0xFFFF_FFFF), UInt32(v >> 32), N_NUM))
        t[].slots.unsafe_set(slot, nid)
        t[].count += 1
        return nid

    def _grow_names(mut self):
        var t = IdTable((self.nm[].n_table.mask + 1))
        for id in range(1, len(self.nm[].recs)):
            var slot = Int(self.nm[].recs.unsafe_get(id).hash) & t.mask
            while t.slots.unsafe_get(slot) != NONE:
                slot = (slot + 1) & t.mask
            t.slots.unsafe_set(slot, UInt32(id))
        t.count = len(self.nm[].recs) - 1
        self.nm[].n_table = t^

    def name_to_string(self, id: UInt32) -> String:
        if id == 0:
            return String("[anonymous]")
        var parts = List[UInt32]()
        var cur = id
        while cur != 0:
            parts.append(cur)
            cur = self.nm[].recs[Int(cur)].parent
        var out = String()
        var i = len(parts) - 1
        while i >= 0:
            var n = parts[i]
            if i != len(parts) - 1:
                out += "."
            if self.nm[].recs[Int(n)].kind == N_NUM:
                out += self.nm[].num_text(self.nm[].num(Int(n)))
            else:
                var o = Int(self.nm[].recs[Int(n)].off)
                var span = Span(self.nm[].n_bytes)[o : o + Int(self.nm[].recs[Int(n)].len)]
                out += String(unsafe_from_utf8=span)
            i -= 1
        return out

    # ------------------------------------------------------------------
    # levels

    def num_levels(self) -> Int:
        return len(self.l_kind)

    def level(mut self, kind: UInt8, a: UInt32, b: UInt32) -> UInt32:
        var h = mix(UInt64(kind) + 0x100, 0)
        var has_param: Bool
        if kind == L_PARAM:
            h = mix(h, UInt64(self.nm[].recs.unsafe_get(Int(a)).hash))
            has_param = True
        elif kind == L_SUCC:
            h = mix(h, UInt64(self.l_hash.unsafe_get(Int(a))))
            has_param = self.l_has_param.unsafe_get(Int(a))
        else:
            h = mix(mix(h, UInt64(self.l_hash.unsafe_get(Int(a)))), UInt64(self.l_hash.unsafe_get(Int(b))))
            has_param = self.l_has_param.unsafe_get(Int(a)) or self.l_has_param.unsafe_get(Int(b))
        var hash = fold(h)
        if self.sh != 0:
            return self._shared_level(kind, a, b, hash, has_param)
        if self.l_table.needs_grow():
            self._grow_levels()
        var t = Pointer(to=self.l_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            if (
                self.l_hash.unsafe_get(Int(id)) == hash
                and self.l_kind.unsafe_get(Int(id)) == kind
                and self.l_a.unsafe_get(Int(id)) == a
                and self.l_b.unsafe_get(Int(id)) == b
            ):
                return id
            slot = (slot + 1) & t[].mask
        var lid = UInt32(len(self.l_kind))
        self.l_kind.append(kind)
        self.l_a.append(a)
        self.l_b.append(b)
        self.l_hash.append(hash)
        self.l_has_param.append(has_param)
        self.l_norm.append(NONE)
        t[].slots.unsafe_set(slot, lid)
        t[].count += 1
        return lid

    def _grow_levels(mut self):
        var t = IdTable(self.l_table.mask + 1)
        for id in range(1, len(self.l_kind)):
            var slot = Int(self.l_hash.unsafe_get(id)) & t.mask
            while t.slots.unsafe_get(slot) != NONE:
                slot = (slot + 1) & t.mask
            t.slots.unsafe_set(slot, UInt32(id))
        t.count = len(self.l_kind) - 1
        self.l_table = t^

    @always_inline
    def _is_level(self, id: UInt32, kind: UInt8, a: UInt32, b: UInt32, hash: UInt32) -> Bool:
        return (
            self.l_hash.unsafe_get(Int(id)) == hash
            and self.l_kind.unsafe_get(Int(id)) == kind
            and self.l_a.unsafe_get(Int(id)) == a
            and self.l_b.unsafe_get(Int(id)) == b
        )

    @no_inline
    def _shared_level(mut self, kind: UInt8, a: UInt32, b: UInt32, hash: UInt32, has_param: Bool) -> UInt32:
        """level() when processes share the levels. A slot of the table gets
        its level once, after all of the level is written, and never changes,
        so looking one up takes no lock; adding one does."""
        var t = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=self.sh + 64)
        var slot = Int(hash) & self.sh_lmask
        while True:
            var id = t[unsafe_offset=slot]
            if id == 0:
                break
            if self._is_level(id, kind, a, b, hash):
                return id
            slot = (slot + 1) & self.sh_lmask
        lock(self.sh)
        # another process may have added it since, here or further on
        while True:
            var id = Atomic[UInt32].load(t.unsafe_offset(slot))
            if id == 0:
                break
            if self._is_level(id, kind, a, b, hash):
                unlock(self.sh)
                return id
            slot = (slot + 1) & self.sh_lmask
        var n = u64_at(self.sh + 8)
        var lid = Int(n[])
        if lid >= self.sh_cap:
            _shared_full()
        self.l_kind.unsafe_set(lid, kind)
        self.l_a.unsafe_set(lid, a)
        self.l_b.unsafe_set(lid, b)
        self.l_hash.unsafe_set(lid, hash)
        self.l_has_param.unsafe_set(lid, has_param)
        self.l_norm.unsafe_set(lid, NONE)
        n[] = UInt64(lid + 1)
        Atomic[UInt32].store(t.unsafe_offset(slot), UInt32(lid))
        unlock(self.sh)
        return UInt32(lid)

    def share_levels(mut self) raises:
        """Move the levels and the level lists to memory that the processes
        which this one starts by fork share, so that each of them can add some
        and all give the same one the same id. Their number has a limit then,
        and a process that meets it ends (see _shared_full)."""
        var nl = len(self.l_kind)
        var nll = len(self.ll_off)
        var ni = len(self.ll_items)
        var cap = max(SHARED_LEVELS, max(4 * max(nl, nll), ni))
        var lt = 1
        while lt < 2 * cap:
            lt *= 2
        var llt = lt
        var sh = share(64 + 4 * (lt + llt), lazy=True)
        try:
            lend(self.l_kind, cap, self.sh_own)
            lend(self.l_a, cap, self.sh_own)
            lend(self.l_b, cap, self.sh_own)
            lend(self.l_hash, cap, self.sh_own)
            lend(self.l_has_param, cap, self.sh_own)
            lend(self.l_norm, cap, self.sh_own)
            lend(self.ll_off, cap, self.sh_own)
            lend(self.ll_len, cap, self.sh_own)
            lend(self.ll_hash, cap, self.sh_own)
            lend(self.ll_items, 4 * cap, self.sh_own)
        except e:
            self._take_back()
            release(sh, 64 + 4 * (lt + llt))
            raise e^
        self.sh = sh
        self.sh_cap = cap
        self.sh_lmask = lt - 1
        self.sh_llmask = llt - 1
        u64_at(self.sh + 8)[] = UInt64(nl)
        u64_at(self.sh + 16)[] = UInt64(nll)
        u64_at(self.sh + 24)[] = UInt64(ni)
        var t = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=self.sh + 64)
        for id in range(1, nl):
            var slot = Int(self.l_hash.unsafe_get(id)) & self.sh_lmask
            while t[unsafe_offset=slot] != 0:
                slot = (slot + 1) & self.sh_lmask
            t[unsafe_offset=slot] = UInt32(id)
        t = t.unsafe_offset(lt)
        for id in range(1, nll):
            var slot = Int(self.ll_hash.unsafe_get(id)) & self.sh_llmask
            while t[unsafe_offset=slot] != 0:
                slot = (slot + 1) & self.sh_llmask
            t[unsafe_offset=slot] = UInt32(id)
        # needs_grow() from now on
        self.ll_table.count = self.ll_table.mask + 1

    # ------------------------------------------------------------------
    # level lists

    def level_list(mut self, items: List[UInt32]) -> UInt32:
        return self.level_list_n(items, len(items))

    def level_list_n(mut self, items: List[UInt32], n: Int) -> UInt32:
        """The list of the first n of the levels in items."""
        if n == 0:
            return 0
        var h = mix(LIST_HASH, UInt64(n))
        for i in range(n):
            h = mix(h, UInt64(self.l_hash.unsafe_get(Int(items.unsafe_get(i)))))
        return self.level_list_at(Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=Int(items.unsafe_ptr())), n, fold(h))

    @always_inline
    def level_list_at(mut self, items: Pointer[UInt32, MutUntrackedOrigin], n: Int, hash: UInt32) -> UInt32:
        """The list of the n > 0 levels at items, which have that hash."""
        if self.ll_table.needs_grow():
            self._grow_level_lists(items, n, hash)
        var t = Pointer(to=self.ll_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            if self.ll_hash.unsafe_get(Int(id)) == hash and Int(self.ll_len.unsafe_get(Int(id))) == n:
                var o = Int(self.ll_off.unsafe_get(Int(id)))
                var i = 0
                while i < n and self.ll_items.unsafe_get(o + i) == items[unsafe_offset=i]:
                    i += 1
                if i == n:
                    return id
            slot = (slot + 1) & t[].mask
        return self._add_level_list(items, n, hash, slot)

    @no_inline
    def _add_level_list(mut self, items: Pointer[UInt32, MutUntrackedOrigin], n: Int, hash: UInt32, slot: Int) -> UInt32:
        var lid = UInt32(len(self.ll_off))
        self.ll_off.append(UInt32(len(self.ll_items)))
        self.ll_len.append(UInt32(n))
        self.ll_hash.append(hash)
        for i in range(n):
            self.ll_items.append(items[unsafe_offset=i])
        self.ll_table.slots.unsafe_set(slot, lid)
        self.ll_table.count += 1
        return lid

    @always_inline
    def _is_level_list(self, id: UInt32, items: Pointer[UInt32, MutUntrackedOrigin], n: Int, hash: UInt32) -> Bool:
        if self.ll_hash.unsafe_get(Int(id)) != hash or Int(self.ll_len.unsafe_get(Int(id))) != n:
            return False
        var o = Int(self.ll_off.unsafe_get(Int(id)))
        var i = 0
        while i < n and self.ll_items.unsafe_get(o + i) == items[unsafe_offset=i]:
            i += 1
        return i == n

    @no_inline
    def _shared_level_list(mut self, items: Pointer[UInt32, MutUntrackedOrigin], n: Int, hash: UInt32) -> UInt32:
        """level_list_at when processes share the level lists, as
        _shared_level."""
        var t = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=self.sh + 64 + 4 * (self.sh_lmask + 1))
        var slot = Int(hash) & self.sh_llmask
        while True:
            var id = t[unsafe_offset=slot]
            if id == 0:
                break
            if self._is_level_list(id, items, n, hash):
                return id
            slot = (slot + 1) & self.sh_llmask
        lock(self.sh)
        while True:
            var id = Atomic[UInt32].load(t.unsafe_offset(slot))
            if id == 0:
                break
            if self._is_level_list(id, items, n, hash):
                unlock(self.sh)
                return id
            slot = (slot + 1) & self.sh_llmask
        var lists = u64_at(self.sh + 16)
        var used = u64_at(self.sh + 24)
        var lid = Int(lists[])
        var o = Int(used[])
        if lid >= self.sh_cap or o + n > 4 * self.sh_cap:
            _shared_full()
        self.ll_off.unsafe_set(lid, UInt32(o))
        self.ll_len.unsafe_set(lid, UInt32(n))
        self.ll_hash.unsafe_set(lid, hash)
        for i in range(n):
            self.ll_items.unsafe_set(o + i, items[unsafe_offset=i])
        lists[] = UInt64(lid + 1)
        used[] = UInt64(o + n)
        Atomic[UInt32].store(t.unsafe_offset(slot), UInt32(lid))
        unlock(self.sh)
        return UInt32(lid)

    def _grow_level_lists(mut self, items: Pointer[UInt32, MutUntrackedOrigin], n: Int, hash: UInt32):
        """Make room in the table for the list that level_list_at looks for.
        When processes share the level lists the table always looks full, and
        what happens here instead is that the list's first slot gets the id
        that all of them have for it, where level_list_at then finds it."""
        if self.sh != 0:
            var id = self._shared_level_list(items, n, hash)
            self.ll_table.slots.unsafe_set(Int(hash) & self.ll_table.mask, id)
            return
        var t = IdTable(self.ll_table.mask + 1)
        for id in range(1, len(self.ll_off)):
            var slot = Int(self.ll_hash.unsafe_get(id)) & t.mask
            while t.slots.unsafe_get(slot) != NONE:
                slot = (slot + 1) & t.mask
            t.slots.unsafe_set(slot, UInt32(id))
        t.count = len(self.ll_off) - 1
        self.ll_table = t^

    def level_list_has_param(self, id: UInt32) -> Bool:
        var o = Int(self.ll_off.unsafe_get(Int(id)))
        for i in range(Int(self.ll_len.unsafe_get(Int(id)))):
            if self.l_has_param.unsafe_get(Int(self.ll_items.unsafe_get(o + i))):
                return True
        return False

    # ------------------------------------------------------------------
    # expressions

    def __deinit__(deinit self):
        self._take_back()
        if self.owns_nodes and self.cap > 0:
            release(NODES_AT, node_number(self.cap) * NODE_BYTES)
            self._release_beside()

    def unshare_levels(mut self):
        """Undo share_levels: the levels and level lists are again those that
        this process had then, and its own. What the processes added since is
        lost to it, so nothing it keeps may name one of those."""
        if self.sh == 0:
            return
        self._take_back()
        release(self.sh, 64 + 4 * (self.sh_lmask + 1 + self.sh_llmask + 1))
        self.sh = 0
        # this fills a new table of the next size
        self.ll_table = IdTable(len(self.ll_off))
        self._grow_level_lists(Pointer[UInt32, MutUntrackedOrigin].unsafe_dangling(), 0, 0)

    def _take_back(mut self):
        """The level arrays get their own memory again, those that
        share_levels gave other memory, in its order."""
        take_back(self.l_kind, self.sh_own, 0)
        take_back(self.l_a, self.sh_own, 1)
        take_back(self.l_b, self.sh_own, 2)
        take_back(self.l_hash, self.sh_own, 3)
        take_back(self.l_has_param, self.sh_own, 4)
        take_back(self.l_norm, self.sh_own, 5)
        take_back(self.ll_off, self.sh_own, 6)
        take_back(self.ll_len, self.sh_own, 7)
        take_back(self.ll_hash, self.sh_own, 8)
        take_back(self.ll_items, self.sh_own, 9)
        self.sh_own.clear()

    def leave_nodes(mut self):
        """Leave the nodes' place to another Store of the same capacity,
        made with `nodes_ready`. This one must not be used again."""
        self._release_beside()
        self.owns_nodes = False

    def _release_beside(self):
        """Give back what is kept beside the nodes."""
        if self.cp_log2 > 0:
            release(Int(self.cp_tab), copies_bytes(self.cp_log2))

    def num_exprs(self) -> Int:
        return node_number(self.count)

    @always_inline
    def node(self, e: UInt32) -> Node:
        return node_ptr()[unsafe_offset=Int(e)]

    @always_inline
    def kind(self, e: UInt32) -> UInt32:
        return self.node(e).info & KIND_BITS

    @always_inline
    def flags(self, e: UInt32) -> UInt32:
        return (self.node(e).info >> _FLAG_SHIFT) & _FLAG_BITS

    @always_inline
    def lbr(self, e: UInt32) -> UInt32:
        return self.node(e).info >> _LBR_SHIFT

    @always_inline
    def a(self, e: UInt32) -> UInt32:
        return self.node(e).a

    @always_inline
    def b(self, e: UInt32) -> UInt32:
        return self.node(e).b

    @always_inline
    def c(self, e: UInt32) -> UInt32:
        return self.node(e).c

    @always_inline
    def hash(self, e: UInt32) -> UInt32:
        var h = Atomic[UInt32].load[ordering=Ordering.relaxed](self.hashes.unsafe_offset(Int(e)))
        if h != 0:
            return h
        return self._hash_lazy(e)

    @inline(.never)
    def _hash_lazy(self, e: UInt32) -> UInt32:
        """Hash a node, operands first. Threads that share the store may do
        this for the same node at once: they write the same value."""
        if self.loading:
            # the loader takes the hash and the rep of a node for one word
            print("internal: a hash while loading")
            exit(3)
        var n = node_ptr()[unsafe_offset=Int(e)]
        var k = n.info & KIND_BITS
        var h = mix(0xB0, UInt64(k))
        if k == E_APP or k == E_LAM or k == E_PI:
            var ha = self.hash(n.a)
            h = mix(mix(h, UInt64(ha)), UInt64(self.hash(n.b)))
        elif k == E_CONST:
            h = mix(mix(h, UInt64(self.nm[].recs.unsafe_get(Int(n.a)).hash)), UInt64(self.ll_hash.unsafe_get(Int(n.b))))
        elif k == E_BVAR or k == E_FVAR:
            h = mix(h, UInt64(n.a))
        else:
            h = self._hash_other(h, n)
        var r = _nz(fold(h))
        Atomic[UInt32].store[ordering=Ordering.relaxed](self.hashes.unsafe_offset(Int(e)), r)
        return r

    @inline(.never)
    def _hash_other(self, h0: UInt64, n: Node) -> UInt64:
        """_hash_lazy for the rarer kinds."""
        var k = n.info & KIND_BITS
        var h = h0
        if k == E_SORT:
            h = mix(h, UInt64(self.l_hash.unsafe_get(Int(n.a))))
        elif k == E_NAT:
            h = self._nat_hash(h, n)
        elif k == E_STR or k == E_BYTES:
            var o = Int(self.str_off[Int(n.a)])
            var len_ = Int(self.str_len[Int(n.a)])
            h = mix(h, UInt64(len_))
            for i in range(len_):
                h = mix(h, UInt64(self.str_bytes[o + i]))
        elif k == E_PROJ:
            var ha = self.hash(n.a)
            h = mix(h, UInt64(self.nm[].recs.unsafe_get(Int(n.b)).hash))
            h = mix(mix(h, UInt64(n.c)), UInt64(ha))
        else:
            var ha = self.hash(n.a)
            var hb = self.hash(n.b)
            h = mix(mix(mix(h, UInt64(ha)), UInt64(hb)), UInt64(self.hash(n.c)))
            if (n.info & (F_NONDEP << _FLAG_SHIFT)) != 0:
                h = mix(h, 1)
        return h

    def _nat_hash(self, h0: UInt64, n: Node) -> UInt64:
        if n.b == 0:
            return mix(h0, 0) if n.a == 0 else mix(mix(h0, 1), UInt64(n.a))
        var o = Int(self.nat_off[Int(n.a)])
        var len_ = Int(self.nat_len[Int(n.a)])
        var h = mix(h0, UInt64(len_))
        for i in range(len_):
            h = mix(h, self.nat_limbs[o + i])
        return h

    def hash_all(self, e0: Int, e1: Int):
        """Compute every hash still pending in [e0, e1)."""
        for e in range(e0, e1, NODE_STEP):
            if self.hashes[unsafe_offset=e] == 0:
                _ = self._hash_lazy(UInt32(e))

    @always_inline
    def set_node(self, e: Int, kind: UInt32, a: UInt32, b: UInt32, c: UInt32):
        """Write a node's kind and operands. finish() fills in the rest once
        the operands are finished."""
        node_ptr()[unsafe_offset=e] = Node(kind, a, b, c)

    @always_inline
    def put_const(mut self, e: Int, name: UInt32, list: UInt32, has_param: Bool):
        """set_node and finish for a constant with a level list that has a
        parameter or not."""
        node_ptr()[unsafe_offset=e] = Node(E_CONST | SHARED_INFO | (F_LPARAM << _FLAG_SHIFT if has_param else 0), name, list, 0)
        self.masks[unsafe_offset=e] = 0

    @always_inline
    def _info(self, kind: UInt32, flags: UInt32, lbr: UInt32) -> UInt32:
        """For what is no application."""
        return kind | SHARED_INFO | (flags << _FLAG_SHIFT) | (lbr << _LBR_SHIFT)

    @always_inline
    def _under(self, e: UInt32) -> UInt32:
        var l = self.lbr(e)
        return l - 1 if l > 0 else UInt32(0)

    @always_inline
    def finish[from_file: Bool = True](self, e: Int) raises NodeError:
        """Compute the flags, loose bound-variable range and hash of node e
        from its operands, which must already be finished. The c of a loaded
        application is its number of arguments. Nodes made while checking
        count no uses, because threads share the store."""
        var n = node_ptr()[unsafe_offset=e]
        var k = n.info & KIND_BITS
        if k == E_APP or k == E_LAM or k == E_PI:
            # as the lbr is in the high bits, combining two infos
            # is an OR of the flag bits and a max of the lbr bits.
            comptime HI = _LBR_BITS
            var xa = node_ptr()[unsafe_offset=Int(n.a)]
            var xb = node_ptr()[unsafe_offset=Int(n.b)]
            var la = xa.info & HI
            var lb = xb.info & HI
            var c = n.c
            var uses = UInt32(0)
            if k != E_APP:
                uses = SHARED_INFO
                lb = lb - (1 << _LBR_SHIFT) if lb != 0 else UInt32(0)
            else:
                c = 1
                var nested = (xa.info & KIND_BITS) == E_APP
                if nested:
                    c += xa.c
                comptime if from_file:
                    uses = n.info & (USED_INFO | SHARED_INFO)
                    if nested and (xa.info & SHARED_INFO) == 0:
                        node_ptr()[unsafe_offset=Int(n.a)].info = xa.info + USED_INFO
            var info = k | uses | ((xa.info | xb.info) & (F_INHERITED << _FLAG_SHIFT)) | max(la, lb)
            node_ptr()[unsafe_offset=e] = Node(info, n.a, n.b, c)
            # the hash waits until hash() asks for it: the fast engine never
            # does. A loaded node's is 0 already, and storing that would use
            # memory.
            comptime if not from_file:
                self.hashes[unsafe_offset=e] = 0
            if self.loading:
                var m: UInt64 = 0
                if (info >> _LBR_SHIFT) != 0:
                    var mb = self._cmask(n.b, e)
                    if k != E_APP:
                        mb = (mb >> 1) | (mb & MASK_WIDE)
                    m = self._cmask(n.a, e) | mb
                self.masks[unsafe_offset=e] = m
            return
        self._finish_other[from_file](e)

    @always_inline
    def _cmask(self, c: UInt32, e: Int) -> UInt64:
        return self.masks[unsafe_offset=Int(c)] if Int(c) < e else ~UInt64(0)

    @inline(.never)
    def _finish_other[from_file: Bool](self, e: Int) raises NodeError:
        var n = node_ptr()[unsafe_offset=e]
        var k = n.info & KIND_BITS
        if k == E_COPY:
            node_ptr()[unsafe_offset=e] = node_ptr()[unsafe_offset=Int(n.a)]
            if self.loading:
                self.masks[unsafe_offset=e] = self._cmask(n.a, e)
            return
        var flags = UInt32(0)
        var lbr = UInt32(0)
        if k == E_BVAR:
            lbr = n.a + 1
        elif k == E_FVAR:
            flags = F_FVAR
        elif k == E_SORT:
            if self.l_has_param.unsafe_get(Int(n.a)):
                flags = F_LPARAM
        elif k == E_CONST:
            if self.level_list_has_param(n.b):
                flags = F_LPARAM
        elif k == E_LET:
            flags = (self.flags(n.a) & F_INHERITED) | (self.flags(n.b) & F_INHERITED) | (self.flags(n.c) & F_INHERITED)
            lbr = max(max(self.lbr(n.a), self.lbr(n.b)), self._under(n.c))
            if (n.info & NONDEP_INFO) != 0:
                flags |= F_NONDEP
        elif k == E_PROJ:
            flags = (self.flags(n.a) & F_INHERITED)
            lbr = self.lbr(n.a)
        elif k == E_NAT or k == E_STR or k == E_BYTES:
            pass
        else:
            raise NodeError(NodeError.CORRUPT)
        if lbr > UInt32(MAX_LBR):
            raise NodeError(NodeError.BVARS)
        var near = NEAR_INFO if k == E_BVAR and Int(n.a) < NEAR else UInt32(0)
        node_ptr()[unsafe_offset=e] = Node(self._info(k, flags, lbr) | near, n.a, n.b, n.c)
        comptime if not from_file:
            self.hashes[unsafe_offset=e] = 0
        if self.loading:
            var m: UInt64 = 0
            if lbr != 0:
                if k == E_BVAR:
                    m = (UInt64(1) << UInt64(n.a)) if n.a < 63 else MASK_FAR
                elif k == E_LET:
                    var mc = self._cmask(n.c, e)
                    m = self._cmask(n.a, e) | self._cmask(n.b, e) | (mc >> 1) | (mc & MASK_WIDE)
                elif k == E_PROJ:
                    m = self._cmask(n.a, e)
                else:
                    m = ~UInt64(0)
            self.masks[unsafe_offset=e] = m

    @always_inline
    def reads_pools(self, e: Int) -> Bool:
        """Whether finish() reads the names, levels or literals for node e."""
        var n = node_ptr()[unsafe_offset=e]
        var k = n.info & KIND_BITS
        return k == E_SORT or k == E_CONST or k == E_STR or k == E_BYTES or (k == E_NAT and n.b != 0)

    def finish_range(self, e0: Int, e1: Int) raises NodeError:
        """finish() the nodes in [e0, e1) but those of reads_pools(),
        prefetching the operands of nodes a little ahead. Operands are often
        far back in the store, so their cache misses dominate otherwise."""
        comptime AHEAD = 24 * NODE_STEP
        for e in range(e0, e1, NODE_STEP):
            var f = e + AHEAD
            if f < e1:
                var x = node_ptr()[unsafe_offset=f]
                prefetch(node_ptr().unsafe_offset(Int(x.a)).unsafe_bitcast[UInt32]())
                prefetch(node_ptr().unsafe_offset(Int(x.b)).unsafe_bitcast[UInt32]())
            var n = node_ptr()[unsafe_offset=e]
            var k = n.info & KIND_BITS
            if k == E_APP:
                put_loaded[E_APP](node_ptr(), self.masks, e, UInt64(n.a), UInt64(n.b))
            elif k == E_LAM:
                put_loaded[E_LAM](node_ptr(), self.masks, e, UInt64(n.a), UInt64(n.b))
            elif k == E_PI:
                put_loaded[E_PI](node_ptr(), self.masks, e, UInt64(n.a), UInt64(n.b))
            elif not self.reads_pools(e):
                self.finish(e)

    # ------------------------------------------------------------------
    # nodes made while checking

    def add_node(mut self, kind: UInt32, a: UInt32, b: UInt32, c: UInt32) raises -> UInt32:
        """make_node for callers that raise an Error."""
        try:
            return self.make_node(kind, a, b, c)
        except e:
            raise e.error()

    def make_node(mut self, kind: UInt32, a: UInt32, b: UInt32, c: UInt32) raises NodeError -> UInt32:
        """A finished node above the loaded ones, hash-consed among the
        nodes made since the last reset(): building the same term twice
        gives the same id, so caches keyed by id hit. These nodes are
        scratch space: reset() drops them."""
        var e = self.count
        if e >= self.limit:
            raise NodeError(NodeError.MEMORY)
        node_ptr()[unsafe_offset=e] = Node(kind, a, b, c)
        self.finish[from_file=False](e)
        var x = node_ptr()[unsafe_offset=e]
        var h = self.hash(UInt32(e))
        if 2 * (self.sc_count + 1) > self.sc_mask + 1:
            self._grow_scratch()
        var slot = Int(h) & self.sc_mask
        while True:
            var v = self.sc_slots.unsafe_get(slot)
            if (v >> 32) != self.sc_gen:
                break
            var id = Int(v & 0xFFFF_FFFF)
            var y = node_ptr()[unsafe_offset=id]
            # slots above `e` are left over from a truncate()
            if id < e and self.hashes[unsafe_offset=id] == h and y.info == x.info and y.a == x.a and y.b == x.b and y.c == x.c:
                return UInt32(id)
            slot = (slot + 1) & self.sc_mask
        self.sc_slots.unsafe_set(slot, (self.sc_gen << 32) | UInt64(e))
        self.sc_count += 1
        self.count = e + NODE_STEP
        return UInt32(e)

    def _grow_scratch(mut self):
        var old = self.sc_slots.copy()
        var n = (self.sc_mask + 1) * 2
        self.sc_slots = List[UInt64](length=n, fill=0)
        self.sc_mask = n - 1
        self.sc_count = 0
        for i in range(len(old)):
            var v = old[i]
            if (v >> 32) != self.sc_gen:
                continue
            var id = Int(v & 0xFFFF_FFFF)
            if id >= self.count:
                continue
            self.sc_count += 1
            var slot = Int(self.hashes[unsafe_offset=id]) & self.sc_mask
            while (self.sc_slots.unsafe_get(slot) >> 32) == self.sc_gen:
                slot = (slot + 1) & self.sc_mask
            self.sc_slots.unsafe_set(slot, v)

    def _sc_delete(mut self, id: Int):
        """Delete the hash-cons slot of node id, if it has one, by backward
        shift: later entries of the probe run move up, so no lookup stops
        early at the hole."""
        var want = (self.sc_gen << 32) | UInt64(id)
        var i = Int(self.hashes[unsafe_offset=id]) & self.sc_mask
        while True:
            var v = self.sc_slots.unsafe_get(i)
            if (v >> 32) != self.sc_gen:
                return
            if v == want:
                break
            i = (i + 1) & self.sc_mask
        var j = i
        while True:
            j = (j + 1) & self.sc_mask
            var v = self.sc_slots.unsafe_get(j)
            if (v >> 32) != self.sc_gen:
                break
            var home = Int(self.hashes[unsafe_offset=Int(v & 0xFFFF_FFFF)]) & self.sc_mask
            # v stays if its home lies cyclically in (i, j]
            var stays = (i < home and home <= j) if i <= j else (i < home or home <= j)
            if stays:
                continue
            self.sc_slots.unsafe_set(i, v)
            i = j
        self.sc_slots.unsafe_set(i, 0)
        self.sc_count -= 1

    def take_memo(mut self) -> Memo:
        if len(self.memos) == 0:
            return Memo()
        var m = self.memos.pop()
        m.reset()
        return m^

    def give_memo(mut self, var m: Memo):
        if len(m.slots) <= (1 << 18) and len(self.memos) < 64:
            self.memos.append(m^)

    def mark(self) -> ScratchMark:
        return ScratchMark(self.count, len(self.nat_off), len(self.nat_limbs), len(self.str_off), len(self.str_bytes))

    def reset(mut self, m: ScratchMark):
        """Drop the scratch nodes made since mark m. Marks are only taken
        between declarations, so the hash-cons table empties completely."""
        self.count = m.count
        self.sc_gen += 1
        self.sc_count = 0
        if len(self.nat_off) != m.nat_n:
            self.nat_off.resize(m.nat_n, 0)
            self.nat_len.resize(m.nat_n, 0)
            self.nat_limbs.resize(m.nat_limbs, 0)
        if len(self.str_off) != m.str_n:
            self.str_off.resize(m.str_n, 0)
            self.str_len.resize(m.str_n, 0)
            self.str_bytes.resize(m.str_bytes, 0)

    def truncate(mut self, m: ScratchMark):
        """Drop the scratch nodes made since mark m, which may be taken
        inside a declaration. Their hash-cons slots are deleted, so the
        nodes before m stay hash-consed and the table does not fill with
        dead entries."""
        var id = self.count - NODE_STEP
        while id >= Int(m.count):
            self._sc_delete(id)
            id -= NODE_STEP
        self.count = m.count
        self.nat_off.resize(m.nat_n, 0)
        self.nat_len.resize(m.nat_n, 0)
        self.nat_limbs.resize(m.nat_limbs, 0)
        self.str_off.resize(m.str_n, 0)
        self.str_len.resize(m.str_n, 0)
        self.str_bytes.resize(m.str_bytes, 0)

    def lit_eq(self, x: UInt32, y: UInt32) -> Bool:
        """Equality of two literal nodes of the same kind."""
        var nx = self.node(x)
        var ny = self.node(y)
        if (nx.info & KIND_BITS) == E_NAT:
            if nx.b == 0 or ny.b == 0:
                return nx.b == ny.b and nx.a == ny.a
            var ox = Int(self.nat_off[Int(nx.a)])
            var oy = Int(self.nat_off[Int(ny.a)])
            var n = Int(self.nat_len[Int(nx.a)])
            if n != Int(self.nat_len[Int(ny.a)]):
                return False
            for i in range(n):
                if self.nat_limbs[ox + i] != self.nat_limbs[oy + i]:
                    return False
            return True
        return self.pool_eq(nx.a, ny.a)

    def pool_eq(self, x: UInt32, y: UInt32) -> Bool:
        """Equality of two entries of the string pool."""
        var ox = Int(self.str_off[Int(x)])
        var oy = Int(self.str_off[Int(y)])
        var n = Int(self.str_len[Int(x)])
        if n != Int(self.str_len[Int(y)]):
            return False
        for i in range(n):
            if self.str_bytes[ox + i] != self.str_bytes[oy + i]:
                return False
        return True

    def nat_pool_add(mut self, limbs: List[UInt64]) -> UInt32:
        var k = UInt32(len(self.nat_off))
        self.nat_off.append(UInt32(len(self.nat_limbs)))
        self.nat_len.append(UInt32(len(limbs)))
        for i in range(len(limbs)):
            self.nat_limbs.append(limbs[i])
        return k

    def str_pool_add(mut self, bytes: Span[UInt8, _]) -> UInt32:
        var k = UInt32(len(self.str_off))
        self.str_off.append(UInt64(len(self.str_bytes)))
        self.str_len.append(UInt32(len(bytes)))
        for i in range(len(bytes)):
            self.str_bytes.append(bytes[i])
        return k

    def memory_bytes(self) -> Int:
        var n = 0
        n += self.num_exprs() * NODE_BYTES
        n += len(self.nm[].recs) * size_of[Name]() + len(self.nm[].n_bytes) + (self.nm[].n_table.mask + 1) * 4
        n += len(self.l_kind) * 14 + len(self.ll_items) * 4 + len(self.ll_off) * 12
        n += len(self.nat_limbs) * 8 + len(self.str_bytes)
        return n


@no_inline
def _shared_full():
    """End a process for which what it shares with the others has no room
    left. Whoever started it then decides the file in another way."""
    print("resource: no room left in shared memory")
    leave(1)
