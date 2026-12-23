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
id assignment. App, binder, let and projection nodes get theirs when
hash() first asks (0 means not yet), also while threads share the store.
"""

from std.atomic import Atomic, Ordering
from std.sys.intrinsics import prefetch

from std.memory import ArcPointer, bitcast

from lojok.io import BytePtr, reserve, release, drop_pages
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
comptime E_BVAR: UInt32 = 0
comptime E_SORT: UInt32 = 1
comptime E_CONST: UInt32 = 2
comptime E_APP: UInt32 = 3
comptime E_LAM: UInt32 = 4
comptime E_PI: UInt32 = 5
comptime E_LET: UInt32 = 6
comptime E_NAT: UInt32 = 7
comptime E_STR: UInt32 = 8
comptime E_PROJ: UInt32 = 9
comptime E_COPY: UInt32 = 10
# A free variable made by the type checker; `a` is its index in the
# checker's local context. Never in a loaded term.
comptime E_FVAR: UInt32 = 11
"""Transient: a node equal to node `a`, made by parallel loading for mdata.
finish() replaces it with a copy of node `a`."""
# A byte array literal; `a` indexes the pool that string literals use.
comptime E_BYTES: UInt32 = 12

# the parts of an application's c (Store.finish)
comptime APP_USES: UInt32 = 3
comptime APP_ARG: UInt32 = 4

comptime F_LPARAM: UInt32 = 1
comptime F_FVAR: UInt32 = 2
comptime F_NONDEP: UInt32 = 4
"""Set on a `let` node whose `nondep` field is true. Unlike the other
flags it describes the node itself and does not propagate to parents."""
comptime F_INHERITED: UInt32 = F_LPARAM | F_FVAR
comptime NONDEP_INFO: UInt32 = F_NONDEP << 4

comptime MAX_LBR = (1 << 20) - 1
comptime _KIND_BITS = 4
comptime _FLAG_SHIFT = 4
comptime _LBR_SHIFT = 11
comptime MASK_WIDE: UInt64 = 1 << 63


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


@always_inline
def _word8(p: Pointer[UInt8, ImmUntrackedOrigin], i: Int) -> UInt64:
    """The 8 bytes of p from i on."""
    return bitcast[DType.uint64, 1](p.unsafe_offset(i).unsafe_load[width=8]())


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
        return (self.count + 1) * 2 > self.mask + 1


struct Names(Copyable, Movable):
    """The name table. Stores made by Store.fork() share it, so it is frozen
    while they exist: a lookup that would add a name raises instead."""

    var n_kind: List[UInt8]
    var n_parent: List[UInt32]
    var n_off: List[UInt32]
    var n_len: List[UInt32]
    var n_num: List[UInt64]
    var n_hash: List[UInt32]
    var n_bytes: List[UInt8]
    var n_table: IdTable
    var frozen: Bool
    var big_nums: List[String]
    """Decimal digits of the numeric components from BIG_NUM up: n_num holds
    BIG_NUM + their index here."""

    def __init__(out self, capacity: Int):
        self.n_kind = [N_ANON]
        self.n_parent = [NONE]
        self.n_off = [UInt32(0)]
        self.n_len = [UInt32(0)]
        self.n_num = [UInt64(0)]
        self.n_hash = [fold(mix(0, 0x4E414D45))]
        self.n_bytes = List[UInt8]()
        self.n_table = IdTable(capacity)
        self.frozen = False
        self.big_nums = List[String]()

    def num_text(self, v: UInt64) -> String:
        """The decimal digits of numeric component v."""
        if v >= BIG_NUM:
            return self.big_nums[Int(v - BIG_NUM)]
        return String(v)

    def big_num(mut self, digits: String) -> UInt64:
        """The n_num value of a component from BIG_NUM up (canonical digits)."""
        for i in range(len(self.big_nums)):
            if self.big_nums[i] == digits:
                return BIG_NUM + UInt64(i)
        self.big_nums.append(digits)
        return BIG_NUM + UInt64(len(self.big_nums) - 1)

    def fit_table(mut self):
        """Rebuild the hash table for the names there are: the loader sizes
        it for the whole file."""
        var t = IdTable(len(self.n_kind))
        for id in range(1, len(self.n_kind)):
            var slot = Int(self.n_hash.unsafe_get(id)) & t.mask
            while t.slots.unsafe_get(slot) != NONE:
                slot = (slot + 1) & t.mask
            t.slots.unsafe_set(slot, UInt32(id))
        t.count = len(self.n_kind) - 1
        self.n_table = t^


@always_inline
def put_app(nodes: Pointer[Node, MutUntrackedOrigin], masks: Pointer[UInt64, MutUntrackedOrigin], e: Int, a: UInt64, b: UInt64):
    """put_loaded for an application."""
    comptime HI = UInt32(0xFFFF_F800)
    var ia = nodes[unsafe_offset=Int(a)].info
    var ib = nodes[unsafe_offset=Int(b)].info
    var c = APP_ARG
    if (ia & 0xF) == E_APP:
        var ca = nodes[unsafe_offset=Int(a)].c
        c += ca & ~APP_USES
        if (ca & APP_USES) < 2:
            nodes[unsafe_offset=Int(a)].c = ca + 1
    masks[unsafe_offset=e] = masks[unsafe_offset=Int(a)] | masks[unsafe_offset=Int(b)]
    var info = ((ia | ib) & (F_INHERITED << _FLAG_SHIFT)) | (max(ia, ib) & HI) | E_APP
    var w = nodes.unsafe_offset(e).unsafe_bitcast[UInt64]()
    w[unsafe_offset=0] = UInt64(info) | a << 32
    w[unsafe_offset=1] = b | UInt64(c) << 32


@always_inline
def put_loaded[kind: UInt32](
    nodes: Pointer[Node, MutUntrackedOrigin], masks: Pointer[UInt64, MutUntrackedOrigin], e: Int, a: UInt64, b: UInt64
):
    """Store.set_node and Store.finish in one step for the loader's
    applications, lambdas and pis, whose operands are finished nodes below e.
    The hash of a fresh node is already 0."""
    comptime HI = UInt32(0xFFFF_F800)
    var ia = nodes[unsafe_offset=Int(a)].info
    var ib = nodes[unsafe_offset=Int(b)].info
    var flags = (ia | ib) & (F_INHERITED << _FLAG_SHIFT)
    var mb = masks[unsafe_offset=Int(b)]
    var c = UInt64(0)
    comptime if kind == E_APP:
        c = UInt64(APP_ARG)
        if (ia & 0xF) == E_APP:
            var ca = nodes[unsafe_offset=Int(a)].c
            c += UInt64(ca & ~APP_USES)
            if (ca & APP_USES) < 2:
                nodes[unsafe_offset=Int(a)].c = ca + 1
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
    w[unsafe_offset=0] = UInt64(kind | flags | lbr) | a << 32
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

    # expressions
    var nodes: Pointer[Node, MutUntrackedOrigin]
    var hashes: Pointer[UInt32, MutUntrackedOrigin]
    var masks: Pointer[UInt64, MutUntrackedOrigin]
    """Each loaded node's loose bound variables, as the fast engine reads
    them: bit i for index i below 63, bit 63 for every index from 63 up.
    finish() fills it while track_masks is set (the loader's nodes)."""
    var track_masks: Bool
    var reps: Pointer[UInt32, MutUntrackedOrigin]
    """For each loaded node the first one that it is a copy of, once
    copies.find_copies has run."""
    var num_reps: Int
    var cap: Int
    """Reserved node slots; the loader may fill them up to here."""
    var limit: Int
    """add_node fails at this id: the end of this store's scratch range."""
    var owns_nodes: Bool
    var count: Int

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

    def __init__(out self, expr_capacity: Int, name_hint: Int = 0) raises:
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
        self.cap = 0
        self.limit = 0
        self.owns_nodes = True
        self.count = 0
        self.nodes = Pointer[Node, MutUntrackedOrigin].unsafe_dangling()
        self.hashes = Pointer[UInt32, MutUntrackedOrigin].unsafe_dangling()
        self.masks = Pointer[UInt64, MutUntrackedOrigin].unsafe_dangling()
        self.track_masks = False
        self.reps = Pointer[UInt32, MutUntrackedOrigin].unsafe_dangling()
        self.num_reps = 0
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
        self.cap = expr_capacity
        self.limit = expr_capacity
        self.nodes = Pointer[Node, MutUntrackedOrigin](unsafe_from_address=reserve(expr_capacity * 16))
        self.hashes = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=reserve(expr_capacity * 4))
        self.masks = Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=reserve(expr_capacity * 8))
        self.track_masks = True
        # name 0 is anonymous, level 0 is zero, level list 0 is empty
        self.l_kind.append(L_ZERO)
        self.l_a.append(NONE)
        self.l_b.append(NONE)
        self.l_hash.append(fold(mix(0, 0x4C564C30)))
        self.l_has_param.append(False)
        self.l_norm.append(0)
        self.ll_off.append(0)
        self.ll_len.append(0)
        self.ll_hash.append(fold(mix(0, 0x4C4C4953)))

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
        self.nodes = fork_of.nodes
        self.hashes = fork_of.hashes
        self.masks = fork_of.masks
        self.track_masks = False
        self.reps = fork_of.reps
        self.num_reps = fork_of.num_reps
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

    def shrink_scratch_table(mut self, max_slots: Int):
        """Replace a hash-cons table that grew past max_slots by a small one.
        Only call this after reset(), when no slot is live."""
        if self.sc_mask + 1 > max_slots:
            self.sc_slots = List[UInt64](length=1 << 16, fill=0)
            self.sc_mask = (1 << 16) - 1
            self.sc_count = 0

    def drop_scratch_above(self, keep_to: Int, high: Int):
        """Return the pages of scratch nodes in [keep_to, high) to the
        kernel. Only call this when no node there is live."""
        if high > keep_to:
            drop_pages(Int(self.nodes) + keep_to * 16, (high - keep_to) * 16)
            drop_pages(Int(self.hashes) + keep_to * 4, (high - keep_to) * 4)

    # ------------------------------------------------------------------
    # names

    def num_names(self) -> Int:
        return len(self.nm[].n_kind)

    def name_str(mut self, parent: UInt32, p: BytePtr, off: Int, n: Int) raises -> UInt32:
        var h = mix(UInt64(self.nm[].n_hash.unsafe_get(Int(parent))), 1)
        var q = p.unsafe_offset(off)
        var i = 0
        while i + 8 <= n:
            h = mix(h, _word8(q, i))
            i += 8
        var last = UInt64(0)
        while i < n:
            last = last << 8 | UInt64(q[unsafe_offset=i])
            i += 1
        var hash = fold(mix(mix(h, last), UInt64(n)))
        var t = Pointer(to=self.nm[].n_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            if (
                self.nm[].n_hash.unsafe_get(Int(id)) == hash
                and self.nm[].n_kind.unsafe_get(Int(id)) == N_STR
                and self.nm[].n_parent.unsafe_get(Int(id)) == parent
                and Int(self.nm[].n_len.unsafe_get(Int(id))) == n
                and self._name_bytes_eq(id, p, off, n)
            ):
                return id
            slot = (slot + 1) & t[].mask
        if self.nm[].frozen:
            raise Error("internal: a new name while the name table is shared")
        if self.nm[].n_table.needs_grow():
            self._grow_names()
            return self.name_str(parent, p, off, n)
        var nid = UInt32(len(self.nm[].n_kind))
        if len(self.nm[].n_bytes) + n > 0xFFFF_FFFF:
            raise Error("name byte pool overflow")
        self.nm[].n_kind.append(N_STR)
        self.nm[].n_parent.append(parent)
        self.nm[].n_off.append(UInt32(len(self.nm[].n_bytes)))
        self.nm[].n_len.append(UInt32(n))
        self.nm[].n_num.append(0)
        self.nm[].n_hash.append(hash)
        self.nm[].n_bytes.extend(Span(unsafe_ptr=q, length=n))
        t[].slots.unsafe_set(slot, nid)
        t[].count += 1
        return nid

    def _name_bytes_eq(self, id: UInt32, p: BytePtr, off: Int, n: Int) -> Bool:
        var o = Int(self.nm[].n_off.unsafe_get(Int(id)))
        for i in range(n):
            if self.nm[].n_bytes.unsafe_get(o + i) != p[unsafe_offset=off + i]:
                return False
        return True

    def name_num(mut self, parent: UInt32, v: UInt64) raises -> UInt32:
        var hash = fold(mix(mix(UInt64(self.nm[].n_hash.unsafe_get(Int(parent))), 2), v))
        var t = Pointer(to=self.nm[].n_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            if (
                self.nm[].n_hash.unsafe_get(Int(id)) == hash
                and self.nm[].n_kind.unsafe_get(Int(id)) == N_NUM
                and self.nm[].n_parent.unsafe_get(Int(id)) == parent
                and self.nm[].n_num.unsafe_get(Int(id)) == v
            ):
                return id
            slot = (slot + 1) & t[].mask
        if self.nm[].frozen:
            raise Error("internal: a new name while the name table is shared")
        if self.nm[].n_table.needs_grow():
            self._grow_names()
            return self.name_num(parent, v)
        var nid = UInt32(len(self.nm[].n_kind))
        self.nm[].n_kind.append(N_NUM)
        self.nm[].n_parent.append(parent)
        self.nm[].n_off.append(0)
        self.nm[].n_len.append(0)
        self.nm[].n_num.append(v)
        self.nm[].n_hash.append(hash)
        t[].slots.unsafe_set(slot, nid)
        t[].count += 1
        return nid

    def _grow_names(mut self):
        var t = IdTable((self.nm[].n_table.mask + 1))
        for id in range(1, len(self.nm[].n_kind)):
            var slot = Int(self.nm[].n_hash.unsafe_get(id)) & t.mask
            while t.slots.unsafe_get(slot) != NONE:
                slot = (slot + 1) & t.mask
            t.slots.unsafe_set(slot, UInt32(id))
        t.count = len(self.nm[].n_kind) - 1
        self.nm[].n_table = t^

    def name_to_string(self, id: UInt32) -> String:
        if id == 0:
            return String("[anonymous]")
        var parts = List[UInt32]()
        var cur = id
        while cur != 0:
            parts.append(cur)
            cur = self.nm[].n_parent[Int(cur)]
        var out = String()
        var i = len(parts) - 1
        while i >= 0:
            var n = parts[i]
            if i != len(parts) - 1:
                out += "."
            if self.nm[].n_kind[Int(n)] == N_NUM:
                out += self.nm[].num_text(self.nm[].n_num[Int(n)])
            else:
                var o = Int(self.nm[].n_off[Int(n)])
                var span = Span(self.nm[].n_bytes)[o : o + Int(self.nm[].n_len[Int(n)])]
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
            h = mix(h, UInt64(self.nm[].n_hash.unsafe_get(Int(a))))
            has_param = True
        elif kind == L_SUCC:
            h = mix(h, UInt64(self.l_hash.unsafe_get(Int(a))))
            has_param = self.l_has_param.unsafe_get(Int(a))
        else:
            h = mix(mix(h, UInt64(self.l_hash.unsafe_get(Int(a)))), UInt64(self.l_hash.unsafe_get(Int(b))))
            has_param = self.l_has_param.unsafe_get(Int(a)) or self.l_has_param.unsafe_get(Int(b))
        var hash = fold(h)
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

    # ------------------------------------------------------------------
    # level lists

    def level_list(mut self, items: List[UInt32]) -> UInt32:
        if len(items) == 0:
            return 0
        var h = mix(0x4C4C4953, UInt64(len(items)))
        for i in range(len(items)):
            h = mix(h, UInt64(self.l_hash.unsafe_get(Int(items[i]))))
        var hash = fold(h)
        if self.ll_table.needs_grow():
            self._grow_level_lists()
        var t = Pointer(to=self.ll_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            if self.ll_hash.unsafe_get(Int(id)) == hash and Int(self.ll_len.unsafe_get(Int(id))) == len(items):
                var o = Int(self.ll_off.unsafe_get(Int(id)))
                var same = True
                for i in range(len(items)):
                    if self.ll_items.unsafe_get(o + i) != items[i]:
                        same = False
                        break
                if same:
                    return id
            slot = (slot + 1) & t[].mask
        var lid = UInt32(len(self.ll_off))
        self.ll_off.append(UInt32(len(self.ll_items)))
        self.ll_len.append(UInt32(len(items)))
        self.ll_hash.append(hash)
        for i in range(len(items)):
            self.ll_items.append(items[i])
        t[].slots.unsafe_set(slot, lid)
        t[].count += 1
        return lid

    def _grow_level_lists(mut self):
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
        if self.owns_nodes and self.cap > 0:
            release(Int(self.nodes), self.cap * 16)
            release(Int(self.hashes), self.cap * 4)
            if self.num_reps > 0:
                release(Int(self.reps), self.num_reps * 4)

    def num_exprs(self) -> Int:
        return self.count

    @always_inline
    def node(self, e: UInt32) -> Node:
        return self.nodes[unsafe_offset=Int(e)]

    @always_inline
    def kind(self, e: UInt32) -> UInt32:
        return self.node(e).info & 0xF

    @always_inline
    def flags(self, e: UInt32) -> UInt32:
        return (self.node(e).info >> _FLAG_SHIFT) & 0x7F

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
        """Hash an app, lambda, pi, let or projection node that finish()
        left at 0, operands first. Threads that share the store may do this
        for the same node at once: they write the same value."""
        var n = self.nodes[unsafe_offset=Int(e)]
        var k = n.info & 0xF
        var h = mix(0xB0, UInt64(k))
        var ha = self.hash(n.a)
        if k == E_PROJ:
            h = mix(h, UInt64(self.nm[].n_hash.unsafe_get(Int(n.b))))
            h = mix(mix(h, UInt64(n.c)), UInt64(ha))
        else:
            var hb = self.hash(n.b)
            h = mix(mix(h, UInt64(ha)), UInt64(hb))
            if k == E_LET:
                h = mix(h, UInt64(self.hash(n.c)))
                if (n.info & (F_NONDEP << _FLAG_SHIFT)) != 0:
                    h = mix(h, 1)
        var r = _nz(fold(h))
        Atomic[UInt32].store[ordering=Ordering.relaxed](self.hashes.unsafe_offset(Int(e)), r)
        return r

    def hash_all(self, e0: Int, e1: Int):
        """Compute every hash still pending in [e0, e1)."""
        for e in range(e0, e1):
            if self.hashes[unsafe_offset=e] == 0:
                _ = self._hash_lazy(UInt32(e))

    @always_inline
    def set_node(self, e: Int, kind: UInt32, a: UInt32, b: UInt32, c: UInt32):
        """Write a node's kind and operands. finish() fills in the rest once
        the operands are finished."""
        self.nodes[unsafe_offset=e] = Node(kind, a, b, c)

    @always_inline
    def _info(self, kind: UInt32, flags: UInt32, lbr: UInt32) -> UInt32:
        return kind | (flags << _FLAG_SHIFT) | (lbr << _LBR_SHIFT)

    @always_inline
    def _under(self, e: UInt32) -> UInt32:
        var l = self.lbr(e)
        return l - 1 if l > 0 else UInt32(0)

    @always_inline
    def finish[loading: Bool = True](self, e: Int) raises:
        """Compute the flags, loose bound-variable range and hash of node e
        from its operands, which must already be finished. The c of a loaded
        application is APP_ARG times its number of arguments plus its number
        of uses as a function, up to 2. Nodes made while checking have 0
        there and count no uses, because threads share the store."""
        var n = self.nodes[unsafe_offset=e]
        var k = n.info & 0xF
        if k == E_APP or k == E_LAM or k == E_PI:
            # info = kind | flags << 4 | lbr << 11, so combining two infos
            # is an OR of the flag bits and a max of the lbr bits.
            comptime HI = UInt32(0xFFFF_F800)
            var xa = self.nodes[unsafe_offset=Int(n.a)]
            var xb = self.nodes[unsafe_offset=Int(n.b)]
            var la = xa.info & HI
            var lb = xb.info & HI
            var c = n.c
            if k != E_APP:
                lb = lb - (1 << _LBR_SHIFT) if lb != 0 else UInt32(0)
            elif loading:
                c = APP_ARG + (c & APP_USES)
                if (xa.info & 0xF) == E_APP:
                    c += xa.c & ~APP_USES
                    if (xa.c & APP_USES) < 2:
                        self.nodes[unsafe_offset=Int(n.a)].c = xa.c + 1
            else:
                c = 0
            var info = k | ((xa.info | xb.info) & (F_INHERITED << _FLAG_SHIFT)) | max(la, lb)
            comptime H_APP = mix(0xB0, UInt64(E_APP))
            comptime H_LAM = mix(0xB0, UInt64(E_LAM))
            comptime H_PI = mix(0xB0, UInt64(E_PI))
            # the hash waits until hash() asks for it: the fast engine
            # never does
            self.nodes[unsafe_offset=e] = Node(info, n.a, n.b, c)
            self.hashes[unsafe_offset=e] = 0
            if self.track_masks:
                var m: UInt64 = 0
                if (info >> _LBR_SHIFT) != 0:
                    var mb = self._cmask(n.b, e)
                    if k != E_APP:
                        mb = (mb >> 1) | (mb & MASK_WIDE)
                    m = self._cmask(n.a, e) | mb
                self.masks[unsafe_offset=e] = m
            return
        self._finish_other(e)

    @always_inline
    def _cmask(self, c: UInt32, e: Int) -> UInt64:
        return self.masks[unsafe_offset=Int(c)] if Int(c) < e else ~UInt64(0)

    @inline(.never)
    def _finish_other(self, e: Int) raises:
        var n = self.nodes[unsafe_offset=e]
        var k = n.info & 0xF
        if k == E_COPY:
            self.nodes[unsafe_offset=e] = self.nodes[unsafe_offset=Int(n.a)]
            self.hashes[unsafe_offset=e] = self.hashes[unsafe_offset=Int(n.a)]
            if self.track_masks:
                self.masks[unsafe_offset=e] = self._cmask(n.a, e)
            return
        var h = mix(0xB0, UInt64(k))
        var flags = UInt32(0)
        var lbr = UInt32(0)
        if k == E_APP:
            h = mix(mix(h, UInt64(self.hash(n.a))), UInt64(self.hash(n.b)))
            flags = (self.flags(n.a) & F_INHERITED) | (self.flags(n.b) & F_INHERITED)
            lbr = max(self.lbr(n.a), self.lbr(n.b))
        elif k == E_LAM or k == E_PI:
            h = mix(mix(h, UInt64(self.hash(n.a))), UInt64(self.hash(n.b)))
            flags = (self.flags(n.a) & F_INHERITED) | (self.flags(n.b) & F_INHERITED)
            lbr = max(self.lbr(n.a), self._under(n.b))
        elif k == E_BVAR:
            h = mix(h, UInt64(n.a))
            lbr = n.a + 1
        elif k == E_FVAR:
            h = mix(h, UInt64(n.a))
            flags = F_FVAR
        elif k == E_SORT:
            h = mix(h, UInt64(self.l_hash.unsafe_get(Int(n.a))))
            if self.l_has_param.unsafe_get(Int(n.a)):
                flags = F_LPARAM
        elif k == E_CONST:
            h = mix(mix(h, UInt64(self.nm[].n_hash.unsafe_get(Int(n.a)))), UInt64(self.ll_hash.unsafe_get(Int(n.b))))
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
        elif k == E_NAT:
            if n.b == 0:
                if n.a == 0:
                    h = mix(h, 0)
                else:
                    h = mix(mix(h, 1), UInt64(n.a))
            else:
                var o = Int(self.nat_off[Int(n.a)])
                var len_ = Int(self.nat_len[Int(n.a)])
                h = mix(h, UInt64(len_))
                for i in range(len_):
                    h = mix(h, self.nat_limbs[o + i])
        elif k == E_STR or k == E_BYTES:
            var o = Int(self.str_off[Int(n.a)])
            var len_ = Int(self.str_len[Int(n.a)])
            h = mix(h, UInt64(len_))
            for i in range(len_):
                h = mix(h, UInt64(self.str_bytes[o + i]))
        else:
            raise Error("corrupt expression node")
        if lbr > UInt32(MAX_LBR):
            raise Error("too many bound variables")
        self.nodes[unsafe_offset=e] = Node(self._info(k, flags, lbr), n.a, n.b, n.c)
        self.hashes[unsafe_offset=e] = 0 if (k == E_LET or k == E_PROJ) else _nz(fold(h))
        if self.track_masks:
            var m: UInt64 = 0
            if lbr != 0:
                if k == E_BVAR:
                    m = (UInt64(1) << UInt64(n.a)) if n.a < 63 else MASK_WIDE
                elif k == E_APP:
                    m = self._cmask(n.a, e) | self._cmask(n.b, e)
                elif k == E_LAM or k == E_PI:
                    var mb = self._cmask(n.b, e)
                    m = self._cmask(n.a, e) | (mb >> 1) | (mb & MASK_WIDE)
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
        var n = self.nodes[unsafe_offset=e]
        var k = n.info & 0xF
        return k == E_SORT or k == E_CONST or k == E_STR or k == E_BYTES or (k == E_NAT and n.b != 0)

    def finish_range(self, e0: Int, e1: Int) raises:
        """finish() the nodes in [e0, e1) but those of reads_pools(),
        prefetching the operands of nodes a little ahead. Operands are often
        far back in the store, so their cache misses dominate otherwise."""
        comptime AHEAD = 24
        var base = Int(self.nodes)
        var mbase = Int(self.masks)
        for e in range(e0, e1):
            var f = e + AHEAD
            if f < e1:
                var x = self.nodes[unsafe_offset=f]
                prefetch(Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=base + Int(x.a) * 16))
                prefetch(Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=base + Int(x.b) * 16))
                prefetch(Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=mbase + Int(x.a) * 8))
                prefetch(Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=mbase + Int(x.b) * 8))
            var n = self.nodes[unsafe_offset=e]
            var k = n.info & 0xF
            if k == E_APP:
                put_app(self.nodes, self.masks, e, UInt64(n.a), UInt64(n.b))
            elif k == E_LAM:
                put_loaded[E_LAM](self.nodes, self.masks, e, UInt64(n.a), UInt64(n.b))
            elif k == E_PI:
                put_loaded[E_PI](self.nodes, self.masks, e, UInt64(n.a), UInt64(n.b))
            elif not self.reads_pools(e):
                self.finish(e)

    # ------------------------------------------------------------------
    # nodes made while checking

    def add_node(mut self, kind: UInt32, a: UInt32, b: UInt32, c: UInt32) raises -> UInt32:
        """A finished node above the loaded ones, hash-consed among the
        nodes made since the last reset(): building the same term twice
        gives the same id, so caches keyed by id hit. These nodes are
        scratch space: reset() drops them."""
        var e = self.count
        if e >= self.limit:
            raise Error("resource: out of term memory")
        self.nodes[unsafe_offset=e] = Node(kind, a, b, c)
        self.finish[loading=False](e)
        var x = self.nodes[unsafe_offset=e]
        var h = self.hash(UInt32(e))
        if 2 * (self.sc_count + 1) > self.sc_mask + 1:
            self._grow_scratch()
        var slot = Int(h) & self.sc_mask
        while True:
            var v = self.sc_slots.unsafe_get(slot)
            if (v >> 32) != self.sc_gen:
                break
            var id = Int(v & 0xFFFF_FFFF)
            var y = self.nodes[unsafe_offset=id]
            # slots above `e` are left over from a truncate()
            if id < e and self.hashes[unsafe_offset=id] == h and y.info == x.info and y.a == x.a and y.b == x.b and y.c == x.c:
                return UInt32(id)
            slot = (slot + 1) & self.sc_mask
        self.sc_slots.unsafe_set(slot, (self.sc_gen << 32) | UInt64(e))
        self.sc_count += 1
        self.count = e + 1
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
        if len(m.keys) <= (1 << 18) and len(self.memos) < 64:
            self.memos.append(m^)

    def mark(self) -> ScratchMark:
        return ScratchMark(self.count, len(self.nat_off), len(self.nat_limbs), len(self.str_off), len(self.str_bytes))

    def reset(mut self, m: ScratchMark):
        """Drop the scratch nodes made since mark m. Marks are only taken
        between declarations, so the hash-cons table empties completely."""
        self.count = m.count
        self.sc_gen += 1
        self.sc_count = 0
        self.nat_off.resize(m.nat_n, 0)
        self.nat_len.resize(m.nat_n, 0)
        self.nat_limbs.resize(m.nat_limbs, 0)
        self.str_off.resize(m.str_n, 0)
        self.str_len.resize(m.str_n, 0)
        self.str_bytes.resize(m.str_bytes, 0)

    def truncate(mut self, m: ScratchMark):
        """Drop the scratch nodes made since mark m, which may be taken
        inside a declaration. Their hash-cons slots are deleted, so the
        nodes before m stay hash-consed and the table does not fill with
        dead entries."""
        var id = self.count - 1
        while id >= Int(m.count):
            self._sc_delete(id)
            id -= 1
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
        if (nx.info & 0xF) == E_NAT:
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
        n += self.count * 20
        n += len(self.nm[].n_kind) * 25 + len(self.nm[].n_bytes) + (self.nm[].n_table.mask + 1) * 4
        n += len(self.l_kind) * 14 + len(self.ll_items) * 4 + len(self.ll_off) * 12
        n += len(self.nat_limbs) * 8 + len(self.str_bytes)
        return n
