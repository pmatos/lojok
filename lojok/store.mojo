"""The term store: hash-consed names, levels, level lists and expressions.

Every node gets a dense 32-bit id. Nodes are structurally unique, so two ids
are equal exactly when the terms are equal. Binder names and binder info are
not stored: the kernel never looks at them, and dropping them makes
alpha-equivalent terms share one node.

Expression nodes are columnar. `info` packs the kind (4 bits), flags (7 bits)
and loose bound-variable range (21 bits); `a` and `b` hold operands; `hash`
is a structural hash that does not depend on id assignment.
"""

from lojok.io import BytePtr

comptime NONE: UInt32 = 0xFFFF_FFFF

# ---- names ----
comptime N_ANON: UInt8 = 0
comptime N_STR: UInt8 = 1
comptime N_NUM: UInt8 = 2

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

comptime F_LPARAM: UInt32 = 1
comptime F_FVAR: UInt32 = 2

comptime MAX_LBR = (1 << 20) - 1
comptime _KIND_BITS = 4
comptime _FLAG_SHIFT = 4
comptime _LBR_SHIFT = 11


@always_inline
def mix(h: UInt64, v: UInt64) -> UInt64:
    var x = (h ^ v) * 0x9E3779B97F4A7C15
    return x ^ (x >> 29)


@always_inline
def fold(h: UInt64) -> UInt32:
    var x = h ^ (h >> 32)
    x *= 0xD6E8FEB86659FD93
    return UInt32((x ^ (x >> 32)) & 0xFFFF_FFFF)


@fieldwise_init
struct Node(TrivialRegisterPassable):
    """One expression node: 16 bytes, so a hash-cons probe touches one cache
    line."""

    var info: UInt32
    var a: UInt32
    var b: UInt32
    var hash: UInt32


struct IdTable(Movable):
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


struct Store(Movable):
    # names
    var n_kind: List[UInt8]
    var n_parent: List[UInt32]
    var n_off: List[UInt32]
    var n_len: List[UInt32]
    var n_num: List[UInt64]
    var n_hash: List[UInt32]
    var n_bytes: List[UInt8]
    var n_table: IdTable

    # levels
    var l_kind: List[UInt8]
    var l_a: List[UInt32]
    var l_b: List[UInt32]
    var l_hash: List[UInt32]
    var l_has_param: List[Bool]
    var l_table: IdTable

    # level lists; id 0 is the empty list
    var ll_off: List[UInt32]
    var ll_len: List[UInt32]
    var ll_hash: List[UInt32]
    var ll_items: List[UInt32]
    var ll_table: IdTable

    # expressions
    var nodes: List[Node]
    var e_extra: List[UInt32]
    var e_table: IdTable

    # literals
    var nat_off: List[UInt32]
    var nat_len: List[UInt32]
    var nat_limbs: List[UInt64]
    var str_off: List[UInt64]
    var str_len: List[UInt32]
    var str_bytes: List[UInt8]

    def __init__(out self, expr_capacity: Int):
        self.n_kind = List[UInt8]()
        self.n_parent = List[UInt32]()
        self.n_off = List[UInt32]()
        self.n_len = List[UInt32]()
        self.n_num = List[UInt64]()
        self.n_hash = List[UInt32]()
        self.n_bytes = List[UInt8]()
        self.n_table = IdTable(expr_capacity // 16)
        self.l_kind = List[UInt8]()
        self.l_a = List[UInt32]()
        self.l_b = List[UInt32]()
        self.l_hash = List[UInt32]()
        self.l_has_param = List[Bool]()
        self.l_table = IdTable(1024)
        self.ll_off = List[UInt32]()
        self.ll_len = List[UInt32]()
        self.ll_hash = List[UInt32]()
        self.ll_items = List[UInt32]()
        self.ll_table = IdTable(1024)
        self.nodes = List[Node](capacity=expr_capacity)
        self.e_extra = List[UInt32]()
        self.e_table = IdTable(expr_capacity)
        self.nat_off = List[UInt32]()
        self.nat_len = List[UInt32]()
        self.nat_limbs = List[UInt64]()
        self.str_off = List[UInt64]()
        self.str_len = List[UInt32]()
        self.str_bytes = List[UInt8]()
        # name 0 is anonymous, level 0 is zero, level list 0 is empty
        self.n_kind.append(N_ANON)
        self.n_parent.append(NONE)
        self.n_off.append(0)
        self.n_len.append(0)
        self.n_num.append(0)
        self.n_hash.append(fold(mix(0, 0x4E414D45)))
        self.l_kind.append(L_ZERO)
        self.l_a.append(NONE)
        self.l_b.append(NONE)
        self.l_hash.append(fold(mix(0, 0x4C564C30)))
        self.l_has_param.append(False)
        self.ll_off.append(0)
        self.ll_len.append(0)
        self.ll_hash.append(fold(mix(0, 0x4C4C4953)))

    # ------------------------------------------------------------------
    # names

    def num_names(self) -> Int:
        return len(self.n_kind)

    def name_str(mut self, parent: UInt32, p: BytePtr, off: Int, n: Int) raises -> UInt32:
        var h = mix(UInt64(self.n_hash.unsafe_get(Int(parent))), 1)
        for i in range(n):
            h = mix(h, UInt64(p[unsafe_offset=off + i]))
        var hash = fold(mix(h, UInt64(n)))
        if self.n_table.needs_grow():
            self._grow_names()
        var t = Pointer(to=self.n_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            if (
                self.n_hash.unsafe_get(Int(id)) == hash
                and self.n_kind.unsafe_get(Int(id)) == N_STR
                and self.n_parent.unsafe_get(Int(id)) == parent
                and Int(self.n_len.unsafe_get(Int(id))) == n
                and self._name_bytes_eq(id, p, off, n)
            ):
                return id
            slot = (slot + 1) & t[].mask
        var nid = UInt32(len(self.n_kind))
        if len(self.n_bytes) + n > 0xFFFF_FFFF:
            raise Error("name byte pool overflow")
        self.n_kind.append(N_STR)
        self.n_parent.append(parent)
        self.n_off.append(UInt32(len(self.n_bytes)))
        self.n_len.append(UInt32(n))
        self.n_num.append(0)
        self.n_hash.append(hash)
        for i in range(n):
            self.n_bytes.append(p[unsafe_offset=off + i])
        t[].slots.unsafe_set(slot, nid)
        t[].count += 1
        return nid

    def _name_bytes_eq(self, id: UInt32, p: BytePtr, off: Int, n: Int) -> Bool:
        var o = Int(self.n_off.unsafe_get(Int(id)))
        for i in range(n):
            if self.n_bytes.unsafe_get(o + i) != p[unsafe_offset=off + i]:
                return False
        return True

    def name_num(mut self, parent: UInt32, v: UInt64) -> UInt32:
        var hash = fold(mix(mix(UInt64(self.n_hash.unsafe_get(Int(parent))), 2), v))
        if self.n_table.needs_grow():
            self._grow_names()
        var t = Pointer(to=self.n_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            if (
                self.n_hash.unsafe_get(Int(id)) == hash
                and self.n_kind.unsafe_get(Int(id)) == N_NUM
                and self.n_parent.unsafe_get(Int(id)) == parent
                and self.n_num.unsafe_get(Int(id)) == v
            ):
                return id
            slot = (slot + 1) & t[].mask
        var nid = UInt32(len(self.n_kind))
        self.n_kind.append(N_NUM)
        self.n_parent.append(parent)
        self.n_off.append(0)
        self.n_len.append(0)
        self.n_num.append(v)
        self.n_hash.append(hash)
        t[].slots.unsafe_set(slot, nid)
        t[].count += 1
        return nid

    def _grow_names(mut self):
        var t = IdTable((self.n_table.mask + 1))
        for id in range(1, len(self.n_kind)):
            var slot = Int(self.n_hash.unsafe_get(id)) & t.mask
            while t.slots.unsafe_get(slot) != NONE:
                slot = (slot + 1) & t.mask
            t.slots.unsafe_set(slot, UInt32(id))
        t.count = len(self.n_kind) - 1
        self.n_table = t^

    def name_to_string(self, id: UInt32) -> String:
        if id == 0:
            return String("[anonymous]")
        var parts = List[UInt32]()
        var cur = id
        while cur != 0:
            parts.append(cur)
            cur = self.n_parent[Int(cur)]
        var out = String()
        var i = len(parts) - 1
        while i >= 0:
            var n = parts[i]
            if i != len(parts) - 1:
                out += "."
            if self.n_kind[Int(n)] == N_NUM:
                out += String(self.n_num[Int(n)])
            else:
                var o = Int(self.n_off[Int(n)])
                var span = Span(self.n_bytes)[o : o + Int(self.n_len[Int(n)])]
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
            h = mix(h, UInt64(self.n_hash.unsafe_get(Int(a))))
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

    def num_exprs(self) -> Int:
        return len(self.nodes)

    @always_inline
    def node(self, e: UInt32) -> Node:
        return self.nodes.unsafe_get(Int(e))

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
    def hash(self, e: UInt32) -> UInt32:
        return self.node(e).hash

    def let_value(self, e: UInt32) -> UInt32:
        return self.e_extra.unsafe_get(Int(self.b(e)))

    def let_body(self, e: UInt32) -> UInt32:
        return self.e_extra.unsafe_get(Int(self.b(e)) + 1)

    def proj_type_name(self, e: UInt32) -> UInt32:
        return self.e_extra.unsafe_get(Int(self.b(e)))

    def proj_index(self, e: UInt32) -> UInt32:
        return self.e_extra.unsafe_get(Int(self.b(e)) + 1)

    @always_inline
    def _intern(mut self, info: UInt32, a: UInt32, b: UInt32, hash: UInt32) -> UInt32:
        """Find or add a node whose operands compare by id. Let and proj
        nodes compare through their extra slots, so they use _intern_extra."""
        if self.e_table.needs_grow():
            self._grow_exprs()
        var slots = self.e_table.slots.unsafe_ptr()
        var mask = self.e_table.mask
        var nodes = self.nodes.unsafe_ptr()
        var slot = Int(hash) & mask
        while True:
            var id = slots[unsafe_offset=slot]
            if id == NONE:
                break
            var n = nodes[unsafe_offset=Int(id)]
            if n.hash == hash and n.info == info and n.a == a and n.b == b:
                return id
            slot = (slot + 1) & mask
        var nid = UInt32(len(self.nodes))
        self.nodes.append(Node(info, a, b, hash))
        self.e_table.slots.unsafe_set(slot, nid)
        self.e_table.count += 1
        return nid

    def _intern_extra(mut self, info: UInt32, a: UInt32, x0: UInt32, x1: UInt32, hash: UInt32) -> UInt32:
        if self.e_table.needs_grow():
            self._grow_exprs()
        var t = Pointer(to=self.e_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            var n = self.node(id)
            if (
                n.hash == hash and n.info == info and n.a == a
                and self.e_extra.unsafe_get(Int(n.b)) == x0
                and self.e_extra.unsafe_get(Int(n.b) + 1) == x1
            ):
                return id
            slot = (slot + 1) & t[].mask
        var nid = UInt32(len(self.nodes))
        var xo = UInt32(len(self.e_extra))
        self.e_extra.append(x0)
        self.e_extra.append(x1)
        self.nodes.append(Node(info, a, xo, hash))
        t[].slots.unsafe_set(slot, nid)
        t[].count += 1
        return nid

    def _grow_exprs(mut self):
        var t = IdTable(self.e_table.mask + 1)
        for id in range(len(self.nodes)):
            var slot = Int(self.nodes.unsafe_get(id).hash) & t.mask
            while t.slots.unsafe_get(slot) != NONE:
                slot = (slot + 1) & t.mask
            t.slots.unsafe_set(slot, UInt32(id))
        t.count = len(self.nodes)
        self.e_table = t^

    @always_inline
    def _info(self, kind: UInt32, flags: UInt32, lbr: UInt32) -> UInt32:
        return kind | (flags << _FLAG_SHIFT) | (lbr << _LBR_SHIFT)

    def bvar(mut self, idx: UInt32) -> UInt32:
        var h = fold(mix(mix(0xB0, UInt64(E_BVAR)), UInt64(idx)))
        return self._intern(self._info(E_BVAR, 0, idx + 1), idx, 0, h)

    def sort(mut self, lvl: UInt32) -> UInt32:
        var h = fold(mix(mix(0xB0, UInt64(E_SORT)), UInt64(self.l_hash.unsafe_get(Int(lvl)))))
        var f = F_LPARAM if self.l_has_param.unsafe_get(Int(lvl)) else UInt32(0)
        return self._intern(self._info(E_SORT, f, 0), lvl, 0, h)

    def const(mut self, name: UInt32, levels: UInt32) -> UInt32:
        var h = mix(mix(0xB0, UInt64(E_CONST)), UInt64(self.n_hash.unsafe_get(Int(name))))
        h = mix(h, UInt64(self.ll_hash.unsafe_get(Int(levels))))
        var f = F_LPARAM if self.level_list_has_param(levels) else UInt32(0)
        return self._intern(self._info(E_CONST, f, 0), name, levels, fold(h))

    @always_inline
    def app(mut self, f: UInt32, x: UInt32) -> UInt32:
        var h = mix(mix(mix(0xB0, UInt64(E_APP)), UInt64(self.hash(f))), UInt64(self.hash(x)))
        var lbr = max(self.lbr(f), self.lbr(x))
        return self._intern(self._info(E_APP, self.flags(f) | self.flags(x), lbr), f, x, fold(h))

    def binder(mut self, kind: UInt32, ty: UInt32, body: UInt32) -> UInt32:
        var h = mix(mix(mix(0xB0, UInt64(kind)), UInt64(self.hash(ty))), UInt64(self.hash(body)))
        var lb = self.lbr(body)
        var lbr = max(self.lbr(ty), lb - 1 if lb > 0 else UInt32(0))
        return self._intern(self._info(kind, self.flags(ty) | self.flags(body), lbr), ty, body, fold(h))

    def let_(mut self, ty: UInt32, val: UInt32, body: UInt32) -> UInt32:
        var h = mix(mix(0xB0, UInt64(E_LET)), UInt64(self.hash(ty)))
        h = mix(mix(h, UInt64(self.hash(val))), UInt64(self.hash(body)))
        var lb = self.lbr(body)
        var lbr = max(max(self.lbr(ty), self.lbr(val)), lb - 1 if lb > 0 else UInt32(0))
        var f = self.flags(ty) | self.flags(val) | self.flags(body)
        return self._intern_extra(self._info(E_LET, f, lbr), ty, val, body, fold(h))

    def proj(mut self, type_name: UInt32, idx: UInt32, s: UInt32) -> UInt32:
        var h = mix(mix(0xB0, UInt64(E_PROJ)), UInt64(self.n_hash.unsafe_get(Int(type_name))))
        h = mix(mix(h, UInt64(idx)), UInt64(self.hash(s)))
        return self._intern_extra(self._info(E_PROJ, self.flags(s), self.lbr(s)), s, type_name, idx, fold(h))

    def nat_lit(mut self, limbs: List[UInt64]) -> UInt32:
        """A natural-number literal from little-endian 64-bit limbs with no
        high zero limbs. Values below 2^32 are stored inline in `a`."""
        var h = mix(mix(0xB0, UInt64(E_NAT)), UInt64(len(limbs)))
        for i in range(len(limbs)):
            h = mix(h, limbs[i])
        var hash = fold(h)
        if len(limbs) == 0 or (len(limbs) == 1 and limbs[0] <= 0xFFFF_FFFF):
            var v = UInt32(limbs[0]) if len(limbs) == 1 else UInt32(0)
            return self._intern(self._info(E_NAT, 0, 0), v, 0, hash)
        if self.e_table.needs_grow():
            self._grow_exprs()
        var info = self._info(E_NAT, 0, 0)
        var t = Pointer(to=self.e_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            var nd = self.node(id)
            if nd.hash == hash and nd.info == info and nd.b == 1:
                var k = Int(nd.a)
                if Int(self.nat_len[k]) == len(limbs):
                    var o = Int(self.nat_off[k])
                    var same = True
                    for i in range(len(limbs)):
                        if self.nat_limbs[o + i] != limbs[i]:
                            same = False
                            break
                    if same:
                        return id
            slot = (slot + 1) & t[].mask
        var k = UInt32(len(self.nat_off))
        self.nat_off.append(UInt32(len(self.nat_limbs)))
        self.nat_len.append(UInt32(len(limbs)))
        for i in range(len(limbs)):
            self.nat_limbs.append(limbs[i])
        var nid = UInt32(len(self.nodes))
        self.nodes.append(Node(info, k, 1, hash))
        t[].slots.unsafe_set(slot, nid)
        t[].count += 1
        return nid

    def str_lit(mut self, bytes: List[UInt8]) -> UInt32:
        var h = mix(mix(0xB0, UInt64(E_STR)), UInt64(len(bytes)))
        for i in range(len(bytes)):
            h = mix(h, UInt64(bytes[i]))
        var hash = fold(h)
        if self.e_table.needs_grow():
            self._grow_exprs()
        var info = self._info(E_STR, 0, 0)
        var t = Pointer(to=self.e_table)
        var slot = Int(hash) & t[].mask
        while True:
            var id = t[].slots.unsafe_get(slot)
            if id == NONE:
                break
            var nd = self.node(id)
            if nd.hash == hash and nd.info == info:
                var k = Int(nd.a)
                if Int(self.str_len[k]) == len(bytes):
                    var o = Int(self.str_off[k])
                    var same = True
                    for i in range(len(bytes)):
                        if self.str_bytes[o + i] != bytes[i]:
                            same = False
                            break
                    if same:
                        return id
            slot = (slot + 1) & t[].mask
        var k = UInt32(len(self.str_off))
        self.str_off.append(UInt64(len(self.str_bytes)))
        self.str_len.append(UInt32(len(bytes)))
        for i in range(len(bytes)):
            self.str_bytes.append(bytes[i])
        var nid = UInt32(len(self.nodes))
        self.nodes.append(Node(info, k, 0, hash))
        t[].slots.unsafe_set(slot, nid)
        t[].count += 1
        return nid

    def memory_bytes(self) -> Int:
        var n = 0
        n += len(self.nodes) * 16 + len(self.e_extra) * 4
        n += (self.e_table.mask + 1) * 4
        n += len(self.n_kind) * 25 + len(self.n_bytes) + (self.n_table.mask + 1) * 4
        n += len(self.l_kind) * 14 + len(self.ll_items) * 4 + len(self.ll_off) * 12
        n += len(self.nat_limbs) * 8 + len(self.str_bytes)
        return n
