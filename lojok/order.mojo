"""The order in which one thread checks the items of a file.

Declarations with the same namespace share more work than neighbours in the
file do, so checking them together makes the caches serve more often. Every
item still comes after all it uses: the order sorts by a key that is never
less than that of anything the item uses, and items with equal keys stay in
file order.

A key is a sweep over the names, in its high bits, and the namespace within
it. An item whose namespace comes after that of all it uses in their last
sweep belongs to that sweep, and else to the next. While the loader reads the
file it keeps for each node the greatest key of the constants in it.

The keys only choose an order. TypeChecker.find_const finds no declaration
that is not checked yet, and unless every item passes, the program starts
again in file order, so the verdict and its message are always those of file
order.

Diesis (github.com/michaelreaton/Diesis, Apache-2.0) checks along the tree of
names. Only the idea is from there.
"""

from std.memory import bitcast
from std.os import getenv

from lojok.env import Env, D_OPAQUE, D_REC
from lojok.io import release_pages
from lojok.level import SPtr
from lojok.store import (
    E_APP, E_CONST, E_LAM, E_LET, E_PI, E_PROJ, FIRST_NODE, KEYS_AT, KEYS_BYTES, KIND_BITS, N_NUM, NODE_STEP, NONE, Names, key_ptr,
    node_id, node_number, node_ptr,
)

comptime SETTING = "LOJOK_ORDER"
"""`file` for file order, `names` for the order of names in small files too."""
comptime IN_FILE_ORDER = "LOJOK_ORDER=file"
comptime _FIRST = 4096
"""The first items stay as they are in the file: the declarations of literals
are among them, and all else uses them."""
comptime _LEAST = 65536
"""A file with fewer items is checked in file order."""
comptime _GROUP_BITS = 23
comptime _GROUPS: UInt32 = (1 << _GROUP_BITS) - 1
comptime _LAST_SWEEP: UInt32 = (1 << (32 - _GROUP_BITS)) - 1

comptime _ITEM = 32
"""What an item weighs besides its nodes."""

comptime KEYS_END = node_id(KEYS_BYTES // 4 - 16384)
"""A file with nodes from this id on is checked in file order. One run of
lines goes past it by at most 10,000 nodes (Parser._hundred)."""


struct ItemKeys(Movable):
    """The keys, worked out while the sequential loader reads a file in format
    3.2."""

    var on: Bool
    """No item so far makes the order of names impossible."""
    var used: Bool
    var decls: List[UInt32]
    """The key of each record."""
    var items: List[UInt64]
    """See Env.items."""
    var start: Int
    """The first node after the last item."""
    var open: List[UInt32]
    """The names of constants met since then that were not declared."""
    var first: Int
    var least: Int

    def __init__(out self):
        self.on = False
        self.used = False
        self.decls = List[UInt32]()
        self.items = List[UInt64]()
        self.start = FIRST_NODE
        self.open = List[UInt32]()
        self.first = _FIRST
        self.least = _LEAST

    def begin(mut self):
        var setting = getenv(SETTING)
        self.on = setting != "file"
        self.used = self.on
        if setting == "names":
            self.first = 0
            self.least = 0

    def end(mut self, mut env: Env):
        """Hand the keys to env, if they are of use."""
        if self.on and len(self.items) >= self.least:
            env.items = self.items^
            self.items = List[UInt64]()
        self.decls = List[UInt32]()
        if self.used:
            release_pages(KEYS_AT, KEYS_BYTES)

    @always_inline
    def pair(self, e: Int, a: Int, b: Int):
        """Node e has the operands a and b."""
        if self.on and e < KEYS_END:
            key_ptr()[unsafe_offset=e] = max(key_ptr()[unsafe_offset=a], key_ptr()[unsafe_offset=b])

    @always_inline
    def put_const(mut self, env: Env, e: Int, name: UInt32):
        """Node e is this constant."""
        if self.on and e < KEYS_END:
            key_ptr()[unsafe_offset=e] = self._constant(env, name)

    @always_inline
    def _constant(mut self, env: Env, name: UInt32) -> UInt32:
        var i = env.lookup(name)
        if i == NONE:
            self.open.append(name)
            return 0
        return self.decls.unsafe_get(Int(i))

    @no_inline
    def node(mut self, env: Env, e: Int):
        """Set the key of any node."""
        if not self.on or e >= KEYS_END:
            return
        var keys = key_ptr()
        var x = node_ptr()[unsafe_offset=e]
        var k = x.info & KIND_BITS
        var key = UInt32(0)
        if k == E_CONST:
            key = self._constant(env, x.a)
        elif k == E_PROJ:
            key = max(keys[unsafe_offset=Int(x.a)], self._constant(env, x.b))
        elif k == E_APP or k == E_LAM or k == E_PI or k == E_LET:
            key = max(keys[unsafe_offset=Int(x.a)], keys[unsafe_offset=Int(x.b)])
            if k == E_LET:
                key = max(key, keys[unsafe_offset=Int(x.c)])
        keys[unsafe_offset=e] = key

    @always_inline
    def declaration(mut self, s: SPtr, env: Env, i: Int):
        """The last line declared record i, which is an item of its own."""
        if not self.on:
            return
        # a constant that is not declared yet can only be one of the block
        # that comes next
        if len(self.open) > 0 or s[].count > KEYS_END:
            self.on = False
            return
        ref d = env.decls.unsafe_get(i)
        var last = key_ptr()[unsafe_offset=Int(d.type)]
        if d.value != NONE:
            last = max(last, key_ptr()[unsafe_offset=Int(d.value)])
        self.start = s[].count
        var key = self._key(s, d.name, last)
        self.decls.append(key)
        self.items.append(UInt64(key) << 32 | UInt64(i))

    @no_inline
    def block(mut self, s: SPtr, env: Env, i: Int):
        """The last line declared the records from i on, as one block."""
        var n = len(env.decls)
        if not self.on or n == i:
            return
        for name in self.open:
            if env.lookup(name) == NONE:
                self.on = False
                return
        self.open.clear()
        var end = s[].count
        if end > KEYS_END:
            self.on = False
            return
        var keys = key_ptr()
        var last = UInt32(0)
        for j in range(i, n):
            ref r = env.decls[j]
            last = max(last, keys[unsafe_offset=Int(r.type)])
            if r.kind == D_REC:
                for k in range(Int(r.list_len)):
                    last = max(last, keys[unsafe_offset=Int(env.rules[3 * (Int(r.list_off) + k) + 2])])
        var key = self._key(s, env.decls[i].name, last)
        self.raise_to(key, end)
        self.start = end
        for _ in range(i, n):
            self.decls.append(key)
        self.items.append(UInt64(key) << 32 | UInt64(i))

    @always_inline
    def raise_to(self, key: UInt32, end: Int):
        """What the block's own constants add to its terms, the nodes from
        `start` to `end`."""
        var keys = key_ptr()
        var e = self.start
        while e + 8 * NODE_STEP <= end:
            var x = keys.unsafe_offset(e)
            x.unsafe_store(max(x.unsafe_load[width=8](), SIMD[DType.uint32, 8](key)))
            e += 8 * NODE_STEP
        while e < end:
            keys[unsafe_offset=e] = max(keys[unsafe_offset=e], key)
            e += NODE_STEP

    @always_inline
    def _key(self, s: SPtr, name: UInt32, last: UInt32) -> UInt32:
        if len(self.items) < self.first:
            return 0
        return key_after(last, name_group(s, name))


@always_inline
def key_after(last: UInt32, group: UInt32) -> UInt32:
    """The key for an item of this group that uses things up to `last`. It is
    not less than last."""
    var sweep = last >> _GROUP_BITS
    if (last & _GROUPS) > group:
        sweep += 1
        if sweep > _LAST_SWEEP:
            return 0xFFFF_FFFF
    return sweep << _GROUP_BITS | group


@always_inline
def name_group(s: SPtr, name: UInt32) -> UInt32:
    return min(_group(s, name), _GROUPS)


@always_inline
def _group(s: SPtr, name: UInt32) -> UInt32:
    """The namespace around that of the declaration, or its own if that has
    none around it. What Lean generated for a declaration goes with it. Name 0
    is the root."""
    ref nm = s[].nm[]
    var x = Int(name)
    var p = _parent(nm, x)
    while p != 0 and _is_generated(nm, x):
        x = p
        p = _parent(nm, x)
    var q = _parent(nm, p)
    return UInt32(p if q == 0 else q)


@always_inline
def _parent(nm: Names, x: Int) -> Int:
    return Int(nm.recs.unsafe_get(x).parent) if x != 0 else 0


@always_inline
def _is_generated(nm: Names, x: Int) -> Bool:
    """Whether the last part of name x looks like one that Lean makes up. A
    wrong answer does no harm."""
    if nm.recs.unsafe_get(x).kind == N_NUM:
        return True
    var o = Int(nm.recs.unsafe_get(x).off)
    if o + 8 > len(nm.n_bytes):
        return False
    comptime LOW = _text["_"]()
    comptime EQ = _text["eq_"]()
    comptime MATCH = _text["match_"]()
    comptime PROOF = _text["proof_"]()
    var w = bitcast[DType.uint64, 1](nm.n_bytes.unsafe_ptr().unsafe_offset(o).unsafe_load[width=8]())
    var six = w & 0xFFFF_FFFF_FFFF
    return (w & 0xFF) == LOW or (w & 0xFF_FFFF) == EQ or six == MATCH or six == PROOF


def _text[s: StaticString]() -> UInt64:
    var v = UInt64(0)
    var b = s.as_bytes()
    for i in range(len(b)):
        v |= UInt64(b[i]) << UInt64(8 * i)
    return v


def names_order(env: Env, keep: Int) -> List[UInt32]:
    """The first records of the items in the order of their keys. Items that
    start before record `keep` come first."""
    var n = len(env.items)
    var a = List[UInt64](capacity=n)
    for x in env.items:
        a.append(x if Int(x & 0xFFFF_FFFF) >= keep else x & 0xFFFF_FFFF)
    var b = List[UInt64](length=n, fill=0)
    # by 11 bits of the key at a time, from the lowest; each pass is stable
    for pass_ in range(3):
        var shift = UInt64(32 + 11 * pass_)
        var at = List[Int](length=2049, fill=0)
        for x in a:
            at[Int((x >> shift) & 2047) + 1] += 1
        for k in range(2048):
            at[k + 1] += at[k]
        for x in a:
            var k = Int((x >> shift) & 2047)
            b[at[k]] = x
            at[k] += 1
        swap(a, b)
    var out = List[UInt32](capacity=n)
    for x in a:
        out.append(UInt32(x & 0xFFFF_FFFF))
    return out^


struct Parts(Movable, Sized):
    """The items that are not checked yet in parts for the processes of
    check._check_forked, each with the items of some namespaces over the whole
    order.

    Items of one namespace share most of their work, and namespaces under the
    same one share more than others. So the parts are ranges of a walk over the
    tree of names, of about the same weight: the nodes that the file has for
    their items. They come in the order of their weight, the heaviest first, so
    that the processes end at about the same time. Any choice of parts is right,
    as each process follows the order of names within its part."""

    var places: List[UInt32]
    """The places in the order of names, part after part, ascending in each."""
    var starts: List[Int]
    """Where each part starts in places, and the end of the last one."""

    def __init__(out self, s: SPtr, env: Env, order: List[UInt32], rest: List[UInt32], most: Int):
        """Make at most that many parts of the items at the places `rest`."""
        # the items' namespaces, each with its weight
        var group_of = List[UInt32](length=len(env.decls), fill=0)
        var weight = List[UInt32](length=len(s[].nm[].recs), fill=0)
        var groups = List[UInt32]()
        var total = 0
        var last = FIRST_NODE
        for x in env.items:
            var i = Int(x & 0xFFFF_FFFF)
            ref d = env.decls.unsafe_get(i)
            var end = Int(d.type)
            if d.value != NONE:
                end = max(end, Int(d.value))
            var own = _ITEM
            if end > last:
                own += node_number(end) - node_number(last)
                last = end
            if d.kind > D_OPAQUE:
                continue
            var g = min(Int(x >> 32) & Int(_GROUPS), len(weight) - 1)
            group_of.unsafe_set(i, UInt32(g))
            if weight.unsafe_get(g) == 0:
                groups.append(UInt32(g))
            weight.unsafe_set(g, UInt32(min(Int(weight.unsafe_get(g)) + own, 0xFFFF_FFFF)))
            total += own
        # cut the walk over them into ranges
        var part_of = _walk(s[].nm[], groups)
        var size = List[Int](length=most, fill=0)
        var before = 0
        for k in range(len(groups)):
            var g = Int(part_of[k])
            var part = min(before * most // max(total, 1), most - 1)
            before += Int(weight[g])
            size[part] += Int(weight[g])
            weight[g] = UInt32(part)
        # the heaviest first
        var by_size = List[Int]()
        for part in range(most):
            var at = len(by_size)
            by_size.append(part)
            while at > 0 and size[by_size[at - 1]] < size[part]:
                by_size[at] = by_size[at - 1]
                at -= 1
            by_size[at] = part
        var number = List[Int](length=most, fill=0)
        for k in range(most):
            number[by_size[k]] = k
        # sort the places by part
        var at = List[Int](length=most + 1, fill=0)
        for k in rest:
            at[number[Int(weight[Int(group_of[Int(order[Int(k)])])])] + 1] += 1
        for k in range(most):
            at[k + 1] += at[k]
        self.starts = at.copy()
        self.places = List[UInt32](length=len(rest), fill=0)
        for k in rest:
            var p = number[Int(weight[Int(group_of[Int(order[Int(k)])])])]
            self.places[at[p]] = k
            at[p] += 1
        while len(self.starts) > 1 and self.starts[len(self.starts) - 2] == len(rest):
            _ = self.starts.pop()

    def __len__(self) -> Int:
        return len(self.starts) - 1

    def part(self, p: Int) -> Span[UInt32, origin_of(self.places)]:
        return Span(self.places)[self.starts[p] : self.starts[p + 1]]


def _walk(nm: Names, groups: List[UInt32]) -> List[UInt32]:
    """These names in the order of a walk over the tree of names, in which a
    name comes before those below it and names side by side come in the order of
    their ids."""
    # the names with all those around them, in the order of their ids, which
    # are greater than that of the name around them
    var index = List[UInt32](length=len(nm.recs), fill=0)
    var wanted = List[Bool](length=len(nm.recs), fill=False)
    var all = List[UInt32]()
    for g in groups:
        wanted[Int(g)] = True
        var x = Int(g)
        while index[x] == 0:
            index[x] = 1
            all.append(UInt32(x))
            x = _parent(nm, x)
    sort(all)
    for k in range(len(all)):
        index[Int(all[k])] = UInt32(k)
    var size = List[UInt32](length=len(all), fill=1)
    for k in range(len(all) - 1, 0, -1):
        size[Int(index[_parent(nm, Int(all[k]))])] += size[k]
    # where the next name below each one goes
    var next = List[UInt32](length=len(all), fill=1)
    var walk = List[UInt32](length=len(all), fill=0)
    for k in range(len(all)):
        var place = UInt32(0)
        if k > 0:
            var p = Int(index[_parent(nm, Int(all[k]))])
            place = next[p]
            next[p] += size[k]
        next[k] = place + 1
        walk[Int(place)] = all[k]
    var out = List[UInt32](capacity=len(groups))
    for x in walk:
        if wanted[Int(x)]:
            out.append(x)
    return out^
