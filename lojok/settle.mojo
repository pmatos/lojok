"""The second thread of the parallel loader: it takes the nodes of the chunks
in file order, once the main thread has put in what they name, and does for
them what the sequential loader does while it reads: their flags, masks and
argument counts, their first copies (lojok.copies) and the keys for the order
of names (order.ItemKeys)."""

from lojok.copies import CopyTable
from lojok.env import Env, D_INDUCT, D_CTOR, D_REC
from lojok.io import release, release_pages, reserve
from lojok.level import SPtr
from lojok.loader import Ids, TermTables
from lojok.order import ItemKeys, KEYS_END, key_after, name_group
from lojok.store import (
    COPIES_LOG2, E_APP, E_CONST, E_LAM, E_LET, E_PI, E_PROJ, FIRST_NODE, KEYS_AT, KEYS_BYTES, KIND_BITS, NODE_STEP, NONE, PARTS_AT,
    copies_bytes, key_ptr, node_number, node_ptr,
)


@fieldwise_init
struct FeedItem(TrivialRegisterPassable):
    """A declaration, or all records of one block."""

    var records: UInt32
    var terms: UInt32
    var group: UInt32
    var is_block: Bool


struct Feed(Movable):
    """What the second thread needs to know about the items of a chunk. It
    reads no list that the main thread still adds to."""

    var items: List[FeedItem]
    var names: List[UInt32]
    """Of their records."""
    var terms: List[UInt32]
    """Their types, values and rules."""

    def __init__(out self):
        self.items = List[FeedItem]()
        self.names = List[UInt32]()
        self.terms = List[UInt32]()

    def fill(mut self, s: SPtr, env: Env, first: Int):
        """The items of the records from `first` on."""
        var n = len(env.decls)
        var i = first
        while i < n:
            ref d = env.decls.unsafe_get(i)
            var is_block = d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC
            var item = FeedItem(0, 0, name_group(s, d.name), is_block)
            while True:
                ref r = env.decls.unsafe_get(i)
                self.names.append(r.name)
                item.records += 1
                self.terms.append(r.type)
                item.terms += 1
                if r.value != NONE:
                    self.terms.append(r.value)
                    item.terms += 1
                if r.kind == D_REC:
                    for k in range(Int(r.list_len)):
                        self.terms.append(env.rules.unsafe_get(3 * (Int(r.list_off) + k) + 2))
                        item.terms += 1
                i += 1
                if i == n or not is_block or env.decls.unsafe_get(i).block != d.block:
                    break
            self.items.append(item)


struct Settler(Movable):
    var s: SPtr
    var memory: Int
    """The table of copies.CopyTable."""
    var log2: Int
    var at: Int
    """The nodes below are done."""
    var keys: ItemKeys
    var key_of: List[UInt32]
    """The key of each declared name, or NONE."""
    var records: Int

    def __init__(out self, s: SPtr, expected: Int) raises:
        self.s = s
        self.log2 = 10
        while (1 << self.log2) <= expected:
            self.log2 += 1
        if self.log2 > COPIES_LOG2:
            raise Error("fallback")
        self.memory = reserve(copies_bytes(self.log2))
        self.at = FIRST_NODE
        self.keys = ItemKeys()
        if s[].v438:
            self.keys.begin()
        self.key_of = List[UInt32]()
        self.records = 0

    def __deinit__(deinit self):
        release(self.memory, copies_bytes(self.log2))

    def take_items(mut self) -> List[UInt64]:
        """Env.items."""
        var out = List[UInt64]()
        if self.keys.on and len(self.keys.items) >= self.keys.least:
            out = self.keys.items^
            self.keys.items = List[UInt64]()
        if self.keys.used:
            release_pages(KEYS_AT, KEYS_BYTES)
        return out^

    def chunk(mut self, feed: Feed, end: Int) raises:
        """Do the nodes below `end`, among which are those of the items."""
        if node_number(end) >= (1 << self.log2):
            self._grow(end)
        if end > KEYS_END:
            self.keys.on = False
        if not self.keys.on:
            self._nodes[False](end)
            return
        var names = 0
        var terms = 0
        for item in feed.items:
            var top = self.at
            for k in range(terms, terms + Int(item.terms)):
                top = max(top, Int(feed.terms.unsafe_get(k)) + NODE_STEP)
            if top > end:
                raise Error("fallback")
            self._nodes[True](top)
            var first = names
            names += Int(item.records)
            var last = UInt32(0)
            for k in range(terms, terms + Int(item.terms)):
                last = max(last, key_ptr()[unsafe_offset=Int(feed.terms.unsafe_get(k))])
            terms += Int(item.terms)
            for name in self.keys.open:
                var own = False
                if item.is_block:
                    for k in range(first, names):
                        own = own or feed.names.unsafe_get(k) == name
                if not own:
                    self.keys.on = False
                    self._nodes[False](end)
                    return
            self.keys.open.clear()
            var key = UInt32(0) if len(self.keys.items) < self.keys.first else key_after(last, item.group)
            if item.is_block:
                self.keys.raise_to(key, top)
            self.keys.start = top
            for k in range(first, names):
                var name = Int(feed.names.unsafe_get(k))
                if name >= len(self.key_of):
                    self.key_of.resize(max(name + 1, 2 * len(self.key_of)), NONE)
                self.key_of.unsafe_set(name, key)
            self.keys.items.append(UInt64(key) << 32 | UInt64(self.records))
            self.records += Int(item.records)
        self._nodes[True](end)

    def _table(self) -> CopyTable[True]:
        return CopyTable[True](self.memory, self.log2)

    @no_inline
    def _grow(mut self, end: Int) raises:
        release(self.memory, copies_bytes(self.log2))
        while (1 << self.log2) <= node_number(end):
            self.log2 += 1
        if self.log2 > COPIES_LOG2:
            self.log2 = 10
            self.memory = reserve(copies_bytes(self.log2))
            raise Error("fallback")
        self.memory = reserve(copies_bytes(self.log2))
        var tab = self._table()
        for e in range(FIRST_NODE, self.at, NODE_STEP):
            tab.fill(e)

    @no_inline
    def _nodes[KEYS: Bool](mut self, end: Int) raises:
        """Do the nodes up to `end`."""
        var to = TermTables[KEYS, True](self._table())
        for e in range(self.at, end, NODE_STEP):
            var raw = to.info(e).unsafe_load[width=4]()
            var kind = raw[0] & KIND_BITS
            if kind == E_APP:
                to.put_one(e, raw.shuffle[2, 1, 2, 1]())
            elif kind == E_LAM:
                to.put_binder[False](e, raw.shuffle[2, 1, 2, 1]())
            elif kind == E_PI:
                to.put_binder[True](e, raw.shuffle[2, 1, 2, 1]())
            else:
                self._other[KEYS](to.copies, e)
        self.at = max(self.at, end)

    @no_inline
    def _other[KEYS: Bool](mut self, copies: CopyTable[True], e: Int) raises:
        if not self.s[].reads_pools(e):
            try:
                self.s[].finish(e)
            except why:
                raise why.error()
        copies.fill(e)
        comptime if KEYS:
            var x = node_ptr()[unsafe_offset=e]
            var kind = x.info & KIND_BITS
            var keys = key_ptr()
            var key = UInt32(0)
            if kind == E_CONST:
                key = self._constant(x.a)
            elif kind == E_PROJ:
                key = max(keys[unsafe_offset=Int(x.a)], self._constant(x.b))
            elif kind == E_APP or kind == E_LAM or kind == E_PI or kind == E_LET:
                key = max(keys[unsafe_offset=Int(x.a)], keys[unsafe_offset=Int(x.b)])
                if kind == E_LET:
                    key = max(key, keys[unsafe_offset=Int(x.c)])
            keys[unsafe_offset=e] = key

    @always_inline
    def _constant(mut self, name: UInt32) -> UInt32:
        if Int(name) < len(self.key_of):
            var key = self.key_of.unsafe_get(Int(name))
            if key != NONE:
                return key
        self.keys.open.append(name)
        return 0
