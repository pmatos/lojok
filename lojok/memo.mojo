"""The memo table of one term traversal (instantiate, abstract, lift, ...).
An open-addressing table with linear probing: the standard Dict was most of
the cost of substitution on large shared terms. Tables are reused through
the store's pool, so a slot counts only if its stamp equals the table's
generation, and reset() empties a table in constant time."""

comptime MISS: UInt32 = 0xFFFF_FFFF


struct Memo(Movable):
    """Maps 64-bit keys to 32-bit values other than MISS. Nothing is
    allocated until the first insertion."""

    var keys: List[UInt64]
    var vals: List[UInt32]
    var gens: List[UInt32]
    var gen: UInt32
    var count: Int
    var mask: UInt64

    def __init__(out self):
        self.keys = List[UInt64]()
        self.vals = List[UInt32]()
        self.gens = List[UInt32]()
        self.gen = 1
        self.count = 0
        self.mask = 0

    def reset(mut self):
        self.count = 0
        self.gen += 1
        if self.gen == 0:
            for i in range(len(self.gens)):
                self.gens[i] = 0
            self.gen = 1

    @always_inline
    def _slot(self, key: UInt64) -> Int:
        var x = key * 0x9E3779B97F4A7C15
        return Int((x ^ (x >> 32)) & self.mask)

    @always_inline
    def get(self, key: UInt64) -> UInt32:
        if self.count == 0:
            return MISS
        var i = self._slot(key)
        while True:
            if self.gens.unsafe_get(i) != self.gen:
                return MISS
            if self.keys.unsafe_get(i) == key:
                return self.vals.unsafe_get(i)
            i = Int(UInt64(i + 1) & self.mask)

    def put(mut self, key: UInt64, v: UInt32):
        if (self.count + 1) * 2 > len(self.keys):
            self._grow()
        var i = self._slot(key)
        while True:
            if self.gens.unsafe_get(i) != self.gen:
                self.gens.unsafe_set(i, self.gen)
                self.keys.unsafe_set(i, key)
                self.vals.unsafe_set(i, v)
                self.count += 1
                return
            if self.keys.unsafe_get(i) == key:
                self.vals.unsafe_set(i, v)
                return
            i = Int(UInt64(i + 1) & self.mask)

    def _grow(mut self):
        var cap = max(16, len(self.keys) * 2)
        var old_keys = self.keys^
        var old_vals = self.vals^
        var old_gens = self.gens^
        self.keys = List[UInt64](length=cap, fill=0)
        self.vals = List[UInt32](length=cap, fill=0)
        self.gens = List[UInt32](length=cap, fill=0)
        self.mask = UInt64(cap - 1)
        for j in range(len(old_keys)):
            if old_gens.unsafe_get(j) == self.gen:
                var k = old_keys.unsafe_get(j)
                var i = self._slot(k)
                while self.gens.unsafe_get(i) == self.gen:
                    i = Int(UInt64(i + 1) & self.mask)
                self.gens.unsafe_set(i, self.gen)
                self.keys.unsafe_set(i, k)
                self.vals.unsafe_set(i, old_vals.unsafe_get(j))
