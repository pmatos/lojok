"""The memo table of one term traversal (instantiate, abstract, lift, ...).
An open-addressing table with linear probing: the standard Dict was most of
the cost of substitution on large shared terms."""

comptime MISS: UInt32 = 0xFFFF_FFFF
comptime _EMPTY: UInt64 = 0xFFFF_FFFF_FFFF_FFFF


struct Memo(Movable):
    """Maps 64-bit keys other than all ones to 32-bit values other than
    MISS. Nothing is allocated until the first insertion."""

    var keys: List[UInt64]
    var vals: List[UInt32]
    var count: Int
    var mask: UInt64

    def __init__(out self):
        self.keys = List[UInt64]()
        self.vals = List[UInt32]()
        self.count = 0
        self.mask = 0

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
            var k = self.keys.unsafe_get(i)
            if k == key:
                return self.vals.unsafe_get(i)
            if k == _EMPTY:
                return MISS
            i = Int(UInt64(i + 1) & self.mask)

    def put(mut self, key: UInt64, v: UInt32):
        if (self.count + 1) * 2 > len(self.keys):
            self._grow()
        var i = self._slot(key)
        while True:
            var k = self.keys.unsafe_get(i)
            if k == key:
                self.vals[i] = v
                return
            if k == _EMPTY:
                self.keys[i] = key
                self.vals[i] = v
                self.count += 1
                return
            i = Int(UInt64(i + 1) & self.mask)

    def _grow(mut self):
        var cap = max(16, len(self.keys) * 2)
        var old_keys = self.keys^
        var old_vals = self.vals^
        self.keys = List[UInt64](length=cap, fill=_EMPTY)
        self.vals = List[UInt32](length=cap, fill=0)
        self.mask = UInt64(cap - 1)
        for j in range(len(old_keys)):
            var k = old_keys.unsafe_get(j)
            if k != _EMPTY:
                var i = self._slot(k)
                while self.keys.unsafe_get(i) != _EMPTY:
                    i = Int(UInt64(i + 1) & self.mask)
                self.keys[i] = k
                self.vals[i] = old_vals.unsafe_get(j)
