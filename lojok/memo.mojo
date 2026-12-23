"""The memo table of one term traversal (instantiate, abstract, lift, ...).
An open-addressing table with linear probing: the standard Dict was most of
the cost of substitution on large shared terms. Tables are reused through
the store's pool, so a slot counts only if its stamp equals the table's
generation, and reset() empties a table in constant time."""

comptime MISS: UInt32 = 0xFFFF_FFFF


struct Slot(TrivialRegisterPassable):
    var key: UInt64
    var val: UInt32
    var gen: UInt32

    @always_inline
    def __init__(out self, key: UInt64, val: UInt32, gen: UInt32):
        self.key = key
        self.val = val
        self.gen = gen


struct Memo(Movable):
    """Maps 64-bit keys to 32-bit values other than MISS. Nothing is
    allocated until the first insertion."""

    var slots: List[Slot]
    var gen: UInt32
    var room: Int
    """Insertions left before the table grows."""
    var mask: UInt64

    def __init__(out self):
        self.slots = List[Slot]()
        self.gen = 1
        self.room = 0
        self.mask = 0

    @always_inline
    def reset(mut self):
        if self.room != len(self.slots) // 2:
            self._reset()

    @no_inline
    def _reset(mut self):
        self.room = len(self.slots) // 2
        self.gen += 1
        if self.gen == 0:
            for i in range(len(self.slots)):
                self.slots[i].gen = 0
            self.gen = 1

    @always_inline
    def _slot(self, key: UInt64) -> Int:
        var x = key * 0x9E3779B97F4A7C15
        return Int((x ^ (x >> 32)) & self.mask)

    @always_inline
    def get(self, key: UInt64) -> UInt32:
        if self.mask == 0:
            return MISS
        var i = self._slot(key)
        while True:
            var x = self.slots.unsafe_get(i)
            if x.gen != self.gen:
                return MISS
            if x.key == key:
                return x.val
            i = Int(UInt64(i + 1) & self.mask)

    def put(mut self, key: UInt64, v: UInt32):
        if self.room == 0:
            self._grow()
        var i = self._slot(key)
        while True:
            var x = self.slots.unsafe_get(i)
            if x.gen != self.gen:
                self.slots.unsafe_set(i, Slot(key, v, self.gen))
                self.room -= 1
                return
            if x.key == key:
                self.slots.unsafe_set(i, Slot(key, v, self.gen))
                return
            i = Int(UInt64(i + 1) & self.mask)

    def _grow(mut self):
        var cap = max(16, len(self.slots) * 2)
        var old = self.slots^
        self.slots = List[Slot](length=cap, fill=Slot(0, 0, 0))
        self.mask = UInt64(cap - 1)
        self.room = cap // 2
        for j in range(len(old)):
            var x = old.unsafe_get(j)
            if x.gen == self.gen:
                var i = self._slot(x.key)
                while self.slots.unsafe_get(i).gen == self.gen:
                    i = Int(UInt64(i + 1) & self.mask)
                self.slots.unsafe_set(i, x)
                self.room -= 1
