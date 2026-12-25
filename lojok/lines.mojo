"""The tables by which the loader reads lines of terms in format 3.2 as
lean4export writes them.

The numbers of a line begin and end at a few places only, and which of its
bytes come after '9' in ASCII tells them. So an instruction or two find the
line's layout, and that says how to check all bytes at once and where to pick
the digits. Diesis (github.com/michaelreaton/Diesis, Apache-2.0) reads lines
by such tables; only the idea is from there."""

from std.bit import count_trailing_zeros, pop_count
from std.memory import bitcast, pack_bits
from std.sys import CompilationTarget, llvm_intrinsic

from lojok.copies import ranks
from lojok.store import FIRST_NODE

comptime Bytes32 = SIMD[DType.uint8, 32]


comptime HAS512 = CompilationTarget.has_avx512f() and CompilationTarget._has_feature["avx512vl"]() and CompilationTarget._has_feature["avx512vbmi"]()
"""Whether the reader uses AVX-512."""


struct Layout(Copyable, TrivialRegisterPassable):
    """How to read 32 bytes that hold numbers of certain lengths."""

    var low: Bytes32
    """The least value of each byte: '0' or '1' for a digit, the text itself
    around the numbers, 0 where anything may be."""
    var span: Bytes32
    """How much larger each byte may be."""
    var pick: Bytes32
    """The shuffle, within each half, that moves the last 8 digits of a number
    to the end of 8 bytes."""
    var add: SIMD[DType.int32, 8]
    """4 times what those digits lack of the numbers, for _values."""
    var tail: Int
    """Where to go on."""

    def __init__(out self):
        self.low = 0
        self.span = 255
        self.pick = 0x80
        self.add = 0
        self.tail = 0

    def number(mut self, which: Int, at: Int, n: Int):
        """Let the n digits at byte `at` be the value `which`, 0 or 1, of
        their half. The digits may lie in both halves: then each half has a
        part of the value's 8 bytes and 0 in the others."""
        # A number of 9 digits has to start with 1: ids go that far, and the
        # sum of its other digits fits the 8 places.
        for i in range(n):
            var first = i == 0 and n > 1
            self.low[at + i] = UInt8(49 if first else 48)
            self.span[at + i] = UInt8(9 if not first else (0 if n == 9 else 8))
            var to = 8 * which + 8 - n + i
            if to >= 8 * which:
                self.pick[to + (at + i) // 16 * 16] = UInt8((at + i) % 16)
        if n == 9:
            var half = at // 16 * 4
            self.add[half + which] = 400_000_000
            self.add[half + which + 2] = 400_000_000

    def text(mut self, at: Int, t: StaticString):
        """Let t be at byte `at`, as far as it lies in the 32."""
        var b = t.as_bytes()
        for i in range(min(len(b), 32 - at)):
            self.low[at + i] = b[i]
            self.span[at + i] = 0

    def high(self, end: Int) -> UInt64:
        """Which of the bytes below `end` come after '9', in a line of this
        layout."""
        var r = UInt64(0)
        for i in range(min(end, 32)):
            if self.low[i] > 57:
                r |= UInt64(1) << UInt64(i)
        return r


struct Fields[START: Int, COUNT: Int, PLACES: UInt32, COLON: Bool](TrivialRegisterPassable):
    """COUNT layouts for the 32 bytes at one place of a kind of line, in the
    tables from START on. PLACES are some of these bytes: which of them hold a
    character after '9' tells the layouts apart.

    A field of all layouts lies together, 32 bytes for each. An x86 address
    can hold only 8 times an index. With COLON the first two of the PLACES,
    which do not count for COUNT, hold `":` in every line, so the index is 4
    times a number and 2 more. The caller has to check these two bytes, as the
    fields are mixed up without them. But what they give always lies in the
    tables, and `tail` is still that of some layout or of none."""

    comptime END = Self.START + 5 * Self.COUNT + 2
    comptime TELL = Self.PLACES & (Self.PLACES - 1) & ((Self.PLACES & (Self.PLACES - 1)) - 1) if Self.COLON else Self.PLACES
    """The PLACES that count."""
    var base: Pointer[UInt8, MutUntrackedOrigin]

    @always_inline
    def __init__(out self, base: Pointer[UInt8, MutUntrackedOrigin]):
        self.base = base

    @staticmethod
    def clear(mut t: List[Bytes32]):
        """Let the layouts accept nothing. Each takes only one text, and that
        text has another layout."""
        comptime assert pop_count(Self.TELL) == UInt32(count_trailing_zeros(Self.COUNT))
        for i in range(1, Self.COUNT):
            t[Self.START + i] = 122
        t[Self.START + Self.COUNT] = 0

    @staticmethod
    def put(mut t: List[Bytes32], l: Layout, end: Int):
        """Enter l. What is in a line from byte `end` on may be anything."""
        comptime TELL = UInt64(Self.TELL)
        var free = ranks(~UInt64(0) << UInt64(end) & TELL, TELL)
        var some = UInt64(0)
        while True:
            var i = Self.START + 1 + Int(ranks(l.high(end) & TELL, TELL) | some)
            t[i] = l.low
            t[Self.COUNT + i] = l.span
            t[2 * Self.COUNT + i] = l.pick
            t[3 * Self.COUNT + i] = bitcast[DType.uint8, 32](l.add)
            t[4 * Self.COUNT + i] = bitcast[DType.uint8, 32](SIMD[DType.uint64, 4](UInt64(l.tail)))
            if some == free:
                break
            some = (some - free) & free

    @staticmethod
    def move_tails(mut t: List[Bytes32], by: Int):
        for i in range(Self.START + 4 * Self.COUNT + 1, Self.END):
            t[i] = bitcast[DType.uint8, 32](bitcast[DType.uint64, 4](t[i]) + SIMD[DType.uint64, 4](UInt64(by)))

    @always_inline
    def index[use: Int](self, v: Bytes32) -> Int:
        """The index of the layout of v, for that use (see constant)."""
        var nines = constant[_NINES, use](self.base)
        var bits = self.base.unsafe_offset(32 * _PLACES + 4 * use).unsafe_bitcast[UInt32]()[]
        var high = pack_bits[.uint32](bitcast[DType.int8, 32](v).gt(bitcast[DType.int8, 32](nines)))
        var i = Int(llvm_intrinsic["llvm.pext", UInt32](high, bits))
        return i if Self.COLON else 4 * i

    @always_inline
    def _field[which: Int](self, i: Int) -> Pointer[UInt8, MutUntrackedOrigin]:
        return self.base.unsafe_offset(32 * (Self.START + which * Self.COUNT) + (16 if Self.COLON else 32)).unsafe_offset(8 * i)

    @always_inline
    def low(self, i: Int) -> Bytes32:
        return self._field[0](i).unsafe_load[width=32]()

    @always_inline
    def span(self, i: Int) -> Bytes32:
        return self._field[1](i).unsafe_load[width=32]()

    @always_inline
    def pick(self, i: Int) -> Bytes32:
        return self._field[2](i).unsafe_load[width=32]()

    @always_inline
    def add[width: Int](self, i: Int) -> SIMD[DType.int32, width]:
        return bitcast[DType.int32, width](self._field[3](i).unsafe_load[width=4 * width]())

    @always_inline
    def tail(self, i: Int) -> Int:
        return self._field[4](i).unsafe_bitcast[Int]()[]


def _bits(*places: Int) -> UInt32:
    var r = UInt32(0)
    for i in places:
        r |= UInt32(1) << UInt32(i)
    return r


comptime Apps = Fields[0, 1 << 11, _bits(0, 1, 6, 8, 11, 13, 16, 17, 18, 22, 23, 24, 28), True]
"""For the two numbers of an app line, up to 9 digits each, from the last two
bytes of `{"app":{"arg":` on. The tail is where the next line starts."""
comptime Binders = Fields[Apps.END, 1 << 11, _bits(4, 5, 11, 14, 18, 19, 22, 24, 26, 28, 29, 30, 31), True]
"""For the numbers of `body` and `name` in a lam or forallE line, from `body":`
on: there the first is in one half and the second in the other. They have 2 to
9 digits and 1 to 7. The tail is where `"type":` starts."""
comptime LamTypes = Fields[Binders.END, 1 << 9, _bits(8, 9, 10, 11, 12, 13, 14, 15, 16), False]
"""For what follows in a lam line, up to its end. The tail is that."""
comptime PiTypes = Fields[LamTypes.END, 1 << 9, _bits(8, 9, 10, 11, 12, 13, 14, 15, 16), False]
"""For the number of `type` in a forallE line. The tail is the line's end."""
comptime _HEADS = PiTypes.END
"""The Heads of lam lines by their byte 27, then those of forallE lines."""
comptime _HEAD = 4
comptime _NINES = _HEADS + 2 * 256 * _HEAD
"""'9' in all bytes."""
comptime FIRSTS = _NINES + _USES
"""FIRST_NODE in all numbers."""
comptime STEPS = FIRSTS + _USES
"""What to add to the limits of the numbers."""
comptime AFTER_TWO = STEPS + _USES
"""What two more ids add to Parser.ie_text."""
comptime _PLACES = AFTER_TWO + 1
"""The PLACES."""
comptime _END = _PLACES + 1

# the uses of these in _term_lines
comptime APP1 = 0
comptime APP2 = 1
comptime ONE_APP = 2
comptime LAM = 3
comptime LAM_TYPE = 4
comptime PI = 5
comptime PI_TYPE = 6
comptime _USES = 7


@always_inline
def constant[which: Int, use: Int](tables: Pointer[UInt8, MutUntrackedOrigin]) -> Bytes32:
    """A constant from the tables. Each use has a copy, so that an instruction
    can read it there. Of a common one the compiler would make a register, and
    there are not enough of them."""
    return tables.unsafe_offset(32 * (which + use)).unsafe_load[width=32]()


@always_inline
def opaque(tables: Pointer[UInt8, MutUntrackedOrigin]) -> Bytes32:
    """AFTER_TWO, which the compiler must not take for a value it knows."""
    return tables.unsafe_offset(32 * AFTER_TWO).unsafe_load[width=32, volatile=True]()


struct Head(TrivialRegisterPassable):
    """A lam or forallE line up to the number of `body`, for one binder info:
    from the comma after the id on, or from the start."""

    var at: Pointer[UInt8, MutUntrackedOrigin]

    @always_inline
    def __init__(out self, base: Pointer[UInt8, MutUntrackedOrigin], is_pi: Bool, byte27: UInt8):
        self.at = base.unsafe_offset(32 * (_HEADS + 256 * _HEAD * Int(is_pi))).unsafe_offset(32 * _HEAD * Int(byte27))

    @always_inline
    def first(self) -> Bytes32:
        """The first 32 bytes."""
        return self.at.unsafe_load[width=32]()

    @always_inline
    def last(self) -> Bytes32:
        """The last 32 bytes, some of them again."""
        return self.at.unsafe_offset(32).unsafe_load[width=32]()

    @always_inline
    def size(self) -> Int:
        """Where `body":` starts at its end."""
        return self.at.unsafe_offset(64).unsafe_bitcast[Int]()[]


def app_pick(halves: Bytes32) -> Bytes32:
    """From the shuffles within each half of an app line's bytes, one that
    takes 16 bytes from all of them, for the first line of two. The second half
    has the same for the other line, whose bytes count from 32. Places without
    a digit get byte 0, which is a quote."""
    var r = Bytes32(0)
    for i in range(16):
        if halves[i] < 16:
            r[i] = halves[i]
        elif halves[16 + i] < 16:
            r[i] = halves[16 + i] + 16
        r[16 + i] = r[i] + 32
    return r


def line_tables(id_len: Int) -> List[Bytes32]:
    """The tables for lines whose own ids have id_len digits. Only those for 9
    accept a number of 9 digits, as others are read without its first (see
    Parser._term_lines)."""
    var longest = 9 if id_len == 9 else 8
    var t = List[Bytes32](length=_END, fill=0)
    Apps.clear(t)
    Binders.clear(t)
    LamTypes.clear(t)
    PiTypes.clear(t)
    for n in range(1, longest + 1):
        for m in range(1, longest + 1):
            var l = Layout()
            l.text(0, '":')
            l.number(0, 2, n)
            l.text(2 + n, ',"fn":')
            l.number(1, 8 + n, m)
            l.text(8 + n + m, '},"ie":')
            # both numbers come out in the first half, wherever they are here
            l.add = max(l.add, l.add.rotate_left[4]())
            l.tail = 29 + n + m
            comptime if HAS512:
                l.pick = app_pick(l.pick)
            Apps.put(t, l, 15 + n + m)
    for n in range(2, longest + 1):
        for m in range(1, 8):
            var l = Layout()
            l.text(0, 'body":')
            l.number(0, 6, n)
            l.text(6 + n, ',"name":')
            l.number(0, 14 + n, m)
            l.text(14 + n + m, ',"type":')
            l.tail = 15 + n + m
            Binders.put(t, l, 22 + n + m)
    for n in range(1, longest + 1):
        var l = Layout()
        l.text(0, '"type":')
        l.number(1, 7, n)
        var pi = l
        l.text(7 + n, '}}\n')
        l.tail = 10 + n
        LamTypes.put(t, l, 10 + n)
        pi.text(7 + n, '},"ie":')
        pi.tail = 16 + n
        PiTypes.put(t, pi, 14 + n)
    for is_pi in range(2):
        for info in ["default", "implicit", "instImplicit", "strictImplicit"]:
            var text = String('{"forallE":{"binderInfo":"') if is_pi == 1 else String(',"lam":{"binderInfo":"')
            text += String(info) + '","body":'
            var b = text.as_bytes()
            var first = Bytes32(0)
            var last = Bytes32(0)
            for i in range(32):
                first[i] = b[i]
                last[i] = b[len(b) - 32 + i]
            var at = _HEADS + _HEAD * (256 * is_pi + Int(b[27]))
            t[at] = first
            t[at + 1] = last
            t[at + 2] = bitcast[DType.uint8, 32](SIMD[DType.uint64, 4](UInt64(len(b) - 6)))
    for use in range(_USES):
        t[_NINES + use] = 57
        t[FIRSTS + use] = bitcast[DType.uint8, 32](SIMD[DType.uint32, 8](FIRST_NODE))
        t[STEPS + use] = bitcast[DType.uint8, 32](SIMD[DType.uint32, 8](8 if use == APP1 else 4))
    t[AFTER_TWO][15] = 2
    var places = SIMD[DType.uint32, 8](0)
    places[APP1] = Apps.PLACES
    places[APP2] = Apps.PLACES
    places[ONE_APP] = Apps.PLACES
    places[LAM] = Binders.PLACES
    places[LAM_TYPE] = LamTypes.PLACES
    places[PI] = Binders.PLACES
    places[PI_TYPE] = PiTypes.PLACES
    t[_PLACES] = bitcast[DType.uint8, 32](places)
    fit_tables(t, id_len)
    return t^


def fit_tables(mut t: List[Bytes32], more: Int):
    """Turn the tables into those for ids with so many digits more, up to 8."""
    Apps.move_tails(t, more)
    PiTypes.move_tails(t, more)


struct NameNumber[KIND: Int](TrivialRegisterPassable):
    """How to read a number of a name line and what follows it, by its length."""

    comptime STR = 0
    """Before `,"str":"`."""
    comptime PRE = 1
    """Before `,"pre":`. This one may have 15 digits, the others 8."""
    comptime END = 2
    """At the end of the line."""
    comptime SIZE = 3 * 33 * 4
    var at: Pointer[UInt8, MutUntrackedOrigin]

    @always_inline
    def __init__(out self, tables: Pointer[UInt8, MutUntrackedOrigin], n: Int):
        """For n digits, or n = 32 for 32 and more."""
        self.at = tables.unsafe_offset(128 * n)

    @always_inline
    def low(self) -> Bytes32:
        return self.at.unsafe_offset(33 * 128 * Self.KIND).unsafe_load[width=32]()

    @always_inline
    def span(self) -> Bytes32:
        return self.at.unsafe_offset(33 * 128 * Self.KIND + 32).unsafe_load[width=32]()

    @always_inline
    def pick(self) -> SIMD[DType.uint8, 16]:
        """The shuffle that moves the digits to the end of 8 bytes, or 16 for
        PRE."""
        return self.at.unsafe_offset(33 * 128 * Self.KIND + 64).unsafe_load[width=16]()


def name_tables() -> List[Bytes32]:
    """The tables for NameNumber."""
    var t = List[Bytes32](length=NameNumber[0].SIZE, fill=0)
    for kind in range(3):
        for n in range(33):
            var l = Layout()
            if n >= 1 and n <= (15 if kind == NameNumber[0].PRE else 8):
                var size = 16 if kind == NameNumber[0].PRE else 8
                for i in range(n):
                    var first = i == 0 and n > 1
                    l.low[i] = 49 if first else 48
                    l.span[i] = 8 if first else 9
                    l.pick[size - n + i] = UInt8(i)
                if kind == NameNumber[0].STR:
                    l.text(n, ',"str":"')
                elif kind == NameNumber[0].PRE:
                    l.text(n, ',"pre":')
                else:
                    l.text(n, '}}\n')
            else:
                # nothing: byte 0 is a digit just if n > 0
                l.low[0] = 48 if n == 0 else 122
                l.span[0] = 0
            var at = 4 * (33 * kind + n)
            t[at] = l.low
            t[at + 1] = l.span
            t[at + 2] = l.pick
    return t^
