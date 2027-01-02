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

from lojok.copies import BEHIND, ranks
from lojok.store import FIRST_NODE

comptime Bytes32 = SIMD[DType.uint8, 32]


comptime HAS512 = CompilationTarget.has_avx512f() and CompilationTarget._has_feature["avx512vl"]() and CompilationTarget._has_feature["avx512vbmi"]()
"""Whether the reader uses AVX-512."""

comptime RUN512 = (
    HAS512
    and CompilationTarget._has_feature["avx512bw"]()
    and CompilationTarget._has_feature["avx512dq"]()
    and CompilationTarget._has_feature["bmi2"]()
)
"""Whether whole lines are read by run512.mojo."""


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


# ----------------------------------------------------------------------
# The tables of run512.mojo, which reads a whole line with AVX-512 VBMI.
#
# One instruction brings each byte of a line to a place that depends only on
# what it is, with constants where the line has none. After one subtraction
# the text is right if no byte is above its span. The last 8 digits of a
# number have 8 bytes to themselves, and three multiplications make of each
# such group 4 times its number, which is what an id adds to FIRST_NODE, in
# the upper half of a word of 64 bits. For app lines the groups are
#
#     0  the arg       1  that of a second app line
#     2  the fn        3  that of a second one
#     4  the own id    5  that of a second one
#     6  nothing       7  1 for the line, in its last byte
#
# and a lam or forallE line has its body in 0, its type in 2 and its name in
# 6, so that the same numbers bound both kinds. Such a line is read in two
# halves, up to the number of `body` and from there, each with a shape of its
# own. A ninth digit is text, always a 1, and a shape says where its value is
# to be added; the first digit of a number of several is also checked, in a
# place of its own, not to be 0. This way of reading is leaner's
# (github.com/CarterT27/leaner-public, Apache-2.0); the tables are written
# anew for lojok's lines and nodes.

comptime K_NINES = 0
"""'9' in all bytes."""
comptime K_LOW = 64
"""The constants that a shape can pick: 0, '0', '1' and what no text is."""
comptime K_BOTH = 128
"""The shuffle that brings the numbers of two app lines together."""
comptime K_TEXT = 192
"""What an app line has at each place, '0' for a digit."""
comptime K_SPAN = 256
"""How much larger each place may be."""
comptime K_TENS = 320
comptime K_HUNDREDS = 384
comptime K_MYRIADS = 448
comptime K_TWO = 512
"""What two lines add to the greatest numbers that a line may have."""
comptime K_ONE = 576
comptime K_IDX = 640
"""Where the numbers of two app lines go in their nodes."""
comptime K_FADD = 704
"""What their nodes have besides."""
comptime K_REC = 768
"""What an application has from both operands, and that of which it has the
greater: the bits of an info that hold the lbr, and the key."""
comptime K_BITS = 832
"""The places that tell the shapes of app lines apart."""
comptime K_SEEN = 840
comptime K_UPPER = 848
comptime K_NOTC = 851
comptime K_FIELDS = 852
comptime K_SOLO = 856
"""The numbers of one line, and that it is one."""
comptime S_P = 864
"""What run512 goes on from and leaves: where the next line starts, the id of
its node, the parts of the table of copies and its mask, and the greatest
numbers that the next line and the one after it may have."""
comptime S_N = 872
comptime S_PARTS = 880
comptime S_MASK = 888
comptime S_NEW = 928
"""Whether the node before the next line is known to be its own first copy."""
comptime K_HEAD_BITS = 896
"""The places that tell the shapes of the halves of a lam line apart, and
at + 16 those of a forallE line."""
comptime K_REST_BITS = 904
comptime S_DUE = 960
comptime K_LAM_BOTH = 1024
"""The shuffle that brings the numbers of both halves of a lam line together,
and at + 64 that of a forallE line."""
comptime K_LAM_ADD = 1152
"""What a lam node has besides its operands, and at + 32 a forallE."""
comptime K_UNDER = 1216
"""What an lbr is less under a binder, as part of an info."""
comptime K_KEEP = 1248
"""What a binder has of what its operands have."""
comptime S_NAMES = 1280
"""For a const line: the names by their ids in the file, what declares each
name and how many names have that, the keys of the declarations, and the level
lists by their text (see LevelText) with the mask for a place there."""
comptime S_DECLARED = 1288
comptime S_DECLARED_LEN = 1296
comptime S_KEYS = 1304
comptime S_LISTS = 1312
comptime S_LISTS_MASK = 1320
comptime SH_APPS = 2048
"""The shapes of app lines: 256 bytes each, the shuffle, what a ninth digit
adds as the first line of two and as the second, and the line's length."""
comptime SH_NEXT = 192
comptime SH_COUNT = 1 << 11
comptime SH_HEADS = SH_APPS + 256 * SH_COUNT
"""The shapes of the first halves of lam lines, and after them those of
forallE lines: 512 bytes each, the shuffle, the text, the spans, what a ninth
digit adds, and the length."""
comptime HEAD_COUNT = 1 << 9
comptime SH_RESTS = SH_HEADS + 2 * 512 * HEAD_COUNT
"""The same for the second halves."""
comptime REST_COUNT = 1 << 11
comptime SH_NAMED = SH_RESTS + 2 * 512 * REST_COUNT
"""The shapes of a const line up to its level list, by the number of digits
of its name, with 2 more, and then that of the rest of the line."""
comptime SH_LISTED = SH_NAMED + 65 * 512
comptime SH_THM = SH_LISTED + 512
"""For a declaration, each table by what shape_of or ends_of says of its
piece: a theorem or a definition up to its list of parameters or its hint,
then from the end of that list to its type, and the last one from there."""
comptime SH_DEF = SH_THM + 65 * 512
comptime SH_THM_NAME = SH_DEF + 65 * 512
comptime SH_DEF_NAME = SH_THM_NAME + 65 * 512
comptime SH_ENDS = SH_DEF_NAME + 65 * 512
comptime SH_SIZE = SH_ENDS + 256 * 512
comptime B_TEXT = 64
comptime B_SPAN = 128
comptime B_NINE = 192
comptime B_NEXT = 256
comptime CONST_NAME = 17
"""Where the name of a const line is: after `{"const":{"name":`."""
comptime LAM_FROM = 6
"""Where the first half of a lam line is read from: after `{"ie":`."""
comptime SH_BITS: UInt64 = (
    (1 << 18) | (1 << 20) | (1 << 23) | (1 << 25) | (1 << 28) | (1 << 29) | (1 << 30) | (1 << 34) | (1 << 35)
    | (1 << 36) | (1 << 40) | 0x3F
)
"""The bytes whose being above '9' gives the index of an app line's shape,
and six of the first bytes, which are not looked at, so that the index is 64
times a number: an address can hold 4 or 8 times that."""

comptime _LOW_ZERO: UInt8 = 0
comptime _LOW_DIGIT: UInt8 = 1
comptime _LOW_ONE: UInt8 = 2
comptime _LOW_NONE: UInt8 = 3

comptime G_ARG = 0
comptime G_FN = 2
comptime G_OWN = 4
comptime G_NAME = 6
comptime G_LEFT = 7
comptime _NUMBERS: UInt64 = 0x00FF_00FF_00FF_00FF
"""The places of the groups 0, 2, 4 and 6."""


def _bits_of(kind: Int, width: Int) -> UInt64:
    """The places that tell apart the shapes of a half of a binder line whose
    own id has `width` digits: the first half of a lam line (0) or of a
    forallE line (1), or the second half (2, 3). A search found them, and
    scripts/shape_bits.py checks that no two shapes are alike at all of them."""
    var bits: List[UInt64] = [
        0x42000280000000, 0x10b020000000000, 0x250a10000000000, 0x10b1840000000000,
        0x2529280000000000, 0x94a6200000000000, 0xf0b4002000000000, 0x7858400000000000,
        0x204040400000000, 0x216040000000000, 0x42e020000000000, 0xf0a01000000000,
        0x1e2c20000000000, 0x1294c20000000000, 0x2529400200000000, 0x94a9420000000000,
        0x10d22000, 0xc94a000, 0x1a94a000, 0x3a52a000,
        0x12aea1000, 0xe554a000, 0x1aab49000, 0x35554a000,
        0x80928000, 0xc170000, 0xe04e0000, 0xe05e0000,
        0x990270000, 0x8b8078000, 0xc70170000, 0xc702e0000,
    ]
    return bits[8 * kind + width - 2] | 0x3F


def _put32(mut t: List[UInt8], at: Int, v: UInt32):
    for i in range(4):
        t[at + i] = UInt8((v >> UInt32(8 * i)) & 0xFF)


def _put64(mut t: List[UInt8], at: Int, v: UInt64):
    for i in range(8):
        t[at + i] = UInt8((v >> UInt64(8 * i)) & 0xFF)


def _text_at(i: Int) -> Int:
    """The i-th place for the text of an app line."""
    if i < 28:
        return 8 + 16 * (i // 7) + i % 7
    return 48 + i - 28


struct LineShape(Movable):
    """The shuffle for one kind of app line with numbers of certain lengths,
    and the line with '0' for every digit."""

    var pick: List[UInt8]
    var line: List[UInt8]
    var texts: Int

    def __init__(out self):
        self.pick = List[UInt8](length=64, fill=_LOW_ZERO)
        self.line = List[UInt8]()
        self.texts = 0
        for g in [G_ARG, G_FN, G_OWN]:
            for i in range(8):
                self.pick[8 * g + i] = _LOW_DIGIT
        self.pick[8 * G_ARG + 15] = _LOW_ONE
        self.pick[8 * G_FN + 15] = _LOW_ONE
        self.pick[8 * G_LEFT + 7] = _LOW_ONE

    def text(mut self, s: StaticString):
        for c in s.as_bytes():
            self.pick[_text_at(self.texts)] = UInt8(64 + len(self.line))
            self.texts += 1
            self.line.append(c)

    def number(mut self, group: Int, n: Int):
        """A number of n digits comes next. Its ninth digit from the end is
        text, and so is the first digit of several where the group has a place
        for that."""
        var at = len(self.line)
        self.pick[_text_at(self.texts)] = UInt8(64 + at) if n == 9 else _LOW_ONE
        self.texts += 1
        for i in range(min(n, 8)):
            self.pick[8 * group + 7 - i] = UInt8(64 + at + n - 1 - i)
        if n > 1 and group != G_OWN:
            self.pick[8 * group + 15] = UInt8(64 + at)
        for _ in range(n):
            self.line.append(48)


def _high(line: List[UInt8]) -> UInt64:
    """Which of the first 64 bytes come after '9'."""
    var r = UInt64(0)
    for i in range(min(len(line), 64)):
        if line[i] > 57:
            r |= UInt64(1) << UInt64(i)
    return r


def _below(n: Int) -> UInt64:
    """The first n bits."""
    return ~UInt64(0) if n >= 64 else (UInt64(1) << UInt64(n)) - 1


def _app_shape(mut t: List[UInt8], a: Int, f: Int, width: Int):
    """Enter the shape of an app line with so many digits."""
    var s = LineShape()
    s.text('{"app":{"arg":')
    s.number(G_ARG, a)
    s.text(',"fn":')
    s.number(G_FN, f)
    s.text('},"ie":')
    s.number(G_OWN, width)
    s.text("}\n")
    var size = len(s.line)
    # what comes after the line can be anything
    var free = SH_BITS & ~_below(size)
    var some = UInt64(0)
    while True:
        var at = SH_APPS + 4 * Int(ranks(((_high(s.line) & ~UInt64(0x3F)) | some) & SH_BITS, SH_BITS))
        for i in range(64):
            t[at + i] = s.pick[i]
        for second in range(2):
            var nine = at + 64 + 64 * second
            if a == 9:
                _put32(t, nine + 8 * (G_ARG + second) + 4, 400_000_000)
            if f == 9:
                _put32(t, nine + 8 * (G_FN + second) + 4, 400_000_000)
            if width == 9:
                _put32(t, nine + 8 * (G_OWN + second) + 4, 400_000_000)
        _put64(t, at + SH_NEXT, UInt64(size))
        if some == free:
            break
        some = (some - free) & free


struct HalfShape(Movable):
    """The shape of one half of a lam or forallE line: where each of its bytes
    goes, what they have to be there and how much more they may be."""

    var pick: List[UInt8]
    var text: List[UInt8]
    var span: List[UInt8]
    var nine: List[UInt32]
    var line: List[UInt8]
    """The half with '0' for every digit."""
    var taken: UInt64
    """The places that have something."""
    var ok: Bool
    """All of it has a place."""

    def __init__(out self):
        self.pick = List[UInt8](length=64, fill=_LOW_ZERO)
        self.text = List[UInt8](length=64, fill=0)
        self.span = List[UInt8](length=64, fill=0)
        self.nine = List[UInt32](length=8, fill=0)
        self.line = List[UInt8]()
        self.taken = 0
        self.ok = True

    def keep(mut self, group: Int, n: Int):
        """A number of n digits will be in that group."""
        for i in range(min(n, 8)):
            self.taken |= UInt64(1) << UInt64(8 * group + 7 - i)

    def place(mut self, apart: Bool = False) -> Int:
        """A free place, for one byte of text. One that need not be 0 there
        is kept `apart` from the numbers."""
        for i in range(64):
            if apart and (i // 8) % 2 == 0:
                continue
            if (self.taken >> UInt64(i)) & 1 == 0:
                self.taken |= UInt64(1) << UInt64(i)
                return i
        self.ok = False
        return 0

    def chars(mut self, s: StaticString):
        for c in s.as_bytes():
            var to = self.place()
            self.pick[to] = UInt8(64 + len(self.line))
            self.text[to] = c
            self.line.append(c)

    def not_zero(mut self):
        """The next byte is a digit from 1 to 9."""
        var to = self.place(True)
        self.pick[to] = UInt8(64 + len(self.line))
        self.text[to] = 49
        self.span[to] = 8

    def number(mut self, group: Int, n: Int, checked: Bool):
        """A number of n digits comes next, which keep() has told. If it is
        `checked`, its first digit of several must not be 0."""
        var at = len(self.line)
        if n == 9:
            var to = self.place()
            self.pick[to] = UInt8(64 + at)
            self.text[to] = 49
            self.nine[group] = 400_000_000
        elif n > 1 and checked:
            self.not_zero()
        for i in range(min(n, 8)):
            var to = 8 * group + 7 - i
            self.pick[to] = UInt8(64 + at + n - 1 - i)
            self.text[to] = 48
            self.span[to] = 9
        for _ in range(n):
            self.line.append(48)

    def enter(self, mut t: List[UInt8], table: Int, bits: UInt64, after: StaticString, before: Int):
        """Put the shape into the table at every index that such a half can
        have, if what follows it begins with `after`. It starts `before` bytes
        into what run512 goes past."""
        if not self.ok or len(self.line) > 64:
            return
        var seen = self.line.copy()
        for c in after.as_bytes():
            seen.append(c)
        var free = bits & ~_below(len(seen))
        var some = UInt64(0)
        for _ in range(1 << Int(pop_count(free))):
            var at = table + 8 * Int(ranks(((_high(seen) & ~UInt64(0x3F)) | some) & bits, bits))
            self.put(t, at, before)
            some = (some - free) & free

    def put(self, mut t: List[UInt8], at: Int, before: Int):
        for i in range(64):
            t[at + i] = self.pick[i]
            t[at + B_TEXT + i] = self.text[i]
            t[at + B_SPAN + i] = self.span[i]
        for g in range(8):
            _put32(t, at + B_NINE + 8 * g + 4, self.nine[g])
        _put64(t, at + B_NEXT, UInt64(len(self.line) + before))


def _info(i: Int) -> StaticString:
    if i == 0:
        return "default"
    if i == 1:
        return "implicit"
    if i == 2:
        return "strictImplicit"
    return "instImplicit"


def _head_shape(mut t: List[UInt8], pi: Bool, width: Int, info: Int, b: Int):
    """Enter the shape of the first half of a binder line: up to the number
    of `body`, which has b digits. That of a lam line starts after
    `{"ie":`."""
    var s = HalfShape()
    s.keep(G_ARG, b)
    if pi:
        s.chars('{"forallE":{"binderInfo":"')
    else:
        s.keep(G_OWN, width)
        s.number(G_OWN, width, False)
        s.chars(',"lam":{"binderInfo":"')
    s.chars(_info(info))
    s.chars('","body":')
    s.number(G_ARG, b, True)
    # the other half must tell where the number ends, within the 64 bytes
    if len(s.line) + 3 > 64:
        return
    var kind = 1 if pi else 0
    s.enter(t, SH_HEADS + 512 * HEAD_COUNT * kind, _bits_of(kind, width), ',"name":0', 0 if pi else LAM_FROM)


def _rest_shape(mut t: List[UInt8], pi: Bool, width: Int, m: Int, ty: Int):
    """Enter the shape of the second half of a binder line, whose name has m
    digits and whose type has ty."""
    var s = HalfShape()
    s.keep(G_NAME, m)
    s.keep(G_FN, ty)
    if pi:
        s.keep(G_OWN, width)
    # that it is a line, and a place that is 0 for sure
    s.taken |= UInt64(3) << 62
    s.pick[63] = _LOW_ONE
    s.text[63] = 48
    s.span[63] = 1
    s.chars(',"name":')
    s.number(G_NAME, m, True)
    s.chars(',"type":')
    s.number(G_FN, ty, True)
    if pi:
        s.chars('},"ie":')
        s.number(G_OWN, width, False)
        s.chars("}\n")
    else:
        s.chars("}}\n")
    var kind = 3 if pi else 2
    # most lines are followed by another
    s.enter(t, SH_RESTS + 512 * REST_COUNT * (kind - 2), _bits_of(kind, width), '{"', 0)


def _const_shapes(mut t: List[UInt8], width: Int):
    """Enter the shapes of const lines. All text has places outside the
    numbers of both halves, so that run512 can add the two."""
    for n in range(1, 9):
        var s = HalfShape()
        s.taken = _NUMBERS | UInt64(3) << 62
        s.chars('{"const":{"name":')
        s.number(G_NAME, n, True)
        s.chars(',"us":[')
        s.put(t, SH_NAMED + 512 * (n + 2), 0)
    var s = HalfShape()
    s.taken = _NUMBERS | UInt64(3) << 62
    s.pick[63] = _LOW_ONE
    s.text[63] = 48
    s.span[63] = 1
    s.chars(']},"ie":')
    s.number(G_OWN, width, False)
    s.chars("}\n")
    s.put(t, SH_LISTED, CONST_NAME)


def _decl_shapes(mut t: List[UInt8], width: Int):
    """Enter the shapes of the pieces of a theorem's or definition's line.
    Only the numbers, and the first digits that are apart from them, are not
    0 once the text is subtracted, so the pieces can be added."""
    for n in range(1, 9):
        for thm in range(2):
            var s = HalfShape()
            s.keep(G_OWN, n)
            if thm == 1:
                s.chars('{"thm":{"all":[')
            else:
                s.chars('{"def":{"all":[')
            s.number(G_OWN, n, True)
            if thm == 1:
                s.chars('],"levelParams":[')
            else:
                s.chars('],"hints":')
            s.put(t, (SH_THM if thm == 1 else SH_DEF) + 512 * n, 0)
            s = HalfShape()
            s.keep(G_NAME, n)
            s.chars('],"name":')
            s.number(G_NAME, n, True)
            if thm == 0:
                s.chars(',"safety":"safe"')
            s.chars(',"type":')
            s.put(t, (SH_THM_NAME if thm == 1 else SH_DEF_NAME) + 512 * (n + 2), 0)
    for a in range(1, width + 1):
        for b in range(1, width + 1):
            var s = HalfShape()
            s.keep(G_FN, a)
            s.keep(G_ARG, b)
            s.number(G_FN, a, True)
            s.chars(',"value":')
            s.number(G_ARG, b, True)
            s.chars("}}\n")
            s.put(t, SH_ENDS + 512 * (16 * (a + 2) + b), 0)


comptime N_NUM_LINES = SH_APPS
"""In a table of name_shapes, the shapes of name lines with a number, by the
number of its digits and 2, times 16, and the number of the parent's digits."""
comptime N_STR_LINES = N_NUM_LINES + 256 * 512
"""The shapes of those with a string, up to it, by the number of the parent's
digits and 2."""
comptime N_SIZE = N_STR_LINES + 16 * 512
comptime NG_PARENT = 0
comptime NG_OWN = 1
comptime NG_NUM = 2
comptime NG_HIGH = 3


def name_shapes(width: Int) -> List[UInt8]:
    """The shapes of name lines whose own ids have so many digits, up to 8. An
    entry is that of a HalfShape, with the numbers in the groups NG_PARENT,
    NG_NUM and NG_OWN. What a number of 9 or 10 digits has before its last 8
    is in NG_HIGH."""
    var t = List[UInt8](length=N_SIZE, fill=0)
    _constants(t)
    _fill_none(t, N_NUM_LINES, 256 + 16, 512)
    for b in range(1, width + 1):
        for a in range(1, 11):
            var s = _name_shape(width, b)
            s.chars(',"num":{"i":')
            if a > 8:
                s.not_zero()
                s.number(NG_HIGH, a - 8, False)
            s.number(NG_NUM, min(a, 8), a <= 8)
            s.chars(',"pre":')
            s.number(NG_PARENT, b, True)
            s.chars("}}\n")
            if s.ok:
                s.put(t, N_NUM_LINES + 512 * (16 * (a + 2) + b), 0)
        var s = _name_shape(width, b)
        s.chars(',"str":{"pre":')
        s.number(NG_PARENT, b, True)
        s.chars(',"str":"')
        if s.ok:
            s.put(t, N_STR_LINES + 512 * (b + 2), 0)
    return t^


def _name_shape(width: Int, b: Int) -> HalfShape:
    """The start of a name line, where only numbers go to the groups 1 and 3,
    so that the first digits that are checked apart do not."""
    var s = HalfShape()
    s.keep(NG_OWN, 8)
    s.keep(NG_PARENT, b)
    s.keep(NG_NUM, 8)
    s.keep(NG_HIGH, 8)
    s.chars('{"in":')
    s.number(NG_OWN, width, False)
    return s^


def _fill_none(mut t: List[UInt8], table: Int, count: Int, size: Int):
    """Make every shape of a table one that no line has."""
    for i in range(count):
        for j in range(64):
            t[table + size * i + j] = _LOW_NONE


def _constants(mut t: List[UInt8]):
    """What Pieces needs besides the shapes."""
    for i in range(64):
        t[K_LOW + i] = 0xFF
        t[K_TENS + i] = 10 if i % 2 == 0 else 1
    t[K_LOW + Int(_LOW_ZERO)] = 0
    t[K_LOW + Int(_LOW_DIGIT)] = 48
    t[K_LOW + Int(_LOW_ONE)] = 49
    for i in range(16):
        _put32(t, K_HUNDREDS + 4 * i, 100 | 1 << 16)
    for i in range(8):
        _put64(t, K_MYRIADS + 8 * i, UInt64(40000) << 32 | 4)


def shape_tables(width: Int) -> List[UInt8]:
    """The tables of run512.mojo for lines whose own ids have so many digits,
    from 2 to 9. A number of 9 digits begins with 1."""
    # copies.mojo looks behind for the nodes that run512 leaves out of its table
    comptime assert RUN512 == BEHIND
    var t = List[UInt8](length=SH_SIZE, fill=0)
    _constants(t)
    for i in range(64):
        t[K_NINES + i] = 57
    # the last group counts the lines
    t[K_TENS + 62] = 1
    # both: the numbers of the first line from the second table, which has
    # the places 64 to 127, and those of the second line beside them
    for g in [G_ARG, G_FN, G_OWN]:
        for i in range(8):
            t[K_BOTH + 8 * g + i] = UInt8(64 + 8 * g + i)
            t[K_BOTH + 8 * g + 8 + i] = UInt8(8 * g + i)
    for i in range(48, 62):
        t[K_BOTH + i] = 64 + 52
    t[K_BOTH + 62] = 64 + 63
    t[K_BOTH + 63] = 63
    # the halves of a binder line: the first has the body, and the own id of
    # a lam line; all else is in the second, where place 62 is 0
    for kind in range(2):
        var both = K_LAM_BOTH + 64 * kind
        for i in range(64):
            t[both + i] = 62
        for i in range(8):
            t[both + 8 * G_ARG + i] = UInt8(64 + 8 * G_ARG + i)
            t[both + 8 * G_FN + i] = UInt8(8 * G_FN + i)
            t[both + 8 * G_OWN + i] = UInt8(8 * G_OWN + i + (64 if kind == 0 else 0))
            t[both + 8 * G_NAME + i] = UInt8(8 * G_NAME + i)
        t[both + 63] = 63
        _put32(t, K_LAM_ADD + 32 * kind, (UInt32(4) if kind == 0 else UInt32(5)) | 0x800)
        _put32(t, K_LAM_ADD + 32 * kind + 4, UInt32(FIRST_NODE))
        _put32(t, K_LAM_ADD + 32 * kind + 8, UInt32(FIRST_NODE))
        _put32(t, K_LAM_ADD + 32 * kind + 24, UInt32(FIRST_NODE))
        _put64(t, K_HEAD_BITS + 16 * kind, _bits_of(kind, width))
        _put64(t, K_REST_BITS + 16 * kind, _bits_of(2 + kind, width))
    _put32(t, K_UNDER, 0x1000)
    _put32(t, K_KEEP, 0xFFFF_F300)
    _put64(t, K_KEEP + 16, ~UInt64(0))
    _put32(t, K_KEEP + 28, 0xFFFF_FFFF)
    # the text of an app line, in the order of its places
    var text = '{"app":{"arg":1,"fn":1},"ie":1}\n'.as_bytes()
    for i in range(32):
        t[K_TEXT + _text_at(i)] = text[i]
    for g in [G_ARG, G_FN, G_OWN]:
        for i in range(8):
            t[K_TEXT + 8 * g + i] = 48
            t[K_SPAN + 8 * g + i] = 9
    for g in [G_ARG, G_FN]:
        t[K_TEXT + 8 * g + 15] = 49
        t[K_SPAN + 8 * g + 15] = 8
    t[K_TEXT + 63] = 48
    t[K_SPAN + 63] = 1
    for g in range(6):
        _put32(t, K_TWO + 8 * g + 4, 8)
        _put32(t, K_ONE + 8 * g + 4, 4)
    _put32(t, K_TWO + 8 * G_LEFT + 4, 0xFFFF_FFF8)
    _put32(t, K_ONE + 8 * G_LEFT + 4, 0xFFFF_FFFC)
    # a node's a is the fn and its b the arg
    for second in range(2):
        _put32(t, K_IDX + 32 * second + 4, UInt32(2 * (G_FN + second) + 1))
        _put32(t, K_IDX + 32 * second + 8, UInt32(2 * (G_ARG + second) + 1))
        _put32(t, K_FADD + 32 * second, 3)
        _put32(t, K_FADD + 32 * second + 4, UInt32(FIRST_NODE))
        _put32(t, K_FADD + 32 * second + 8, UInt32(FIRST_NODE))
        _put32(t, K_FADD + 32 * second + 12, 1)
        # and its own id, as the first node with its parts until one is found
        _put32(t, K_IDX + 32 * second + 24, UInt32(2 * (G_OWN + second) + 1))
        _put32(t, K_FADD + 32 * second + 24, UInt32(FIRST_NODE))
    _put32(t, K_REC, 0x300)
    for i in range(16, 24):
        t[K_REC + i] = 0xFF
    _put32(t, K_REC + 32, 0xFFFF_F000)
    _put32(t, K_REC + 60, 0xFFFF_FFFF)
    _put64(t, K_BITS, SH_BITS)
    _put64(t, K_SEEN, ~UInt64(0x3F))
    t[K_UPPER] = 0xAA
    t[K_UPPER + 1] = 0xAA
    t[K_NOTC] = 0xF7
    t[K_FIELDS] = 0x46
    t[K_FIELDS + 1] = 0x46
    _put64(t, K_SOLO, 0x80FF_00FF_00FF_00FF)
    _fill_none(t, SH_APPS, SH_COUNT, 256)
    _fill_none(t, SH_HEADS, 2 * HEAD_COUNT, 512)
    _fill_none(t, SH_RESTS, 2 * REST_COUNT, 512)
    _fill_none(t, SH_NAMED, 65, 512)
    _const_shapes(t, width)
    _fill_none(t, SH_THM, 4 * 65 + 256, 512)
    _decl_shapes(t, width)
    # a line names earlier ones, whose numbers are no longer
    for a in range(1, width + 1):
        for f in range(1, width + 1):
            _app_shape(t, a, f, width)
    for kind in range(2):
        for b in range(1, width + 1):
            for info in range(4):
                _head_shape(t, kind == 1, width, info, b)
            # a ninth digit is only added by the code for ids of 9 digits
            for m in range(1, 10 if width == 9 else 9):
                _rest_shape(t, kind == 1, width, m, b)
    return t^


comptime Bytes64 = SIMD[DType.uint8, 64]


@always_inline
def above(p: Pointer[UInt8, ImmUntrackedOrigin]) -> UInt64:
    """Which of the 64 bytes at p come after '9'."""
    return pack_bits[.uint64](p.unsafe_load[width=64]().gt(Bytes64(57)))


struct Pieces(TrivialRegisterPassable):
    """A line read in pieces with the shapes of HalfShape."""

    var tables: Int
    var line: Bytes64
    """The sum of the pieces, less their text."""
    var bad: Bytes64
    """Not 0 if a byte is not as it must be."""

    @always_inline
    def __init__(out self, tables: Int):
        self.tables = tables
        self.line = 0
        self.bad = 0

    @always_inline
    def _at(self, at: Int) -> Bytes64:
        return Pointer[UInt8, ImmUntrackedOrigin](unsafe_from_address=self.tables + at).unsafe_load[width=64]()

    @always_inline
    def less(self, text: Bytes64, shape: Int) -> Bytes64:
        """A text less that of the shape, each byte in its place."""
        var x = llvm_intrinsic["llvm.x86.avx512.vpermi2var.qi.512", Bytes64](
            self._at(K_LOW), self._at(shape), text)
        return x - self._at(shape + B_TEXT)

    @always_inline
    def groups(self, x: Bytes64) -> SIMD[DType.uint32, 16]:
        """4 times the number of each group in the second word of its two."""
        var x2 = llvm_intrinsic["llvm.x86.avx512.pmaddubs.w.512", SIMD[DType.int16, 32]](x, bitcast[DType.int8, 64](self._at(K_TENS)))
        var x4 = llvm_intrinsic["llvm.x86.avx512.pmaddw.d.512", SIMD[DType.int32, 16]](x2, bitcast[DType.int16, 32](self._at(K_HUNDREDS)))
        return bitcast[DType.uint32, 16](bitcast[DType.uint64, 8](x4) * bitcast[DType.uint64, 8](self._at(K_MYRIADS)))

    @always_inline
    def one(self, text: Bytes64, shape: Int, mut bad: UInt64) -> SIMD[DType.uint32, 8]:
        """The groups 0 to 3 of a line with one piece, which is not as it must
        be if `bad` is not 0."""
        var x = self.less(text, shape)
        bad = pack_bits[.uint64](x.gt(self._at(shape + B_SPAN)))
        return self.groups(x).slice[8]()

    @always_inline
    def add(mut self, p: Pointer[UInt8, ImmUntrackedOrigin], shape: Int):
        """The piece at p has the shape at that place in the tables."""
        var x = self.less(p.unsafe_load[width=64](), shape)
        self.bad |= llvm_intrinsic["llvm.usub.sat", Bytes64](x, self._at(shape + B_SPAN))
        self.line += x

    @always_inline
    def numbers(self, last: Int) -> SIMD[DType.uint32, 16]:
        """4 times the number of each group in the second word of its two.
        The last piece has the shape `last`; only that may have ninth
        digits."""
        var x = self.line & bitcast[DType.uint8, 64](SIMD[DType.uint64, 8](0xFF, 0, 0xFF, 0, 0xFF, 0, 0xFF, 0) * 0x0101_0101_0101_0101)
        var x2 = llvm_intrinsic["llvm.x86.avx512.pmaddubs.w.512", SIMD[DType.int16, 32]](x, bitcast[DType.int8, 64](self._at(K_TENS)))
        var x4 = llvm_intrinsic["llvm.x86.avx512.pmaddw.d.512", SIMD[DType.int32, 16]](x2, bitcast[DType.int16, 32](self._at(K_HUNDREDS)))
        var x8 = bitcast[DType.uint64, 8](x4) * bitcast[DType.uint64, 8](self._at(K_MYRIADS))
        return bitcast[DType.uint32, 16](x8) + bitcast[DType.uint32, 16](self._at(last + B_NINE))

    @always_inline
    def ok(self) -> Bool:
        return pack_bits[.uint64](self.bad.ne(Bytes64(0))) == 0
