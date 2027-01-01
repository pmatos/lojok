"""Load a lean4export NDJSON file into a Store and an Env.

Behaviour on malformed input follows `leanchecker --from-export` at the
pinned nightly (probed by hand, see docs/m1-loader.md):

- the first line is ignored, whatever it holds;
- every other line must be one JSON object whose top-level keys are exactly
  those of a known record; nested objects may carry extra keys;
- references must name ids bound on earlier lines, and an id is bound once
  (name 0 and level 0 are predefined);
- a bound variable index of 2^20 - 1 or more is an error.

That is format 3.1, which the 4.36 toolchain writes. The first line names the
format. The reader of format 3.2 (Lean 4.38) is stricter:

- every id is the next one of its sequence;
- objects hold exactly the keys of their record, and numbers are integers.

Errors raise. A message starting with "decline:" means the input is outside
what lojok can faithfully read; any other message is a rejection.
"""

from std.bit import count_trailing_zeros, pop_count
from std.memory import pack_bits, bitcast
from std.sys import CompilationTarget, llvm_intrinsic, size_of
from std.sys._assembly import inlined_assembly
from std.sys.intrinsics import unlikely

from lojok.env import (
    Env, Decl, D_AXIOM, D_DEF, D_THM, D_OPAQUE, D_QUOT, D_INDUCT, D_CTOR,
    D_REC, HINT_OPAQUE, HINT_ABBREV, HINT_REGULAR, SAFE, UNSAFE, PARTIAL,
    QUOT_TYPE, QUOT_CTOR, QUOT_LIFT, QUOT_IND,
)
from lojok.copies import CopyTable, add_copies, grow_copies, new_node, open_copies, ranks
from lojok.io import BytePtr, MappedFile, drop_pages

comptime Bytes32 = SIMD[DType.uint8, 32]

comptime _DROP_BYTES = 64 * 1024 * 1024
from lojok.json import JsonDoc, unescape, utf8_valid, T_OBJ
from lojok.level import SPtr
from lojok.lines import (
    HAS512, RUN512, Apps, Binders, Head, LamTypes, PiTypes, fit_tables, line_tables, constant, FIRSTS, STEPS, opaque,
    NameNumber, name_tables, APP1, APP2, ONE_APP, LAM, LAM_TYPE, PI, PI_TYPE,
    shape_tables, name_shapes, NG_PARENT, NG_NUM, NG_OWN, NG_HIGH, N_NUM_LINES, N_STR_LINES, Bytes64, Pieces, above, SH_THM, SH_DEF, SH_THM_NAME, SH_DEF_NAME, SH_ENDS, G_ARG, G_FN, G_OWN, G_NAME, S_P, S_N, S_PARTS, S_MASK, S_NEW, S_DUE, S_NAMES, S_DECLARED, S_DECLARED_LEN, S_KEYS, S_LISTS,
)
from lojok.order import ItemKeys, KEYS_END
from lojok.run512 import run512
from lojok.store import (
    const_info, mix, key_ptr, node_ptr, Masks, NodePart, Reps, NODES_AT, FIRST_NODE, NODE_STEP, node_id, node_number,
    BIG_NUM,
    Store, Name, Names, crc, str_hash, num_hash, NONE, N_STR, N_NUM, L_SUCC, L_MAX, L_IMAX, L_PARAM, E_BVAR, E_SORT,
    put_loaded, Node, E_CONST, E_APP, E_LAM, E_PI, E_LET, E_NAT, E_STR, E_BYTES, E_PROJ, E_COPY, MAX_LBR, NONDEP_INFO, _LBR_SHIFT, _LBR_BITS, _FLAG_SHIFT, F_INHERITED, SHARED_INFO, USED_INFO,
)

comptime _NL = UInt8(10)
comptime _QUOTE = UInt8(34)
comptime _BSLASH = UInt8(92)


def _pat[s: StaticString, W: Int]() -> SIMD[DType.uint8, W]:
    var v = SIMD[DType.uint8, W](0)
    var b = s.as_bytes()
    for i in range(len(b)):
        v[i] = b[i]
    return v


def _mask[n: Int, W: Int]() -> SIMD[DType.uint8, W]:
    var v = SIMD[DType.uint8, W](0)
    for i in range(n):
        v[i] = 255
    return v


@always_inline
def _lit[s: StaticString](p: BytePtr, pos: Int, end: Int, size: Int) -> Int:
    """Position after `s` if it occurs at `pos` within the line, else -1.

    When the SIMD load stays inside the file, no separate end-of-line check
    is needed: the byte at `end` is a newline (or the file ends there and the
    load guard fails), and `s` contains no newline, so a match cannot cross
    the end of the line."""
    comptime n = s.byte_length()
    comptime W = 16 if n <= 16 else 32
    comptime assert n <= 32, "literal too long"
    if pos < 0:
        return -1
    if pos + W <= size:
        comptime P = _pat[s, W]()
        comptime M = _mask[n, W]()
        var v = p.unsafe_offset(pos).unsafe_load[width=W]()
        if ((v ^ P) & M).reduce_or() == 0:
            return pos + n
        return -1
    if pos + n > end:
        return -1
    var b = s.unsafe_ptr()
    for i in range(n):
        if p[unsafe_offset=pos + i] != b[unsafe_offset=i]:
            return -1
    return pos + n


struct Num(TrivialRegisterPassable):
    var value: UInt64
    var pos: Int

    @always_inline
    def __init__(out self, value: UInt64, pos: Int):
        self.value = value
        self.pos = pos




@inline(.never)
def _bind_slow(mut m: List[UInt32], id: UInt64, v: UInt32, what: StaticString) raises:
    var i = Int(id)
    if i >= len(m):
        m.resize(max(i + 1, len(m) * 2), NONE)
    if m.unsafe_get(i) != NONE:
        raise Error(String(what) + " index " + String(id) + " bound twice")
    m.unsafe_set(i, v)


def _bind_hi_in(mut m: List[UInt32], i: Int, v: UInt32, what: StaticString, key: String) raises:
    if i >= len(m):
        m.resize(i + 1, NONE)
    if m[i] != NONE:
        raise Error(String(what) + " index " + key + " bound twice")
    m[i] = v


@always_inline
def _bind(mut m: List[UInt32], id: UInt64, v: UInt32, what: StaticString, max_id: UInt64) raises -> Bool:
    """Bind id in m. False for an id beyond max_id (see Parser._bind_hi)."""
    if id < UInt64(len(m)) and m.unsafe_get(Int(id)) == NONE:
        m.unsafe_set(Int(id), v)
        return True
    if id > max_id:
        return False
    _bind_slow(m, id, v, what)
    return True


@inline(.never)
def _not_found(what: StaticString, id: UInt64) raises:
    raise Error(String(what) + " not found " + String(id))





comptime _ONES = UInt64(0x0101010101010101)
comptime _HIGHS = UInt64(0x8080808080808080)


@always_inline
def _load_u64(p: BytePtr, pos: Int) -> UInt64:
    return _pack8(p.unsafe_offset(pos).unsafe_load[width=8]())


@always_inline
def _pack8(v: SIMD[DType.uint8, 8]) -> UInt64:
    return bitcast[DType.uint64, 1](v)


@always_inline
def _conv8(v: UInt64) -> UInt64:
    """Value of a word whose bytes are decimal digit values, most
    significant first."""
    var x = (v * 10) + (v >> 8)
    x = ((x & 0x00FF00FF00FF00FF) * ((100 << 16) + 1)) >> 16
    return ((x & 0x0000FFFF0000FFFF) * ((10000 << 32) + 1)) >> 32


@always_inline
def _swar8(word: UInt64, n: Int) -> UInt64:
    """Value of the first n (1..8) ASCII digits of a little-endian word."""
    return _conv8((word - _ONES * 48) << UInt64(8 * (8 - n)))


@always_inline
def _swar16(w1: UInt64, w2: UInt64, n: Int) -> UInt64:
    """Value of the first n (9..15) ASCII digits of two consecutive words.
    The 16 digit bytes are shifted as one 128-bit value so that leading zero
    digits fill the front, as in _swar8."""
    var d1 = w1 - _ONES * 48
    var d2 = w2 - _ONES * 48
    var sh = UInt64(8 * (16 - n))
    var lo = d1 << sh
    var hi = (d2 << sh) | (d1 >> (64 - sh))
    return _conv8(lo) * 100_000_000 + _conv8(hi)


@always_inline
def _saturate(v: UInt64) -> UInt32:
    """A count or index as 32 bits. Every value too wide for them becomes the
    largest one, which no count that lojok computes reaches, so it still
    differs from the right value."""
    return UInt32(min(v, 0xFFFF_FFFF))


@always_inline
def _digit(c: UInt8) -> Bool:
    return c >= 48 and c <= 57


@always_inline
def _digit_count(word: UInt64) -> Int:
    """Number of leading ASCII digits in a little-endian word (0..8)."""
    var x = word - _ONES * 48
    var bad = (x | (x + _ONES * 0x76)) & _HIGHS
    if bad == 0:
        return 8
    return Int(count_trailing_zeros(bad)) >> 3


@always_inline
def _uint(p: BytePtr, pos: Int, end: Int, size: Int) -> Num:
    """A canonical JSON non-negative integer of at most 15 digits. On any
    other input the returned pos is -1, and the slow path decides.

    As in _lit, a digit run cannot cross the newline at `end`."""
    if pos < 0:
        return Num(0, -1)
    if pos + 16 > size:
        return _uint_scalar(p, pos, end)
    var w = _load_u64(p, pos)
    var n = _digit_count(w)
    if n == 0 or ((w & 0xFF) == 48 and n > 1):
        return Num(0, -1)
    var v = _swar8(w, n)
    var tail = w
    var tn = n
    if n == 8:
        tail = _load_u64(p, pos + 8)
        tn = _digit_count(tail)
        if tn == 8:
            return _uint_scalar(p, pos, end)
        if tn > 0:
            v = _swar16(w, tail, 8 + tn)
    var d = (tail >> UInt64(8 * tn)) & 0xFF
    if d == 46 or (d | 0x20) == 101:
        return Num(0, -1)
    return Num(v, pos + n + (tn if n == 8 else 0))


@inline(.never)
def _uint_scalar(p: BytePtr, pos: Int, end: Int) -> Num:
    var c = p[unsafe_offset=pos]
    if c < 48 or c > 57:
        return Num(0, -1)
    if c == 48:
        if pos + 1 < end:
            var d = p[unsafe_offset=pos + 1]
            if (d >= 48 and d <= 57) or d == 46 or d == 101 or d == 69:
                return Num(0, -1)
        return Num(0, pos + 1)
    var v = UInt64(0)
    var i = pos
    while i < end:
        var d = p[unsafe_offset=i]
        if d < 48 or d > 57:
            break
        v = v * 10 + UInt64(d - 48)
        i += 1
        if i - pos > 18:
            return Num(0, -1)
    if i < end:
        var d = p[unsafe_offset=i]
        if d == 46 or d == 101 or d == 69:
            return Num(0, -1)
    return Num(v, i)


def _pat64[s: StaticString]() -> UInt64:
    var v = UInt64(0)
    var b = s.as_bytes()
    for i in range(len(b)):
        v |= UInt64(b[i]) << UInt64(8 * i)
    return v


def _pat32[s: StaticString]() -> UInt32:
    comptime assert s.byte_length() == 4
    return UInt32(_pat64[s]())


def _mask64[n: Int]() -> UInt64:
    return UInt64(0xFFFF_FFFF_FFFF_FFFF) if n >= 8 else (UInt64(1) << UInt64(8 * n)) - 1


@always_inline
def _sep[s: StaticString](p: BytePtr, pos: Int) -> Bool:
    """Whether the bytes at pos are `s` (at most 8 bytes, no bounds check)."""
    comptime assert s.byte_length() <= 8, "separator too long"
    comptime P = _pat64[s]()
    comptime M = _mask64[s.byte_length()]()
    return ((_load_u64(p, pos) ^ P) & M) == 0


@always_inline
def _is16[s: StaticString](p: BytePtr, pos: Int) -> Bool:
    """_sep for up to 16 bytes."""
    comptime assert s.byte_length() <= 16, "separator too long"
    comptime P = _pat16[s]()
    comptime M = _mask16[s.byte_length()]()
    var x = p.unsafe_offset(pos).unsafe_load[width=16]() ^ P
    comptime if CompilationTarget.has_avx2():
        return llvm_intrinsic["llvm.x86.sse41.ptestz", Int32](bitcast[DType.int64, 2](x), bitcast[DType.int64, 2](M)) != 0
    else:
        return (x & M).reduce_or() == 0


def _pat16[s: StaticString]() -> SIMD[DType.uint8, 16]:
    var v = SIMD[DType.uint8, 16](0)
    for i in range(s.byte_length()):
        v[i] = s.as_bytes()[i]
    return v


def _mask16[n: Int]() -> SIMD[DType.uint8, 16]:
    var v = SIMD[DType.uint8, 16](0)
    for i in range(n):
        v[i] = 0xFF
    return v


@always_inline
def _same_under(p: BytePtr, pos: Int, text: Bytes32, mask: Bytes32) -> Bool:
    """Whether the bytes at pos are those of text where mask is set."""
    return _none_under(p.unsafe_offset(pos).unsafe_load[width=32]() ^ text, mask)


@always_inline
def _none_under(x: Bytes32, mask: Bytes32) -> Bool:
    """Whether x is 0 where mask is set."""
    comptime if CompilationTarget.has_avx2():
        return llvm_intrinsic["llvm.x86.avx.ptestz.256", Int32](bitcast[DType.int64, 4](x), bitcast[DType.int64, 4](mask)) != 0
    else:
        return (x & mask).reduce_or() == 0


@always_inline
def _run_value(p: BytePtr, pos: Int, n: Int) -> UInt64:
    """Value of the n (1..15) ASCII digits at pos (no bounds check)."""
    var w = _load_u64(p, pos)
    if n <= 8:
        return _swar8(w, n)
    return _swar16(w, _load_u64(p, pos + 8), n)


@always_inline
def _id8(p: BytePtr, tab: Pointer[UInt64, MutUntrackedOrigin], mut pos: Int, mut ok: Bool) -> UInt64:
    """The number at pos, and pos after its first 8 digits. ok becomes False
    when it has no digits or a leading zero, or is 0. The caller must check that
    no digit follows. tab is that of _digit_table."""
    var w = _load_u64(p, pos)
    var n = _digit_count(w)
    pos += n
    var v = _conv8((w - _ONES * 48) << UInt64((64 - 8 * n) & 63))
    ok = ok & (v >= tab[unsafe_offset=n])
    return v


@always_inline
def _digit_mask(p: BytePtr, pos: Int) -> UInt64:
    """Bit i is set when byte pos + i is an ASCII digit (64 bytes)."""
    var v = p.unsafe_offset(pos).unsafe_load[width=64]()
    return pack_bits[.uint64]((v - SIMD[DType.uint8, 64](48)).lt(SIMD[DType.uint8, 64](10)))


@always_inline
def _digits32(p: BytePtr, pos: Int) -> UInt32:
    """As _digit_mask, for 32 bytes."""
    var v = p.unsafe_offset(pos).unsafe_load[width=32]()
    return pack_bits[.uint32]((v - SIMD[DType.uint8, 32](48)).lt(SIMD[DType.uint8, 32](10)))


@always_inline
def _short_num(p: BytePtr, pos: Int, n: Int, mut v: UInt64) -> Bool:
    """Read the n digits at pos into v. False if there are none, more than 9
    or a leading zero. The number 0 also gives False."""
    if n < 1 or n > 9:
        return False
    var w = _load_u64(p, pos)
    if (w & 0xFF) == 48:
        return False
    if n <= 8:
        v = _swar8(w, n)
    else:
        v = _swar8(w, 8) * 10 + UInt64(p[unsafe_offset=pos + 8] - 48)
    return True


@always_inline
def _short_nums(p: BytePtr, pa: Int, na: Int, pb: Int, nb: Int, mut a: UInt64, mut b: UInt64) -> Bool:
    """Two calls of _short_num at once."""
    if max(UInt64(na) - 1, UInt64(nb) - 1) >= 8:
        return _short_num(p, pa, na, a) and _short_num(p, pb, nb, b)
    var wa = _load_u64(p, pa)
    var wb = _load_u64(p, pb)
    if (wa & 0xFF) == 48 or (wb & 0xFF) == 48:
        return False
    # _swar8 on both, with the digits combined in vector lanes
    var w = SIMD[DType.uint64, 2](wa << UInt64(8 * (8 - na)), wb << UInt64(8 * (8 - nb)))
    var x2 = bitcast[DType.uint16, 8](w) & 0x0F0F
    var x4 = bitcast[DType.uint32, 4]((x2 * 2561) >> 8)
    var x8 = bitcast[DType.uint64, 2]((x4 * 6553601) >> 16)
    var v = (x8 & 0xFFFF_FFFF) * 10000 + (x8 >> 32)
    a = v[0]
    b = v[1]
    return True


@always_inline
def _nondigits32(p: BytePtr, pos: Int) -> UInt64:
    """Bit i is set when byte pos + i is no ASCII digit (32 bytes)."""
    var v = p.unsafe_offset(pos).unsafe_load[width=32]()
    var x = bitcast[DType.int8, 32](v + SIMD[DType.uint8, 32](256 - 48 - 128))
    return UInt64(pack_bits[.uint32](x.gt(SIMD[DType.int8, 32](-128 + 9))))


@always_inline
def _nine(p: BytePtr, tab: Pointer[UInt64, MutUntrackedOrigin], pos: Int, n: Int, mut v: UInt64) -> Bool:
    """Complete v, which _two_nums read from the last 8 of the n digits at
    pos. False when there are more than 9, or for what _two_nums refuses."""
    comptime if not CompilationTarget.has_avx2():
        return False
    if n != 9:
        return n < 9 and v >= tab[unsafe_offset=n]
    var d = UInt64(p[unsafe_offset=pos]) - 48
    v += d * 100_000_000
    return d != 0


@inline(.never)
def _long_nums(p: BytePtr, tab: Pointer[UInt64, MutUntrackedOrigin], pa: Int, na: Int, pb: Int, nb: Int, mut a: UInt64, mut b: UInt64) -> Bool:
    """_short_nums for what _two_nums does not read, from what it left in a
    and b."""
    if _nine(p, tab, pa, na, a) and _nine(p, tab, pb, nb, b):
        return True
    return _short_nums(p, pa, na, pb, nb, a, b)


comptime _MASKS = 72
"""Where the digit masks start in _digit_table, in words."""


def _digit_table() -> List[UInt64]:
    """Word n, up to 64, is the least number of n digits, or 2^64 - 1 for n
    without a _two_nums result. The 8 bytes at byte 8 * _MASKS + n are 15
    where the last n of 8 bytes are, for n up to 9, and 0 before."""
    var t = List[UInt64](length=_MASKS + 10, fill=0xFFFF_FFFF_FFFF_FFFF)
    var v = UInt64(1)
    for n in range(1, 9):
        t[n] = v
        v *= 10
    t[_MASKS] = 0
    t[_MASKS + 1] = 0x0F0F_0F0F_0F0F_0F0F
    t[_MASKS + 2] = 0x0F
    return t^


@always_inline
def _two_nums(p: BytePtr, tab: Pointer[UInt64, MutUntrackedOrigin], ea: Int, na: Int, eb: Int, nb: Int, mut a: UInt64, mut b: UInt64) -> Bool:
    """The numbers of na and nb digits that end before ea and eb. False when
    one has no digits, more than 8 or a leading zero, or is 0."""
    comptime if not CompilationTarget.has_avx2():
        return False
    var m = tab.unsafe_offset(_MASKS).unsafe_bitcast[UInt8]()
    var w = SIMD[DType.uint64, 2](_load_u64(p, ea - 8), _load_u64(p, eb - 8))
    w &= SIMD[DType.uint64, 2](
        _pack8(m.unsafe_offset(na).unsafe_load[width=8]()), _pack8(m.unsafe_offset(nb).unsafe_load[width=8]())
    )
    var x2 = llvm_intrinsic["llvm.x86.ssse3.pmadd.ub.sw.128", SIMD[DType.int16, 8]](
        bitcast[DType.int8, 16](w), bitcast[DType.int8, 16](SIMD[DType.uint16, 8](10 | 1 << 8)))
    var x4 = llvm_intrinsic["llvm.x86.sse2.pmadd.wd", SIMD[DType.int32, 4]](
        x2, bitcast[DType.int16, 8](SIMD[DType.uint32, 4](100 | 1 << 16)))
    var x5 = llvm_intrinsic["llvm.x86.sse41.packusdw", SIMD[DType.int16, 8]](x4, x4)
    var x8 = llvm_intrinsic["llvm.x86.sse2.pmadd.wd", SIMD[DType.int32, 4]](
        x5, bitcast[DType.int16, 8](SIMD[DType.uint32, 4](10000 | 1 << 16)))
    var v = bitcast[DType.uint64, 2](x8)[0]
    a = v & 0xFFFF_FFFF
    b = v >> 32
    return a >= tab[unsafe_offset=na] and b >= tab[unsafe_offset=nb]


def _text_of[s: StaticString, at: Int, mask: Bool]() -> Bytes32:
    """32 bytes of s from `at` on, or where there are some."""
    var r = Bytes32(0)
    var b = s.as_bytes()
    for i in range(min(32, len(b) - at)):
        r[i] = 255 if mask else b[at + i]
    return r


struct Cursor(TrivialRegisterPassable):
    """Reads a line whose text is known but for its numbers. Nothing is checked
    until `ok`; a caller that loops over a list must ask it each time, and
    that `p` is not too near to the end of the file."""

    var p: BytePtr
    var bad: Bytes32
    """Not 0 if something was not as it must be."""

    @always_inline
    def __init__(out self, p: BytePtr):
        self.p = p
        self.bad = 0

    @always_inline
    def ok(self) -> Bool:
        return _none(self.bad)

    @always_inline
    def need(mut self, ok: Bool):
        if not ok:
            self.bad = 1

    @always_inline
    def text[s: StaticString](mut self):
        """The text s comes next."""
        comptime n = s.byte_length()
        comptime for i in range(0, n, 32):
            comptime t = _text_of[s, i, False]()
            comptime m = _text_of[s, i, True]()
            self.bad |= (self.p.unsafe_offset(i).unsafe_load[width=32]() ^ t) & m
        self.p = self.p.unsafe_offset(n)

    @always_inline
    def number(mut self) -> UInt64:
        """A number of up to 15 digits."""
        var w = _load_u64(self.p, 0)
        var n = _digit_count(w)
        if n == 0 or n == 8 or (w & 255 == 48 and n > 1):
            return self._rare_number()
        self.p = self.p.unsafe_offset(n)
        return _swar8(w, n)

    @no_inline
    def _rare_number(mut self) -> UInt64:
        var n = 0
        var v = UInt64(0)
        while n < 16 and self.p[unsafe_offset=n] - 48 <= 9:
            v = v * 10 + UInt64(self.p[unsafe_offset=n] - 48)
            n += 1
        self.need(n > 0 and n < 16 and (n == 1 or self.p[] != 48))
        self.p = self.p.unsafe_offset(n)
        return v

    @always_inline
    def small(mut self) -> UInt32:
        var v = self.number()
        self.need(v < 0xFFFF_FFFF)
        return UInt32(v & 0xFFFF_FFFF)

    @always_inline
    def truth(mut self) -> Bool:
        """`true` or `false`."""
        var w = self.p.unsafe_bitcast[UInt32]()[]
        var yes = w == _pat32['true']()
        self.need(yes or (w == _pat32['fals']() and self.p[unsafe_offset=4] == 101))
        self.p = self.p.unsafe_offset(4 if yes else 5)
        return yes

    @always_inline
    def more(mut self, end: BytePtr) -> Bool:
        """Whether a comma comes next, and not the end of the list."""
        var c = self.p[]
        self.p = self.p.unsafe_offset(1)
        self.need((c == 44 or c == 93) and self.p < end)
        return c == 44 and self.ok()


struct LevelText(Copyable, TrivialRegisterPassable):
    """A level list by its text in a const line, with the bracket after it and
    then zeros."""

    var text: Bytes32
    var node: SIMD[DType.uint32, 4]
    """The node of a constant with that list and the name 0."""
    comptime SIZE = 64

    @always_inline
    def __init__(out self):
        """For a free place: no text begins like this. run512 relies on it."""
        comptime assert size_of[Self]() == Self.SIZE
        self.text = Bytes32(0xFF)
        self.node = 0

    @always_inline
    def __init__(out self, text: Bytes32, list: UInt32, has_param: Bool):
        self.text = text
        self.node = SIMD[DType.uint32, 4](const_info(has_param), 0, list, 0)

    @staticmethod
    @always_inline
    def place(text: Bytes32, count: Int) -> Int:
        """The place of this text among `count`, a power of two. run512 has
        the same."""
        var x = bitcast[DType.uint64, 4](text)
        var low = x.slice[2]()
        var y = llvm_intrinsic["llvm.x86.aesni.aesenc", SIMD[DType.uint64, 2]](low, x.slice[2, offset=2]())
        y = llvm_intrinsic["llvm.x86.aesni.aesenc", SIMD[DType.uint64, 2]](y, low)
        # a place in bytes has these bits
        return Int(y[0] >> 6) & (count - 1)


comptime _LAYOUTS = CompilationTarget.has_avx2() and CompilationTarget._has_feature["bmi2"]()
"""Whether _term_lines can run."""

@always_inline
def _values(d: Bytes32) -> SIMD[DType.int32, 8]:
    """4 times the values of the first 8 digits, then of the last 8, then both
    again, for each half of d. A byte of d is 0 or an ASCII digit."""
    return _values_of(d & 15)


@always_inline
def _values_of(d: Bytes32) -> SIMD[DType.int32, 8]:
    """_values of digits as numbers."""
    var x2 = llvm_intrinsic["llvm.x86.avx2.pmadd.ub.sw", SIMD[DType.int16, 16]](
        d, bitcast[DType.int8, 32](SIMD[DType.uint16, 16](10 | 1 << 8)))
    var x4 = llvm_intrinsic["llvm.x86.avx2.pmadd.wd", SIMD[DType.int32, 8]](
        x2, bitcast[DType.int16, 16](SIMD[DType.uint32, 8](100 | 1 << 16)))
    x4 *= SIMD[DType.int32, 8](40000, 4, 40000, 4, 40000, 4, 40000, 4)
    return llvm_intrinsic["llvm.x86.avx2.phadd.d", SIMD[DType.int32, 8]](x4, x4)


@always_inline
def _picked(v: Bytes32, pick: Bytes32) -> Bytes32:
    return llvm_intrinsic["llvm.x86.avx2.pshuf.b", Bytes32](v, pick)


@always_inline
def _digits(v: Bytes32, w: Bytes32, pick: Bytes32) -> Bytes32:
    """The digits, as numbers, that pick chooses from v and w (see
    lines.app_pick). Any character before '0' gives 0."""
    return llvm_intrinsic["llvm.usub.sat", Bytes32](llvm_intrinsic["llvm.x86.avx512.vpermi2var.qi.256", Bytes32](v, pick, w), Bytes32(48))


@always_inline
def _over(v: Bytes32, low: Bytes32, span: Bytes32) -> Bytes32:
    """What is not 0 where a byte of v is not from low to low + span."""
    return llvm_intrinsic["llvm.usub.sat", Bytes32](v - low, span)


@always_inline
def _above(v: SIMD[DType.int32, 8], limits: SIMD[DType.int32, 8]) -> Bytes32:
    """What is not 0 where v is greater."""
    return bitcast[DType.uint8, 32](v.gt(limits).select(SIMD[DType.int32, 8](-1), SIMD[DType.int32, 8](0)))


@always_inline
def _halves[a: Int, b: Int](x: Bytes32, y: Bytes32) -> Bytes32:
    """Half a of x and half b of y."""
    return x.slice[16, offset=16 * a]().join(y.slice[16, offset=16 * b]())


def _text_step(last: UInt8, before: UInt8, before_that: UInt8) -> Bytes32:
    var r = Bytes32(0)
    r[15] = last
    r[14] = before
    r[13] = before_that
    return r


comptime _ONE = _text_step(1, 0, 0)
"""What to add to Parser.ie_text for the next id."""
comptime _TEN = _text_step(246, 1, 0)
"""The carry from the last digit."""
comptime _HUNDRED = _text_step(0, 246, 1)


@always_inline
def _first_bytes(x: Bytes64, n: Int) -> Bytes64:
    """The first n bytes of x, up to 63, and zeros after them."""
    comptime if HAS512:
        return inlined_assembly["vmovdqu8 $1, ${0}{$2}{z}", Bytes64, constraints="=v,v,^Yk", has_side_effect=False](
            x, (UInt64(1) << UInt64(n)) - 1)
    else:
        return 0


@always_inline
def _put_name(mut names: Names, recs: Pointer[Name, MutUntrackedOrigin], id: Int, name: Name) -> Bool:
    """Write a new name, for which there is room, but leave the length of the
    lists. False if there may be such a name already."""
    var slots = names.n_table.slots.unsafe_ptr()
    var slot = Int(name.hash) & names.n_table.mask
    if unlikely(slots[unsafe_offset=slot] != NONE):
        slot = _free_slot(names, slot, name.hash)
        if slot < 0:
            return False
    slots[unsafe_offset=slot] = UInt32(id)
    recs[unsafe_offset=id] = name
    return True


@no_inline
def _free_slot(names: Names, start: Int, hash: UInt32) -> Int:
    """The free place of Names.n_table for a new name with that hash, looked
    for from `start` on. -1 if there is a name with the same hash."""
    var slot = start
    while True:
        var id = names.n_table.slots.unsafe_get(slot)
        if id == NONE:
            return slot
        if names.recs.unsafe_get(Int(id)).hash == hash:
            return -1
        slot = (slot + 1) & names.n_table.mask


@always_inline
def _none(x: Bytes32) -> Bool:
    return _none_under(x, x)


comptime Ids = SIMD[DType.uint32, 4]


@always_inline
def _ids[use: Int](fours: SIMD[DType.int32, 8], tables: Pointer[UInt8, MutUntrackedOrigin]) -> Ids:
    """The ids of the nodes whose numbers times 4 are the first 4."""
    comptime assert NODE_STEP == 4
    return bitcast[DType.uint32, 4](fours.slice[4]()) + bitcast[DType.uint32, 8](constant[FIRSTS, use](tables)).slice[4]()


@always_inline
def _unknown[constraints: StaticString, T: TrivialRegisterPassable](x: T) -> T:
    """x, which the compiler must not take for a value it knows. So it stays in
    a register."""
    comptime if CompilationTarget.has_avx2():
        return inlined_assembly["", T, constraints=constraints, has_side_effect=False](x)
    else:
        return x


@always_inline
def _after(p: BytePtr, x: Bytes32) -> BytePtr:
    """p, but worked out after x, which then needs no copy of what p comes
    from."""
    comptime if CompilationTarget.has_avx2():
        return inlined_assembly["", BytePtr, constraints="=r,0,v", has_side_effect=False](p, x)
    else:
        return p


@always_inline
def _some(bits: UInt32) -> SIMD[DType.bool, 8]:
    """A mask for AVX-512 instructions, which stays in a register."""
    comptime if HAS512:
        return inlined_assembly["kmovd $1, $0", SIMD[DType.bool, 8], constraints="=^Yk,r", has_side_effect=False](bits)
    else:
        return SIMD[DType.bool, 8](fill=False)


@always_inline
def _make_app[by: Int, HALF: Bool](
    a: Int, b: Int, base: Int, both: SIMD[DType.uint32, 8], lbr: SIMD[DType.uint32, 8],
    not_c: SIMD[DType.bool, 8], half: SIMD[DType.bool, 8], fields: SIMD[DType.uint32, 8],
):
    """Make the record of the node base + by, an application of a to b, with
    AVX-512: the greater of the two lbr, the flags and mask bits of both, the c
    of a, and `fields` added, or with HALF only their first half. LLVM neither
    reads b's record as part of these instructions nor leaves the masks in
    their registers, so this is assembly."""
    # where node 0 would be, which must fit an address
    comptime assert NODES_AT - 8 * FIRST_NODE == 0x6FFF_FFF8
    comptime IN = "r,r,r,v,v,^Yk,^Yk,v,~{ymm0},~{ymm1},~{memory}"
    comptime if HALF:
        comptime assert by == 0
        inlined_assembly[
            "vmovdqu 0x6FFFFFF8(,$0,8), %ymm0\n"
            "vpmaxud 0x6FFFFFF8(,$1,8), %ymm0, %ymm1\n"
            "vpternlogd $$0xC8, 0x6FFFFFF8(,$1,8), $3, %ymm0 {$5}\n"
            "vpternlogd $$0xF8, $4, %ymm1, %ymm0\n"
            "vpaddd $7, %ymm0, %ymm0 {$6}\n"
            "vmovdqu %ymm0, 0x6FFFFFF8(,$2,8)",
            NoneType, constraints=IN, has_side_effect=True,
        ](a, b, base, both, lbr, not_c, half, fields)
    elif by == 0:
        inlined_assembly[
            "vmovdqu 0x6FFFFFF8(,$0,8), %ymm0\n"
            "vpmaxud 0x6FFFFFF8(,$1,8), %ymm0, %ymm1\n"
            "vpternlogd $$0xC8, 0x6FFFFFF8(,$1,8), $3, %ymm0 {$5}\n"
            "vpternlogd $$0xF8, $4, %ymm1, %ymm0\n"
            "vpaddd $7, %ymm0, %ymm0\n"
            "vmovdqu %ymm0, 0x6FFFFFF8(,$2,8)",
            NoneType, constraints=IN, has_side_effect=True,
        ](a, b, base, both, lbr, not_c, half, fields)
    else:
        comptime assert by == 4
        inlined_assembly[
            "vmovdqu 0x6FFFFFF8(,$0,8), %ymm0\n"
            "vpmaxud 0x6FFFFFF8(,$1,8), %ymm0, %ymm1\n"
            "vpternlogd $$0xC8, 0x6FFFFFF8(,$1,8), $3, %ymm0 {$5}\n"
            "vpternlogd $$0xF8, $4, %ymm1, %ymm0\n"
            "vpaddd $7, %ymm0, %ymm0\n"
            "vmovdqu %ymm0, 0x70000018(,$2,8)",
            NoneType, constraints=IN, has_side_effect=True,
        ](a, b, base, both, lbr, not_c, half, fields)


struct TermTables[KEYS: Bool, NEAR: Bool = False](TrivialRegisterPassable):
    """Where _term_lines puts its nodes. The operands of a node come as the
    vector (b, a, b, a)."""

    var copies: CopyTable[Self.NEAR]
    comptime Record = SIMD[DType.uint32, 8]
    """All that a node has: its Node, its mask, its copy and its key."""
    var app: Self.Record
    """In each half, what an app node has besides its operands: its kind, and
    one argument more than its function."""
    var both: Self.Record
    """What an app has from both operands."""
    var lbr: Self.Record
    """What an app has the greater of: the bits of an info that hold the lbr,
    and the key."""
    var not_c: SIMD[DType.bool, 8]
    """All words of a record but c."""
    var half: SIMD[DType.bool, 8]
    """The first half of a record."""

    @always_inline
    def __init__(out self, s: SPtr):
        self = Self(CopyTable[Self.NEAR](s))

    @always_inline
    def __init__(out self, copies: CopyTable[Self.NEAR]):
        self.copies = copies
        comptime ALL = UInt32(0xFFFF_FFFF)
        self.app = _unknown["=v,0"](Self.Record(E_APP, 0, 0, 1, E_APP, 0, 0, 1))
        self.both = _unknown["=v,0"](Self.Record(F_INHERITED << _FLAG_SHIFT, 0, 0, 0, ALL, ALL, 0, 0))
        self.lbr = _unknown["=v,0"](Self.Record(_LBR_BITS, 0, 0, 0, 0, 0, 0, ALL))
        self.not_c = _some(0xF7)
        self.half = _some(0x0F)

    @staticmethod
    @always_inline
    def info(e: Int) -> Pointer[UInt32, MutUntrackedOrigin]:
        return node_ptr().unsafe_offset(e).unsafe_bitcast[UInt32]()

    @staticmethod
    @always_inline
    def rep(e: Int) -> UInt64:
        """The entry in Store.reps, in the high half. The low half is the upper
        half of the mask, which must be 0."""
        comptime assert Masks.AT + 8 == Reps.AT
        return NodePart[UInt64, Reps.AT - 4]()[unsafe_offset=e]

    @always_inline
    def put_app[by: Int = 0, HALF: Bool = False](self, base: Int, ab: Ids, fields: Self.Record = 0):
        """Make the application of a to b as the node base + by. `fields` are
        for _make_app."""
        var at = base + by
        var a = Int(ab[1])
        var b = Int(ab[0])
        var ia = self.info(a)
        # one byte of it, as the compiler can then test and count in memory
        if (ia.unsafe_bitcast[UInt8]()[unsafe_offset=1] & UInt8(SHARED_INFO >> 8)) == 0:
            ia[] += USED_INFO
        elif (ia.unsafe_bitcast[UInt8]()[] & (E_LET | E_STR)) != 0:
            Self.odd_app(self.copies, Int(new_node[by](base)), ab)
            return
        # Now the c of node a is its number of arguments, or 0. The record is
        # made as a whole: a maximum for the info's lbr, an OR for its flags
        # and for the mask.
        comptime if HAS512:
            _make_app[by, HALF](a, b, base, self.both, self.lbr, self.not_c, self.half, fields)
            self._put_app_rest[by](base, a, b)
            return
        var x = ia.unsafe_load[width=8]()
        var y = self.info(b)
        comptime INHERITED = F_INHERITED << _FLAG_SHIFT
        # where zeros would do, they would cost another instruction
        comptime ALL = UInt32(0xFFFF_FFFF)
        var r = max(x, y.unsafe_load[width=8]()) & Self.Record(_LBR_BITS, ALL, ALL, ALL, ALL, ALL, ALL, ALL)
        r |= (x | y.unsafe_load[width=8, volatile=True]()) & Self.Record(INHERITED, ALL, ALL, ALL, ALL, ALL, ALL, 0)
        r = r.shuffle[0, 1, 2, 11, 4, 5, 6, 7](x)
        r += Self.Record(E_APP, 0, 0, 1, 0, 0, 0, 0)
        self.info(at).unsafe_store(r.shuffle[0, 9, 10, 3, 4, 5, 6, 7](ab.join(ab)))
        self._put_app_rest[by](base, a, b)

    @always_inline
    def fields(self, ab: SIMD[DType.uint32, 8]) -> Self.Record:
        """In each half, what _make_app adds for the operands in that half."""
        return self.app.shuffle[0, 9, 10, 3, 4, 13, 14, 7](ab)

    @always_inline
    def put_one(self, at: Int, ab: Ids):
        """Make one application."""
        comptime if HAS512:
            self.put_app(at, ab, self.app.slice[4]().shuffle[0, 5, 6, 3](ab).join(Ids(0)))
        else:
            self.put_app(at, ab)

    @always_inline
    def put_two(self, at: Int, ab: SIMD[DType.uint32, 8]):
        """Make the applications of two lines in a row."""
        comptime if HAS512:
            var f = _unknown["=v,0"](self.fields(ab))
            self.put_app[0, True](at, ab.slice[4](), f)
            var g = f.slice[4, offset=4]()
            self.put_app[NODE_STEP](at, g.shuffle[2, 1, 2, 1](), g.join(Ids(0)))
        else:
            self.put_app(at, ab.slice[4]())
            self.put_app(at + NODE_STEP, ab.slice[4, offset=4]())

    @always_inline
    def _put_app_rest[by: Int](self, base: Int, a: Int, b: Int):
        """The copy of an application whose record is made."""
        var ma = Store.masks[unsafe_offset=a]
        var mb = Store.masks[unsafe_offset=b]
        # volatile, or the compiler takes it from the record's vector
        var m = Store.masks.beyond[by](base).unsafe_load[width=1, volatile=True]()
        # at most 30 variables: this is the usual case
        if m - 1 < (1 << 30) - 1:
            Store.reps.beyond[by](base)[] = self.copies.first[by](base, self.rep(a) | ranks(ma, m), self.rep(b) | ranks(mb, m))
        elif m == 0:
            # a closed node is its own first copy
            Store.reps.beyond[by](base)[] = new_node[by](base)
        else:
            self.fill(Int(new_node[by](base)))

    @staticmethod
    @no_inline
    def odd_app(copies: CopyTable[Self.NEAR], at: Int, ab: Ids):
        """put_app for a function whose c is something else."""
        put_loaded[E_APP](node_ptr(), Store.masks, at, UInt64(ab[1]), UInt64(ab[0]))
        Self.put_key(at, Int(ab[1]), Int(ab[0]))
        copies.fill(at)

    @staticmethod
    @always_inline
    def put_key(at: Int, a: Int, b: Int):
        """ItemKeys.pair, if the keys are wanted."""
        comptime if Self.KEYS:
            key_ptr()[unsafe_offset=at] = max(key_ptr()[unsafe_offset=a], key_ptr()[unsafe_offset=b])

    @always_inline
    def fill(self, at: Int):
        self.copies.fill(at)

    @always_inline
    def put_binder[IS_PI: Bool](self, at: Int, ab: Ids):
        """Make the lambda or Pi with the type a and the body b."""
        var a = Int(ab[1])
        var b = Int(ab[0])
        var x = bitcast[DType.int32, 4](self.info(a).unsafe_load[width=4]())
        var y = bitcast[DType.int32, 4](self.info(b).unsafe_load[width=4]())
        comptime INHERITED = F_INHERITED << _FLAG_SHIFT
        # An lbr of 0 becomes a negative number here and one from 2^19 on is
        # one, but then there is a variable from 63 on: odd_binder.
        # The numbers beside it do not matter, but zeros would cost another
        # instruction for each of the constants.
        var under = y - SIMD[DType.int32, 4](1 << _LBR_SHIFT, 1, 2, 3)
        var r = bitcast[DType.uint32, 4](max(x, under)) & Ids(_LBR_BITS, 1, 1, 0)
        r |= bitcast[DType.uint32, 4](x | y) & Ids(INHERITED, 0, 0, 0)
        r |= Ids(UInt32(E_PI if IS_PI else E_LAM) | SHARED_INFO, 0, 0, 0)
        self.info(at).unsafe_store(r.shuffle[0, 5, 6, 3](ab))
        self.put_key(at, a, b)
        var ma = Store.masks[unsafe_offset=a]
        var mb = Store.masks[unsafe_offset=b]
        # Bit 63 stands for all variables from 63 on: it stays, and as one of
        # them may now be 62, it goes there as well.
        var m = ma | UInt64(Int64(mb) >> 1)
        Store.masks[unsafe_offset=at] = m
        if m - 1 < (1 << 30) - 1:
            Store.reps[unsafe_offset=at] = self.copies.first_binder(
                at, IS_PI, self.rep(a) | ranks(ma, m), self.rep(b) | ranks(mb, m << 1 | 1)
            )
        elif m == 0:
            Store.reps[unsafe_offset=at] = UInt32(at)
        else:
            Self.odd_binder[IS_PI](self.copies, at, ab)

    @staticmethod
    @no_inline
    def odd_binder[IS_PI: Bool](copies: CopyTable[Self.NEAR], at: Int, ab: Ids):
        """put_binder for a node with many variables or an inexact mask."""
        comptime if IS_PI:
            put_loaded[E_PI](node_ptr(), Store.masks, at, UInt64(ab[1]), UInt64(ab[0]))
        else:
            put_loaded[E_LAM](node_ptr(), Store.masks, at, UInt64(ab[1]), UInt64(ab[0]))
        copies.fill(at)

    @always_inline
    def put_raw(self, at: Int, kind: UInt32, ab: Ids):
        """Store.set_node for the kind and the operands a and b."""
        self.info(at).unsafe_store(Ids(kind, ab[1], ab[0], 0))


@fieldwise_init
struct RawName(TrivialRegisterPassable):
    """A name of a chunk. Their ids follow each other from tn.first on."""

    var parent: UInt32
    """An export id."""
    var len: UInt32
    """NONE for a number."""
    var value: UInt64
    """The number, or where its text starts in c_name_bytes."""


struct LineTables(Movable):
    """The tables of _term_lines, which the parsers of all chunks share."""

    var by_len: List[List[Bytes32]]
    """line_tables, by the length of the ids."""
    var names: List[Bytes32]
    """lines.name_tables."""

    def __init__(out self):
        self.names = name_tables()
        self.by_len = List[List[Bytes32]]()
        var t = line_tables(0)
        for _ in range(9):
            self.by_len.append(t.copy())
            fit_tables(t, 1)
        self.by_len.append(line_tables(9))


@always_inline
def _run(nd: UInt64, at: Int) -> Int:
    """Length of the digit run starting at window offset `at`, given the
    inverted digit mask; 0 when there is none or it may not end inside the
    window."""
    var n = Int(count_trailing_zeros(nd >> UInt64(at)))
    if n > 15 or at + n >= 64:
        return 0
    return n


@always_inline
def _run2(lo: UInt64, hi: UInt64, at: Int) -> Int:
    """As _run, over a 128-byte window given as two inverted digit masks."""
    var n: Int
    if at < 64:
        n = Int(count_trailing_zeros(lo >> UInt64(at)))
        if n >= 64 - at:
            n = 64 - at + Int(count_trailing_zeros(hi))
    else:
        n = Int(count_trailing_zeros(hi >> UInt64(at - 64)))
    if n > 15 or at + n >= 128:
        return 0
    return n


@always_inline
def _bad_lead(p: BytePtr, pos: Int, n: Int) -> Bool:
    """A digit run with a leading zero, which canonical JSON forbids."""
    return n > 1 and p[unsafe_offset=pos] == 48


@always_inline
def _binder_info_len(p: BytePtr, pos: Int) -> Int:
    """Length of a binder info value and its closing quote at pos, or 0."""
    if _sep['default"'](p, pos):
        return 8
    if _sep['implicit'](p, pos) and p[unsafe_offset=pos + 8] == _QUOTE:
        return 9
    if _sep['instImpl'](p, pos) and _sep['icit"'](p, pos + 8):
        return 13
    if _sep['strictIm'](p, pos) and _sep['plicit"'](p, pos + 8):
        return 15
    return 0


@inline(.never)
def _out_of_order(id: UInt64) raises:
    raise Error("index " + String(id) + " out of order")


struct Track(TrivialRegisterPassable):
    """Bookkeeping for one id sequence (names, levels or expressions) inside
    a chunk parsed in parallel. The chunk must bind consecutive ids; a
    reference below the chunk's first id is checked once all chunks are
    done (see check_chunks)."""

    var defined: Bool
    var first: UInt64
    var next: UInt64
    var pre_max: UInt64
    var has_pre: Bool

    def __init__(out self):
        self.defined = False
        self.first = 0
        self.next = 0
        self.pre_max = 0
        self.has_pre = False


@inline(.never)
def _fallback() raises:
    raise Error("fallback")


@always_inline
def _pref(mut t: Track, r: UInt64) raises -> UInt32:
    if t.defined:
        if r >= t.next:
            _fallback()
    elif not t.has_pre or r > t.pre_max:
        t.pre_max = r
        t.has_pre = True
    return UInt32(r)

@always_inline
def _pbind(mut t: Track, id: UInt64, limit: UInt64) raises:
    if id >= limit:
        _fallback()
    if t.defined:
        if id != t.next:
            _fallback()
        t.next += 1
    else:
        t.defined = True
        t.first = id
        t.next = id + 1


struct Parser[PAR: Bool](Movable):
    """Parses lines of a lean4export file.

    PAR=False is the exact sequential loader: it maps export ids through
    tables, so it accepts sparse and out-of-order ids, and it raises the same
    errors as the official checker. PAR=True parses one chunk of a file
    concurrently with other chunks. It writes each expression node at its
    export id, keeps names, levels and declarations with export ids for a
    later merge, and raises "fallback" on anything irregular; the caller then
    reloads the file with the sequential parser."""

    var p: BytePtr
    var size: Int
    var st: Pointer[Store, MutUntrackedOrigin]
    var env: Env
    var keys: ItemKeys
    var doc: JsonDoc
    var scratch: List[UInt8]
    var ids: List[UInt32]
    var line_no: Int
    var line_end: Int
    var lines: Int
    var fast_lines: Int
    var v32: Bool
    """The file is in format 3.2 (Store.v438)."""
    # sequential mode
    var name_map: List[UInt32]
    var level_map: List[UInt32]
    var expr_map: List[UInt32]
    """Format 3.1 only. In format 3.2 ids are consecutive and every line
    makes one node, so an expression's id is its node index."""
    var next_n: UInt64
    """The next name, level and expression id, which format 3.2 requires."""
    var next_l: UInt64
    var next_e: UInt64
    var max_id: UInt64
    var big: Dict[String, UInt64]
    """Ids above max_id, by their digits: the k-th has slot max_id + 1 + k
    in the dense tables. Only the slow path reads them (see big_mode)."""
    var big_keys: List[String]
    var big_mode: Bool
    """Set at the first id above max_id: from that line on every line takes
    the slow path, so the fast paths never meet such an id."""
    var id_of: UInt64
    """The expression id in ie_text, or 0."""
    var ie_text: SIMD[DType.uint8, 32]
    """What ends an app line with that id and starts another: `},"ie":`, the
    id, `}` and a newline, then `{"app":{"arg":`, all of it at the end of the
    32 bytes. So the id ends at byte 15 for any length up to 9. next_mask
    covers all, ie_mask the first line's part and lam_mask that from `"ie":`
    to the id. Adding _ONE gives the text of the next id, unless that ends in
    0. Then _TEN is also added, and that is right unless it ends in 00, when
    _HUNDRED is added too, unless it ends in 000."""
    var layouts: List[Bytes32]
    """line_tables for ids of id_len digits. Chunks use LineTables instead."""
    var shapes: List[UInt8]
    """shape_tables for the nodes from shape_from up to shape_to, or
    nothing."""
    var shape_from: Int
    var shape_to: Int
    var name_shapes: List[UInt8]
    """The shapes of name lines with ids of name_len digits, which serve for
    the ids below names_to, while there are less than name_ids_to Names."""
    var name_len: Int
    var names_to: UInt64
    var name_ids_to: Int
    var in_text: Bytes32
    """How a name line starts whose id is in_of: `{"in":`, the id and
    `,"str":{"pre":`. str_mask covers that."""
    var in_num: Bytes32
    """What makes of it the start of a name line with a number: the xor with
    `,"num":{"i":` after the id. num_mask covers that."""
    var in_one: Bytes32
    """What to add to in_text for the next id, and in_carry if that is
    in_ten."""
    var in_carry: Bytes32
    var str_mask: Bytes32
    var num_mask: Bytes32
    var in_of: UInt64
    var in_ten: UInt64
    """The next id that ends in 0."""
    var in_len: Int
    """The number of digits of in_of."""
    var name_fields: List[Bytes32]
    """See lines.name_tables."""
    var us_masks: List[UInt8]
    """The 32 bytes at 32 - n are 255 up to byte n, and 0 from there."""
    var us_lists: List[LevelText]
    """Level lists met in const lines, at places by the hash of their text.
    Without text it is the empty list."""
    var blank: List[Decl]
    """A record without anything."""
    var name_lists: List[LevelText]
    """Lists of universe parameters by their text, with where env.ids has
    them and how many they are."""
    var ten: Int
    """The id of the next node whose number ends in 0, for _term_lines."""
    var hundred: Int
    """The same for one that ends in 00."""
    var next_mask: SIMD[DType.uint8, 32]
    var ie_mask: SIMD[DType.uint8, 32]
    var lam_mask: SIMD[DType.uint8, 32]
    var id_len: Int
    var digit_tab: List[UInt64]
    var lv_buf: List[UInt32]
    var fd_all: List[UInt64]
    var fd_lps: List[UInt64]
    # parallel mode
    var start: Int
    var stop: Int
    var failed: Bool
    var tables: Int
    """The address of the LineTables, or 0."""
    var tn: Track
    var tl: Track
    var te: Track
    var c_names: List[RawName]
    var c_name_bytes: List[UInt8]
    var c_level_id: List[UInt32]
    var c_level_kind: List[UInt8]
    var c_level_a: List[UInt32]
    var c_level_b: List[UInt32]
    var c_lists_off: List[UInt32]
    var c_lists_len: List[UInt32]
    var c_lists: List[UInt32]
    var c_fix_sort: List[UInt32]
    var c_fix_const: List[UInt32]
    var c_fix_proj: List[UInt32]
    var c_fix_nat: List[UInt32]
    var c_fix_str: List[UInt32]
    var c_nat_off: List[UInt32]
    var c_nat_len: List[UInt32]
    var c_nat_limbs: List[UInt64]
    var c_str_off: List[UInt32]
    var c_str_len: List[UInt32]
    var c_str_bytes: List[UInt8]

    def __init__(out self, p: BytePtr, size: Int, st: Pointer[Store, MutUntrackedOrigin], start: Int, stop: Int):
        self.p = p
        self.size = size
        self.st = st
        self.env = Env()
        self.keys = ItemKeys()
        self.doc = JsonDoc()
        self.scratch = List[UInt8]()
        self.ids = List[UInt32]()
        self.line_no = 0
        self.line_end = 0
        self.lines = 0
        self.fast_lines = 0
        self.v32 = st[].v438
        self.doc.ints_only = self.v32
        self.next_n = 1
        self.next_l = 1
        self.next_e = 0
        var est = size // 40 + 1024
        comptime if Self.PAR:
            self.name_map = List[UInt32]()
            self.level_map = List[UInt32]()
            self.expr_map = List[UInt32]()
        else:
            self.name_map = List[UInt32](length=est // 16, fill=NONE)
            self.level_map = List[UInt32](length=1024, fill=NONE)
            self.expr_map = List[UInt32]()
            self.name_map[0] = 0
            self.level_map[0] = 0
        self.max_id = UInt64(size) + 1_000_000
        self.big = Dict[String, UInt64]()
        self.big_keys = List[String]()
        self.big_mode = False
        self.id_of = 0
        self.ie_text = 0
        self.shapes = List[UInt8]()
        self.shape_from = 0
        self.shape_to = 0
        self.layouts = List[Bytes32]()
        self.name_shapes = List[UInt8]()
        self.names_to = 0
        self.name_len = 0
        self.name_ids_to = 0
        self.in_text = 0
        self.in_num = 0
        self.in_one = 0
        self.in_carry = 0
        self.str_mask = 0
        self.num_mask = 0
        self.in_of = 0
        self.in_ten = 0
        self.in_len = 0
        self.name_fields = List[Bytes32]()
        self.us_masks = List[UInt8]()
        self.us_lists = List[LevelText]()
        self.blank = [Decl.blank(D_THM, 0)]
        self.name_lists = List[LevelText]()
        self.ten = 0
        self.hundred = 0
        self.next_mask = 0
        self.ie_mask = 0
        self.lam_mask = 0
        self.id_len = 0
        self.digit_tab = _digit_table()
        self.lv_buf = List[UInt32](capacity=16)
        self.fd_all = List[UInt64](capacity=16)
        self.fd_lps = List[UInt64](capacity=16)
        self.start = start
        self.stop = stop
        self.failed = False
        self.tables = 0
        self.tn = Track()
        self.tl = Track()
        self.te = Track()
        self.c_names = List[RawName]()
        self.c_name_bytes = List[UInt8]()
        self.c_level_id = List[UInt32]()
        self.c_level_kind = List[UInt8]()
        self.c_level_a = List[UInt32]()
        self.c_level_b = List[UInt32]()
        self.c_lists_off = List[UInt32]()
        self.c_lists_len = List[UInt32]()
        self.c_lists = List[UInt32]()
        self.c_fix_sort = List[UInt32]()
        self.c_fix_const = List[UInt32]()
        self.c_fix_proj = List[UInt32]()
        self.c_fix_nat = List[UInt32]()
        self.c_fix_str = List[UInt32]()
        self.c_nat_off = List[UInt32]()
        self.c_nat_len = List[UInt32]()
        self.c_nat_limbs = List[UInt64]()
        self.c_str_off = List[UInt32]()
        self.c_str_len = List[UInt32]()
        self.c_str_bytes = List[UInt8]()

    # ------------------------------------------------------------------
    # references and bindings

    @always_inline
    def _get(self, m: List[UInt32], id: UInt64, what: StaticString) raises -> UInt32:
        if id < UInt64(len(m)):
            var v = m.unsafe_get(Int(id))
            if v != NONE:
                return v
        # a miss path that always raises keeps the hot path fast: one that
        # may return costs about 1 G instructions on mathlib with PGO
        _not_found(what, id)
        return NONE

    @inline(.never)
    def _bind_hi(mut self, which: Int, id: UInt64, v: UInt32, what: StaticString) raises:
        """Bind an id above max_id in the name (0), level (1) or expression
        (2) table. Outside big_mode it is a raw id from the file: switch to
        big_mode, and run() reads the line again."""
        if not self.big_mode:
            self.big_mode = True
            raise Error("bigid")
        var i = Int(id)
        var key = self.big_keys[i - Int(self.max_id) - 1]
        if which == 0:
            _bind_hi_in(self.name_map, i, v, what, key)
        elif which == 1:
            _bind_hi_in(self.level_map, i, v, what, key)
        else:
            _bind_hi_in(self.expr_map, i, v, what, key)

    @always_inline
    @staticmethod
    def _in_order(strict: Bool, mut next: UInt64, id: UInt64) raises:
        if strict and id != next:
            _out_of_order(id)
        next += 1

    @always_inline
    def _name(mut self, id: UInt64) raises -> UInt32:
        comptime if Self.PAR:
            return _pref(self.tn, id)
        return self._get(self.name_map, id, "Name")

    @always_inline
    def _level(mut self, id: UInt64) raises -> UInt32:
        comptime if Self.PAR:
            return _pref(self.tl, id)
        return self._get(self.level_map, id, "Level")

    @always_inline
    def _expr(mut self, id: UInt64) raises -> UInt32:
        comptime if Self.PAR:
            return UInt32(node_id(Int(_pref(self.te, id))))
        if self.v32:
            if id >= self.next_e:
                _not_found("Expr", id)
            return UInt32(node_id(Int(id)))
        return self._get(self.expr_map, id, "Expr")

    @always_inline
    def _put(mut self, id: UInt64, kind: UInt32, a: UInt32, b: UInt32, c: UInt32) raises -> Int:
        """Bind expression `id` to a new node and return the node's id."""
        comptime if Self.PAR:
            _pbind(self.te, id, UInt64(node_number(self.st[].cap)))
            var e = node_id(Int(id))
            self.st[].set_node(e, kind, a, b, c)
            return e
        Self._in_order(self.v32, self.next_e, id)
        var idx = self.st[].count
        if idx >= self.st[].cap:
            raise Error("decline: too many expressions")
        if not self.v32:
            if not _bind(self.expr_map, id, UInt32(idx), "Expr", self.max_id):
                self._bind_hi(2, id, UInt32(idx), "Expr")
        elif idx != node_id(Int(id)):
            raise Error("decline: expression ids and nodes differ")
        self.st[].count += NODE_STEP
        self.st[].set_node(idx, kind, a, b, c)
        try:
            self.st[].finish(idx)
        except why:
            raise why.error()
        if self.v32:
            self.keys.node(self.env, idx)
        return idx

    def _add_decl(mut self, var d: Decl) raises:
        comptime if Self.PAR:
            self.env.decls.append(d^)
        else:
            var i = len(self.env.decls)
            var in_block = d.block != NONE
            _ = self.env.add(d^)
            if not in_block:
                self.keys.declaration(self.st, self.env, i)

    # ------------------------------------------------------------------
    # record handlers, shared by the fast and slow paths

    def _on_name_str(mut self, id: UInt64, pre: UInt64, bp: BytePtr, off: Int, n: Int) raises:
        var parent = self._name(pre)
        comptime if Self.PAR:
            if id == 0 or n >= 0xFFFF_FFFF:
                _fallback()
            _pbind(self.tn, id, 0xFFFF_FFFF)
            self.c_names.append(RawName(parent, UInt32(n), UInt64(len(self.c_name_bytes))))
            for i in range(n):
                self.c_name_bytes.append(bp[unsafe_offset=off + i])
            return
        Self._in_order(self.v32, self.next_n, id)
        var nid = self.st[].name_str(parent, bp, off, n)
        if not _bind(self.name_map, id, nid, "Name", self.max_id):
            self._bind_hi(0, id, nid, "Name")

    def _on_name_num(mut self, id: UInt64, pre: UInt64, v: UInt64) raises:
        var parent = self._name(pre)
        comptime if Self.PAR:
            if id == 0:
                _fallback()
            _pbind(self.tn, id, 0xFFFF_FFFF)
            self.c_names.append(RawName(parent, NONE, v))
            return
        Self._in_order(self.v32, self.next_n, id)
        var nid = self.st[].name_num(parent, v)
        if not _bind(self.name_map, id, nid, "Name", self.max_id):
            self._bind_hi(0, id, nid, "Name")

    def _on_level(mut self, id: UInt64, kind: UInt8, a: UInt64, b: UInt64) raises:
        var ra: UInt32
        var rb = NONE
        if kind == L_PARAM:
            ra = self._name(a)
        elif kind == L_SUCC:
            ra = self._level(a)
        else:
            ra = self._level(a)
            rb = self._level(b)
        comptime if Self.PAR:
            if id == 0:
                _fallback()
            _pbind(self.tl, id, 0xFFFF_FFFF)
            self.c_level_id.append(UInt32(id))
            self.c_level_kind.append(kind)
            self.c_level_a.append(ra)
            self.c_level_b.append(rb)
            return
        Self._in_order(self.v32, self.next_l, id)
        var lid = self.st[].level(kind, ra, rb)
        if not _bind(self.level_map, id, lid, "Level", self.max_id):
            self._bind_hi(1, id, lid, "Level")

    def _on_bvar(mut self, id: UInt64, idx: UInt64) raises:
        if idx >= UInt64(MAX_LBR):
            raise Error("too many bound variables")
        _ = self._put(id, E_BVAR, UInt32(idx), 0, 0)

    def _on_sort(mut self, id: UInt64, lvl: UInt64) raises:
        var l = self._level(lvl)
        var e = self._put(id, E_SORT, l, 0, 0)
        comptime if Self.PAR:
            self.c_fix_sort.append(UInt32(e))

    def _on_const(mut self, id: UInt64, name: UInt64) raises:
        """Levels are in self.ids, as export level ids."""
        var n = self._name(name)
        self.lv_buf.clear()
        for i in range(len(self.ids)):
            self.lv_buf.append(self._level(UInt64(self.ids[i])))
        comptime if Self.PAR:
            var e = self._put(id, E_CONST, n, self._new_list(), 0)
            self.c_fix_const.append(UInt32(e))
        else:
            _ = self._put(id, E_CONST, n, self.st[].level_list(self.lv_buf), 0)

    @always_inline
    def _on_app(mut self, id: UInt64, fn_: UInt64, arg: UInt64) raises:
        var f = self._expr(fn_)
        var a = self._expr(arg)
        _ = self._put(id, E_APP, f, a, 0)

    @always_inline
    def _on_binder(mut self, id: UInt64, kind: UInt32, name: UInt64, ty: UInt64, body: UInt64) raises:
        _ = self._name(name)
        var t = self._expr(ty)
        var b = self._expr(body)
        _ = self._put(id, kind, t, b, 0)

    def _on_let(mut self, id: UInt64, name: UInt64, ty: UInt64, val: UInt64, body: UInt64, nondep: Bool) raises:
        _ = self._name(name)
        var t = self._expr(ty)
        var v = self._expr(val)
        var b = self._expr(body)
        _ = self._put(id, E_LET | (NONDEP_INFO if nondep else 0), t, v, b)

    def _on_proj(mut self, id: UInt64, type_name: UInt64, idx: UInt64, s: UInt64) raises:
        var tn = self._name(type_name)
        var st = self._expr(s)
        var e = self._put(id, E_PROJ, st, tn, _saturate(idx))
        comptime if Self.PAR:
            self.c_fix_proj.append(UInt32(e))

    def _on_nat_limbs(mut self, id: UInt64, limbs: List[UInt64]) raises:
        if len(limbs) == 0 or (len(limbs) == 1 and limbs[0] <= 0xFFFF_FFFF):
            var v = UInt32(limbs[0]) if len(limbs) == 1 else UInt32(0)
            _ = self._put(id, E_NAT, v, 0, 0)
            return
        comptime if Self.PAR:
            var k = UInt32(len(self.c_nat_off))
            self.c_nat_off.append(UInt32(len(self.c_nat_limbs)))
            self.c_nat_len.append(UInt32(len(limbs)))
            for i in range(len(limbs)):
                self.c_nat_limbs.append(limbs[i])
            var e = self._put(id, E_NAT, k, 1, 0)
            self.c_fix_nat.append(UInt32(e))
            return
        var k = self.st[].nat_pool_add(limbs)
        _ = self._put(id, E_NAT, k, 1, 0)

    def _on_str(mut self, id: UInt64, kind: UInt32) raises:
        """A string or byte array literal; its bytes are in self.scratch."""
        comptime if Self.PAR:
            var k = UInt32(len(self.c_str_off))
            self.c_str_off.append(UInt32(len(self.c_str_bytes)))
            self.c_str_len.append(UInt32(len(self.scratch)))
            for i in range(len(self.scratch)):
                self.c_str_bytes.append(self.scratch[i])
            var e = self._put(id, kind, k, 0, 0)
            self.c_fix_str.append(UInt32(e))
            return
        var k = self.st[].str_pool_add(Span(self.scratch))
        _ = self._put(id, kind, k, 0, 0)

    def _on_mdata(mut self, id: UInt64, inner: UInt64) raises:
        self.st[].metadata = True
        var e = self._expr(inner)
        comptime if Self.PAR:
            _ = self._put(id, E_COPY, e, 0, 0)
            return
        if self.v32:
            _ = self._put(id, E_COPY, e, 0, 0)
            return
        Self._in_order(self.v32, self.next_e, id)
        if not _bind(self.expr_map, id, e, "Expr", self.max_id):
            self._bind_hi(2, id, e, "Expr")

    # ------------------------------------------------------------------
    # fast paths: canonical lean4export lines only; -1 means "not handled"
    #
    # They are called with end = file size and find the line end
    # themselves: a record must be followed by a newline or the end of the
    # file. Literals contain no newline and digit runs stop at one, so no
    # match crosses a line.

    @always_inline
    def _fast_app(mut self, s: Int) raises -> Int:
        """`{"app":{"arg":A,"fn":F},"ie":I}` read from one 64-byte window.
        Returns 1 when handled, 0 to try the general fast path. Needs 80
        readable bytes at s."""
        var p = self.p
        if not _sep['{"app":{'](p, s) or not _sep['"arg":'](p, s + 8):
            return 0
        var nd = ~_digit_mask(p, s)
        var la = _run(nd, 14)
        if la == 0:
            return 0
        var q = 14 + la
        if not _sep[',"fn":'](p, s + q):
            return 0
        var f0 = q + 6
        var lf = _run(nd, f0)
        if lf == 0:
            return 0
        q = f0 + lf
        if not _sep['},"ie":'](p, s + q):
            return 0
        var i0 = q + 7
        var li = _run(nd, i0)
        if li == 0:
            return 0
        q = s + i0 + li
        if p[unsafe_offset=q] != 125 or (q + 1 < self.size and p[unsafe_offset=q + 1] != 10):
            return 0
        if (
            (la > 1 and p[unsafe_offset=s + 14] == 48)
            or (lf > 1 and p[unsafe_offset=s + f0] == 48)
            or (li > 1 and p[unsafe_offset=s + i0] == 48)
        ):
            return 0
        self.line_end = q + 1
        self._on_app(_run_value(p, s + i0, li), _run_value(p, s + f0, lf), _run_value(p, s + 14, la))
        return 1

    @always_inline
    def _fast_win(mut self, s: Int) raises -> Int:
        """Lines of fixed shape read from one 128-byte window: app, forallE
        and lam. Returns 1 when handled, 0 to try the general fast path.
        Needs 160 readable bytes at s."""
        var p = self.p
        var c = p[unsafe_offset=s + 2]
        if c == 97:
            return self._fast_app(s)
        var lo = ~_digit_mask(p, s)
        var hi = ~_digit_mask(p, s + 64)
        var q: Int
        var i0 = 0
        var li = 0
        var kind: UInt32
        if c == 102:
            if (
                not _sep['{"forall'](p, s) or not _sep['E":{"bin'](p, s + 8)
                or not _sep['derInfo"'](p, s + 16) or not _sep[':"'](p, s + 24)
            ):
                return 0
            q = 26
            kind = E_PI
        elif c == 105:
            if not _sep['{"ie":'](p, s):
                return 0
            i0 = 6
            li = _run2(lo, hi, 6)
            if li == 0:
                return 0
            q = 6 + li
            if not _sep[',"lam":{'](p, s + q) or not _sep['"binderI'](p, s + q + 8) or not _sep['nfo":"'](p, s + q + 16):
                return 0
            q += 22
            kind = E_LAM
        else:
            return 0
        var bl = _binder_info_len(p, s + q)
        if bl == 0:
            return 0
        q += bl
        if not _sep[',"body":'](p, s + q):
            return 0
        var b0 = q + 8
        var lb = _run2(lo, hi, b0)
        if lb == 0:
            return 0
        q = b0 + lb
        if not _sep[',"name":'](p, s + q):
            return 0
        var n0 = q + 8
        var ln = _run2(lo, hi, n0)
        if ln == 0:
            return 0
        q = n0 + ln
        if not _sep[',"type":'](p, s + q):
            return 0
        var t0 = q + 8
        var lt = _run2(lo, hi, t0)
        if lt == 0:
            return 0
        q = t0 + lt
        if kind == E_PI:
            if not _sep['},"ie":'](p, s + q):
                return 0
            i0 = q + 7
            li = _run2(lo, hi, i0)
            if li == 0:
                return 0
            q = i0 + li
            if p[unsafe_offset=s + q] != 125:
                return 0
            q += 1
        else:
            if not _sep['}}'](p, s + q):
                return 0
            q += 2
        q += s
        if q < self.size and p[unsafe_offset=q] != 10:
            return 0
        if (
            _bad_lead(p, s + i0, li) or _bad_lead(p, s + b0, lb)
            or _bad_lead(p, s + n0, ln) or _bad_lead(p, s + t0, lt)
        ):
            return 0
        self.line_end = q
        self._on_binder(
            _run_value(p, s + i0, li), kind, _run_value(p, s + n0, ln),
            _run_value(p, s + t0, lt), _run_value(p, s + b0, lb),
        )
        return 1

    @no_inline
    def _spell_ie(mut self, v: UInt64):
        """Spell out v, from 10 up, as the end of an app line."""
        var n = 1
        var pow = UInt64(10)
        while v >= pow:
            pow *= 10
            n += 1
        self.id_of = v
        if n > 9:
            # no text: see id_len's uses
            self.id_len = n
            return
        var s = 9 - n
        # as four words: the digits end the second, with `},"ie":` before
        # them
        comptime BEFORE = _pat64['},"ie":']()
        # the last 8 digits, the first one in the lowest byte: two numbers
        # of 4 digits side by side, each split into two of 2, and these
        # into digits
        var top = v // 100_000_000
        var low = v - top * 100_000_000
        var hi = low // 10_000 | (low % 10_000) << 32
        var tens = ((hi * 10486) >> 20) & 0x0000_007F_0000_007F
        hi = tens | (hi - tens * 100) << 16
        tens = ((hi * 103) >> 10) & 0x000F_000F_000F_000F
        hi = (tens | (hi - tens * 10) << 8) + 0x3030_3030_3030_3030
        var lo = UInt64(0)
        if n == 9:
            lo = BEFORE | (48 + top) << 56
        else:
            if s < 8:
                lo = BEFORE << UInt64(8 * s)
            hi = hi >> UInt64(8 * (s - 1)) << UInt64(8 * (s - 1)) | BEFORE >> UInt64(64 - 8 * s)
        self.ie_text = bitcast[DType.uint8, 32](
            SIMD[DType.uint64, 4](lo, hi, _pat64['}\n{"app"'](), _pat64[':{"arg":']()))
        self.ten = node_id(Int(v - v % 10 + 10))
        self.hundred = node_id(Int(v - v % 100 + 100))
        if n != self.id_len:
            comptime if _LAYOUTS and not Self.PAR:
                if n == 9:
                    self.layouts = line_tables(9)
                else:
                    fit_tables(self.layouts, n - self.id_len)
            self.id_len = n
            self.next_mask = 0
            self.ie_mask = 0
            self.lam_mask = 0
            for i in range(s, 32):
                self.next_mask[i] = 0xFF
            for i in range(s, 18):
                self.ie_mask[i] = 0xFF
            for i in range(s + 2, 16):
                self.lam_mask[i] = 0xFF

    @always_inline
    def _line_ends(self, q: Int, text: Bytes32) -> Bool:
        """Whether the rest of a line from q on is its id as in text."""
        return _same_under(self.p, q + self.id_len - 9, text, self.ie_mask)

    @no_inline
    def _node_lines(mut self, start: Int) raises -> Int:
        """Read the run of app, forallE, lam, name, theorem and definition
        lines at `start` in format 3.2, and return where it ends. Any line that is not exactly as
        lean4export writes it, or that is wrong, ends the run: the paths that
        take one line at a time decide on it.

        The file must give each expression the next id, so `ie` is compared
        with the text of that id instead of being read."""
        var p = self.p
        var pos = start
        ref st = self.st[]
        var next = Int(self.next_e)
        if st.count != node_id(next) or next < 10:
            return pos
        # a line here has at least 35 bytes, so ids stay below the limits
        var stop = min(self.size - 256, pos + 35 * (min(node_number(st.cap), 1_000_000_000) - next - 1))
        if pos > stop:
            return pos
        if self.id_of != UInt64(next):
            if self.id_of + 1 == UInt64(next) and next % 10 != 0:
                self.ie_text += _ONE
                self.id_of = UInt64(next)
            else:
                self._spell_ie(UInt64(next))
        if st.cp_done < node_id(next):
            add_copies(self.st, node_id(next))
        if next + 110 >= (1 << st.cp_log2):
            grow_copies(self.st, node_id(next))
        if self.id_len > 9:
            return pos
        var names = self.next_n
        # 10 lines of a run have less than 1,200 bytes
        var runs = stop - 1200
        while pos <= stop:
            var q = pos
            comptime if RUN512 and not Self.PAR:
                if pos <= runs:
                    # it ends in front of a line that is not for it, which
                    # is read below at once
                    var decls = len(self.env.decls)
                    q = self._lines512(pos, min(runs, start + _DROP_BYTES), next)
                    pos = q
                    decls = len(self.env.decls) - decls
                    self.line_no += decls
                    self.lines += decls
                    self.fast_lines += decls
                    if pos - start >= _DROP_BYTES:
                        # run() has to drop what has been read
                        break
            elif _LAYOUTS:
                if pos <= runs:
                    # Ids of up to 4 digits do not need LONG, but without
                    # them no small file would give it a profile.
                    var long = self.id_len == 9 or self.id_len <= 4
                    if self.keys.on and node_id(next) < KEYS_END:
                        if long:
                            q = self._term_lines[True, True](pos, runs, next)
                        else:
                            q = self._term_lines[True, False](pos, runs, next)
                    elif long:
                        q = self._term_lines[False, True](pos, runs, next)
                    else:
                        q = self._term_lines[False, False](pos, runs, next)
            if q == pos:
                var c = p.unsafe_offset(pos).unsafe_bitcast[UInt32]()[]
                comptime if RUN512 and not Self.PAR:
                    if c != _pat32['{"th']() and c != _pat32['{"de']():
                        self._text(next)
                if c == _pat32['{"co']():
                    q = self._const_line(pos, node_id(next), self.ie_text)
                elif c == _pat32['{"ap']():
                    q = self._app_line(pos, next, self.ie_text)
                elif c == _pat32['{"ie']() or c == _pat32['{"fo']():
                    q = self._binder_line(pos, next, self.ie_text)
                elif c == _pat32['{"th']() or c == _pat32['{"de']():
                    self._bound(next, names)
                    names = self.next_n
                    # for its errors
                    self.line_no += 1
                    q = self._decl_line(pos)
                    if q == 0:
                        self.line_no -= 1
                        break
                    self.lines += 1
                    self.fast_lines += 1
                    pos = q + 1
                    if pos - start >= _DROP_BYTES:
                        break
                    continue
                else:
                    break
                if q == 0:
                    break
                CopyTable(self.st).fill(node_id(next))
                next += 1
                self._next_text(next)
                self.id_of = UInt64(next)
            pos = q
            if next + 110 >= (1 << st.cp_log2):
                break
        self._bound(next, names)
        return pos

    @always_inline
    def _bound(mut self, next: Int, names: UInt64):
        """_node_lines has read all lines up to the node of number `next` and,
        since there was `names`, up to the name next_n."""
        var n = next - Int(self.next_e) + Int(self.next_n - names)
        self.next_e = UInt64(next)
        # _lines512 leaves ie_text behind, and id_of says where
        comptime if not RUN512 or Self.PAR:
            self.id_of = UInt64(next)
        ref st = self.st[]
        st.count = node_id(next)
        st.cp_done = st.count
        self.line_no += n
        self.lines += n
        self.fast_lines += n

    @no_inline
    def _chunk_lines(mut self, start: Int) -> Int:
        """_node_lines for a chunk: read the run of usual app, forallE and lam
        lines at `start`, once the chunk has bound an expression, and return
        where it ends. The nodes are left as set_node leaves them."""
        var next = Int(self.te.next)
        var pos = start
        # A run may go on for 10 lines after `end`, which have less than 1,200
        # bytes, and _term_lines reads up to 256 bytes ahead.
        var end = min(self.stop, self.size - 256) - 1200
        if self.tables == 0 or not self.te.defined or next < 10 or pos > end:
            return pos
        # a line here has at least 35 bytes, so ids stay below the limits
        end = min(end, pos + 35 * (min(node_number(self.st[].cap), 1_000_000_000) - next - 20))
        if pos > end:
            return pos
        if self.id_of != UInt64(next):
            if self.id_of + 1 == UInt64(next) and next % 10 != 0:
                self.ie_text += _ONE
            else:
                self._spell_ie(UInt64(next))
            self.id_of = UInt64(next)
        if self.id_len > 9:
            return pos
        # The names that a line may name without a change to self.tn. A name
        # has up to 8 digits there.
        self.next_n = self.tn.next if self.tn.defined else (self.tn.pre_max + 1 if self.tn.has_pre else 0)
        self.next_n = min(self.next_n, 1 << 29)
        var names = self.next_n
        if len(self.us_lists) == 0:
            self.us_masks = List[UInt8](length=32, fill=255)
            self.us_masks.resize(64, 0)
            self.us_lists = List[LevelText](length=1 << 10, fill=LevelText())
        while pos <= end:
            var q = self._term_lines[False, True](pos, end, next)
            if q == pos:
                break
            pos = q
        var n = next - Int(self.te.next)
        self.te.next = UInt64(next)
        self.id_of = UInt64(next)
        if self.next_n != names:
            self.tn.next = self.next_n
            n += Int(self.next_n - names)
        self.lines += n
        self.fast_lines += n
        return pos

    @always_inline
    def _next_text(mut self, next: Int):
        """Turn ie_text from that of the id before `next` into that of next."""
        var text = self.ie_text + _ONE
        if node_id(next) == self.ten:
            _ = self._ten(self.ten, False, text)
        self.ie_text = text

    @no_inline
    def _decl_line(mut self, pos: Int) raises -> Int:
        """Read the theorem or definition at pos if its line is of the usual
        form with ids of up to 8 digits. Returns where the line ends, or 0 when
        nothing was read."""
        var p = self.p
        if pos + 512 > self.size:
            return 0
        if _is16['{"inductive":{"c'](p, pos):
            return self._inductive_line(pos)
        var thm = _is16['{"thm":{"all":['](p, pos)
        if not thm and not _is16['{"def":{"all":['](p, pos):
            return 0
        var q = pos + 15
        var ok = True
        var tab = Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=Int(self.digit_tab.unsafe_ptr()))
        var all = _id8(p, tab, q, ok)
        ok = ok & _sep[']'](p, q)
        q += 1
        var hint = HINT_OPAQUE
        var height = UInt64(0)
        if not thm:
            if _is16[',"hints":{"regul'](p, q) and _sep['ar":'](p, q + 16):
                q += 20
                height = _id8(p, tab, q, ok)
                ok = ok & _sep['}'](p, q)
                q += 1
                hint = HINT_REGULAR
            elif _is16[',"hints":"abbrev'](p, q) and _sep['"'](p, q + 16):
                q += 17
                hint = HINT_ABBREV
            else:
                return 0
        if not ok or not _is16[',"levelParams":['](p, q):
            return 0
        q += 16
        # if the line is refused later on, nothing uses what is left in ids
        var off = len(self.env.ids)
        if p[unsafe_offset=q] == 93:
            q += 1
        else:
            while True:
                var i = _id8(p, tab, q, ok)
                if not ok or i >= UInt64(len(self.name_map)) or q + 256 > self.size:
                    return 0
                var l = self.name_map.unsafe_get(Int(i))
                if l == NONE:
                    return 0
                self.env.ids.append(l)
                q += 1
                var c = p[unsafe_offset=q - 1]
                if c == 93:
                    break
                if c != 44:
                    return 0
        ok = _sep[',"name":'](p, q)
        q += 8
        var name = _id8(p, tab, q, ok)
        if not thm:
            ok = ok & _is16[',"safety":"safe"'](p, q)
            q += 16
        ok = ok & _sep[',"type":'](p, q)
        q += 8
        var type = _id8(p, tab, q, ok)
        ok = ok & _is16[',"value":'](p, q)
        q += 9
        var value = _id8(p, tab, q, ok)
        if not ok or not _sep['}}\n'](p, q) or max(type, value) >= self.next_e or max(all, name) >= UInt64(len(self.name_map)):
            return 0
        var nm = self.name_map.unsafe_get(Int(name))
        var al = self.name_map.unsafe_get(Int(all))
        if nm == NONE or al == NONE:
            return 0
        var d = Decl.blank(D_THM if thm else D_DEF, nm)
        d.lparams_off = UInt32(off)
        d.lparams_len = UInt32(len(self.env.ids) - off)
        d.type = UInt32(node_id(Int(type)))
        d.value = UInt32(node_id(Int(value)))
        d.hint = hint
        d.height = UInt32(height)
        d.all_off = UInt32(len(self.env.ids))
        d.all_len = 1
        self.env.ids.append(al)
        self._add_decl(d)
        return q + 2

    @no_inline
    def _carry(mut self, next: Int, text: Bytes32) -> Bytes32:
        """The ie_text of `next`, a multiple of 10, from the text that counting
        up its last digit gave."""
        if next % 100 != 0:
            return text + _TEN
        if next % 1000 != 0:
            return text + _TEN + _HUNDRED
        self._spell_ie(UInt64(next))
        return self.ie_text

    @no_inline
    def _app_line(self, pos: Int, next: Int, text: Bytes32) -> Int:
        """Read the app line at pos into the node of line `next`, whose id is
        the one in text. Returns where the line ends, or 0."""
        var p = self.p
        if not _is16['{"app":{"arg":'](p, pos):
            return 0
        var a = UInt64(0)
        var b = UInt64(0)
        var q = pos + 14
        var nd = _nondigits32(p, q)
        var n = Int(count_trailing_zeros(nd))
        var m = Int(count_trailing_zeros(nd >> UInt64((n + 6) & 63)))
        var r = q + n + 6
        if not _sep[',"fn":'](p, q + n) or not _short_nums(p, r, m, q, n, a, b):
            return 0
        if not self._line_ends(r + m, text) or max(a, b) >= UInt64(next):
            return 0
        ref st = self.st[]
        put_loaded[E_APP](node_ptr(), st.masks, node_id(next), UInt64(node_id(Int(a))), UInt64(node_id(Int(b))))
        self.keys.pair(node_id(next), node_id(Int(a)), node_id(Int(b)))
        return r + m + self.id_len + 9

    @no_inline
    def _text(mut self, node: Int):
        """Make ie_text that of `node`, which _lines512 does not keep."""
        var v = UInt64(node)
        if self.id_of + 1 == v and node % 10 != 0:
            self.ie_text += _ONE
            self.id_of = v
        elif self.id_of != v:
            if self.id_len >= 5 and self.id_len <= 9 and v // 10_000 == self.id_of // 10_000:
                # only the last four digits differ: two numbers of 2 digits,
                # then their digits, the first one in the lowest byte
                var x = v % 10_000
                var tens = (x * 10486) >> 20
                x = tens | (x - tens * 100) << 16
                tens = ((x * 103) >> 10) & 0x000F_000F
                var words = bitcast[DType.uint32, 8](self.ie_text)
                words[3] = UInt32((tens | (x - tens * 10) << 8) + 0x3030_3030)
                self.ie_text = bitcast[DType.uint8, 32](words)
                self.id_of = v
                self.ten = node_id(Int(v - v % 10 + 10))
                self.hundred = node_id(Int(v - v % 100 + 100))
            else:
                self._spell_ie(v)

    def _shapes(mut self, node: Int):
        """Make the tables of run512 for the lines from `node` on."""
        var width = 1
        var to = 10
        while node >= to and width < 10:
            to *= 10
            width += 1
        self.shape_from = to // 10
        self.shape_to = to
        if width > 9:
            # no tables: the lines are read one by one
            self.shape_from = node
            self.shape_to = node
            return
        if width == 9:
            # such a number begins with 1 there
            self.shape_to = 200_000_000
            if node >= self.shape_to:
                self.shape_from = node
                self.shape_to = node
                return
        self.shapes = shape_tables(width)
        var lists = Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=Int(self.shapes.unsafe_ptr()) + S_LISTS)
        lists[unsafe_offset=0] = UInt64(Int(self.us_lists.unsafe_ptr()))
        lists[unsafe_offset=1] = UInt64((len(self.us_lists) - 1) * LevelText.SIZE)

    @no_inline
    def _lines512(mut self, start: Int, end: Int, mut node: Int) -> Int:
        """_term_lines with run512: read lines of terms from `start` on into
        the nodes from `node` on, and the name lines between them, up to the
        first line that is of a rare kind or not of the usual form, or to
        where a table is full, or to a line after `end`. Returns where the
        last one ends, and leaves `node` at the next node. ie_text is that of
        the node id_of, which need not be `node`. There are nodes before
        `node` (_node_lines reads none of the first 10)."""
        var p = self.p
        var pos = start
        ref st = self.st[]
        while pos <= end:
            # name lines, of which any number may come before the next node,
            # need none of what follows, and other lines are not read here
            var first = p.unsafe_offset(pos).unsafe_bitcast[UInt32]()[]
            if first == _pat32['{"in']():
                var n = self._names512(pos, end)
                if n == 0:
                    break
                pos += n
                continue
            if not Self._for512(first):
                break
            if node < self.shape_from or node >= self.shape_to:
                self._shapes(node)
            # how many lines run512 may read: none is longer than 128 bytes,
            # ids have as many digits as the tables are for, and the tables
            # of nodes, copies and keys have room
            var left = min((end - pos) // 128 + 1, self.shape_to - node)
            left = min(left, min(node_number(st.cap), 1_000_000_000) - node - 1)
            left = min(left, (1 << st.cp_log2) - 110 - node)
            if left <= 0:
                break
            var copies = CopyTable(self.st)
            var t = Int(self.shapes.unsafe_ptr())
            var state = Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=t)
            state[unsafe_offset=S_N // 8] = UInt64(node_id(node))
            state[unsafe_offset=S_PARTS // 8] = UInt64(Int(copies.parts))
            state[unsafe_offset=S_MASK // 8] = copies.mask
            var last = node_id(node - 1)
            state[unsafe_offset=S_NEW // 8] = 1 if Int(Store.reps[unsafe_offset=last]) == last else 0
            # the greatest numbers, times 4 and in the upper halves, that the
            # next line and the one after it may have as their arg, their fn
            # and their own id, then that of the name of a binder and the
            # number of lines left, both with 2 more so that they are never
            # met exactly. A binder has its body as an arg and its type as a
            # fn.
            var due = Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=t + S_DUE)
            var before = UInt64(4 * (node - 1)) << 32
            comptime FOUR = UInt64(4) << 32
            due[unsafe_offset=0] = before
            due[unsafe_offset=1] = before + FOUR
            due[unsafe_offset=2] = before
            due[unsafe_offset=3] = before + FOUR
            due[unsafe_offset=4] = before + FOUR
            due[unsafe_offset=5] = before + 2 * FOUR
            due[unsafe_offset=7] = UInt64(4 * left + 2) << 32
            state[unsafe_offset=S_NAMES // 8] = UInt64(Int(self.name_map.unsafe_ptr()))
            self._declared(state)
            var nine = node >= 100_000_000
            while True:
                var c = p.unsafe_offset(pos).unsafe_bitcast[UInt32]()[]
                if Self._for512(c):
                    due[unsafe_offset=6] = UInt64(4 * (self.next_n - 1) + 2) << 32
                    state[unsafe_offset=S_P // 8] = UInt64(Int(p) + pos)
                    if nine:
                        run512[True](t)
                    else:
                        run512[False](t)
                    var read = node_number(Int(state[unsafe_offset=S_N // 8])) - node
                    node += read
                    left -= read
                    pos = Int(state[unsafe_offset=S_P // 8]) - Int(p)
                    c = p.unsafe_offset(pos).unsafe_bitcast[UInt32]()[]
                # a line that is not for run512, or that it has left, counts
                # as the lines that its bytes could be
                var lines: Int
                if c == _pat32['{"in']():
                    var n = self._names512(pos, end)
                    if n == 0:
                        return pos
                    pos += n
                    lines = (n + 127) >> 7
                elif c == _pat32['{"th']() or c == _pat32['{"de']():
                    var n = self._decl512(pos, node)
                    if n == 0:
                        return pos
                    self._declared(state)
                    pos += n
                    lines = (n + 127) >> 7
                else:
                    if left <= 0:
                        break
                    var q = self._slow512(pos, node, c)
                    if q == 0:
                        return pos
                    lines = (q - pos + 127) >> 7
                    pos = q
                    var at = node_id(node)
                    node += 1
                    state[unsafe_offset=S_N // 8] = UInt64(node_id(node))
                    state[unsafe_offset=S_NEW // 8] = 1 if Int(Store.reps[unsafe_offset=at]) == at else 0
                    comptime for i in range(6):
                        due[unsafe_offset=i] += FOUR
                left -= lines
                if left <= 0:
                    break
                due[unsafe_offset=7] -= UInt64(4 * lines) << 32
        return pos

    @no_inline
    def _names_room(mut self) -> Bool:
        """Make the tables for the name next_n, and say in names_to and
        name_ids_to up to where they serve, and up to which Names id there is
        room. False if there is none for next_n."""
        var width = 1
        var to = UInt64(10)
        while self.next_n >= to and width < 9:
            to *= 10
            width += 1
        if width > 8:
            return False
        ref nm = self.st[].nm[]
        if nm.frozen or not nm.n_table.has_room(1):
            return False
        if len(nm.recs) == nm.recs.capacity():
            nm.recs.reserve(2 * len(nm.recs))
        if self.next_n >= self.names_to or len(self.name_shapes) == 0:
            self.name_shapes = name_shapes(width)
        # all ids up to there have as many digits
        self.name_len = width
        self.names_to = min(to, UInt64(len(self.name_map)))
        self.name_ids_to = min(nm.recs.capacity(), (nm.n_table.mask + 1) // 2)
        return self.next_n < self.names_to

    @no_inline
    def _names512(mut self, start: Int, end: Int) -> Int:
        """Read the name lines from `start` on, up to the first that is not of
        the usual form or comes after `end`. Returns their length, or 0 if
        there is none."""
        ref nm = self.st[].nm[]
        if self.next_n >= self.names_to or len(nm.recs) >= self.name_ids_to:
            if not self._names_room():
                return self._name_line(self.p.unsafe_offset(start))
        var line = self.p.unsafe_offset(start)
        var past = self.p.unsafe_offset(end)
        var shapes = Pieces(Int(self.name_shapes.unsafe_ptr()))
        var recs = Pointer[Name, MutUntrackedOrigin](unsafe_from_address=Int(nm.recs.unsafe_ptr()))
        var bytes = nm.n_bytes.unsafe_ptr()
        var off = len(nm.n_bytes)
        var most = nm.n_bytes.capacity() - 64
        var map = self.name_map.unsafe_ptr()
        var next = self.next_n
        # the Names id of a name less its id in the file
        var ahead = len(nm.recs) - Int(next)
        var last = min(self.names_to, UInt64(self.name_ids_to - ahead))
        var at = self.name_len + 8
        while True:
            var text = line.unsafe_load[width=64]()
            var bits = pack_bits[.uint64](text.gt(Bytes64(57)))
            var bad = UInt64(0)
            # what comes after the own id is as long in both kinds of lines up
            # to this letter
            if line[unsafe_offset=at] == 110:
                # past `{"in":`, the id and `,"num":{"i":`
                var i = Int(count_trailing_zeros(bits >> UInt64(at + 10)))
                var j = Int(count_trailing_zeros((bits >> UInt64(at + 15)) >> UInt64(i)))
                var g = shapes.one(text, N_NUM_LINES + 512 * ((16 * i + j) & 255), bad)
                var own = g[2 * NG_OWN + 1]
                var pre = g[2 * NG_PARENT + 1]
                if bad != 0 or own != UInt32(4 * next) or pre >= own:
                    break
                var parent = map.unsafe_bitcast[UInt8]().unsafe_offset(Int(pre)).unsafe_bitcast[UInt32]()[]
                if parent == NONE:
                    break
                var v = UInt64(g[2 * NG_NUM + 1] >> 2)
                if unlikely(i > 10):
                    v += UInt64(g[2 * NG_HIGH + 1] >> 2) * 100_000_000
                var hash = num_hash(recs[unsafe_offset=Int(parent)].hash, v)
                if not _put_name(nm, recs, Int(next) + ahead, Name(hash, parent, UInt32(v & 0xFFFF_FFFF), UInt32(v >> 32), N_NUM)):
                    break
                line = line.unsafe_offset(at + i + j + 18)
            else:
                # past `{"in":`, the id and `,"str":{"pre":`
                var j = Int(count_trailing_zeros(bits >> UInt64(at + 12)))
                var g = shapes.one(text, N_STR_LINES + 512 * (j & 15), bad)
                var own = g[2 * NG_OWN + 1]
                var pre = g[2 * NG_PARENT + 1]
                if bad != 0 or own != UInt32(4 * next) or pre >= own or off > most:
                    break
                var parent = map.unsafe_bitcast[UInt8]().unsafe_offset(Int(pre)).unsafe_bitcast[UInt32]()[]
                if parent == NONE:
                    break
                var s = line.unsafe_offset(at + j + 18)
                var w = s.unsafe_load[width=64]()
                # the quote becomes a space and the space a quote, so that the
                # quote, control characters and what is not ASCII are up to
                # the space
                var ends = pack_bits[.uint64](
                    bitcast[DType.int8, 64](w ^ 2).le(SIMD[DType.int8, 64](32)) | w.eq(Bytes64(_BSLASH)))
                var n = Int(count_trailing_zeros(ends))
                # without an end n is 64, where there is no quote then
                if s.unsafe_offset(n).unsafe_bitcast[UInt32]()[] != _pat32['"}}\n']() or (n - 1) & 63 == 63:
                    break
                var to = bytes.unsafe_offset(off)
                to.unsafe_store(_first_bytes(w, n))
                var h = UInt64(recs[unsafe_offset=Int(parent)].hash ^ UInt32(n))
                comptime for i in range(4):
                    h = crc(h, to.unsafe_offset(8 * i).unsafe_bitcast[UInt64]()[])
                if unlikely(n > 32):
                    comptime for i in range(4, 8):
                        h = crc(h, to.unsafe_offset(8 * i).unsafe_bitcast[UInt64]()[])
                if not _put_name(nm, recs, Int(next) + ahead, Name(UInt32(h & 0xFFFF_FFFF), parent, UInt32(off), UInt32(n), N_STR)):
                    break
                off += n
                line = s.unsafe_offset(n + 4)
            map[unsafe_offset=Int(next)] = UInt32(Int(next) + ahead)
            next += 1
            if line.unsafe_bitcast[UInt32]()[] != _pat32['{"in']() or line > past or next >= last:
                break
        var n = Int(line) - Int(self.p) - start
        if n == 0:
            return self._name_line(line)
        nm.n_table.count += Int(next - self.next_n)
        nm.recs.resize(unsafe_uninit_length=Int(next) + ahead)
        nm.n_bytes.resize(unsafe_uninit_length=off)
        self.next_n = next
        return n

    @always_inline
    def _declared(self, state: Pointer[UInt64, MutUntrackedOrigin]):
        """Tell run512 what const lines need of the declarations. Without keys
        each such line is read on its own."""
        state[unsafe_offset=S_DECLARED // 8] = UInt64(Int(self.env.by_name.unsafe_ptr()))
        state[unsafe_offset=S_DECLARED_LEN // 8] = UInt64(len(self.env.by_name) if self.keys.on else 0)
        state[unsafe_offset=S_KEYS // 8] = UInt64(Int(self.keys.decls.unsafe_ptr()))

    @no_inline
    def _decl512(mut self, pos: Int, node: Int) -> Int:
        """_decl_line in pieces: read the theorem or definition at pos, which
        comes before the node of number `node`. Returns the length of its
        line, or 0 when nothing was read."""
        var p = self.p
        var thm = p[unsafe_offset=pos + 2] == 116
        var line = Pieces(Int(self.shapes.unsafe_ptr()))
        var q = p.unsafe_offset(pos)
        # the one name in `all`, whose end is a bracket
        var n = Int(count_trailing_zeros(above(q) >> 15))
        line.add(q, (SH_THM if thm else SH_DEF) + 512 * n)
        q = q.unsafe_offset(n + 32)
        var hint = HINT_OPAQUE
        var height = UInt64(0)
        if not thm:
            # past `{"def":{"all":[`, the number and `],"hints":`
            q = q.unsafe_offset(-7)
            if _is16['"abbrev","levelP'](q, 0):
                hint = HINT_ABBREV
                q = q.unsafe_offset(8)
            elif _is16['"opaque","levelP'](q, 0):
                q = q.unsafe_offset(8)
            else:
                var digits = q.unsafe_offset(11).unsafe_bitcast[UInt64]()[]
                var k = _digit_count(digits)
                if not _is16['{"regular":'](q, 0) or k == 0 or k == 8 or (k > 1 and digits & 255 == 48) or q[unsafe_offset=11 + k] != 125:
                    return 0
                hint = HINT_REGULAR
                height = _swar8(digits, k)
                q = q.unsafe_offset(12 + k)
            if not _is16[',"levelParams":['](q, 0):
                return 0
            q = q.unsafe_offset(16)
        # the parameters: up to 31 bytes of text name a list that was met
        # before
        var text = q.unsafe_load[width=32]()
        n = Int(count_trailing_zeros(pack_bits[.uint32](text.eq(Bytes32(93)))))
        if n == 32:
            return 0
        text &= self.us_masks.unsafe_ptr().unsafe_offset(31 - n).unsafe_load[width=32]()
        var known = Pointer[LevelText, MutUntrackedOrigin](unsafe_from_address=Int(self.name_lists.unsafe_ptr())).unsafe_offset(
            LevelText.place(text, len(self.name_lists)))
        if not _none(known[].text ^ text):
            if not self._name_list(q, n, known, text):
                return 0
        q = q.unsafe_offset(n)
        # the name, after which comes the t of `type` or the s of `safety`
        n = Int(count_trailing_zeros(above(q) >> 9))
        line.add(q, (SH_THM_NAME if thm else SH_DEF_NAME) + 512 * n)
        q = q.unsafe_offset(n + (15 if thm else 31))
        # the type, up to the v of `value`, and the value
        var bits = above(q)
        var i = Int(count_trailing_zeros(bits))
        var j = Int(count_trailing_zeros(bits >> UInt64((i + 7) & 63)))
        var ends = SH_ENDS + 512 * ((16 * i + j) & 255)
        line.add(q, ends)
        q = q.unsafe_offset(i + j + 10)
        if not line.ok():
            return 0
        var numbers = line.numbers(ends)
        var all = Int(numbers[2 * G_OWN + 1]) // 4
        var name = Int(numbers[2 * G_NAME + 1]) // 4
        var type = Int(numbers[2 * G_FN + 1])
        var value = Int(numbers[2 * G_ARG + 1])
        if max(all, name) >= Int(self.next_n) or max(type, value) >= 4 * node:
            return 0
        var nm = self.name_map.unsafe_get(name)
        var al = self.name_map.unsafe_get(all)
        if nm == NONE or al == NONE or not self.env.takes(nm):
            return 0
        var at = len(self.env.decls)
        var d = self.env.append(nm, self.blank)
        d[].kind = D_THM if thm else D_DEF
        d[].lparams_off = known[].node[0]
        d[].lparams_len = known[].node[1]
        d[].type = UInt32(type + FIRST_NODE)
        d[].value = UInt32(value + FIRST_NODE)
        d[].hint = hint
        d[].height = UInt32(height)
        d[].all_off = UInt32(len(self.env.ids))
        d[].all_len = 1
        self.env.ids.append(al)
        self.st[].count = node_id(node)
        self.keys.declaration(self.st, self.env, at)
        return Int(q) - Int(p) - pos

    @no_inline
    def _name_list(mut self, q: BytePtr, n: Int, place: Pointer[LevelText, MutUntrackedOrigin], text: Bytes32) -> Bool:
        """Put the list of names whose text is the n bytes at q into env.ids
        and, with its text, into its place. False if it is wrong."""
        var off = len(self.env.ids)
        var i = 0
        while i < n:
            var u = _uint(q, i, n + 1, n + 32)
            if u.pos < 0 or u.value >= self.next_n:
                return False
            var name = self.name_map.unsafe_get(Int(u.value))
            if name == NONE:
                return False
            self.env.ids.append(name)
            i = u.pos
            if i < n:
                if q[unsafe_offset=i] != 44 or i + 1 == n:
                    return False
                i += 1
        place[] = LevelText(text, 0, False)
        place[].node = SIMD[DType.uint32, 4](UInt32(off), UInt32(len(self.env.ids) - off), 0, 0)
        return True

    @always_inline
    @staticmethod
    def _for512(c: UInt32) -> Bool:
        """Whether a line that starts with the bytes c is one for run512: an
        app, forallE or lam line; some other kinds start like the last."""
        return c == _pat32['{"ap']() or c == _pat32['{"ie']() or c == _pat32['{"fo']() or c == _pat32['{"co']()

    @no_inline
    def _slow512(mut self, pos: Int, node: Int, c: UInt32) -> Int:
        """Read the line at pos, which starts with the bytes c and which
        run512 has left, into `node`, with its first copy. Returns where it
        ends, or 0 if it is not of a usual form or wrong."""
        var at = node_id(node)
        var q = 0
        if c == _pat32['{"co']():
            self._text(node)
            q = self._const_line(pos, at, self.ie_text)
            if q != 0:
                Store.reps[unsafe_offset=at] = UInt32(at)
        elif c == _pat32['{"ap']():
            self._text(node)
            q = self._app_line(pos, node, self.ie_text)
            if q != 0:
                CopyTable(self.st).fill(at)
        elif c == _pat32['{"ie']() or c == _pat32['{"fo']():
            # `{"ie":`, the id and `,"lam"`, or another kind of node
            self._text(node)
            var lam = c == _pat32['{"fo']()
            if not lam:
                lam = self.p.unsafe_offset(pos + 6 + self.id_len).unsafe_bitcast[UInt32]()[] == _pat32[',"la']()
            if lam:
                q = self._binder_line(pos, node, self.ie_text)
                if q != 0:
                    CopyTable(self.st).fill(at)
            if q == 0 and c == _pat32['{"ie']():
                q = self._other_line(pos, at, self.ie_text)
        return q

    @no_inline
    def _term_lines[KEYS: Bool, LONG: Bool](mut self, start: Int, end: Int, mut node: Int) -> Int:
        """Read lines of terms from `start` on into the nodes from `node` on,
        and the name lines between them, up to the first line that is of a rare
        kind or not of the usual form, or to a multiple of 100, or to one of
        the 10 lines after `end`. Returns where the last one ends, and leaves
        `node` at the next node.

        The vectors hold 4 times the numbers, which is what an id adds to
        FIRST_NODE. With KEYS, the nodes get their ItemKeys. Ids of 9 digits
        need LONG. For others the tables accept no number of 9 digits, and
        without LONG its first digit would be ignored."""
        var line = self.p.unsafe_offset(start)
        var past = self.p.unsafe_offset(end)
        var to = TermTables[KEYS](self.st)
        var tables = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=Int(self.layouts.unsafe_ptr()))
        comptime if Self.PAR:
            ref shared = Pointer[LineTables, MutUntrackedOrigin](unsafe_from_address=self.tables)[]
            tables = {unsafe_from_address = Int(shared.by_len.unsafe_get(self.id_len).unsafe_ptr())}
        var layouts = Apps(tables)
        var text = self.ie_text
        var at = node_id(node)
        # the greatest number that a line may name, and in the second half the
        # same for the line after
        var most = SIMD[DType.int32, 8](4 * Int32(node - 1))
        most += SIMD[DType.int32, 8](0, 0, 0, 0, 4, 4, 4, 4)
        # the same for the name of a lam or forallE line
        var names = SIMD[DType.int32, 8](4 * Int32(self.next_n - 1))
        comptime assert FIRST_NODE % (2 * NODE_STEP) < NODE_STEP
        var done = False
        while True:
            while not done:
                var c = line.unsafe_bitcast[UInt32]()[]
                if c == _pat32['{"ap']():
                    done = not _is16['{"app":{"arg":'](line, 0)
                    break
                var ids: Ids
                if c == _pat32['{"ie']():
                    ids = self._binder[False, LONG](tables, text, most, names, line, done)
                    if done:
                        comptime if not Self.PAR:
                            var q = self._other_line(Int(line) - Int(self.p), at, text)
                            if q != 0:
                                done = False
                                line = self.p.unsafe_offset(q)
                                at = _unknown["=r,0"](at + NODE_STEP)
                                text = _unknown["=v,0"](text + _ONE)
                                most = _unknown["=v,0"](most + bitcast[DType.int32, 8](constant[STEPS, ONE_APP](tables)))
                                if at == self.ten:
                                    done = self._ten(at, line > past, text)
                                continue
                        break
                    comptime if Self.PAR:
                        to.put_raw(at, E_LAM, ids)
                    else:
                        to.put_binder[False](at, ids)
                elif c == _pat32['{"fo']():
                    ids = self._binder[True, LONG](tables, text, most, names, line, done)
                    if done:
                        break
                    comptime if Self.PAR:
                        to.put_raw(at, E_PI, ids)
                    else:
                        to.put_binder[True](at, ids)
                elif c == _pat32['{"co']():
                    var q = self._const_line(Int(line) - Int(self.p), at, text)
                    if q == 0:
                        done = True
                        break
                    line = self.p.unsafe_offset(q)
                    comptime if not Self.PAR:
                        Store.reps[unsafe_offset=at] = UInt32(at)
                elif c == _pat32['{"in']():
                    var n = self._name_line(line)
                    line = line.unsafe_offset(n)
                    names += bitcast[DType.int32, 8](constant[STEPS, ONE_APP](tables))
                    # any number of these may come before the next node
                    done = n == 0 or line > past
                    continue
                else:
                    done = True
                    break
                at = _unknown["=r,0"](at + NODE_STEP)
                text = _unknown["=v,0"](text + _ONE)
                most = _unknown["=v,0"](most + bitcast[DType.int32, 8](constant[STEPS, ONE_APP](tables)))
                if at == self.ten:
                    done = self._ten(at, line > past, text)
            if done:
                break
            while True:
                # Two lines at a time, from an even node on: a multiple of 10
                # never comes between them. An id's text is compared up to 18
                # bytes before the next line starts, as text has it.
                if at & NODE_STEP == 0:
                    var ended = False
                    while True:
                        var v1 = line.unsafe_offset(12).unsafe_load[width=32]()
                        var i1 = layouts.index[APP1](v1)
                        var line2 = _unknown["=r,0"](line.unsafe_offset(layouts.tail(i1)))
                        var x1 = line2.unsafe_offset(-18).unsafe_load[width=32]() ^ text
                        var v2 = line2.unsafe_offset(12).unsafe_load[width=32]()
                        var i2 = layouts.index[APP2](v2)
                        var line3 = _unknown["=r,0"](_after(line2, x1).unsafe_offset(layouts.tail(i2)))
                        var text2 = _unknown["=v,0"](text + _ONE)
                        var x2 = line3.unsafe_offset(-18).unsafe_load[width=32]() ^ text2
                        var ab: SIMD[DType.int32, 8]
                        comptime if HAS512:
                            ab = _values_of(_digits(v1, v2, _halves[0, 1](layouts.pick(i1), layouts.pick(i2))))
                        else:
                            var p1 = _picked(v1, layouts.pick(i1))
                            var p2 = _picked(v2, layouts.pick(i2))
                            ab = _values(_halves[0, 0](p1, p2) | _halves[1, 1](p1, p2))
                        comptime if LONG:
                            ab += layouts.add[4](i1).join(layouts.add[4](i2))
                        var bad = _over(v1, layouts.low(i1), layouts.span(i1)) | _over(v2, layouts.low(i2), layouts.span(i2)) | _above(ab, most)
                        var ids = bitcast[DType.uint32, 8](ab) + bitcast[DType.uint32, 8](constant[FIRSTS, APP1](tables))
                        if not _none(bad | ((x1 | x2) & self.next_mask)):
                            var next_mask = Pointer(to=self.next_mask).unsafe_bitcast[UInt8]().unsafe_load[width=32, volatile=True]()
                            # loaded again, as x2 has no register above
                            x2 = line3.unsafe_offset(-18).unsafe_load[width=32, volatile=True]() ^ text2
                            if not _none(bad | (x1 & next_mask) | (x2 & self.ie_mask)):
                                # back to where it was
                                line = line3.unsafe_offset(-layouts.tail(i2) - layouts.tail(i1))
                                break
                            # the last two app lines of this run
                            ended = True
                            line = line3
                            comptime if Self.PAR:
                                to.put_raw(at, E_APP, ids.slice[4]())
                                to.put_raw(at + NODE_STEP, E_APP, ids.slice[4, offset=4]())
                            else:
                                to.put_two(at, ids)
                            # With what comes below for these, the compiler
                            # would do that before it knows whether the lines
                            # are right, and keep the old values as well.
                            var two = opaque(tables)
                            at += Int(two[15]) * NODE_STEP
                            text += two
                            most += bitcast[DType.int32, 8](constant[STEPS, APP1](tables))
                            if at == self.ten:
                                done = self._ten(at, line > past, text)
                            break
                        line = line3
                        comptime if Self.PAR:
                            to.put_raw(at, E_APP, ids.slice[4]())
                            to.put_raw(at + NODE_STEP, E_APP, ids.slice[4, offset=4]())
                        else:
                            to.put_two(at, ids)
                        at = _unknown["=r,0"](at + 2 * NODE_STEP)
                        text = _unknown["=v,0"](text2 + _ONE)
                        most = _unknown["=v,0"](most + bitcast[DType.int32, 8](constant[STEPS, APP1](tables)))
                        if at == self.ten:
                            done = self._ten(at, line > past, text)
                            if done:
                                break
                    if done or ended:
                        break
                var v = line.unsafe_offset(12).unsafe_load[width=32]()
                var i = layouts.index[ONE_APP](v)
                var ab: SIMD[DType.int32, 8]
                comptime if HAS512:
                    ab = _values_of(_digits(v, v, layouts.pick(i)))
                else:
                    var p = _picked(v, layouts.pick(i))
                    ab = _values((p.slice[16]() | p.slice[16, offset=16]()).join(SIMD[DType.uint8, 16](0)))
                comptime if LONG:
                    ab += layouts.add[4](i).join(SIMD[DType.int32, 4](0))
                var bad = _over(v, layouts.low(i), layouts.span(i)) | _above(ab, most)
                var next = line.unsafe_offset(layouts.tail(i))
                var x = next.unsafe_offset(-18).unsafe_load[width=32]() ^ text
                var ids = _ids[ONE_APP](ab, tables)
                if _none(bad | (x & self.next_mask)):
                    # another app line follows
                    line = next
                    comptime if Self.PAR:
                        to.put_raw(at, E_APP, ids)
                    else:
                        to.put_one(at, ids)
                    at = _unknown["=r,0"](at + NODE_STEP)
                    text = _unknown["=v,0"](text + _ONE)
                    most = _unknown["=v,0"](most + bitcast[DType.int32, 8](constant[STEPS, ONE_APP](tables)))
                    if at == self.ten:
                        done = self._ten(at, line > past, text)
                        if done:
                            break
                    continue
                done = not _none(bad | (x & self.ie_mask))
                if done:
                    break
                # the last app line of this run
                line = next
                comptime if Self.PAR:
                    to.put_raw(at, E_APP, ids)
                else:
                    to.put_one(at, ids)
                at = _unknown["=r,0"](at + NODE_STEP)
                text = _unknown["=v,0"](text + _ONE)
                most = _unknown["=v,0"](most + bitcast[DType.int32, 8](constant[STEPS, ONE_APP](tables)))
                if at == self.ten:
                    done = self._ten(at, line > past, text)
                break
            if done:
                break
        node = node_number(at)
        self.ie_text = text
        return Int(line) - Int(self.p)

    @always_inline
    def _binder[IS_PI: Bool, LONG: Bool](
        self, tables: Pointer[UInt8, MutUntrackedOrigin], text: Bytes32, most: SIMD[DType.int32, 8],
        names: SIMD[DType.int32, 8], mut line: BytePtr, mut done: Bool,
    ) -> Ids:
        """Read the lam or forallE line at `line`, whose first 4 bytes are
        right, and go on to the next, or set `done`. Returns the ids of its
        body and type, twice."""
        var head = line
        var bad = Bytes32(0)
        comptime if not IS_PI:
            # its id is where text has it, one byte on
            var after = line.unsafe_offset(self.id_len)
            bad = (after.unsafe_offset(-10).unsafe_load[width=32]() ^ text) & self.lam_mask
            head = after.unsafe_offset(6)
        var h = Head(tables, IS_PI, head[unsafe_offset=27])
        bad |= head.unsafe_load[width=32]() ^ h.first()
        # the numbers of `body` and `name`
        var body = head.unsafe_offset(h.size())
        bad |= body.unsafe_offset(-26).unsafe_load[width=32]() ^ h.last()
        var binders = Binders(tables)
        var v = body.unsafe_load[width=32]()
        var i = binders.index[PI if IS_PI else LAM](v)
        bad |= _over(v, binders.low(i), binders.span(i))
        # that of `type`
        var type = body.unsafe_offset(binders.tail(i))
        var w = type.unsafe_load[width=32]()
        var digits = _picked(v, binders.pick(i))
        var values: SIMD[DType.int32, 8]
        var next: BytePtr
        comptime if IS_PI:
            var types = PiTypes(tables)
            var j = types.index[PI_TYPE](w)
            bad |= _over(w, types.low(j), types.span(j))
            values = _values(digits | _picked(w, types.pick(j)))
            comptime if LONG:
                values += binders.add[8](i) + types.add[8](j)
            next = type.unsafe_offset(types.tail(j))
            bad |= (next.unsafe_offset(-18).unsafe_load[width=32]() ^ text) & self.ie_mask
        else:
            var types = LamTypes(tables)
            var j = types.index[LAM_TYPE](w)
            bad |= _over(w, types.low(j), types.span(j))
            values = _values(digits | _picked(w, types.pick(j)))
            comptime if LONG:
                values += binders.add[8](i) + types.add[8](j)
            next = type.unsafe_offset(types.tail(j))
        bad |= _above(values, most.slice[4]().join(names.slice[4, offset=4]()))
        if _none(bad):
            line = next
        else:
            done = True
        return _ids[PI if IS_PI else LAM](values, tables)

    @no_inline
    def _other_line(mut self, pos: Int, at: Int, text: Bytes32) -> Int:
        """Read the letE or proj line at pos into node `at`, whose id in the
        file is the one in text. Returns where the line ends, or 0 if it is not
        of the usual form or wrong."""
        var p = self.p
        var len = self.id_len
        if not _same_under(p, pos + len - 10, text, self.lam_mask):
            return 0
        var q = pos + 6 + len
        var tab = Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=Int(self.digit_tab.unsafe_ptr()))
        var top = UInt64(node_number(at))
        var ok = True
        var node: Node
        if _is16[',"letE":{"body":'](p, q):
            q += 16
            var body = _id8(p, tab, q, ok)
            ok = ok & _sep[',"name":'](p, q)
            q += 8
            var name = _id8(p, tab, q, ok)
            ok = ok & _is16[',"nondep":false,'](p, q)
            q += 16
            ok = ok & _sep['"type":'](p, q)
            q += 7
            var type = _id8(p, tab, q, ok)
            ok = ok & _is16[',"value":'](p, q)
            q += 9
            var value = _id8(p, tab, q, ok)
            if not ok or name >= self.next_n or max(max(body, type), value) >= top:
                return 0
            node = Node(E_LET, UInt32(node_id(Int(type))), UInt32(node_id(Int(value))), UInt32(node_id(Int(body))))
        elif _is16[',"proj":{"idx":'](p, q):
            var field = UInt32(p[unsafe_offset=q + 15]) - 48
            ok = field < 10 and _is16[',"struct":'](p, q + 16)
            q += 26
            var struct_ = _id8(p, tab, q, ok)
            ok = ok & _is16[',"typeName":'](p, q)
            q += 12
            var name = _id8(p, tab, q, ok)
            if not ok or name >= self.next_n or struct_ >= top:
                return 0
            node = Node(E_PROJ, UInt32(node_id(Int(struct_))), self.name_map.unsafe_get(Int(name)), field)
        elif _is16[',"strVal":"'](p, q):
            q = self._string(q + 11)
            if q == 0:
                return 0
            node = Node(E_STR, UInt32(self.st[].str_off.__len__() - 1), 0, 0)
        else:
            return 0
        # _string has seen what ends its line, which is as long
        if node.info != E_STR and not _sep['}}\n'](p, q):
            return 0
        node_ptr()[unsafe_offset=at] = node
        try:
            self.st[].finish(at)
        except:
            return 0
        self.keys.node(self.env, at)
        CopyTable(self.st).fill(at)
        return q + 3

    def _string(mut self, start: Int) -> Int:
        """Put the string that begins at `start` into the pool of strings if
        it is ASCII without a \\u. Returns where its closing quote is, which
        ends the value of the line, or 0 if nothing was read."""
        var p = self.p
        var q = start
        ref st = self.st[]
        var first = len(st.str_bytes)
        var n = first
        while q + 64 <= self.size and n - first < 0xFFFF_0000:
            if n + 32 > st.str_bytes.capacity():
                st.str_bytes.resize(unsafe_uninit_length=n)
                st.str_bytes.reserve(2 * n + 4096)
            var v = p.unsafe_offset(q).unsafe_load[width=32]()
            var to = st.str_bytes.unsafe_ptr().unsafe_offset(n)
            to.unsafe_store(v)
            # as in _names512: a quote, a backslash, or what is not printable
            # ASCII
            var ends = pack_bits[.uint32](
                bitcast[DType.int8, 32](v ^ 2).le(SIMD[DType.int8, 32](32)) | v.eq(Bytes32(_BSLASH)))
            if ends == 0:
                q += 32
                n += 32
                continue
            var i = Int(count_trailing_zeros(ends))
            q += i
            n += i
            if p[unsafe_offset=q] == _QUOTE:
                if not _sep['"}\n'](p, q):
                    break
                st.str_bytes.resize(unsafe_uninit_length=n)
                st.str_off.append(UInt64(first))
                st.str_len.append(UInt32(n - first))
                return q
            if p[unsafe_offset=q] != _BSLASH:
                break
            var c = p[unsafe_offset=q + 1]
            if c == 110:
                c = 10
            elif c == 116:
                c = 9
            elif c != _QUOTE and c != _BSLASH:
                break
            to[unsafe_offset=i] = c
            q += 2
            n += 1
        st.str_bytes.resize(unsafe_uninit_length=first)
        return 0

    @always_inline
    def _ten(mut self, at: Int, past: Bool, mut text: Bytes32) -> Bool:
        """Carry in the text of node `at`, whose number is a multiple of 10.
        Whether _term_lines has to end there."""
        self.ten += 10 * NODE_STEP
        if at == self.hundred:
            self.hundred += 100 * NODE_STEP
            return self._hundred(at, past, text)
        text += _TEN
        return past

    @no_inline
    def _hundred(mut self, at: Int, past: Bool, mut text: Bytes32) -> Bool:
        """_ten for a multiple of 100, where the table of copies may be full
        or the ids get another digit."""
        var node = node_number(at)
        text = self._carry(node, text)
        comptime if Self.PAR:
            return True
        else:
            return past or node < 10_000 or node % 10_000 == 0 or node + 110 >= (1 << self.st[].cp_log2)

    @no_inline
    def _const_line(mut self, pos: Int, e: Int, text: Bytes32) -> Int:
        """Read the const line at pos into node e, whose id in the file is the one
        in text. Returns where the line ends, or 0 if it is not of the usual form
        or wrong."""
        var p = self.p
        if p[unsafe_offset=pos] != 123 or not _is16['"const":{"name":'](p, pos + 1):
            return 0
        var q = pos + 17
        var n = Int(count_trailing_zeros(_nondigits32(p, q)))
        var id = UInt64(0)
        if not _short_num(p, q, n, id) or not _sep[',"us":['](p, q + n):
            return 0
        var name: UInt32
        comptime if Self.PAR:
            if id >= self.next_n:
                return 0
            name = UInt32(id)
        else:
            if id >= UInt64(len(self.name_map)):
                return 0
            name = self.name_map.unsafe_get(Int(id))
        q += n + 7
        # the levels: up to 31 bytes of text name a list that was met before
        var us = p.unsafe_offset(q).unsafe_load[width=32]()
        n = Int(count_trailing_zeros(pack_bits[.uint32](us.eq(Bytes32(93)))))
        if n == 32 or name == NONE or not self._line_ends(q + n + 1, text):
            return 0
        # the bracket stays, so that a zero byte before it is not taken for none
        us &= self.us_masks.unsafe_ptr().unsafe_offset(31 - n).unsafe_load[width=32]()
        var i = LevelText.place(us, len(self.us_lists))
        var known = Pointer[LevelText, MutUntrackedOrigin](unsafe_from_address=Int(self.us_lists.unsafe_ptr())).unsafe_offset(i)
        if not _none(known[].text ^ us):
            var l = self._level_text(q, n)
            if l == NONE:
                return 0
            comptime if Self.PAR:
                known[] = LevelText(us, l, False)
            else:
                known[] = LevelText(us, l, self.st[].level_list_has_param(l))
        comptime if Self.PAR:
            node_ptr()[unsafe_offset=e] = Node(E_CONST, name, known[].node[2], 0)
            self.c_fix_const.append(UInt32(e))
            return q + n + 10 + self.id_len
        var node = known[].node
        node_ptr()[unsafe_offset=e] = Node(node[0], name, node[2], 0)
        self.st[].masks[unsafe_offset=e] = 0
        self.keys.put_const(self.env, e, name)
        return q + n + 10 + self.id_len

    @no_inline
    def _level_text(mut self, pos: Int, n: Int) -> UInt32:
        """The level list that the n bytes at pos name, NONE for anything
        wrong."""
        var p = self.p
        var q = pos
        self.lv_buf.clear()
        while q < pos + n:
            var u = _uint(p, q, self.size, self.size)
            if u.pos < 0:
                return NONE
            var l: UInt32
            comptime if Self.PAR:
                try:
                    l = self._level(u.value)
                except:
                    return NONE
            else:
                if u.value >= UInt64(len(self.level_map)):
                    return NONE
                l = self.level_map.unsafe_get(Int(u.value))
                if l == NONE:
                    return NONE
            self.lv_buf.append(l)
            q = u.pos
            if q < pos + n:
                # another level has to follow a comma
                if p[unsafe_offset=q] != 44 or q + 1 == pos + n:
                    return NONE
                q += 1
        comptime if Self.PAR:
            return self._new_list()
        else:
            return self.st[].level_list(self.lv_buf)

    def _new_list(mut self) -> UInt32:
        """Add lv_buf to a chunk's level lists. Returns its index there."""
        self.c_lists_off.append(UInt32(len(self.c_lists)))
        self.c_lists_len.append(UInt32(len(self.lv_buf)))
        self.c_lists.extend(Span(self.lv_buf))
        return UInt32(len(self.c_lists_off) - 1)

    @no_inline
    def _spell_in(mut self):
        """Make the texts for the name id next_n. They serve for the ids up to
        the next multiple of 100."""
        var v = self.next_n
        self.in_of = v
        self.in_ten = v - v % 10 + 10
        self.in_text = 0
        self.in_num = 0
        self.in_one = 0
        self.in_carry = 0
        self.str_mask = 0
        self.num_mask = 0
        var n = 1
        while v >= 10:
            v //= 10
            n += 1
        var room = True
        comptime if not Self.PAR:
            ref nm = self.st[].nm[]
            room = not nm.frozen and nm.n_table.has_room(100) and self.next_n + 100 <= UInt64(len(self.name_map))
        if n > 9 or not room:
            # no line looks like this
            self.str_mask = 255
            self.num_mask = 255
            return
        self.in_len = n
        var before = '{"in":'.as_bytes()
        for i in range(6):
            self.in_text[i] = before[i]
        v = self.in_of
        for i in range(n):
            self.in_text[5 + n - i] = UInt8(48 + v % 10)
            v //= 10
        self.in_one[5 + n] = 1
        self.in_carry[5 + n] = 246
        self.in_carry[4 + n] = 1
        var str = ',"str":{"pre":'.as_bytes()
        var num = ',"num":{"i":'.as_bytes()
        for i in range(14):
            self.in_text[6 + n + i] = str[i]
            if i < 12:
                self.in_num[6 + n + i] = str[i] ^ num[i]
        for i in range(20 + n):
            self.str_mask[i] = 0xFF
            if i < 18 + n:
                self.num_mask[i] = 0xFF

    @always_inline
    def _name_number[kind: Int](self, r: BytePtr, mut n: Int, mut bad: Bytes32) -> UInt64:
        """The number at r in a name line, which has n digits. `bad` gets bits
        where that or what has to follow is wrong."""
        var w = r.unsafe_load[width=32]()
        n = Int(count_trailing_zeros(pack_bits[.uint32](bitcast[DType.int8, 32](w + (127 - 57)).lt(SIMD[DType.int8, 32](127 - 9)))))
        var fields = Int(self.name_fields.unsafe_ptr())
        comptime if Self.PAR:
            fields = Int(Pointer[LineTables, MutUntrackedOrigin](unsafe_from_address=self.tables)[].names.unsafe_ptr())
        var f = NameNumber[kind](Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=fields), n)
        bad |= _over(w, f.low(), f.span())
        var d = llvm_intrinsic["llvm.x86.ssse3.pshuf.b.128", SIMD[DType.uint8, 16]](w.slice[16](), f.pick()) & 15
        var x2 = llvm_intrinsic["llvm.x86.ssse3.pmadd.ub.sw.128", SIMD[DType.int16, 8]](
            d, bitcast[DType.int8, 16](SIMD[DType.uint16, 8](10 | 1 << 8)))
        var x4 = llvm_intrinsic["llvm.x86.sse2.pmadd.wd", SIMD[DType.int32, 4]](
            x2, bitcast[DType.int16, 8](SIMD[DType.uint32, 4](100 | 1 << 16)))
        var x5 = llvm_intrinsic["llvm.x86.sse41.packusdw", SIMD[DType.int16, 8]](x4, x4)
        var x8 = llvm_intrinsic["llvm.x86.sse2.pmadd.wd", SIMD[DType.int32, 4]](
            x5, bitcast[DType.int16, 8](SIMD[DType.uint32, 4](10000 | 1 << 16)))
        comptime if kind == NameNumber[0].PRE:
            # 16 digits, the first 8 in the lower half
            var v = bitcast[DType.uint64, 2](x8)[0]
            return (v & 0xFFFF_FFFF) * 100_000_000 + (v >> 32)
        else:
            return UInt64(bitcast[DType.uint32, 4](x8)[0])

    @always_inline
    def _new_name(mut self, hash: UInt32, parent: UInt32, off: UInt32, size: UInt32, kind: UInt8) -> Bool:
        """Bind the id next_n to a new name, for which _spell_in has made sure
        that there is room. False if there may be such a name already."""
        var id = self.st[].nm[].add(Name(hash, parent, off, size, kind))
        if id == NONE:
            return False
        self.name_map.unsafe_set(Int(self.next_n), id)
        self._next_name()
        return True

    @always_inline
    def _next_name(mut self):
        self.next_n += 1
        self.in_text += self.in_one
        if self.next_n == self.in_ten:
            if self.next_n % 100 == 0:
                # in_of is wrong now, so _spell_in comes next
                return
            self.in_ten += 10
            self.in_text += self.in_carry
        self.in_of = self.next_n

    @always_inline
    def _name_line(mut self, line: BytePtr) -> Int:
        """Read the name line at `line`, and return its length, or 0 for one
        that is not of the most usual form, or is wrong, or needs more room.
        _name_lines reads some of these."""
        comptime if Self.PAR:
            # the first name of a chunk is not read here
            if not self.tn.defined or self.next_n >= 1 << 29:
                return 0
        if self.in_of != self.next_n:
            self._spell_in()
        var x = line.unsafe_load[width=32]() ^ self.in_text
        var bad = Bytes32(0)
        var n = 0
        if _none_under(x, self.str_mask):
            var s = line.unsafe_offset(self.in_len + 20)
            var pre = self._name_number[0](s, n, bad)
            if not _none(bad) or pre >= self.next_n:
                return 0
            s = s.unsafe_offset(n + 8)
            n = 0
            while True:
                # up to a quote, a backslash, or a byte that is no printable
                # ASCII character
                var v = s.unsafe_offset(n).unsafe_load[width=32]()
                var ends = pack_bits[.uint32](
                    v.eq(Bytes32(_QUOTE)) | v.eq(Bytes32(_BSLASH)) | bitcast[DType.int8, 32](v).lt(SIMD[DType.int8, 32](32)))
                if ends != 0:
                    n += Int(count_trailing_zeros(ends))
                    break
                n += 32
                if n > 256:
                    return 0
            if s.unsafe_offset(n).unsafe_bitcast[UInt32]()[] != _pat32['"}}\n']() or n == 0:
                return 0
            comptime if Self.PAR:
                var off = len(self.c_name_bytes)
                # n is up to 288, and 32 bytes at a time are copied
                if off + 320 > self.c_name_bytes.capacity():
                    self.c_name_bytes.reserve(2 * off + 4096)
                var to = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=Int(self.c_name_bytes.unsafe_ptr()) + off)
                for i in range(0, n, 32):
                    to.unsafe_offset(i).unsafe_store(s.unsafe_offset(i).unsafe_load[width=32]())
                self.c_name_bytes.resize(unsafe_uninit_length=off + n)
                self.c_names.append(RawName(UInt32(pre), UInt32(n), UInt64(off)))
                self._next_name()
                return Int(s) - Int(line) + n + 4
            var parent = self.name_map.unsafe_get(Int(pre))
            if parent == NONE:
                return 0
            ref nm = self.st[].nm[]
            var hash = str_hash[True](nm.recs.unsafe_get(Int(parent)).hash, s, n)
            var off = len(nm.n_bytes)
            # they stay out of n_bytes if it is no new name
            if not nm.put_bytes(s, n) or not self._new_name(hash, parent, UInt32(off), UInt32(n), N_STR):
                return 0
            nm.n_bytes.resize(unsafe_uninit_length=off + n)
            return Int(s) - Int(line) + n + 4
        if not _none_under(x ^ self.in_num, self.num_mask):
            return 0
        var s = line.unsafe_offset(self.in_len + 18)
        var v = self._name_number[1](s, n, bad)
        s = s.unsafe_offset(n + 7)
        var pre = self._name_number[2](s, n, bad)
        if not _none(bad) or pre >= self.next_n:
            return 0
        comptime if Self.PAR:
            self.c_names.append(RawName(UInt32(pre), NONE, v))
            self._next_name()
            return Int(s) - Int(line) + n + 3
        var parent = self.name_map.unsafe_get(Int(pre))
        if parent == NONE:
            return 0
        var hash = num_hash(self.st[].nm[].recs.unsafe_get(Int(parent)).hash, v)
        if not self._new_name(hash, parent, UInt32(v & 0xFFFF_FFFF), UInt32(v >> 32), N_NUM):
            return 0
        return Int(s) - Int(line) + n + 3

    @no_inline
    def _name_lines(mut self, start: Int) raises -> Int:
        """Read the run of name lines at `start` in format 3.2, and return
        where it ends. Any line that is not of the usual form, or that is
        wrong, ends the run."""
        var p = self.p
        var pos = start
        var first = self.next_n
        var tab = Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=Int(self.digit_tab.unsafe_ptr()))
        while pos + 256 <= self.size and _sep['{"in":'](p, pos):
            var a = UInt64(0)
            var b = UInt64(0)
            var nd = _nondigits32(p, pos + 6)
            var n = Int(count_trailing_zeros(nd))
            var q = pos + 6 + n
            if _is16[',"str":{"pre":'](p, q):
                var m = Int(count_trailing_zeros(nd >> UInt64((n + 14) & 63)))
                var r = q + 14 + m
                if not _sep[',"str":"'](p, r):
                    break
                if not _two_nums(p, tab, q, n, r, m, a, b):
                    # the parent 0 is common
                    if m != 1 or p[unsafe_offset=r - 1] != 48 or not _short_num(p, pos + 6, n, a):
                        break
                    b = 0
                if a != self.next_n or b >= UInt64(len(self.name_map)):
                    break
                r += 8
                var e = r
                var high = UInt32(0)
                while e + 256 <= self.size:
                    # up to a quote, a backslash or a control character
                    var v = p.unsafe_offset(e).unsafe_load[width=32]()
                    var ends = pack_bits[.uint32](v.eq(Bytes32(_QUOTE)) | v.eq(Bytes32(_BSLASH)) | v.lt(Bytes32(32)))
                    var top = pack_bits[.uint32](v.ge(Bytes32(0x80)))
                    if ends != 0:
                        high |= top & (ends ^ (ends - 1))
                        e += Int(count_trailing_zeros(ends))
                        break
                    high |= top
                    e += 32
                if not _sep['"}}\n'](p, e):
                    break
                if high != 0 and not utf8_valid(Span[UInt8, ImmUntrackedOrigin](unsafe_ptr=p.unsafe_offset(r), length=e - r)):
                    break
                var parent = self.name_map.unsafe_get(Int(b))
                if parent == NONE:
                    break
                self._add_name(self.st[].name_str(parent, p, r, e - r))
                pos = e + 4
            elif _is16[',"num":{"i":'](p, q):
                var i = q + 12
                nd = _nondigits32(p, i)
                var k = Int(count_trailing_zeros(nd))
                var m = Int(count_trailing_zeros(nd >> UInt64((k + 7) & 63)))
                var r = i + k + 7 + m
                var v = UInt64(0)
                if k == 0 or k > 15 or _bad_lead(p, i, k):
                    break
                v = _run_value(p, i, k)
                if not _sep[',"pre":'](p, i + k) or not _sep['}}\n'](p, r):
                    break
                if not _two_nums(p, tab, q, n, r, m, a, b):
                    break
                if a != self.next_n or b >= UInt64(len(self.name_map)):
                    break
                var parent = self.name_map.unsafe_get(Int(b))
                if parent == NONE:
                    break
                self._add_name(self.st[].name_num(parent, v))
                pos = r + 3
            else:
                break
        var n = Int(self.next_n - first)
        self.line_no += n
        self.lines += n
        self.fast_lines += n
        return pos

    @always_inline
    def _add_name(mut self, name: UInt32):
        """Bind the next name id. A free place in the table exists for it or
        is made."""
        var i = Int(self.next_n)
        if i >= len(self.name_map):
            self.name_map.resize(max(i + 1, len(self.name_map) * 2), NONE)
        self.name_map.unsafe_set(i, name)
        self.next_n += 1

    @no_inline
    def _binder_line(self, pos: Int, next: Int, text: SIMD[DType.uint8, 32]) -> Int:
        """Read the lam or forallE line at pos into node `next`, whose id is
        the one in text. Returns where the line ends, or 0."""
        var p = self.p
        var len = self.id_len
        comptime PI = _pat64['{"forall']()
        comptime LAM = _pat64['{"ie":']()
        var kind: UInt32
        var a = UInt64(0)
        var b = UInt64(0)
        var w = _load_u64(p, pos)
        var q = pos + 26
        if (w & 0xFFFF_FFFF_FFFF) == LAM:
            kind = E_LAM
            q = pos + 6 + len
            # its id is where text has it, one byte on
            if (
                not _same_under(p, pos + len - 10, text, self.lam_mask) or not _sep[',"lam":{'](p, q)
                or not _sep['"binderI'](p, q + 8) or not _sep['rInfo":"'](p, q + 14)
            ):
                return 0
            q += 22
        elif w == PI:
            kind = E_PI
            if (
                not _sep['E":{"bin'](p, pos + 8) or not _sep['derInfo"'](p, pos + 16)
                or not _sep['rInfo":"'](p, pos + 18)
            ):
                return 0
        else:
            return 0
        var tab = Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=Int(self.digit_tab.unsafe_ptr()))
        var n = _binder_info_len(p, q)
        if n == 0 or not _sep[',"body":'](p, q + n):
            return 0
        q += n + 8
        var nd = ~_digit_mask(p, q)
        n = Int(count_trailing_zeros(nd))
        var body = q
        var ln = n
        q += n
        if n > 9 or not _sep[',"name":'](p, q):
            return 0
        q += 8
        nd = nd >> UInt64(n + 8)
        n = Int(count_trailing_zeros(nd))
        var name = UInt64(0)
        if not _short_num(p, q, n, name) or name >= self.next_n:
            return 0
        q += n
        if not _sep[',"type":'](p, q):
            return 0
        q += 8
        n = Int(count_trailing_zeros(nd >> UInt64(n + 8)))
        if not _two_nums(p, tab, q + n, n, body + ln, ln, a, b) and not _long_nums(p, tab, q, n, body, ln, a, b):
            return 0
        q += n
        if kind == E_LAM:
            if not _sep['}}\n'](p, q):
                return 0
            q += 3
        else:
            if not self._line_ends(q, text):
                return 0
            q += 9 + len
        if max(a, b) >= UInt64(next):
            return 0
        ref st = self.st[]
        if kind == E_LAM:
            put_loaded[E_LAM](node_ptr(), st.masks, node_id(next), UInt64(node_id(Int(a))), UInt64(node_id(Int(b))))
        else:
            put_loaded[E_PI](node_ptr(), st.masks, node_id(next), UInt64(node_id(Int(a))), UInt64(node_id(Int(b))))
        self.keys.pair(node_id(next), node_id(Int(a)), node_id(Int(b)))
        return q

    @always_inline
    def _not_eol(mut self, q: Int) -> Bool:
        """False, recording the line end, if q is just before a newline or
        at the end of the file."""
        if q < 0 or (q < self.size and self.p[unsafe_offset=q] != 10):
            return True
        self.line_end = q
        return False

    def _fast_ids(mut self, pos: Int, end: Int, mut out: List[UInt64]) -> Int:
        """Parse `[n,n,...]` at pos into out. Returns the position after
        the closing bracket, or -1."""
        var p = self.p
        out.clear()
        var q = _lit["["](p, pos, end, self.size)
        if q < 0:
            return -1
        var r = _lit["]"](p, q, end, self.size)
        if r >= 0:
            return r
        while True:
            var u = _uint(p, q, end, self.size)
            if u.pos < 0:
                return -1
            out.append(u.value)
            r = _lit[","](p, u.pos, end, self.size)
            if r < 0:
                return _lit["]"](p, u.pos, end, self.size)
            q = r

    def _raw_decl(mut self, kind: UInt8, name: UInt64, lps: List[UInt64], ty: UInt64) raises -> Decl:
        var n = self._name(name)
        var d = Decl.blank(kind, n)
        d.lparams_off = UInt32(len(self.env.ids))
        for i in range(len(lps)):
            self.env.ids.append(self._name(lps[i]))
        d.lparams_len = UInt32(len(lps))
        d.type = self._expr(ty)
        return d

    def _raw_all(mut self, mut d: Decl, all: List[UInt64]) raises:
        d.all_off = UInt32(len(self.env.ids))
        for i in range(len(all)):
            self.env.ids.append(self._name(all[i]))
        d.all_len = UInt32(len(all))

    def _fast_decl(mut self, s: Int, end: Int) raises -> Bool:
        var all = self.fd_all^
        self.fd_all = List[UInt64]()
        var lps = self.fd_lps^
        self.fd_lps = List[UInt64]()
        var r = self._fast_decl_in(s, end, all, lps)
        self.fd_all = all^
        self.fd_lps = lps^
        return r

    def _fast_decl_in(mut self, s: Int, end: Int, mut all: List[UInt64], mut lps: List[UInt64]) raises -> Bool:
        """_fast_decl with reused buffers."""
        var p = self.p
        var z = self.size
        all.clear()
        lps.clear()
        var q = _lit['{"thm":{"all":'](p, s, end, z)
        if q >= 0:
            q = self._fast_ids(q, end, all)
            q = _lit[',"levelParams":'](p, q, end, z)
            q = self._fast_ids(q, end, lps)
            q = _lit[',"name":'](p, q, end, z)
            var n = _uint(p, q, end, z)
            q = _lit[',"type":'](p, n.pos, end, z)
            var t = _uint(p, q, end, z)
            q = _lit[',"value":'](p, t.pos, end, z)
            var v = _uint(p, q, end, z)
            if v.pos < 0 or self._not_eol(_lit["}}"](p, v.pos, end, z)):
                return False
            var d = self._raw_decl(D_THM, n.value, lps, t.value)
            d.value = self._expr(v.value)
            self._raw_all(d, all)
            self._add_decl(d)
            return True
        q = _lit['{"def":{"all":'](p, s, end, z)
        if q >= 0:
            q = self._fast_ids(q, end, all)
            q = _lit[',"hints":'](p, q, end, z)
            var hint = HINT_OPAQUE
            var height = UInt64(0)
            var r = _lit['"abbrev"'](p, q, end, z)
            if r >= 0:
                hint = HINT_ABBREV
            else:
                r = _lit['"opaque"'](p, q, end, z)
                if r < 0:
                    r = _lit['{"regular":'](p, q, end, z)
                    var h = _uint(p, r, end, z)
                    r = _lit["}"](p, h.pos, end, z)
                    if r < 0 or h.value > 0xFFFF_FFFF:
                        return False
                    hint = HINT_REGULAR
                    height = h.value
            q = _lit[',"levelParams":'](p, r, end, z)
            q = self._fast_ids(q, end, lps)
            q = _lit[',"name":'](p, q, end, z)
            var n = _uint(p, q, end, z)
            q = _lit[',"safety":"'](p, n.pos, end, z)
            var safety = SAFE
            r = _lit['safe"'](p, q, end, z)
            if r < 0:
                safety = UNSAFE
                r = _lit['unsafe"'](p, q, end, z)
                if r < 0:
                    safety = PARTIAL
                    r = _lit['partial"'](p, q, end, z)
            q = _lit[',"type":'](p, r, end, z)
            var t = _uint(p, q, end, z)
            q = _lit[',"value":'](p, t.pos, end, z)
            var v = _uint(p, q, end, z)
            if v.pos < 0 or self._not_eol(_lit["}}"](p, v.pos, end, z)):
                return False
            var d = self._raw_decl(D_DEF, n.value, lps, t.value)
            d.value = self._expr(v.value)
            d.hint = hint
            d.height = UInt32(height)
            d.safety = safety
            self._raw_all(d, all)
            self._add_decl(d)
            return True
        return False

    def _binder_info(self, pos: Int, end: Int) -> Int:
        var q = _lit['default"'](self.p, pos, end, self.size)
        if q >= 0:
            return q
        q = _lit['implicit"'](self.p, pos, end, self.size)
        if q >= 0:
            return q
        q = _lit['instImplicit"'](self.p, pos, end, self.size)
        if q >= 0:
            return q
        return _lit['strictImplicit"'](self.p, pos, end, self.size)

    @inline(.never)
    def _fast(mut self, s: Int, end: Int) raises -> Bool:
        var p = self.p
        if s + 8 > self.size or p[unsafe_offset=s] != 123 or p[unsafe_offset=s + 1] != _QUOTE:
            return False
        var c = p[unsafe_offset=s + 2]
        if c == 97:  # a: app
            var q = _lit['{"app":{"arg":'](p, s, end, self.size)
            var a = _uint(p, q, end, self.size)
            q = _lit[',"fn":'](p, a.pos, end, self.size)
            var f = _uint(p, q, end, self.size)
            q = _lit['},"ie":'](p, f.pos, end, self.size)
            var i = _uint(p, q, end, self.size)
            if i.pos < 0 or self._not_eol(_lit["}"](p, i.pos, end, self.size)):
                return False
            self._on_app(i.value, f.value, a.value)
            return True
        if c == 105:  # i: ie / in / il
            var q = _lit['{"ie":'](p, s, end, self.size)
            if q >= 0:
                var i = _uint(p, q, end, self.size)
                if i.pos < 0:
                    return False
                var r = _lit[',"lam":{"binderInfo":"'](p, i.pos, end, self.size)
                if r >= 0:
                    return self._fast_binder(r, end, i.value, E_LAM)
                r = _lit[',"letE":{"body":'](p, i.pos, end, self.size)
                if r >= 0:
                    var b = _uint(p, r, end, self.size)
                    r = _lit[',"name":'](p, b.pos, end, self.size)
                    var n = _uint(p, r, end, self.size)
                    r = _lit[',"nondep":'](p, n.pos, end, self.size)
                    var r2 = _lit["false"](p, r, end, self.size)
                    var nondep = False
                    if r2 < 0:
                        r2 = _lit["true"](p, r, end, self.size)
                        nondep = True
                    r = _lit[',"type":'](p, r2, end, self.size)
                    var t = _uint(p, r, end, self.size)
                    r = _lit[',"value":'](p, t.pos, end, self.size)
                    var v = _uint(p, r, end, self.size)
                    if v.pos < 0 or self._not_eol(_lit["}}"](p, v.pos, end, self.size)):
                        return False
                    self._on_let(i.value, n.value, t.value, v.value, b.value, nondep)
                    return True
                r = _lit[',"proj":{"idx":'](p, i.pos, end, self.size)
                if r >= 0:
                    var k = _uint(p, r, end, self.size)
                    r = _lit[',"struct":'](p, k.pos, end, self.size)
                    var st = _uint(p, r, end, self.size)
                    r = _lit[',"typeName":'](p, st.pos, end, self.size)
                    var tn = _uint(p, r, end, self.size)
                    if tn.pos < 0 or self._not_eol(_lit["}}"](p, tn.pos, end, self.size)):
                        return False
                    self._on_proj(i.value, tn.value, k.value, st.value)
                    return True
                r = _lit[',"sort":'](p, i.pos, end, self.size)
                if r >= 0:
                    var l = _uint(p, r, end, self.size)
                    if l.pos < 0 or self._not_eol(_lit["}"](p, l.pos, end, self.size)):
                        return False
                    self._on_sort(i.value, l.value)
                    return True
                return False
            q = _lit['{"in":'](p, s, end, self.size)
            if q >= 0:
                var i = _uint(p, q, end, self.size)
                if i.pos < 0:
                    return False
                var r = _lit[',"str":{"pre":'](p, i.pos, end, self.size)
                if r >= 0:
                    var pre = _uint(p, r, end, self.size)
                    r = _lit[',"str":"'](p, pre.pos, end, self.size)
                    if r < 0:
                        return False
                    var j = r
                    var high = False
                    while j < end:
                        var b = p[unsafe_offset=j]
                        if b == _QUOTE or b == _BSLASH or b < 32:
                            break
                        if b >= 0x80:
                            high = True
                        j += 1
                    if j >= end or p[unsafe_offset=j] != _QUOTE:
                        return False
                    if self._not_eol(_lit["}}"](p, j + 1, end, self.size)):
                        return False
                    if high and not utf8_valid(Span[UInt8, ImmUntrackedOrigin](unsafe_ptr=p.unsafe_offset(r), length=j - r)):
                        return False
                    self._on_name_str(i.value, pre.value, p, r, j - r)
                    return True
                r = _lit[',"num":{"i":'](p, i.pos, end, self.size)
                if r >= 0:
                    var k = _uint(p, r, end, self.size)
                    r = _lit[',"pre":'](p, k.pos, end, self.size)
                    var pre = _uint(p, r, end, self.size)
                    if pre.pos < 0 or self._not_eol(_lit["}}"](p, pre.pos, end, self.size)):
                        return False
                    self._on_name_num(i.value, pre.value, k.value)
                    return True
                return False
            q = _lit['{"il":'](p, s, end, self.size)
            if q >= 0:
                var i = _uint(p, q, end, self.size)
                if i.pos < 0:
                    return False
                var r = _lit[',"succ":'](p, i.pos, end, self.size)
                if r >= 0:
                    var a = _uint(p, r, end, self.size)
                    if a.pos < 0 or self._not_eol(_lit["}"](p, a.pos, end, self.size)):
                        return False
                    self._on_level(i.value, L_SUCC, a.value, 0)
                    return True
                r = _lit[',"param":'](p, i.pos, end, self.size)
                if r >= 0:
                    var a = _uint(p, r, end, self.size)
                    if a.pos < 0 or self._not_eol(_lit["}"](p, a.pos, end, self.size)):
                        return False
                    self._on_level(i.value, L_PARAM, a.value, 0)
                    return True
                var kind = L_MAX
                r = _lit[',"max":['](p, i.pos, end, self.size)
                if r < 0:
                    kind = L_IMAX
                    r = _lit[',"imax":['](p, i.pos, end, self.size)
                if r < 0:
                    return False
                var a = _uint(p, r, end, self.size)
                r = _lit[","](p, a.pos, end, self.size)
                var b = _uint(p, r, end, self.size)
                if b.pos < 0 or self._not_eol(_lit["]}"](p, b.pos, end, self.size)):
                    return False
                self._on_level(i.value, kind, a.value, b.value)
                return True
            return False
        if c == 102:  # f: forallE
            var q = _lit['{"forallE":{"binderInfo":"'](p, s, end, self.size)
            if q < 0:
                return False
            return self._fast_binder_pi(q, end)
        if c == 99:  # c: const
            var q = _lit['{"const":{"name":'](p, s, end, self.size)
            var n = _uint(p, q, end, self.size)
            q = _lit[',"us":['](p, n.pos, end, self.size)
            if q < 0:
                return False
            self.ids.clear()
            if _lit["]"](p, q, end, self.size) < 0:
                while True:
                    var u = _uint(p, q, end, self.size)
                    if u.pos < 0 or u.value > 0xFFFF_FFFF:
                        return False
                    self.ids.append(UInt32(u.value))
                    var r = _lit[","](p, u.pos, end, self.size)
                    if r < 0:
                        q = u.pos
                        break
                    q = r
            q = _lit[']},"ie":'](p, q, end, self.size)
            var i = _uint(p, q, end, self.size)
            if i.pos < 0 or self._not_eol(_lit["}"](p, i.pos, end, self.size)):
                return False
            self._on_const(i.value, n.value)
            return True
        if c == 116 or c == 100:  # t / d: thm, def
            return self._fast_decl(s, end)
        if c == 98:  # b: bvar
            var q = _lit['{"bvar":'](p, s, end, self.size)
            var k = _uint(p, q, end, self.size)
            q = _lit[',"ie":'](p, k.pos, end, self.size)
            var i = _uint(p, q, end, self.size)
            if i.pos < 0 or self._not_eol(_lit["}"](p, i.pos, end, self.size)):
                return False
            self._on_bvar(i.value, k.value)
            return True
        return False

    @always_inline
    def _fast_binder(mut self, pos: Int, end: Int, id: UInt64, kind: UInt32) raises -> Bool:
        var p = self.p
        var q = self._binder_info(pos, end)
        q = _lit[',"body":'](p, q, end, self.size)
        var b = _uint(p, q, end, self.size)
        q = _lit[',"name":'](p, b.pos, end, self.size)
        var n = _uint(p, q, end, self.size)
        q = _lit[',"type":'](p, n.pos, end, self.size)
        var t = _uint(p, q, end, self.size)
        if t.pos < 0 or self._not_eol(_lit["}}"](p, t.pos, end, self.size)):
            return False
        self._on_binder(id, kind, n.value, t.value, b.value)
        return True

    @always_inline
    def _fast_binder_pi(mut self, pos: Int, end: Int) raises -> Bool:
        var p = self.p
        var q = self._binder_info(pos, end)
        q = _lit[',"body":'](p, q, end, self.size)
        var b = _uint(p, q, end, self.size)
        q = _lit[',"name":'](p, b.pos, end, self.size)
        var n = _uint(p, q, end, self.size)
        q = _lit[',"type":'](p, n.pos, end, self.size)
        var t = _uint(p, q, end, self.size)
        q = _lit['},"ie":'](p, t.pos, end, self.size)
        var i = _uint(p, q, end, self.size)
        if i.pos < 0 or self._not_eol(_lit["}"](p, i.pos, end, self.size)):
            return False
        self._on_binder(i.value, E_PI, n.value, t.value, b.value)
        return True

    # ------------------------------------------------------------------
    # slow path: strict JSON, any key order

    @inline(.never)
    def _u(self, tok: Int) raises -> UInt64:
        """A numeric field that is not an id, UInt64.MAX if it is wider."""
        var over = False
        var v = self._num(tok, over)
        return UInt64.MAX if over else v

    @inline(.never)
    def _uid(mut self, tok: Int) raises -> UInt64:
        """An id field. The reference keys ids by any natural number: one
        above max_id gets a slot above it (see big)."""
        var over = False
        var v = self._num(tok, over)
        if not over and v <= self.max_id:
            return v
        comptime if Self.PAR:
            _fallback()
        # the slow path reads the rest of the file from now on (run())
        self.big_mode = True
        var key = self.doc.digits(tok)
        var k = self.big.get(key)
        if k:
            return self.max_id + 1 + k.value()
        var n = UInt64(len(self.big))
        self.big[key] = n
        self.big_keys.append(key)
        return self.max_id + 1 + n

    def _req_id(mut self, obj: Int, key: StaticString) raises -> UInt64:
        return self._uid(self._req(obj, key))

    @inline(.never)
    def _name_num(mut self, tok: Int) raises -> UInt64:
        """The `i` of a Name.num: from BIG_NUM up, stored by its digits."""
        var over = False
        var v = self._num(tok, over)
        if not over and v < BIG_NUM:
            return v
        comptime if Self.PAR:
            _fallback()
        return self.st[].nm[].big_num(self.doc.digits(tok))

    @inline(.never)
    def _num(self, tok: Int, mut over: Bool) raises -> UInt64:
        """An integer field, matched as the reference's `.num (n : Nat)`.
        Lean's parser keeps a number as a mantissa and a decimal exponent
        without normalizing: `1.5e1` is 15, but `0.0` and `10e-1` are
        not natural numbers, and `-0` is 0."""
        var d = Pointer(to=self.doc)
        if d[].kind(tok) != 4:
            raise Error("invalid field: expected an integer")
        var p = self.p
        var s = d[].start(tok)
        var e = d[].end(tok)
        var neg = p[unsafe_offset=s] == 45
        if neg:
            s += 1
        var w = s
        while w < e and _digit(p[unsafe_offset=w]):
            w += 1
        if w == e and not neg and e - s <= 19:
            # plain digits, which JsonDoc checked: no overflow possible
            var v = UInt64(0)
            for i in range(s, e):
                v = v * 10 + UInt64(p[unsafe_offset=i] - 48)
            return v
        var f0 = w
        var f1 = w
        if w < e and p[unsafe_offset=w] == 46:
            f0 = w + 1
            f1 = f0
            while f1 < e and _digit(p[unsafe_offset=f1]):
                f1 += 1
        var decimals = f1 - f0
        var shift = 0
        var x = f1
        if x < e:
            x += 1
            var eneg = p[unsafe_offset=x] == 45
            if eneg or p[unsafe_offset=x] == 43:
                x += 1
            while x < e and p[unsafe_offset=x] == 48:
                x += 1
            var n = 0
            while x < e:
                n = min(n * 10 + Int(p[unsafe_offset=x]) - 48, 1_000_000)
                x += 1
            if eneg:
                if n > 0:
                    raise Error("invalid field: not a natural number")
            else:
                shift = n
        if shift < decimals:
            raise Error("invalid field: not a natural number")
        if neg:
            for i in range(s, f1):
                var c = p[unsafe_offset=i]
                if c != 46 and c != 48:
                    raise Error("invalid field: negative integer")
        # the mantissa's digits, then shift - decimals zeros
        var v = UInt64(0)
        var zeros = shift - decimals
        var digits = 0
        for i in range(s, f1):
            if i == w:
                continue
            var c = UInt64(p[unsafe_offset=i]) - 48
            if digits == 0 and c == 0:
                continue
            digits += 1
            if digits > 20 or v > (UInt64.MAX - c) // 10:
                over = True
                return 0
            v = v * 10 + c
        if v != 0:
            for _ in range(zeros):
                if v > UInt64.MAX // 10:
                    over = True
                    return 0
                v *= 10
        return v

    def _req(self, obj: Int, key: StaticString) raises -> Int:
        var v = self.doc.field(obj, key)
        if v < 0:
            raise Error(String("invalid record: missing ") + String(key))
        return v

    def _req_u(self, obj: Int, key: StaticString) raises -> UInt64:
        return self._u(self._req(obj, key))

    def _req_bool(self, obj: Int, key: StaticString) raises -> Bool:
        return self.doc.boolean(self._req(obj, key))

    def _str_is(self, tok: Int, s: StaticString) -> Bool:
        if not self.doc.is_string(tok):
            return False
        if not self.doc.escaped(tok):
            return self.doc.key_is(tok, s)
        var sp = self.doc.string_span(tok)
        var text = List[UInt8]()
        try:
            unescape(self.p, sp[0], sp[1], text, self.v32)
        except:
            return False
        return Span(text) == s.as_bytes()

    def _id_array(mut self, tok: Int, is_level: Bool) raises -> List[UInt32]:
        """An array of name ids (or level ids), resolved."""
        if self.doc.kind(tok) != 2:
            raise Error("invalid field: expected an array")
        var out = List[UInt32](capacity=8)
        var e = self.doc.array_first(tok)
        while e >= 0:
            var v = self._uid(e)
            out.append(self._level(v) if is_level else self._name(v))
            e = self.doc.array_next(tok, e)
        return out^

    def _slow(mut self, s: Int, end: Int) raises:
        self.doc.parse(self.p, s, end)
        if self.doc.kind(0) != T_OBJ:
            raise Error("Unknown export object")
        var nkeys = self.doc.num_fields(0)
        if nkeys == 2:
            var v = self.doc.field(0, "ie")
            if v >= 0:
                self._slow_expr(self._uid(v))
                return
            v = self.doc.field(0, "in")
            if v >= 0:
                self._slow_name(self._uid(v))
                return
            v = self.doc.field(0, "il")
            if v >= 0:
                self._slow_level(self._uid(v))
                return
        elif nkeys == 1:
            var v = self.doc.field(0, "axiom")
            if v >= 0:
                return self._decl_axiom(v)
            v = self.doc.field(0, "def")
            if v >= 0:
                return self._decl_def(v)
            v = self.doc.field(0, "thm")
            if v >= 0:
                return self._decl_thm(v)
            v = self.doc.field(0, "opaque")
            if v >= 0:
                return self._decl_opaque(v)
            v = self.doc.field(0, "quot")
            if v >= 0:
                return self._decl_quot(v)
            v = self.doc.field(0, "inductive")
            if v >= 0:
                return self._decl_inductive(v)
        raise Error("Unknown export object")

    def _obj(self, tok: Int, keys: Int) raises -> Int:
        """The object `tok`, which has `keys` keys. Format 3.1 allows more."""
        if self.doc.kind(tok) != T_OBJ:
            raise Error("invalid record: expected an object")
        if self.v32 and self.doc.num_fields(tok) != keys:
            raise Error("invalid record: unknown or missing key")
        return tok

    def _slow_name(mut self, id: UInt64) raises:
        var v = self.doc.field(0, "str")
        if v >= 0:
            var o = self._obj(v, 2)
            var pre = self._req_id(o, "pre")
            var st = self._req(o, "str")
            if not self.doc.is_string(st):
                raise Error("invalid Name.str")
            var sp = self.doc.string_span(st)
            unescape(self.p, sp[0], sp[1], self.scratch, self.v32)
            var bp = BytePtr(unsafe_from_address=Int(self.scratch.unsafe_ptr()))
            self._on_name_str(id, pre, bp, 0, len(self.scratch))
            _ = self.scratch[0] if len(self.scratch) > 0 else UInt8(0)
            return
        v = self.doc.field(0, "num")
        if v >= 0:
            var o = self._obj(v, 2)
            var pre = self._req_id(o, "pre")
            self._on_name_num(id, pre, self._name_num(self._req(o, "i")))
            return
        raise Error("Unknown export object")

    def _slow_level(mut self, id: UInt64) raises:
        var v = self.doc.field(0, "succ")
        if v >= 0:
            return self._on_level(id, L_SUCC, self._uid(v), 0)
        v = self.doc.field(0, "param")
        if v >= 0:
            return self._on_level(id, L_PARAM, self._uid(v), 0)
        var kind = L_MAX
        v = self.doc.field(0, "max")
        if v < 0:
            kind = L_IMAX
            v = self.doc.field(0, "imax")
        if v < 0:
            raise Error("Unknown export object")
        if self.doc.kind(v) != 2 or self.doc.array_len(v) != 2:
            raise Error("invalid Level.max")
        var a = self.doc.array_first(v)
        var b = self.doc.array_next(v, a)
        var la = self._uid(a)
        self._on_level(id, kind, la, self._uid(b))

    def _binder_info_ok(self, o: Int) raises:
        var bi = self._req(o, "binderInfo")
        if not (
            self._str_is(bi, "default") or self._str_is(bi, "implicit")
            or self._str_is(bi, "instImplicit") or self._str_is(bi, "strictImplicit")
        ):
            raise Error("Invalid binder info")

    def _slow_expr(mut self, id: UInt64) raises:
        var v = self.doc.field(0, "app")
        if v >= 0:
            var o = self._obj(v, 2)
            return self._on_app(id, self._req_id(o, "fn"), self._req_id(o, "arg"))
        v = self.doc.field(0, "lam")
        if v < 0:
            v = self.doc.field(0, "forallE")
            if v >= 0:
                var o = self._obj(v, 4)
                self._binder_info_ok(o)
                return self._on_binder(id, E_PI, self._req_id(o, "name"), self._req_id(o, "type"), self._req_id(o, "body"))
        else:
            var o = self._obj(v, 4)
            self._binder_info_ok(o)
            return self._on_binder(id, E_LAM, self._req_id(o, "name"), self._req_id(o, "type"), self._req_id(o, "body"))
        v = self.doc.field(0, "const")
        if v >= 0:
            var o = self._obj(v, 2)
            var n = self._req_id(o, "name")
            var us = self._req(o, "us")
            if self.doc.kind(us) != 2:
                raise Error("Expr.const invalid")
            self.ids.clear()
            var e = self.doc.array_first(us)
            while e >= 0:
                var u = self._uid(e)
                if u > 0xFFFF_FFFF:
                    raise Error("Level not found " + String(u))
                self.ids.append(UInt32(u))
                e = self.doc.array_next(us, e)
            return self._on_const(id, n)
        v = self.doc.field(0, "bvar")
        if v >= 0:
            return self._on_bvar(id, self._u(v))
        v = self.doc.field(0, "sort")
        if v >= 0:
            return self._on_sort(id, self._uid(v))
        v = self.doc.field(0, "letE")
        if v >= 0:
            var o = self._obj(v, 5)
            var nondep = self._req_bool(o, "nondep")
            return self._on_let(
                id, self._req_id(o, "name"), self._req_id(o, "type"), self._req_id(o, "value"), self._req_id(o, "body"), nondep
            )
        v = self.doc.field(0, "proj")
        if v >= 0:
            var o = self._obj(v, 3)
            return self._on_proj(id, self._req_id(o, "typeName"), self._req_u(o, "idx"), self._req_id(o, "struct"))
        v = self.doc.field(0, "natVal")
        if v >= 0:
            return self._on_nat(id, v)
        v = self.doc.field(0, "strVal")
        if v >= 0:
            if not self.doc.is_string(v):
                raise Error("Expr.lit strVal invalid")
            var sp = self.doc.string_span(v)
            unescape(self.p, sp[0], sp[1], self.scratch, self.v32)
            self._on_str(id, E_STR)
            return
        if self.v32:
            v = self.doc.field(0, "byteArrayVal")
            if v >= 0:
                self._hex_bytes(v)
                self._on_str(id, E_BYTES)
                return
        v = self.doc.field(0, "mdata")
        if v >= 0:
            var o = self._obj(v, 2)
            var inner = self._req_id(o, "expr")
            var data = self._req(o, "data")
            if self.doc.kind(data) != T_OBJ:
                raise Error("Expr.mdata invalid")
            self._on_mdata(id, inner)
            return
        raise Error("Unknown export object")

    def _hex_bytes(mut self, tok: Int) raises:
        """Put the bytes that a string of lowercase hex digit pairs denotes
        in self.scratch."""
        if not self.doc.is_string(tok):
            raise Error("Expr.lit byteArrayVal invalid")
        var sp = self.doc.string_span(tok)
        unescape(self.p, sp[0], sp[1], self.scratch, self.v32)
        var n = len(self.scratch)
        if n % 2 != 0:
            raise Error("Expr.lit byteArrayVal invalid")
        for i in range(n):
            var c = self.scratch[i]
            var v: UInt8
            if 48 <= c and c <= 57:
                v = c - 48
            elif 97 <= c and c <= 102:
                v = c - 87
            else:
                raise Error("Expr.lit byteArrayVal invalid")
            if i % 2 == 0:
                self.scratch[i // 2] = v << 4
            else:
                self.scratch[i // 2] |= v
        self.scratch.resize(n // 2, 0)

    def _on_nat(mut self, id: UInt64, tok: Int) raises:
        if not self.doc.is_string(tok):
            raise Error("Expr.lit natVal invalid")
        var sp = self.doc.string_span(tok)
        var p = self.p
        var s = sp[0]
        var e = sp[1]
        if sp[2] or not self.v32:
            unescape(self.p, s, e, self.scratch)
            if not self.v32:
                _drop_separators(self.scratch)
            p = BytePtr(unsafe_from_address=Int(self.scratch.unsafe_ptr()))
            s = 0
            e = len(self.scratch)
        if s == e:
            raise Error("Expr.lit natVal invalid")
        # Accumulate base-10^9 chunks into 32-bit limbs, then pack to 64 bits.
        var limbs32 = List[UInt32](capacity=8)
        var i = s
        var first = (e - s) % 9
        if first == 0:
            first = 9
        while i < e:
            var chunk = UInt64(0)
            var take = first if i == s else 9
            var scale = UInt64(1)
            for k in range(take):
                var c = p[unsafe_offset=i + k]
                if c < 48 or c > 57:
                    raise Error("Expr.lit natVal invalid")
                chunk = chunk * 10 + UInt64(c - 48)
                scale *= 10
            i += take
            var carry = chunk
            for j in range(len(limbs32)):
                var t = UInt64(limbs32[j]) * scale + carry
                limbs32[j] = UInt32(t & 0xFFFF_FFFF)
                carry = t >> 32
            while carry > 0:
                limbs32.append(UInt32(carry & 0xFFFF_FFFF))
                carry >>= 32
        var limbs = List[UInt64]()
        var j = 0
        while j < len(limbs32):
            var lo = UInt64(limbs32[j])
            var hi = UInt64(limbs32[j + 1]) if j + 1 < len(limbs32) else UInt64(0)
            limbs.append(lo | (hi << 32))
            j += 2
        while len(limbs) > 0 and limbs[len(limbs) - 1] == 0:
            _ = limbs.pop()
        _ = len(self.scratch)
        self._on_nat_limbs(id, limbs)

    # ------------------------------------------------------------------
    # declarations

    def _common(mut self, o: Int, kind: UInt8) raises -> Decl:
        var name = self._name(self._req_id(o, "name"))
        var lps = self._id_array(self._req(o, "levelParams"), False)
        var d = Decl.blank(kind, name)
        var r = self.env.push_ids(lps)
        d.lparams_off = r[0]
        d.lparams_len = r[1]
        d.type = self._expr(self._req_id(o, "type"))
        return d

    def _all(mut self, o: Int, mut d: Decl) raises:
        var all = self._id_array(self._req(o, "all"), False)
        var r = self.env.push_ids(all)
        d.all_off = r[0]
        d.all_len = r[1]

    def _decl_axiom(mut self, v: Int) raises:
        var o = self._obj(v, 4)
        var d = self._common(o, D_AXIOM)
        d.safety = UNSAFE if self._req_bool(o, "isUnsafe") else SAFE
        self._add_decl(d)

    def _decl_def(mut self, v: Int) raises:
        var o = self._obj(v, 7)
        var d = self._common(o, D_DEF)
        d.value = self._expr(self._req_id(o, "value"))
        var h = self._req(o, "hints")
        if self._str_is(h, "opaque"):
            d.hint = HINT_OPAQUE
        elif self._str_is(h, "abbrev"):
            d.hint = HINT_ABBREV
        elif self.doc.kind(h) == T_OBJ:
            var r = self.doc.field(h, "regular")
            if r < 0 or (self.v32 and self.doc.num_fields(h) != 1):
                raise Error("defnInfo invalid")
            # the reference keeps `level.toUInt32`: the value modulo 2^32
            var over = False
            var height = self._num(r, over)
            if over:
                height = 0
                for c in self.doc.digits(r).as_bytes():
                    height = (height * 10 + UInt64(c - 48)) & 0xFFFF_FFFF
            d.hint = HINT_REGULAR
            d.height = UInt32(height & 0xFFFF_FFFF)
        else:
            raise Error("defnInfo invalid")
        var sf = self._req(o, "safety")
        if self._str_is(sf, "safe"):
            d.safety = SAFE
        elif self._str_is(sf, "unsafe"):
            d.safety = UNSAFE
        elif self._str_is(sf, "partial"):
            d.safety = PARTIAL
        else:
            raise Error("defnInfo invalid")
        self._all(o, d)
        self._add_decl(d)

    def _decl_thm(mut self, v: Int) raises:
        var o = self._obj(v, 5)
        var d = self._common(o, D_THM)
        d.value = self._expr(self._req_id(o, "value"))
        self._all(o, d)
        self._add_decl(d)

    def _decl_opaque(mut self, v: Int) raises:
        var o = self._obj(v, 6)
        var d = self._common(o, D_OPAQUE)
        d.value = self._expr(self._req_id(o, "value"))
        d.safety = UNSAFE if self._req_bool(o, "isUnsafe") else SAFE
        self._all(o, d)
        self._add_decl(d)

    def _decl_quot(mut self, v: Int) raises:
        var o = self._obj(v, 4)
        var d = self._common(o, D_QUOT)
        var k = self._req(o, "kind")
        if self._str_is(k, "type"):
            d.quot_kind = QUOT_TYPE
        elif self._str_is(k, "ctor"):
            d.quot_kind = QUOT_CTOR
        elif self._str_is(k, "lift"):
            d.quot_kind = QUOT_LIFT
        elif self._str_is(k, "ind"):
            d.quot_kind = QUOT_IND
        else:
            raise Error("quotInfo invalid")
        self._add_decl(d)

    def _small(self, o: Int, key: StaticString) raises -> UInt32:
        return _saturate(self._req_u(o, key))

    @always_inline
    def _name_at(self, mut c: Cursor) -> UInt32:
        var id = c.number()
        var name = NONE
        if id < UInt64(len(self.name_map)):
            name = self.name_map.unsafe_get(Int(id))
        c.need(name != NONE)
        return name

    @always_inline
    def _expr_at(self, mut c: Cursor) -> UInt32:
        var id = c.number()
        c.need(id < self.next_e)
        return UInt32(node_id(Int(id)) & 0xFFFF_FFFF)

    def _names_at(mut self, mut c: Cursor, end: BytePtr, mut off: UInt32, mut count: UInt32):
        """Put the rest of a list of names, after its bracket, into env.ids."""
        var first = len(self.env.ids)
        if c.p[] == 93:
            c.p = c.p.unsafe_offset(1)
        else:
            while True:
                self.env.ids.append(self._name_at(c))
                if not c.more(end):
                    break
        off = UInt32(first)
        count = UInt32(len(self.env.ids) - first)

    def _no_inductive(mut self, ids: Int, rules: Int) -> Int:
        """Take back what _inductive_line has put into the lists."""
        self.env.ids.shrink(ids)
        self.env.rules.shrink(rules)
        return 0

    def _inductive_line(mut self, pos: Int) raises -> Int:
        """_decl_inductive for a line of format 3.2 of the usual form. Returns
        where it ends, or 0 when nothing was read."""
        # no part of a line without a list has as many bytes
        var end = self.p.unsafe_offset(self.size - 1024)
        var c = Cursor(self.p.unsafe_offset(pos))
        if c.p >= end:
            return 0
        var ids = len(self.env.ids)
        var rules = len(self.env.rules)
        var block = self.env.num_blocks
        var parts = List[Decl]()
        c.text['{"inductive":{"ctors":[']()
        if c.p[] == 93:
            c.p = c.p.unsafe_offset(1)
        else:
            while True:
                var d = Decl.blank(D_CTOR, NONE)
                d.block = block
                c.text['{"cidx":']()
                d.n1 = c.small()
                c.text[',"induct":']()
                d.n0 = self._name_at(c)
                c.text[',"isUnsafe":']()
                d.safety = UNSAFE if c.truth() else SAFE
                c.text[',"levelParams":[']()
                self._names_at(c, end, d.lparams_off, d.lparams_len)
                c.text[',"name":']()
                d.name = self._name_at(c)
                c.text[',"numFields":']()
                d.n3 = c.small()
                c.text[',"numParams":']()
                d.n2 = c.small()
                c.text[',"type":']()
                d.type = self._expr_at(c)
                c.text['}']()
                parts.append(d^)
                if not c.more(end):
                    break
        if not c.ok():
            return self._no_inductive(ids, rules)
        c.text[',"recs":[']()
        if c.p[] == 93:
            c.p = c.p.unsafe_offset(1)
        else:
            while True:
                var d = Decl.blank(D_REC, NONE)
                d.block = block
                c.text['{"all":[']()
                self._names_at(c, end, d.all_off, d.all_len)
                c.text[',"isUnsafe":']()
                d.safety = UNSAFE if c.truth() else SAFE
                c.text[',"k":']()
                d.k = c.truth()
                c.text[',"levelParams":[']()
                self._names_at(c, end, d.lparams_off, d.lparams_len)
                c.text[',"name":']()
                d.name = self._name_at(c)
                c.text[',"numIndices":']()
                d.n1 = c.small()
                c.text[',"numMinors":']()
                d.n3 = c.small()
                c.text[',"numMotives":']()
                d.n2 = c.small()
                c.text[',"numParams":']()
                d.n0 = c.small()
                c.text[',"rules":[']()
                d.list_off = UInt32(len(self.env.rules) // 3)
                if c.p[] == 93:
                    c.p = c.p.unsafe_offset(1)
                else:
                    while True:
                        c.text['{"ctor":']()
                        self.env.rules.append(self._name_at(c))
                        c.text[',"nfields":']()
                        self.env.rules.append(c.small())
                        c.text[',"rhs":']()
                        self.env.rules.append(self._expr_at(c))
                        c.text['}']()
                        d.list_len += 1
                        if not c.more(end):
                            break
                c.text[',"type":']()
                d.type = self._expr_at(c)
                c.text['}']()
                parts.append(d^)
                if not c.more(end):
                    break
        if not c.ok():
            return self._no_inductive(ids, rules)
        c.text[',"types":[']()
        var types = len(parts)
        if c.p[] == 93:
            c.p = c.p.unsafe_offset(1)
        else:
            while True:
                var d = Decl.blank(D_INDUCT, NONE)
                d.block = block
                c.text['{"all":[']()
                self._names_at(c, end, d.all_off, d.all_len)
                c.text[',"ctors":[']()
                self._names_at(c, end, d.list_off, d.list_len)
                c.text[',"hasEta":']()
                d.has_eta = c.truth()
                c.text[',"hasLargeElim":']()
                d.large_elim = c.truth()
                c.text[',"hasProjections":']()
                d.has_proj = c.truth()
                c.text[',"isImpredicative":']()
                d.impredicative = c.truth()
                c.text[',"isK":']()
                d.k = c.truth()
                c.text[',"isRec":']()
                d.is_rec = c.truth()
                c.text[',"isUnsafe":']()
                d.safety = UNSAFE if c.truth() else SAFE
                c.text[',"levelParams":[']()
                self._names_at(c, end, d.lparams_off, d.lparams_len)
                c.text[',"name":']()
                d.name = self._name_at(c)
                c.text[',"numIndices":']()
                d.n1 = c.small()
                c.text[',"numNested":']()
                d.n2 = c.small()
                c.text[',"numParams":']()
                d.n0 = c.small()
                c.text[',"type":']()
                d.type = self._expr_at(c)
                c.text['}']()
                parts.append(d^)
                if not c.more(end):
                    break
        c.text['}}\n']()
        if not c.ok():
            return self._no_inductive(ids, rules)
        self.env.num_blocks += 1
        var first = len(self.env.decls)
        for i in range(types, len(parts)):
            self._add_decl(parts[i].copy())
        for i in range(types):
            self._add_decl(parts[i].copy())
        self.keys.block(self.st, self.env, first)
        return Int(c.p) - Int(self.p) - 1

    def _decl_inductive(mut self, v: Int) raises:
        var o = self._obj(v, 3)
        var types = self._req(o, "types")
        var ctors = self._req(o, "ctors")
        var recs = self._req(o, "recs")
        if self.doc.kind(types) != 2 or self.doc.kind(ctors) != 2 or self.doc.kind(recs) != 2:
            raise Error("inductive invalid")
        var first = len(self.env.decls)
        var block = self.env.num_blocks
        self.env.num_blocks += 1
        var e = self.doc.array_first(types)
        while e >= 0:
            var t = self._obj(e, 15)
            var d = self._common(t, D_INDUCT)
            d.block = block
            d.n0 = self._small(t, "numParams")
            d.n1 = self._small(t, "numIndices")
            d.n2 = self._small(t, "numNested")
            self._all(t, d)
            var cl = self._id_array(self._req(t, "ctors"), False)
            var r = self.env.push_ids(cl)
            d.list_off = r[0]
            d.list_len = r[1]
            d.is_rec = self._req_bool(t, "isRec")
            if self.v32:
                d.impredicative = self._req_bool(t, "isImpredicative")
                d.k = self._req_bool(t, "isK")
                d.has_proj = self._req_bool(t, "hasProjections")
                d.has_eta = self._req_bool(t, "hasEta")
                d.large_elim = self._req_bool(t, "hasLargeElim")
            else:
                d.is_reflexive = self._req_bool(t, "isReflexive")
            d.safety = UNSAFE if self._req_bool(t, "isUnsafe") else SAFE
            self._add_decl(d)
            e = self.doc.array_next(types, e)
        e = self.doc.array_first(ctors)
        while e >= 0:
            var c = self._obj(e, 8)
            var d = self._common(c, D_CTOR)
            d.block = block
            d.n0 = self._name(self._req_id(c, "induct"))
            d.n1 = self._small(c, "cidx")
            d.n2 = self._small(c, "numParams")
            d.n3 = self._small(c, "numFields")
            d.safety = UNSAFE if self._req_bool(c, "isUnsafe") else SAFE
            self._add_decl(d)
            e = self.doc.array_next(ctors, e)
        e = self.doc.array_first(recs)
        while e >= 0:
            var r = self._obj(e, 11)
            var d = self._common(r, D_REC)
            d.block = block
            self._all(r, d)
            d.n0 = self._small(r, "numParams")
            d.n1 = self._small(r, "numIndices")
            d.n2 = self._small(r, "numMotives")
            d.n3 = self._small(r, "numMinors")
            d.k = self._req_bool(r, "k")
            d.safety = UNSAFE if self._req_bool(r, "isUnsafe") else SAFE
            var rules = self._req(r, "rules")
            if self.doc.kind(rules) != 2:
                raise Error("recursorInfo invalid")
            d.list_off = UInt32(len(self.env.rules) // 3)
            var n = 0
            var x = self.doc.array_first(rules)
            while x >= 0:
                var ro = self._obj(x, 3)
                self.env.rules.append(self._name(self._req_id(ro, "ctor")))
                self.env.rules.append(self._small(ro, "nfields"))
                self.env.rules.append(self._expr(self._req_id(ro, "rhs")))
                n += 1
                x = self.doc.array_next(rules, x)
            d.list_len = UInt32(n)
            self._add_decl(d)
            e = self.doc.array_next(recs, e)
        comptime if not Self.PAR:
            self.keys.block(self.st, self.env, first)

    # ------------------------------------------------------------------
    # driver

    def run(mut self) raises:
        """Parse lines in [start, stop). The sequential parser is given the
        whole file and skips its first line."""
        var p = self.p
        var size = self.size
        var pos = self.start
        var stop = self.stop
        comptime if not Self.PAR:
            self.line_no = 1
            read_format(p, size, self.st)
            self.v32 = self.st[].v438
            self.doc.ints_only = self.v32
            if not self.v32:
                self.expr_map = List[UInt32](length=size // 40 + 1024, fill=NONE)
            pos = find_line_end(p, 0, size)
            if pos >= size:
                return
            if self.v32:
                comptime if _LAYOUTS:
                    self.layouts = line_tables(0)
                    self.name_fields = name_tables()
                self.us_masks = List[UInt8](length=32, fill=255)
                self.us_masks.resize(64, 0)
                self.us_lists = List[LevelText](length=1 << 15, fill=LevelText())
                comptime if RUN512:
                    self.name_lists = List[LevelText](length=1 << 13, fill=LevelText())
                # lines of mathlib have 63 bytes on average
                open_copies(self.st, size // 56)
                self.keys.begin()
            pos += 1
            stop = size
        var dropped = pos
        var line = pos
        try:
            while pos < stop:
                comptime if not Self.PAR:
                    if self.v32:
                        pos = self._node_lines(pos)
                        if pos >= stop:
                            break
                        if pos + 256 <= size and _sep['{"in":'](p, pos):
                            var q = self._name_lines(pos)
                            if q != pos:
                                pos = q
                                continue
                elif _LAYOUTS:
                    pos = self._chunk_lines(pos)
                    if pos >= stop:
                        break
                line = pos
                self.line_no += 1
                self.lines += 1
                var end: Int
                var after = 0
                comptime if not Self.PAR:
                    if self.v32:
                        after = self._decl_line(pos)
                if after != 0:
                    self.fast_lines += 1
                    end = after
                elif not self.v32 and pos + 160 <= size and self._fast_win(pos) != 0:
                    self.fast_lines += 1
                    end = self.line_end
                elif self._fast(pos, size):
                    self.fast_lines += 1
                    end = self.line_end
                else:
                    end = find_line_end(p, pos, size)
                    self._slow(pos, end)
                    if self.big_mode:
                        line = end + 1
                        raise Error("bigmode")
                pos = end + 1
                comptime if not Self.PAR:
                    if pos - dropped >= _DROP_BYTES:
                        drop_pages(Int(p) + dropped, pos - dropped)
                        dropped = pos
        except e:
            var m = String(e)
            comptime if Self.PAR:
                raise e^
            if m != "bigid" and m != "bigmode":
                raise e^
            # an id above max_id: after it, only the slow path, which gives
            # such ids their slots. A fast path stopped at one before
            # binding anything ("bigid"), so that line is read again.
            comptime if not Self.PAR:
                if m == "bigid":
                    self.line_no -= 1
                    self.lines -= 1
                pos = line
                while pos < stop:
                    self.line_no += 1
                    self.lines += 1
                    var end = find_line_end(p, pos, size)
                    self._slow(pos, end)
                    pos = end + 1
        comptime if not Self.PAR:
            self.keys.end(self.env)
            self.expr_map = List[UInt32]()
            self.name_map = List[UInt32]()
            self.level_map = List[UInt32]()


def _drop_separators(mut digits: List[UInt8]) raises:
    """Take the underscores out of a number. String.toNat?, which reads the
    numbers of format 3.1, allows one between two digits."""
    var n = 0
    for i in range(len(digits)):
        if digits[i] == 95:
            if i == 0 or i + 1 == len(digits) or digits[i + 1] == 95:
                raise Error("Expr.lit natVal invalid")
            continue
        digits[n] = digits[i]
        n += 1
    digits.resize(n, 0)


def read_format(p: BytePtr, size: Int, st: Pointer[Store, MutUntrackedOrigin]) raises:
    """Set Store.v438 from the format version in the file's first line. Any
    line that names no version counts as format 3.1, whose reader skips it."""
    st[].v438 = False
    var end = find_line_end(p, 0, size)
    var doc = JsonDoc()
    var version = String()
    var keys: Int
    var repeated = False
    try:
        doc.parse(p, 0, end)
    except e:
        if String(e) != "duplicate key":
            return
        repeated = True
    if repeated:
        # The reader of format 3.2 skips the header and allows these in it,
        # but they must leave no doubt about the version.
        doc.ints_only = True
        var sure = False
        try:
            doc.parse(p, 0, end)
            var meta = doc.field(0, "meta")
            if meta < 0:
                return
            var formats = doc.count(meta, "format")
            var versions = doc.count(doc.field(meta, "format"), "version") if formats == 1 else formats
            if versions == 0:
                return
            sure = versions == 1
        except:
            pass
        if not sure:
            raise Error("decline: duplicate key in the first line")
    try:
        var meta = doc.field(0, "meta")
        var format = doc.field(meta, "format") if meta >= 0 else -1
        var v = doc.field(format, "version") if format >= 0 else -1
        if v < 0 or not doc.is_string(v):
            return
        var sp = doc.string_span(v)
        var text = List[UInt8]()
        unescape(p, sp[0], sp[1], text)
        for c in text:
            version += chr(Int(c))
        keys = doc.num_fields(0)
    except:
        return
    var parts = version.split(".")
    if len(parts) < 2:
        return
    var major: Int
    var minor: Int
    try:
        major = Int(String(parts[0]))
        minor = Int(String(parts[1]))
    except:
        return
    if parts[0] != String(major) or parts[1] != String(minor):
        # Int also reads " 3", "3 " and "03"
        return
    if major > 3 or (major == 3 and minor > 2):
        raise Error("decline: export format " + version + " is newer than 3.2")
    if major < 3 or minor < 2:
        return
    if keys != 1:
        raise Error("the meta header has another key")
    doc.ints_only = True
    doc.parse(p, 0, end)
    st[].v438 = True


@always_inline
def find_line_end(p: BytePtr, pos: Int, size: Int) -> Int:
    """Index of the next newline at or after pos, or size."""
    comptime W = 32
    var i = pos
    while i + W <= size:
        var v = p.unsafe_offset(i).unsafe_load[width=W]()
        var bits = pack_bits[.uint32](v.eq(SIMD[DType.uint8, W](10)))
        if bits != 0:
            return i + Int(count_trailing_zeros(bits))
        i += W
    while i < size:
        if p[unsafe_offset=i] == _NL:
            return i
        i += 1
    return size
