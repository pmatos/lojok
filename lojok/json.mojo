"""A strict JSON parser for single NDJSON lines.

The fast paths in the loader handle the common lean4export record shapes.
Everything else goes through `JsonDoc`, which accepts any key order and any
whitespace but rejects anything that is not valid JSON.
"""

from std.collections import Set

from lojok.io import BytePtr

comptime T_OBJ: UInt8 = 1
comptime T_ARR: UInt8 = 2
comptime T_STR: UInt8 = 3
comptime T_NUM: UInt8 = 4
comptime T_TRUE: UInt8 = 5
comptime T_FALSE: UInt8 = 6
comptime T_NULL: UInt8 = 7

comptime _MAX_DEPTH = 64


@always_inline
def _is_ws(c: UInt8) -> Bool:
    return c == 32 or c == 9 or c == 10 or c == 13


@always_inline
def _is_digit(c: UInt8) -> Bool:
    return c >= 48 and c <= 57


@always_inline
def _hex(c: UInt8) -> Int:
    if c >= 48 and c <= 57:
        return Int(c) - 48
    if c >= 97 and c <= 102:
        return Int(c) - 87
    if c >= 65 and c <= 70:
        return Int(c) - 55
    return -1


def _utf8_one(p: BytePtr, i: Int, end: Int) -> Int:
    """The length of the UTF-8 character at i, or 0 if it is invalid, as the
    runtime's validate_utf8_one decides."""
    var c = Int(p[unsafe_offset=i])
    var n: Int
    var lo: Int
    var hi = 0x10FFFF
    if c & 0xE0 == 0xC0:
        n = 2
        lo = 0x80
        c &= 0x1F
    elif c & 0xF0 == 0xE0:
        n = 3
        lo = 0x800
        c &= 0x0F
    elif c & 0xF8 == 0xF0:
        n = 4
        lo = 0x10000
        c &= 0x07
    else:
        return 0
    if i + n - 1 >= end:
        return 0
    var r = c
    for k in range(1, n):
        var d = Int(p[unsafe_offset=i + k])
        if d & 0xC0 != 0x80:
            return 0
        r = (r << 6) | (d & 0x3F)
    if r < lo or r > hi or (r >= 0xD800 and r <= 0xDFFF):
        return 0
    return n


def unescape[clear_output: Bool = True](p: BytePtr, start: Int, end: Int, mut out: List[UInt8], strict: Bool = False) raises:
    """Decode the contents of a JSON string (already validated by JsonDoc)
    into UTF-8 bytes, as LeanChecker reads them. Its getLine replaces each
    invalid UTF-8 sequence with U+FFFD (lean_mk_string_lossy_recover), and
    Lean's JSON parser turns a \\u escape that leaves a lone surrogate into
    U+FFFD. With strict, both are errors: such text denotes no String."""
    comptime if clear_output:
        out.clear()
    var i = start
    while i < end:
        var c = p[unsafe_offset=i]
        if c >= 0x80:
            var n = _utf8_one(p, i, end)
            if n > 0:
                for k in range(n):
                    out.append(p[unsafe_offset=i + k])
                i += n
            else:
                if strict:
                    raise Error("invalid UTF-8 in a string")
                _push_utf8(0xFFFD, out)
                i += 1
                while i < end and p[unsafe_offset=i] & 0xC0 == 0x80:
                    i += 1
            continue
        if c != 92:
            out.append(c)
            i += 1
            continue
        var e = p[unsafe_offset=i + 1]
        if e == 117:
            var cp = _hex4(p, i + 2)
            i += 6
            if cp >= 0xD800 and cp < 0xDC00:
                # finishSurrogatePair: \\u, then d or D, then three hex
                # digits worth at least 0xC00
                var paired = False
                if i + 6 <= end and p[unsafe_offset=i] == 92 and p[unsafe_offset=i + 1] == 117:
                    var d = p[unsafe_offset=i + 2]
                    if d == 100 or d == 68:
                        var v = (_hex(p[unsafe_offset=i + 3]) << 8) | (_hex(p[unsafe_offset=i + 4]) << 4) | _hex(p[unsafe_offset=i + 5])
                        if v >= 0xC00:
                            cp = (((cp & 0x3FF) << 10) | (v & 0x3FF)) + 0x10000
                            i += 6
                            paired = True
                if not paired:
                    cp = -1
            elif cp >= 0xDC00 and cp < 0xE000:
                cp = -1
            if cp < 0:
                if strict:
                    raise Error("lone surrogate in a string")
                cp = 0xFFFD
            _push_utf8(cp, out)
            continue
        if e == 110:
            out.append(10)
        elif e == 116:
            out.append(9)
        elif e == 114:
            out.append(13)
        elif e == 98:
            out.append(8)
        elif e == 102:
            out.append(12)
        else:
            out.append(e)
        i += 2


def _hex4(p: BytePtr, i: Int) -> Int:
    var v = 0
    for k in range(4):
        v = v * 16 + _hex(p[unsafe_offset=i + k])
    return v


def _push_utf8(cp: Int, mut out: List[UInt8]):
    if cp < 0x80:
        out.append(UInt8(cp))
    elif cp < 0x800:
        out.append(UInt8(0xC0 | (cp >> 6)))
        out.append(UInt8(0x80 | (cp & 0x3F)))
    elif cp < 0x10000:
        out.append(UInt8(0xE0 | (cp >> 12)))
        out.append(UInt8(0x80 | ((cp >> 6) & 0x3F)))
        out.append(UInt8(0x80 | (cp & 0x3F)))
    else:
        out.append(UInt8(0xF0 | (cp >> 18)))
        out.append(UInt8(0x80 | ((cp >> 12) & 0x3F)))
        out.append(UInt8(0x80 | ((cp >> 6) & 0x3F)))
        out.append(UInt8(0x80 | (cp & 0x3F)))


def utf8_valid(s: Span[UInt8, _]) -> Bool:
    var i = 0
    var n = len(s)
    while i < n:
        var c = s[i]
        if c < 0x80:
            i += 1
            continue
        var need: Int
        var cp: Int
        if c >= 0xC2 and c <= 0xDF:
            need = 1
            cp = Int(c & 0x1F)
        elif c >= 0xE0 and c <= 0xEF:
            need = 2
            cp = Int(c & 0x0F)
        elif c >= 0xF0 and c <= 0xF4:
            need = 3
            cp = Int(c & 0x07)
        else:
            return False
        if i + need >= n:
            return False
        for k in range(1, need + 1):
            var d = s[i + k]
            if (d & 0xC0) != 0x80:
                return False
            cp = (cp << 6) | Int(d & 0x3F)
        if need == 2 and (cp < 0x800 or (cp >= 0xD800 and cp <= 0xDFFF)):
            return False
        if need == 3 and (cp < 0x10000 or cp > 0x10FFFF):
            return False
        i += need + 1
    return True


struct Tok(TrivialRegisterPassable):
    var start: Int
    var end: Int
    var next: Int32
    var kind: UInt8
    var escaped: Bool

    @always_inline
    def __init__(out self, start: Int, next: Int, kind: UInt8):
        self.start = start
        self.end = start
        self.next = Int32(next)
        self.kind = kind
        self.escaped = False


struct JsonDoc(Movable):
    """Flat token tree. Token 0 is the root. For an object, its children
    alternate key (a string token) and value. A token's `next` is the index
    just past its subtree, which links siblings."""

    var p: BytePtr
    var toks: List[Tok]
    """The first n are the document's."""
    var n: Int
    var key_bytes: List[UInt8]
    var ints_only: Bool
    """Refuse fractions and exponents, as the reader of format 3.2 does. It
    also skips the header's value and the data of an `mdata` record without
    looking for duplicate keys."""
    var skipping: Bool

    def __init__(out self):
        self.p = BytePtr.unsafe_dangling()
        self.toks = List[Tok](length=64, fill=Tok(0, 0, 0))
        self.n = 0
        self.key_bytes = List[UInt8]()
        self.ints_only = False
        self.skipping = False

    def parse(mut self, p: BytePtr, start: Int, end: Int) raises:
        self.p = p
        self.skipping = False
        self.n = 0
        self.key_bytes.clear()
        var pos = self._skip_ws(start, end)
        pos = self._value(pos, end, 0)
        pos = self._skip_ws(pos, end)
        if pos != end:
            raise Error("trailing characters after JSON value")

    @always_inline
    def _at(self, i: Int) -> UInt8:
        return self.p[unsafe_offset=i]

    def _skip_ws(self, pos: Int, end: Int) -> Int:
        var i = pos
        while i < end and _is_ws(self._at(i)):
            i += 1
        return i

    @always_inline
    def _push(mut self, kind: UInt8, start: Int) raises -> Int:
        var idx = self.n
        if idx == len(self.toks):
            if idx >= 1 << 30:
                raise Error("decline: too many JSON values in one line")
            self.toks.resize(2 * idx, Tok(0, 0, 0))
        self.toks.unsafe_set(idx, Tok(start, idx + 1, kind))
        self.n = idx + 1
        return idx

    @always_inline
    def kind(self, tok: Int) -> UInt8:
        return self.toks.unsafe_get(tok).kind

    @always_inline
    def start(self, tok: Int) -> Int:
        return self.toks.unsafe_get(tok).start

    @always_inline
    def end(self, tok: Int) -> Int:
        return self.toks.unsafe_get(tok).end

    @always_inline
    def next(self, tok: Int) -> Int:
        return Int(self.toks.unsafe_get(tok).next)

    @always_inline
    def escaped(self, tok: Int) -> Bool:
        return self.toks.unsafe_get(tok).escaped

    def _value(mut self, pos: Int, end: Int, depth: Int) raises -> Int:
        if depth > _MAX_DEPTH:
            raise Error("decline: JSON nesting too deep")
        if pos >= end:
            raise Error("unexpected end of line")
        var c = self._at(pos)
        if c == 123:
            return self._object(pos, end, depth)
        if c == 91:
            return self._array(pos, end, depth)
        if c == 34:
            return self._string(pos, end)
        if c == 45 or _is_digit(c):
            return self._number(pos, end)
        if self._lit(pos, end, "true"):
            var t = self._push(T_TRUE, pos)
            self.toks.unsafe_get(t).end = pos + 4
            return pos + 4
        if self._lit(pos, end, "false"):
            var t = self._push(T_FALSE, pos)
            self.toks.unsafe_get(t).end = pos + 5
            return pos + 5
        if self._lit(pos, end, "null"):
            var t = self._push(T_NULL, pos)
            self.toks.unsafe_get(t).end = pos + 4
            return pos + 4
        raise Error("invalid JSON value")

    def _lit(self, pos: Int, end: Int, lit: StaticString) -> Bool:
        var n = lit.byte_length()
        if pos + n > end:
            return False
        var b = lit.unsafe_ptr()
        for i in range(n):
            if self._at(pos + i) != b[unsafe_offset=i]:
                return False
        return True

    def _object(mut self, pos: Int, end: Int, depth: Int) raises -> Int:
        var t = self._push(T_OBJ, pos)
        var i = self._skip_ws(pos + 1, end)
        if i < end and self._at(i) == 125:
            self.toks.unsafe_get(t).end = i + 1
            self.toks.unsafe_get(t).next = Int32(self.n)
            return i + 1
        var fields = 0
        while True:
            if i >= end or self._at(i) != 34:
                raise Error("expected object key")
            var key = self.n
            i = self._string[True](i, end)
            fields += 1
            i = self._skip_ws(i, end)
            if i >= end or self._at(i) != 58:
                raise Error("expected ':'")
            i = self._skip_ws(i + 1, end)
            var skip = self.ints_only and not self.skipping and self._is_skipped(key, depth)
            if skip:
                self.skipping = True
            i = self._value(i, end, depth + 1)
            if skip:
                self.skipping = False
            i = self._skip_ws(i, end)
            if i >= end:
                raise Error("unterminated object")
            var c = self._at(i)
            if c == 44:
                i = self._skip_ws(i + 1, end)
                continue
            if c == 125:
                self.toks.unsafe_get(t).end = i + 1
                self.toks.unsafe_get(t).next = Int32(self.n)
                if not self.skipping:
                    self._unique_keys(t, fields)
                return i + 1
            raise Error("expected ',' or '}'")

    def _is_skipped(self, key: Int, depth: Int) -> Bool:
        var k = self._key_span(key)
        return (depth == 0 and k == "meta".as_bytes()) or (depth == 1 and k == "data".as_bytes())

    def _key_span(self, tok: Int) -> Span[UInt8, ImmUntrackedOrigin]:
        # A negative start addresses the decoded key buffer. ASCII keys
        # without escapes and all value strings still reference the input.
        var start = self.start(tok)
        var end = self.end(tok)
        if start < 0:
            var offset = -1 - start
            var p = BytePtr(unsafe_from_address=Int(self.key_bytes.unsafe_ptr()))
            return Span(unsafe_ptr=p.unsafe_offset(offset), length=end - offset)
        return Span(unsafe_ptr=self.p.unsafe_offset(start), length=end - start)

    def _unique_keys(self, obj: Int, fields: Int) raises:
        # Compare small records in place; keep the cost bounded for wide objects.
        var stop = self.next(obj)
        if fields > 12:
            var seen = Set[String]()
            var tok = obj + 1
            while tok < stop:
                var key = String(unsafe_from_utf8=self._key_span(tok))
                if key in seen:
                    raise Error("duplicate key")
                seen.add(key^)
                tok = self.next(tok + 1)
            return
        # One bit per key, from its length and first four bytes. The
        # multiplier keeps the keys of every record of the export apart, so
        # those need no comparison.
        var seen = UInt64(0)
        var again = False
        var tok = obj + 1
        while tok < stop:
            var key = self._key_span(tok)
            var h = UInt32(len(key))
            if len(key) >= 4:
                h += Pointer[UInt32, ImmUntrackedOrigin](unsafe_from_address=Int(key.unsafe_ptr()))[]
            elif len(key) > 0:
                h += UInt32(key.unsafe_get(0))
            var bit = UInt64(1) << UInt64((h * 0xC386BBC5) >> 26)
            again |= (seen & bit) != 0
            seen |= bit
            tok = self.next(tok + 1)
        if not again:
            return
        tok = self.next(obj + 2)
        while tok < stop:
            var key = self._key_span(tok)
            var prev = obj + 1
            while prev < tok:
                if key == self._key_span(prev):
                    raise Error("duplicate key")
                prev = self.next(prev + 1)
            tok = self.next(tok + 1)

    def _array(mut self, pos: Int, end: Int, depth: Int) raises -> Int:
        var t = self._push(T_ARR, pos)
        var i = self._skip_ws(pos + 1, end)
        if i < end and self._at(i) == 93:
            self.toks.unsafe_get(t).end = i + 1
            self.toks.unsafe_get(t).next = Int32(self.n)
            return i + 1
        while True:
            i = self._value(i, end, depth + 1)
            i = self._skip_ws(i, end)
            if i >= end:
                raise Error("unterminated array")
            var c = self._at(i)
            if c == 44:
                i = self._skip_ws(i + 1, end)
                continue
            if c == 93:
                self.toks.unsafe_get(t).end = i + 1
                self.toks.unsafe_get(t).next = Int32(self.n)
                return i + 1
            raise Error("expected ',' or ']'")

    def _string[object_key: Bool = False](mut self, pos: Int, end: Int) raises -> Int:
        var t = self._push(T_STR, pos + 1)
        var i = pos + 1
        var esc = False
        var non_ascii = False
        while i < end:
            var c = self._at(i)
            if c != 34 and c != 92 and c >= 32 and c < 128:
                i += 1
                continue
            if c == 34:
                self.toks.unsafe_get(t).end = i
                self.toks.unsafe_get(t).escaped = esc
                comptime if object_key:
                    if esc or non_ascii:
                        self.toks.unsafe_get(t).start = -1 - len(self.key_bytes)
                        unescape[False](self.p, pos + 1, i, self.key_bytes, self.ints_only)
                        self.toks.unsafe_get(t).end = len(self.key_bytes)
                else:
                    if self.skipping and (esc or non_ascii):
                        var text = List[UInt8]()
                        unescape(self.p, pos + 1, i, text, True)
                return i + 1
            if c == 92:
                esc = True
                if i + 1 >= end:
                    raise Error("unterminated string")
                var e = self._at(i + 1)
                if e == 117:
                    if i + 5 >= end:
                        raise Error("invalid \\u escape")
                    for k in range(2, 6):
                        if _hex(self._at(i + k)) < 0:
                            raise Error("invalid \\u escape")
                    i += 6
                    continue
                if not (e == 34 or e == 92 or e == 47 or e == 98 or e == 102 or e == 110 or e == 114 or e == 116):
                    raise Error("invalid escape")
                i += 2
                continue
            if c < 32:
                raise Error("control character in string")
            non_ascii |= c >= 128
            i += 1
        raise Error("unterminated string")

    def _number(mut self, pos: Int, end: Int) raises -> Int:
        var t = self._push(T_NUM, pos)
        var i = pos
        if self._at(i) == 45:
            i += 1
        if i >= end or not _is_digit(self._at(i)):
            raise Error("invalid number")
        if self._at(i) == 48:
            i += 1
        else:
            while i < end and _is_digit(self._at(i)):
                i += 1
        if self.ints_only and i < end and (self._at(i) == 46 or self._at(i) == 101 or self._at(i) == 69):
            raise Error("invalid number: not an integer")
        if i < end and self._at(i) == 46:
            i += 1
            if i >= end or not _is_digit(self._at(i)):
                raise Error("invalid number")
            while i < end and _is_digit(self._at(i)):
                i += 1
        if i < end and (self._at(i) == 101 or self._at(i) == 69):
            i += 1
            if i < end and (self._at(i) == 43 or self._at(i) == 45):
                i += 1
            var neg = self._at(i - 1) == 45
            if i >= end or not _is_digit(self._at(i)):
                raise Error("invalid number")
            var n = 0
            while i < end and _is_digit(self._at(i)):
                n = min(n * 10 + Int(self._at(i)) - 48, 1_000_000)
                i += 1
            if not neg and n > 100_000:
                # Lean's parser refuses to shift the mantissa this far
                raise Error("invalid number: exponent too large")
        self.toks.unsafe_get(t).end = i
        return i

    # ---- queries ----

    def key_is(self, tok: Int, key: StaticString) -> Bool:
        """Compare a decoded key or a raw string token with a static string."""
        var data = self._key_span(tok)
        var n = key.byte_length()
        if len(data) != n:
            return False
        var b = key.unsafe_ptr()
        for i in range(n):
            if data[i] != b[unsafe_offset=i]:
                return False
        return True

    def field(self, obj: Int, key: StaticString) raises -> Int:
        """Value token of `key` in object `obj`, or -1."""
        if self.kind(obj) != T_OBJ:
            raise Error("expected an object")
        var k = obj + 1
        var stop = self.next(obj)
        while k < stop:
            var v = k + 1
            if self.key_is(k, key):
                return v
            k = self.next(v)
        return -1

    def count(self, obj: Int, key: StaticString) raises -> Int:
        """How often `key` occurs in object `obj`, where the parser allowed it
        to be repeated."""
        if self.kind(obj) != T_OBJ:
            raise Error("expected an object")
        var n = 0
        var k = obj + 1
        var stop = self.next(obj)
        while k < stop:
            n += Int(self.key_is(k, key))
            k = self.next(k + 1)
        return n

    def require(self, obj: Int, key: StaticString) raises -> Int:
        var v = self.field(obj, key)
        if v < 0:
            raise Error(String("missing key ") + String(key))
        return v

    def num_fields(self, obj: Int) -> Int:
        var n = 0
        var k = obj + 1
        var stop = self.next(obj)
        while k < stop:
            n += 1
            k = self.next(k + 1)
        return n

    def first_key(self, obj: Int) -> Int:
        """Token of the first key of `obj`, or -1 when it is empty."""
        if obj + 1 < self.next(obj):
            return obj + 1
        return -1

    def next_key(self, obj: Int, key: Int) -> Int:
        """The key after `key` in object `obj`, or -1."""
        var n = self.next(key + 1)
        if n < self.next(obj):
            return n
        return -1

    def uint(self, tok: Int) raises -> UInt64:
        """A non-negative integer. Anything else raises."""
        if self.kind(tok) != T_NUM:
            raise Error("expected a number")
        var s = self.start(tok)
        var e = self.end(tok)
        if s == e or self._at(s) == 45:
            raise Error("expected a non-negative integer")
        var v: UInt64 = 0
        for i in range(s, e):
            var c = self._at(i)
            if not _is_digit(c):
                raise Error("expected an integer")
            var d = UInt64(c - 48)
            if v > (UInt64.MAX - d) // 10:
                raise Error("integer too large")
            v = v * 10 + d
        return v

    @inline(.never)
    def digits(self, tok: Int) raises -> String:
        """The canonical decimal digits of a natural number, which the
        loader has accepted (see Parser._num)."""
        var p = self.p
        var s = self.start(tok)
        var e = self.end(tok)
        if p[unsafe_offset=s] == 45:
            s += 1
        var out = String()
        var decimals = 0
        var i = s
        var frac = False
        while i < e and p[unsafe_offset=i] != 101 and p[unsafe_offset=i] != 69:
            var c = p[unsafe_offset=i]
            if c == 46:
                frac = True
            else:
                if frac:
                    decimals += 1
                if out.byte_length() > 0 or c != 48:
                    out += chr(Int(c))
            i += 1
        var shift = 0
        if i < e:
            i += 1
            if p[unsafe_offset=i] == 43 or p[unsafe_offset=i] == 45:
                i += 1
            while i < e:
                shift = shift * 10 + Int(p[unsafe_offset=i]) - 48
                i += 1
        if out.byte_length() == 0:
            return String("0")
        for _ in range(shift - decimals):
            out += "0"
        return out^

    def boolean(self, tok: Int) raises -> Bool:
        if self.kind(tok) == T_TRUE:
            return True
        if self.kind(tok) == T_FALSE:
            return False
        raise Error("expected a boolean")

    def array_len(self, tok: Int) raises -> Int:
        if self.kind(tok) != T_ARR:
            raise Error("expected an array")
        var n = 0
        var e = tok + 1
        while e < self.next(tok):
            n += 1
            e = self.next(e)
        return n

    def array_first(self, tok: Int) -> Int:
        if tok + 1 < self.next(tok):
            return tok + 1
        return -1

    def array_next(self, arr: Int, elem: Int) -> Int:
        var n = self.next(elem)
        if n < self.next(arr):
            return n
        return -1

    def is_string(self, tok: Int) -> Bool:
        return self.kind(tok) == T_STR

    def is_object(self, tok: Int) -> Bool:
        return self.kind(tok) == T_OBJ

    def string_span(self, tok: Int) -> Tuple[Int, Int, Bool]:
        """Raw (start, end, has_escapes) of a string token's contents."""
        return (self.start(tok), self.end(tok), self.escaped(tok))
