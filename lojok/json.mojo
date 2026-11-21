"""A strict JSON parser for single NDJSON lines.

The fast paths in the loader handle the common lean4export record shapes.
Everything else goes through `JsonDoc`, which accepts any key order and any
whitespace but rejects anything that is not valid JSON.
"""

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


def unescape(p: BytePtr, start: Int, end: Int, mut out: List[UInt8]) raises:
    """Decode the contents of a JSON string (already validated by JsonDoc)
    into UTF-8 bytes. Raw bytes must be valid UTF-8 and a \\u escape must not
    leave a lone surrogate; both raise a "decline:" error, because we cannot
    tell what the official kernel makes of them."""
    out.clear()
    var i = start
    while i < end:
        var c = p[unsafe_offset=i]
        if c != 92:
            out.append(c)
            i += 1
            continue
        var e = p[unsafe_offset=i + 1]
        if e == 117:
            var cp = _hex4(p, i + 2)
            i += 6
            if cp >= 0xD800 and cp <= 0xDBFF:
                if i + 6 <= end and p[unsafe_offset=i] == 92 and p[unsafe_offset=i + 1] == 117:
                    var lo = _hex4(p, i + 2)
                    if lo >= 0xDC00 and lo <= 0xDFFF:
                        cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00)
                        i += 6
                    else:
                        raise Error("decline: lone surrogate in string")
                else:
                    raise Error("decline: lone surrogate in string")
            elif cp >= 0xDC00 and cp <= 0xDFFF:
                raise Error("decline: lone surrogate in string")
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
    if not utf8_valid(Span(out)):
        raise Error("decline: invalid UTF-8 in string")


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


struct JsonDoc(Movable):
    """Flat token tree. Token 0 is the root. For an object, its children
    alternate key (a string token) and value. `next[i]` is the index just past
    token i's subtree, which links siblings."""

    var p: BytePtr
    var kind: List[UInt8]
    var start: List[Int]
    var end: List[Int]
    var next: List[Int]
    var escaped: List[Bool]

    def __init__(out self):
        self.p = BytePtr.unsafe_dangling()
        self.kind = List[UInt8]()
        self.start = List[Int]()
        self.end = List[Int]()
        self.next = List[Int]()
        self.escaped = List[Bool]()

    def parse(mut self, p: BytePtr, start: Int, end: Int) raises:
        self.p = p
        self.kind.clear()
        self.start.clear()
        self.end.clear()
        self.next.clear()
        self.escaped.clear()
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

    def _push(mut self, kind: UInt8, start: Int) -> Int:
        var idx = len(self.kind)
        self.kind.append(kind)
        self.start.append(start)
        self.end.append(start)
        self.next.append(idx + 1)
        self.escaped.append(False)
        return idx

    def _value(mut self, pos: Int, end: Int, depth: Int) raises -> Int:
        if depth > _MAX_DEPTH:
            raise Error("JSON nesting too deep")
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
            self.end[t] = pos + 4
            return pos + 4
        if self._lit(pos, end, "false"):
            var t = self._push(T_FALSE, pos)
            self.end[t] = pos + 5
            return pos + 5
        if self._lit(pos, end, "null"):
            var t = self._push(T_NULL, pos)
            self.end[t] = pos + 4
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
            self.end[t] = i + 1
            self.next[t] = len(self.kind)
            return i + 1
        while True:
            if i >= end or self._at(i) != 34:
                raise Error("expected object key")
            i = self._string(i, end)
            i = self._skip_ws(i, end)
            if i >= end or self._at(i) != 58:
                raise Error("expected ':'")
            i = self._skip_ws(i + 1, end)
            i = self._value(i, end, depth + 1)
            i = self._skip_ws(i, end)
            if i >= end:
                raise Error("unterminated object")
            var c = self._at(i)
            if c == 44:
                i = self._skip_ws(i + 1, end)
                continue
            if c == 125:
                self.end[t] = i + 1
                self.next[t] = len(self.kind)
                return i + 1
            raise Error("expected ',' or '}'")

    def _array(mut self, pos: Int, end: Int, depth: Int) raises -> Int:
        var t = self._push(T_ARR, pos)
        var i = self._skip_ws(pos + 1, end)
        if i < end and self._at(i) == 93:
            self.end[t] = i + 1
            self.next[t] = len(self.kind)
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
                self.end[t] = i + 1
                self.next[t] = len(self.kind)
                return i + 1
            raise Error("expected ',' or ']'")

    def _string(mut self, pos: Int, end: Int) raises -> Int:
        var t = self._push(T_STR, pos + 1)
        var i = pos + 1
        var esc = False
        while i < end:
            var c = self._at(i)
            if c == 34:
                self.end[t] = i
                self.escaped[t] = esc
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
            if i >= end or not _is_digit(self._at(i)):
                raise Error("invalid number")
            while i < end and _is_digit(self._at(i)):
                i += 1
        self.end[t] = i
        return i

    # ---- queries ----

    def key_is(self, tok: Int, key: StaticString) -> Bool:
        """True if string token `tok` (unescaped) equals `key`. Keys in the
        lean4export format never need escapes."""
        if self.escaped[tok]:
            return False
        var n = key.byte_length()
        if self.end[tok] - self.start[tok] != n:
            return False
        var b = key.unsafe_ptr()
        var s = self.start[tok]
        for i in range(n):
            if self._at(s + i) != b[unsafe_offset=i]:
                return False
        return True

    def field(self, obj: Int, key: StaticString) raises -> Int:
        """Value token of `key` in object `obj`, or -1. Duplicate keys raise."""
        if self.kind[obj] != T_OBJ:
            raise Error("expected an object")
        var found = -1
        var k = obj + 1
        var stop = self.next[obj]
        while k < stop:
            var v = k + 1
            if self.key_is(k, key):
                if found >= 0:
                    raise Error("duplicate key")
                found = v
            k = self.next[v]
        return found

    def require(self, obj: Int, key: StaticString) raises -> Int:
        var v = self.field(obj, key)
        if v < 0:
            raise Error(String("missing key ") + String(key))
        return v

    def num_fields(self, obj: Int) -> Int:
        var n = 0
        var k = obj + 1
        var stop = self.next[obj]
        while k < stop:
            n += 1
            k = self.next[k + 1]
        return n

    def first_key(self, obj: Int) -> Int:
        """Token of the first key of `obj`, or -1 when it is empty."""
        if obj + 1 < self.next[obj]:
            return obj + 1
        return -1

    def next_key(self, obj: Int, key: Int) -> Int:
        """The key after `key` in object `obj`, or -1."""
        var n = self.next[key + 1]
        if n < self.next[obj]:
            return n
        return -1

    def uint(self, tok: Int) raises -> UInt64:
        """A non-negative integer. Anything else raises."""
        if self.kind[tok] != T_NUM:
            raise Error("expected a number")
        var s = self.start[tok]
        var e = self.end[tok]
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

    def boolean(self, tok: Int) raises -> Bool:
        if self.kind[tok] == T_TRUE:
            return True
        if self.kind[tok] == T_FALSE:
            return False
        raise Error("expected a boolean")

    def array_len(self, tok: Int) raises -> Int:
        if self.kind[tok] != T_ARR:
            raise Error("expected an array")
        var n = 0
        var e = tok + 1
        while e < self.next[tok]:
            n += 1
            e = self.next[e]
        return n

    def array_first(self, tok: Int) -> Int:
        if tok + 1 < self.next[tok]:
            return tok + 1
        return -1

    def array_next(self, arr: Int, elem: Int) -> Int:
        var n = self.next[elem]
        if n < self.next[arr]:
            return n
        return -1

    def is_string(self, tok: Int) -> Bool:
        return self.kind[tok] == T_STR

    def is_object(self, tok: Int) -> Bool:
        return self.kind[tok] == T_OBJ

    def string_span(self, tok: Int) -> Tuple[Int, Int, Bool]:
        """Raw (start, end, has_escapes) of a string token's contents."""
        return (self.start[tok], self.end[tok], self.escaped[tok])
