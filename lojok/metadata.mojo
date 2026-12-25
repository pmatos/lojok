"""Metadata inside inductive types.

The loader drops `mdata`: a term means the same with and without it. The
official kernel ignores it too, except in inductive types and the quotient,
where it compares terms as they are written: a constructor whose result is
wrapped in metadata is rejected, and so is a recursor that has it in another
place than the constructors. lojok can't tell these files from valid ones, so
it declines them. Lean's exporter leaves metadata out unless it is told to
keep it."""

from std.collections import Dict, Set

from lojok.io import BytePtr
from lojok.json import JsonDoc, unescape
from lojok.loader import find_line_end


struct _Scan(Movable):
    """What the lines read so far say."""
    var doc: JsonDoc
    var marked: Set[UInt64]
    """The terms with metadata in them."""
    var large: Dict[String, UInt64]
    """Numbers of 2^63 or more, by their digits."""
    var known: Dict[String, UInt64]
    """The first id of each name: a file may give one name several ids."""
    var same: Dict[UInt64, UInt64]

    def __init__(out self, strict: Bool):
        self.doc = JsonDoc()
        # as the loader read it
        self.doc.ints_only = strict
        self.marked = Set[UInt64]()
        self.large = Dict[String, UInt64]()
        self.known = Dict[String, UInt64]()
        self.same = Dict[UInt64, UInt64]()

    def number(mut self, tok: Int) raises -> UInt64:
        """A number of any size and form, as a key."""
        var digits = self.doc.digits(tok)
        if digits.byte_length() < 19:
            return UInt64(Int(digits))
        var k = self.large.get(digits)
        if k:
            return k.value()
        var key = (UInt64(1) << 63) + UInt64(len(self.large))
        self.large[digits] = key
        return key

    def name(mut self, tok: Int) raises -> UInt64:
        """The first id of the name that a field refers to."""
        var id = self.number(tok)
        return self.same.get(id, id)

    def mark(mut self, o: Int, key: StaticString) raises -> Bool:
        """Whether a field refers to a term with metadata."""
        var v = self.doc.field(o, key)
        if v < 0:
            return False
        var id = self.number(v)
        return id in self.marked

    def on_term(mut self, id: UInt64) raises:
        var found = self.doc.field(0, "mdata") >= 0
        var k = self.doc.first_key(0)
        while k >= 0 and not found:
            if self.doc.is_object(k + 1):
                for key in [StaticString("fn"), StaticString("arg"), StaticString("type"), StaticString("value"), StaticString("body"), StaticString("struct")]:
                    found = found or self.mark(k + 1, key)
            k = self.doc.next_key(0, k)
        if found:
            self.marked.add(id)

    def on_name(mut self, p: BytePtr, id: UInt64) raises:
        var text = List[UInt8]()
        var o = self.doc.field(0, "str")
        var key = String("s")
        if o >= 0:
            var sp = self.doc.string_span(self.doc.require(o, "str"))
            unescape(p, sp[0], sp[1], text, self.doc.ints_only)
        else:
            o = self.doc.require(0, "num")
            key = "n" + String(self.number(self.doc.require(o, "i")))
        key = String(self.name(self.doc.require(o, "pre"))) + key + String(unsafe_from_utf8=text)
        if key in self.known:
            self.same[id] = self.known[key]
        else:
            self.known[key] = id

    def in_records(mut self, block: Int, part: StaticString) raises -> Bool:
        """Whether a type, constructor or recursor of a block has metadata."""
        var a = self.doc.require(block, part)
        var x = self.doc.array_first(a)
        while x >= 0:
            if self.mark(x, "type"):
                return True
            var rules = self.doc.field(x, "rules")
            var r = self.doc.array_first(rules) if rules >= 0 else -1
            while r >= 0:
                if self.mark(r, "rhs"):
                    return True
                r = self.doc.array_next(rules, r)
            x = self.doc.array_next(a, x)
        return False

    def list_names(mut self, block: Int, line: Int, mut listed: Dict[UInt64, Int]) raises:
        """Note the constants that the types of a block name as their own."""
        var types = self.doc.require(block, "types")
        var x = self.doc.array_first(types)
        while x >= 0:
            for key in [StaticString("all"), StaticString("ctors")]:
                var a = self.doc.require(x, key)
                var n = self.doc.array_first(a)
                while n >= 0:
                    listed[self.name(n)] = line
                    n = self.doc.array_next(a, n)
            x = self.doc.array_next(types, x)


def block_with_metadata(p: BytePtr, size: Int, v438: Bool) raises -> Int:
    """The line of the first inductive block or quotient constant that has
    metadata in one of its terms, or 0. A block can also list constants that
    have records of their own. The file has been loaded, so its records are
    known to be whole."""
    var scan = _Scan(v438)
    var outside = List[UInt64]()
    var listed = Dict[UInt64, Int]()
    var at = find_line_end(p, 0, size) + 1
    var line = 1
    while at < size:
        var end = find_line_end(p, at, size)
        line += 1
        scan.doc.parse(p, at, end)
        at = end + 1
        var id = scan.doc.field(0, "ie")
        if id >= 0:
            scan.on_term(scan.number(id))
            continue
        id = scan.doc.field(0, "in")
        if id >= 0:
            scan.on_name(p, scan.number(id))
            continue
        var quot = scan.doc.field(0, "quot")
        if quot >= 0 and scan.mark(quot, "type"):
            return line
        for kind in [StaticString("axiom"), StaticString("def"), StaticString("thm"), StaticString("opaque")]:
            var d = scan.doc.field(0, kind)
            if d >= 0 and scan.mark(d, "type"):
                outside.append(scan.name(scan.doc.require(d, "name")))
        var block = scan.doc.field(0, "inductive")
        if block >= 0:
            if scan.in_records(block, "types") or scan.in_records(block, "ctors") or scan.in_records(block, "recs"):
                return line
            scan.list_names(block, line, listed)
    for name in outside:
        if name in listed:
            return listed[name]
    return 0
