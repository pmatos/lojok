"""Declarations as read from the export, in file order.

A declaration is a flat record. List-valued fields (level parameters, `all`,
constructor lists, recursor rules) live in shared pools and are referenced by
offset and length. Each record of an `inductive` line becomes one
declaration, and all of them share a block id.
"""

from std.sys import size_of

from lojok.store import NONE

comptime D_AXIOM: UInt8 = 0
comptime D_DEF: UInt8 = 1
comptime D_THM: UInt8 = 2
comptime D_OPAQUE: UInt8 = 3
comptime D_QUOT: UInt8 = 4
comptime D_INDUCT: UInt8 = 5
comptime D_CTOR: UInt8 = 6
comptime D_REC: UInt8 = 7

comptime HINT_OPAQUE: UInt8 = 0
comptime HINT_ABBREV: UInt8 = 1
comptime HINT_REGULAR: UInt8 = 2

comptime SAFE: UInt8 = 0
comptime UNSAFE: UInt8 = 1
comptime PARTIAL: UInt8 = 2

comptime QUOT_TYPE: UInt8 = 0
comptime QUOT_CTOR: UInt8 = 1
comptime QUOT_LIFT: UInt8 = 2
comptime QUOT_IND: UInt8 = 3


@fieldwise_init
struct Decl(ImplicitlyCopyable, Movable):
    var kind: UInt8
    var name: UInt32
    var lparams_off: UInt32
    var lparams_len: UInt32
    var type: UInt32
    var value: UInt32
    var block: UInt32
    """Inductive block id (for D_INDUCT, D_CTOR, D_REC), else NONE."""
    var hint: UInt8
    var height: UInt32
    var safety: UInt8
    var quot_kind: UInt8
    var all_off: UInt32
    var all_len: UInt32
    # inductive types: numParams, numIndices, numNested; ctors list
    # constructors: induct (name), cidx, numParams, numFields
    # recursors: numParams, numIndices, numMotives, numMinors; rules list
    var n0: UInt32
    var n1: UInt32
    var n2: UInt32
    var n3: UInt32
    var list_off: UInt32
    var list_len: UInt32
    var is_rec: Bool
    var is_reflexive: Bool
    """Read from format 3.1 only: format 3.2 has no such field."""
    var k: Bool
    """K-like reduction. For an inductive type, `isK` of format 3.2."""
    # inductive types of format 3.2, which the kernel checks and the
    # 4.38 rules read
    var impredicative: Bool
    var has_proj: Bool
    var has_eta: Bool
    var large_elim: Bool

    @staticmethod
    def blank(kind: UInt8, name: UInt32) -> Decl:
        return Decl(
            kind=kind, name=name, lparams_off=0, lparams_len=0, type=NONE,
            value=NONE, block=NONE, hint=HINT_OPAQUE, height=0, safety=SAFE,
            quot_kind=0, all_off=0, all_len=0, n0=0, n1=0, n2=0, n3=0,
            list_off=0, list_len=0, is_rec=False, is_reflexive=False, k=False,
            impredicative=False, has_proj=False, has_eta=False, large_elim=False,
        )


struct Prelude(Copyable, Movable):
    """What lojok.prelude found out about the export's own prelude: which
    literals have a type and which operations are computed natively. By
    default none."""

    var nat_ok: Bool
    var str_ok: Bool
    var bytes_ok: Bool
    var nat_at: UInt32
    """The last declaration a literal of the kind needs, or NONE when that
    is to be looked up at each use."""
    var str_at: UInt32
    var bytes_at: UInt32
    var str_bytes: Bool
    """`String.ofList` is Lean's, so a string's first field is its UTF-8
    encoding, which the 4.38 rules use directly."""
    var ops: List[Bool]
    """For each of TypeChecker.nat_bin_ops."""
    var bytes_size: Bool
    var bytes_get: Bool

    def __init__(out self):
        self.nat_ok = False
        self.str_ok = False
        self.bytes_ok = False
        self.nat_at = NONE
        self.str_at = NONE
        self.bytes_at = NONE
        self.str_bytes = False
        self.ops = List[Bool]()
        self.bytes_size = False
        self.bytes_get = False

    def types_only(self) -> Self:
        """For an environment built up in another order: the types, and the
        operations on numerals. Those are Lean's by the digests of the
        export's records, and no file is accepted if one of them is missing
        from that environment or differs in it."""
        var p = Self()
        p.ops = self.ops.copy()
        p.nat_ok = self.nat_ok
        p.str_ok = self.str_ok
        p.bytes_ok = self.bytes_ok
        return p^

    def summary(self) -> String:
        var n = 0
        for x in self.ops:
            n += 1 if x else 0
        return (
            "nat " + String(Int(self.nat_ok)) + " string " + String(Int(self.str_ok))
            + " bytes " + String(Int(self.bytes_ok)) + " string_bytes " + String(Int(self.str_bytes))
            + " nat_ops " + String(n) + " bytes_ops " + String(Int(self.bytes_size) + Int(self.bytes_get))
        )


struct Env(Copyable, Movable):
    var prelude: Prelude
    var decls: List[Decl]
    var ids: List[UInt32]
    """Shared pool for level parameters, `all` lists and constructor lists."""
    var rules: List[UInt32]
    """Recursor rules as (ctor name, nfields, rhs) triples."""
    var by_name: List[UInt32]
    """Declaration index for each name id, or NONE."""
    var num_blocks: UInt32
    var block_ok: List[Bool]
    """Set for an inductive block once lojok has checked it. Its inductive
    records then hold the metadata the official kernel computes."""
    var verified: List[Bool]
    """Set for a constructor, recursor or quotient record once it has been
    found equal to the constant the kernel generates."""
    var block_ok_at: List[UInt32]
    """The declaration index at which block_ok was set. A declaration
    checked out of file order sees only the blocks before it."""
    var missing_at: List[UInt32]
    """For each name id, the first block whose check generated that
    constant while the export lacks it, or NONE."""
    var n_file: Int
    """The records read from the export. Constants a checked block generated
    but the export lacks are added after them, outside by_name."""
    var generated: Dict[UInt32, UInt32]
    """Those constants by name (see find_const)."""
    var items: List[UInt64]
    """For each item its key in the order of names, over its first record
    (see order.ItemKeys). Empty: check in file order."""
    var place: List[UInt32]
    """When the check does not follow the file: the place of each record's item
    in the order of names, or NONE if nothing may use it. Empty otherwise."""
    var at: UInt32
    """The place of the item that is checked now. A record counts as checked if
    its place is before this one."""

    def __init__(out self):
        self.prelude = Prelude()
        self.decls = List[Decl]()
        self.ids = List[UInt32]()
        self.rules = List[UInt32]()
        self.by_name = List[UInt32]()
        self.num_blocks = 0
        self.block_ok = List[Bool]()
        self.verified = List[Bool]()
        self.block_ok_at = List[UInt32]()
        self.missing_at = List[UInt32]()
        self.n_file = 0
        self.generated = Dict[UInt32, UInt32]()
        self.items = List[UInt64]()
        self.place = List[UInt32]()
        self.at = 0

    def add(mut self, var d: Decl) raises -> UInt32:
        """Append a declaration. Raises if its name is already declared."""
        var n = Int(d.name)
        if n >= len(self.by_name):
            self.by_name.resize(max(n + 1, len(self.by_name) * 2), NONE)
        if self.by_name[n] != NONE:
            raise Error("duplicate declaration")
        var idx = UInt32(len(self.decls))
        self.by_name[n] = idx
        self.decls.append(d^)
        return idx

    @always_inline
    def takes(self, name: UInt32) -> Bool:
        """Whether append() may declare this name."""
        return Int(name) < len(self.by_name) and self.by_name.unsafe_get(Int(name)) == NONE

    @always_inline
    def append(mut self, name: UInt32, like: List[Decl]) -> Pointer[Decl, MutUntrackedOrigin]:
        """add() for a name that takes() allows, with the first record of
        `like` copied as bytes. The caller writes the fields that differ."""
        var n = len(self.decls)
        if n == self.decls.capacity():
            self.decls.reserve(2 * n + 64)
        comptime assert size_of[Decl]() == 80
        var to = Pointer[Decl, MutUntrackedOrigin](unsafe_from_address=Int(self.decls.unsafe_ptr()) + 80 * n)
        var bytes = to.unsafe_bitcast[UInt8]()
        var of = like.unsafe_ptr().unsafe_bitcast[UInt8]()
        bytes.unsafe_store(of.unsafe_load[width=64]())
        bytes.unsafe_offset(64).unsafe_store(of.unsafe_offset(64).unsafe_load[width=16]())
        self.decls.resize(unsafe_uninit_length=n + 1)
        self.by_name.unsafe_set(Int(name), UInt32(n))
        to[].name = name
        return to

    def lookup(self, name: UInt32) -> UInt32:
        if Int(name) >= len(self.by_name):
            return NONE
        return self.by_name[Int(name)]

    def push_ids(mut self, items: List[UInt32]) -> Tuple[UInt32, UInt32]:
        var off = UInt32(len(self.ids))
        for i in range(len(items)):
            self.ids.append(items[i])
        return (off, UInt32(len(items)))

    def id_at(self, off: UInt32, i: Int) -> UInt32:
        return self.ids[Int(off) + i]
