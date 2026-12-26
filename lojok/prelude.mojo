"""Which of the kernel's shortcuts an export's own prelude justifies.

The kernel gives `Nat`, `String` and `ByteArray` literals a type, and computes
`Nat.add` and the like on numerals, by name alone. The official kernel assumes
that these names have the definitions Lean ships. An export need not: with
`Nat.add n m := 0`, native addition proves `False`. So before checking
starts, this module looks at the declarations themselves.

A literal is an abbreviation, usable when what it abbreviates is well-typed:

* `5` is `Nat.succ (... Nat.zero)`, so `Nat` must be the standard inductive
  type;
* `"a"` is `String.ofList [Char.ofNat 97]`, and a byte array literal is
  `ctor (Array.mk [UInt8.ofNat 97])`, so those constants must have the
  standard types. Their definitions do not matter.

An operation is computed natively only when its definition and everything
the definition uses are Lean's own, compared through a SHA-256 digest with
the table below. Any other definition is not an error: it is
unfolded like every other constant, which is slower but always right.
"""

from std.collections import Dict, Set

from lojok.env import Decl, Prelude, D_AXIOM, D_DEF, D_THM, D_OPAQUE, D_QUOT, D_INDUCT, D_CTOR, D_REC, SAFE
from lojok.expr import expr_eq, kind, mk_app, mk_binder, mk_bvar, mk_const, mk_sort
from lojok.io import BytePtr
from lojok.kernel import TypeChecker, EPtr, intern_name, nat_op_names
from lojok.level import SPtr, la, lb, lkind, mk_param, mk_succ
from lojok.memo import Memo, MISS
from lojok.prelude_table import known_digests
from lojok.sha256 import sha256_hex
from lojok.store import (
    NONE, KIND_BITS, N_NUM, L_ZERO, L_SUCC, L_PARAM, E_BVAR, E_SORT, E_CONST, E_APP, E_LAM, E_PI, E_LET, E_NAT, E_STR,
    E_PROJ,
)

comptime MAX_LEVEL_DEPTH = 64


# ----------------------------------------------------------------------
# the types literals need


def _safe(env: EPtr, name: UInt32) -> UInt32:
    """The index of the record of a constant that replay adds, or NONE. It
    leaves out what is unsafe, but the kernel itself makes the constructors
    that a safe type lists, from their records."""
    var i = env[].lookup(name)
    if i == NONE:
        return NONE
    var d = env[].decls[Int(i)]
    if d.safety == SAFE:
        return i
    if d.kind != D_CTOR:
        return NONE
    var j = Int(i)
    while j > 0 and env[].decls[j - 1].block == d.block:
        j -= 1
    while j < len(env[].decls) and env[].decls[j].block == d.block:
        var t = env[].decls[j]
        if t.kind == D_INDUCT and t.safety == SAFE:
            for k in range(Int(t.list_len)):
                if env[].ids[Int(t.list_off) + k] == name:
                    return i
        j += 1
    return NONE


def _has_type(s: SPtr, env: EPtr, name: UInt32, ty: UInt32, mut at: UInt32) raises -> Bool:
    """Whether `name` is a constant without universe parameters of the type
    ty. Raises `at` to its index."""
    var i = _safe(env, name)
    if i == NONE:
        return False
    var d = env[].decls[Int(i)]
    if d.lparams_len != 0 or not expr_eq(s, d.type, ty):
        return False
    at = max(at, i)
    return True


def _single_inductive(env: EPtr, name: UInt32, nctors: Int) -> UInt32:
    """The index of `name` when it is an inductive type of its own block,
    without parameters, indices or universe parameters."""
    var i = _safe(env, name)
    if i == NONE:
        return NONE
    var d = env[].decls[Int(i)]
    if (
        d.kind != D_INDUCT or d.lparams_len != 0 or d.n0 != 0 or Int(d.list_len) != nctors
        or d.all_len != 1 or env[].ids[Int(d.all_off)] != name
    ):
        return NONE
    return i


def _ctor(env: EPtr, ind: Decl, k: Int) -> UInt32:
    """The index of constructor k of ind."""
    var i = _safe(env, env[].ids[Int(ind.list_off) + k])
    if i == NONE:
        return NONE
    var c = env[].decls[Int(i)]
    return i if c.kind == D_CTOR and c.block == ind.block else NONE


def _find_nat(s: SPtr, env: EPtr, tc: TypeChecker) raises -> UInt32:
    var i = _single_inductive(env, tc.n_nat, 2)
    if i == NONE:
        return NONE
    var d = env[].decls[Int(i)]
    var ids = env[].ids[Int(d.list_off)], env[].ids[Int(d.list_off) + 1]
    if ids[0] != tc.n_nat_zero or ids[1] != tc.n_nat_succ or _ctor(env, d, 0) == NONE or _ctor(env, d, 1) == NONE:
        return NONE
    var nat = mk_const(s, tc.n_nat, 0)
    var at = i
    if not expr_eq(s, d.type, mk_sort(s, mk_succ(s, 0))):
        return NONE
    if not _has_type(s, env, tc.n_nat_zero, nat, at):
        return NONE
    if not _has_type(s, env, tc.n_nat_succ, mk_binder(s, E_PI, nat, nat), at):
        return NONE
    return at


def _poly_type(s: SPtr, env: EPtr, name: UInt32, mut at: UInt32) raises -> Tuple[UInt32, UInt32]:
    """The type of the constant `name.{u}` and the level u, or NONE."""
    var i = _safe(env, name)
    if i == NONE or env[].decls[Int(i)].lparams_len != 1:
        return (NONE, NONE)
    var d = env[].decls[Int(i)]
    at = max(at, i)
    return (d.type, mk_param(s, env[].ids[Int(d.lparams_off)]))


def _of(s: SPtr, former: UInt32, u: UInt32, arg: UInt32) raises -> UInt32:
    var us = List[UInt32](capacity=8)
    us.append(u)
    return mk_app(s, mk_const(s, former, s[].level_list(us)), arg)


def _find_list(s: SPtr, env: EPtr, tc: TypeChecker, n_list: UInt32) raises -> UInt32:
    """`List.nil : {α : Type u} → List α` and
    `List.cons : {α : Type u} → α → List α → List α`."""
    var at: UInt32 = 0
    var nil = _poly_type(s, env, tc.n_list_nil, at)
    var cons = _poly_type(s, env, tc.n_list_cons, at)
    if nil[0] == NONE or cons[0] == NONE:
        return NONE
    var b0 = mk_bvar(s, 0)
    var b1 = mk_bvar(s, 1)
    var b2 = mk_bvar(s, 2)
    var want = mk_binder(s, E_PI, mk_sort(s, mk_succ(s, nil[1])), _of(s, n_list, nil[1], b0))
    if not expr_eq(s, nil[0], want):
        return NONE
    var u = cons[1]
    var tail = mk_binder(s, E_PI, _of(s, n_list, u, b1), _of(s, n_list, u, b2))
    want = mk_binder(s, E_PI, mk_sort(s, mk_succ(s, u)), mk_binder(s, E_PI, b0, tail))
    return at if expr_eq(s, cons[0], want) else NONE


def _find_str(s: SPtr, env: EPtr, tc: TypeChecker, base: UInt32, n_list: UInt32) raises -> UInt32:
    """`Char.ofNat : Nat → Char` and `String.ofList : List Char → String`,
    given the last declaration `Nat` and `List` need."""
    var at = base
    var nat = mk_const(s, tc.n_nat, 0)
    var char_t = mk_const(s, tc.n_char, 0)
    var string = mk_const(s, tc.n_string, 0)
    if not _has_type(s, env, tc.n_char_of_nat, mk_binder(s, E_PI, nat, char_t), at):
        return NONE
    if not _has_type(s, env, tc.n_string_of_list, mk_binder(s, E_PI, _of(s, n_list, 0, char_t), string), at):
        return NONE
    return at


def _find_bytes(s: SPtr, env: EPtr, tc: TypeChecker, base: UInt32, n_list: UInt32) raises -> UInt32:
    """`UInt8.ofNat : Nat → UInt8`,
    `Array.mk : {α : Type u} → List α → Array α`, and the structure
    `ByteArray` whose only field is an `Array UInt8`."""
    var at = base
    var nat = mk_const(s, tc.n_nat, 0)
    var byte_t = mk_const(s, tc.n_uint8, 0)
    var n_array = intern_name(s, "Array")
    if not _has_type(s, env, tc.n_uint8_of_nat, mk_binder(s, E_PI, nat, byte_t), at):
        return NONE
    var mk = _poly_type(s, env, tc.n_array_mk, at)
    if mk[0] == NONE:
        return NONE
    var u = mk[1]
    var rest = mk_binder(s, E_PI, _of(s, n_list, u, mk_bvar(s, 0)), _of(s, n_array, u, mk_bvar(s, 1)))
    if not expr_eq(s, mk[0], mk_binder(s, E_PI, mk_sort(s, mk_succ(s, u)), rest)):
        return NONE
    var i = _single_inductive(env, tc.n_bytes, 1)
    if i == NONE:
        return NONE
    var c = _ctor(env, env[].decls[Int(i)], 0)
    if c == NONE:
        return NONE
    var field = _of(s, n_array, 0, byte_t)
    var want = mk_binder(s, E_PI, field, mk_const(s, tc.n_bytes, 0))
    return at if _has_type(s, env, env[].decls[Int(c)].name, want, at) else NONE


# ----------------------------------------------------------------------
# digests of definitions


def _code(kind: UInt32) -> Int:
    """The number that stands for a node's kind in the digests of the table."""
    if kind == E_LET:
        return 6
    if kind == E_NAT:
        return 7
    if kind == E_STR:
        return 8
    if kind == E_PROJ:
        return 9
    return Int(kind)


struct Digester(Movable):
    """SHA-256 digests of declarations together with all they use.

    A declaration's digest covers its kind, name, type and value, with each
    constant replaced by the digest of its declaration. A theorem counts by
    its statement only: every proof is checked anyway, and any two are equal.
    An inductive block counts by what its author wrote; the kernel derives
    the rest. Terms are numbered by content in traversal order, so the way an
    export shares subterms does not matter."""

    var s: SPtr
    var env: EPtr
    var done: Dict[UInt32, String]
    """By first record of a declaration or block. Empty: no digest."""
    # the unit being written
    var out: List[UInt8]
    var ok: Bool
    var lp_off: Int
    var lp_len: Int
    var block: UInt32
    var local: Memo
    var by_content: Dict[UInt128, UInt32]
    var lits: List[UInt32]
    var lit_ids: List[UInt32]
    var next: UInt32

    def __init__(out self, s: SPtr, env: EPtr):
        self.s = s
        self.env = env
        self.done = Dict[UInt32, String]()
        self.out = List[UInt8]()
        self.ok = True
        self.lp_off = 0
        self.lp_len = 0
        self.block = NONE
        self.local = Memo()
        self.by_content = Dict[UInt128, UInt32]()
        self.lits = List[UInt32]()
        self.lit_ids = List[UInt32]()
        self.next = 0

    def digest(mut self, name: UInt32) raises -> String:
        """The digest of the declaration `name`, or an empty string when it
        or something it uses is missing, unsafe or declared too late."""
        var i = _safe(self.env, name)
        if i == NONE:
            return String()
        var root = self._unit(i)
        if root not in self.done:
            var units = self._closure(root)
            sort(units)
            for u in units:
                if u not in self.done:
                    self.done[u] = self._write_unit(u)
        return self.done[root]

    def _unit(self, i: UInt32) -> UInt32:
        """The first record of i's block, or i."""
        var b = self.env[].decls[Int(i)].block
        var j = Int(i)
        while b != NONE and j > 0 and self.env[].decls[j - 1].block == b:
            j -= 1
        return UInt32(j)

    def _roots(self, u: UInt32) -> List[UInt32]:
        """The terms a unit's digest covers."""
        var r = List[UInt32](capacity=8)
        ref decls = self.env[].decls
        var d = decls[Int(u)]
        if d.block == NONE:
            r.append(d.type)
            if d.kind == D_DEF or d.kind == D_OPAQUE:
                r.append(d.value)
            return r^
        var j = Int(u)
        while j < len(decls) and decls[j].block == d.block:
            if decls[j].kind != D_REC:
                r.append(decls[j].type)
            j += 1
        return r^

    def _closure(self, root: UInt32) raises -> List[UInt32]:
        var units = List[UInt32](capacity=8)
        var seen = Dict[UInt32, Bool]()
        var nodes = Memo()
        units.append(root)
        seen[root] = True
        var k = 0
        while k < len(units):
            var stack = self._roots(units[k])
            k += 1
            while len(stack) > 0:
                var e = stack.pop()
                if nodes.get(UInt64(e)) != MISS:
                    continue
                nodes.put(UInt64(e), 0)
                var x = self.s[].node(e)
                var kd = x.info & KIND_BITS
                var used = NONE
                if kd == E_CONST:
                    used = x.a
                elif kd == E_PROJ:
                    used = x.b
                    stack.append(x.a)
                elif kd == E_APP or kd == E_LAM or kd == E_PI or kd == E_LET:
                    stack.append(x.a)
                    stack.append(x.b)
                    if kd == E_LET:
                        stack.append(x.c)
                if used == NONE:
                    continue
                var i = _safe(self.env, used)
                if i == NONE:
                    continue
                var v = self._unit(i)
                if v not in seen and v not in self.done:
                    seen[v] = True
                    units.append(v)
        return units^

    # -- writing one unit ------------------------------------------------

    def _byte(mut self, b: Int):
        self.out.append(UInt8(b))

    def _u32(mut self, v: UInt32):
        for i in range(4):
            self.out.append(UInt8((v >> UInt32(8 * i)) & 0xFF))

    def _u64(mut self, v: UInt64):
        self._u32(UInt32(v & 0xFFFF_FFFF))
        self._u32(UInt32(v >> 32))

    def _name(mut self, n: UInt32):
        """The components, last first, each with its kind and length."""
        var x = n
        while x != 0:
            ref nm = self.s[].nm[]
            if nm.recs[Int(x)].kind == N_NUM:
                self._byte(2)
                var t = nm.num_text(nm.num(Int(x)))
                self._u32(UInt32(t.byte_length()))
                for c in t.as_bytes():
                    self.out.append(c)
            else:
                self._byte(1)
                var o = Int(nm.recs[Int(x)].off)
                var n_ = Int(nm.recs[Int(x)].len)
                self._u32(UInt32(n_))
                for i in range(n_):
                    self.out.append(nm.n_bytes[o + i])
            x = nm.recs[Int(x)].parent
        self._byte(0)

    def _level(mut self, l: UInt32, depth: Int):
        if depth > MAX_LEVEL_DEPTH:
            self.ok = False
            return
        var k = lkind(self.s, l)
        self._byte(Int(k))
        if k == L_PARAM:
            for i in range(self.lp_len):
                if self.env[].ids[self.lp_off + i] == la(self.s, l):
                    self._u32(UInt32(i))
                    return
            self.ok = False
        elif k != L_ZERO:
            self._level(la(self.s, l), depth + 1)
            if k != L_SUCC:
                self._level(lb(self.s, l), depth + 1)

    def _ref(mut self, name: UInt32) raises:
        """A constant: its name and the digest of what it stands for."""
        var i = _safe(self.env, name)
        if i == NONE:
            self.ok = False
            return
        var d = self.env[].decls[Int(i)]
        if d.block != NONE and d.block == self.block:
            self._byte(1)
            self._name(name)
            return
        var u = self._unit(i)
        if u not in self.done or self.done[u].byte_length() == 0:
            self.ok = False
            return
        self._byte(3 if d.kind == D_THM else 2)
        var h = self.done[u]
        for c in h.as_bytes():
            self.out.append(c)
        if d.kind != D_THM:
            self._name(name)

    def _new_id(mut self) -> UInt32:
        self.next += 1
        return self.next - 1

    def _node(mut self, e: UInt32) raises -> UInt32:
        """The number of node e, whose children are numbered. Written out if
        no equal node was."""
        var x = self.s[].node(e)
        var k = x.info & KIND_BITS
        if k == E_NAT or k == E_STR:
            for j in range(len(self.lits)):
                if self.s[].kind(self.lits[j]) == k and self.s[].lit_eq(self.lits[j], e):
                    return self.lit_ids[j]
            self.lits.append(e)
            self.lit_ids.append(self._new_id())
            self._byte(_code(k))
            if k == E_STR:
                var o = Int(self.s[].str_off[Int(x.a)])
                var n = Int(self.s[].str_len[Int(x.a)])
                self._u32(UInt32(n))
                for i in range(n):
                    self.out.append(self.s[].str_bytes[o + i])
            elif x.b == 0:
                self._u32(1)
                self._u64(UInt64(x.a))
            else:
                var o = Int(self.s[].nat_off[Int(x.a)])
                var n = Int(self.s[].nat_len[Int(x.a)])
                self._u32(UInt32(n))
                for i in range(n):
                    self._u64(self.s[].nat_limbs[o + i])
            return self.lit_ids[len(self.lit_ids) - 1]
        var a = x.a
        var b = UInt32(0)
        var c = UInt32(0)
        if k == E_APP or k == E_LAM or k == E_PI or k == E_LET:
            a = self.local.get(UInt64(x.a))
            b = self.local.get(UInt64(x.b))
            if k == E_LET:
                c = self.local.get(UInt64(x.c))
        elif k == E_PROJ:
            a = self.local.get(UInt64(x.a))
            b = x.b
            c = x.c
        elif k == E_CONST:
            b = x.b
        elif k != E_BVAR and k != E_SORT:
            self.ok = False
            return 0
        var key = (UInt128(k) << 96) | (UInt128(a) << 64) | (UInt128(b) << 32) | UInt128(c)
        var hit = self.by_content.get(key)
        if hit:
            return hit.value()
        var id = self._new_id()
        self.by_content[key] = id
        self._byte(_code(k))
        if k == E_SORT:
            self._level(a, 0)
        elif k == E_CONST:
            self._ref(a)
            var o = Int(self.s[].ll_off[Int(b)])
            var n = Int(self.s[].ll_len[Int(b)])
            self._u32(UInt32(n))
            for i in range(n):
                self._level(self.s[].ll_items[o + i], 0)
        elif k == E_PROJ:
            self._u32(a)
            self._ref(b)
            self._u32(c)
        else:
            self._u32(a)
            if k != E_BVAR:
                self._u32(b)
            if k == E_LET:
                self._u32(c)
        return id

    def _term(mut self, root: UInt32) raises:
        var stack = List[UInt32](capacity=32)
        stack.append(root)
        while len(stack) > 0 and self.ok:
            var e = stack[len(stack) - 1]
            if self.local.get(UInt64(e)) != MISS:
                _ = stack.pop()
                continue
            var x = self.s[].node(e)
            var k = x.info & KIND_BITS
            var n0 = len(stack)
            if k == E_LET and self.local.get(UInt64(x.c)) == MISS:
                stack.append(x.c)
            if (k == E_APP or k == E_LAM or k == E_PI or k == E_LET) and self.local.get(UInt64(x.b)) == MISS:
                stack.append(x.b)
            if (
                (k == E_APP or k == E_LAM or k == E_PI or k == E_LET or k == E_PROJ)
                and self.local.get(UInt64(x.a)) == MISS
            ):
                stack.append(x.a)
            if len(stack) > n0:
                continue
            self.local.put(UInt64(e), self._node(e))
            _ = stack.pop()
        self._byte(0xFF)
        self._u32(self.local.get(UInt64(root)))

    def _write_unit(mut self, u: UInt32) raises -> String:
        var d = self.env[].decls[Int(u)]
        self.out.clear()
        self.ok = True
        self.lp_off = Int(d.lparams_off)
        self.lp_len = Int(d.lparams_len)
        self.block = d.block
        self.local.reset()
        self.by_content = Dict[UInt128, UInt32]()
        self.lits.clear()
        self.lit_ids.clear()
        self.next = 0
        self._byte(Int(d.kind))
        self._u32(d.lparams_len)
        if d.block == NONE:
            if d.kind == D_QUOT:
                self._byte(Int(d.quot_kind))
            if d.kind != D_THM:
                self._name(d.name)
            for e in self._roots(u):
                self._term(e)
        else:
            self._write_block(u)
        if not self.ok:
            return String()
        return sha256_hex(self.out)

    def _write_block(mut self, u: UInt32) raises:
        var env = self.env
        var first = env[].decls[Int(u)]
        var j = Int(u)
        while j < len(env[].decls) and env[].decls[j].block == first.block:
            var d = env[].decls[j]
            j += 1
            if d.kind != D_INDUCT:
                continue
            if d.safety != SAFE or d.lparams_len != first.lparams_len:
                self.ok = False
                return
            for i in range(self.lp_len):
                if env[].ids[Int(d.lparams_off) + i] != env[].ids[self.lp_off + i]:
                    self.ok = False
                    return
            self._byte(Int(D_INDUCT))
            self._name(d.name)
            self._u32(d.n0)
            self._u32(d.all_len)
            for i in range(Int(d.all_len)):
                self._name(env[].ids[Int(d.all_off) + i])
            self._term(d.type)
            self._u32(d.list_len)
            for i in range(Int(d.list_len)):
                var c = _ctor(env, d, i)
                if c == NONE:
                    self.ok = False
                    return
                var cd = env[].decls[Int(c)]
                if cd.lparams_len != first.lparams_len:
                    self.ok = False
                    return
                for q in range(self.lp_len):
                    if env[].ids[Int(cd.lparams_off) + q] != env[].ids[self.lp_off + q]:
                        self.ok = False
                        return
                self._name(cd.name)
                self._term(cd.type)


comptime EXTRA_OPS = 3


def _op_names(s: SPtr, tc: TypeChecker) raises -> List[UInt32]:
    """What the table has digests of: the operations on numerals, then
    `String.ofList` and the two operations on byte arrays."""
    var r = List[UInt32](capacity=8)
    for op in nat_op_names():
        r.append(intern_name(s, op))
    r.append(tc.n_string_of_list)
    r.append(intern_name(s, "ByteArray.size"))
    r.append(intern_name(s, "ByteArray.getAsNat!"))
    return r^


def print_digests(s: SPtr, env: EPtr) raises:
    """The lines of prelude_table.mojo for this export."""
    var tc = TypeChecker(s, env, False)
    var dg = Digester(s, env)
    for n in _op_names(s, tc):
        var h = dg.digest(n)
        if h.byte_length() > 0:
            print(s[].name_to_string(n), h)


def inspect(s: SPtr, env: EPtr, tc: TypeChecker) raises -> Prelude:
    """Examine the declarations of an export. `tc` supplies the names."""
    var p = Prelude()
    var mark = s[].mark()
    p.nat_at = _find_nat(s, env, tc)
    if p.nat_at != NONE:
        var n_list = intern_name(s, "List")
        var base = _find_list(s, env, tc, n_list)
        if base != NONE:
            base = max(base, p.nat_at)
            p.str_at = _find_str(s, env, tc, base, n_list)
            if tc.v438:
                p.bytes_at = _find_bytes(s, env, tc, base, n_list)
    s[].reset(mark)
    p.nat_ok = p.nat_at != NONE
    p.str_ok = p.str_at != NONE
    p.bytes_ok = p.bytes_at != NONE
    var dg = Digester(s, env)
    var known = Set[String]()
    for h in known_digests():
        known.add(h)
    var names = _op_names(s, tc)
    for n in names:
        var ok = p.nat_ok
        if ok:
            var h = dg.digest(n)
            ok = h.byte_length() > 0 and h in known
        p.ops.append(ok)
    var k = len(names) - EXTRA_OPS
    p.str_bytes = p.ops[k] and p.str_ok and p.bytes_ok
    p.bytes_size = p.ops[k + 1] and p.bytes_ok
    p.bytes_get = p.ops[k + 2] and p.bytes_ok
    p.ops.resize(k, False)
    return p^
