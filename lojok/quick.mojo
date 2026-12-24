"""A quick check of inductive blocks, by comparison instead of construction.

`lojok.inductive` does what the official kernel does: it opens the types of
a block, generates the recursors from them, and `check` compares these with
the exported ones. Nearly every exported block is written in one simple form,
and for it the exported recursors can be compared with the constructors
directly. `quick_block` does that. It makes no terms.

It only ever accepts. A block it does not accept, for whatever reason, is
checked by `lojok.inductive` from the start, which alone rejects. So all that
matters for soundness is that `lojok.inductive` would accept what
`quick_block` accepts, by the 4.38 rules. docs/m3-inductive.md has the
argument, and the verify modes run both.

Terms are compared under a renumbering of their variables. A constructor's
field stands under the parameters and the fields before it. In a recursor
the motives and minor premises come between the two, so the parameters have
higher numbers there and nothing else differs. Store.reps and Store.masks
mostly tell whether that is so without looking inside the terms.
"""

from lojok.env import Decl, D_AXIOM, D_CTOR, D_DEF, D_INDUCT, D_REC, SAFE
from lojok.expr import kind
from lojok.fast import fast_check_decl, fast_pi_sorts
from lojok.inductive import IndDecl, check_name, _mentions_any
from lojok.kernel import TypeChecker, TMP_BLOCK, intern_name
from lojok.level import SPtr, mk_param, is_equivalent, is_geq, is_not_zero, normalizes_to_zero
from lojok.names import mk_name_str, name_append_after
from lojok.store import (
    KIND_BITS, NONE, NONDEP_INFO, MASK_WIDE, E_BVAR, E_SORT, E_CONST, E_APP, E_LAM, E_PI, E_LET, E_NAT, E_STR, E_BYTES,
    E_PROJ,
)


comptime FUEL = 200_000
"""Nodes that one block's comparisons may look at. Terms are walked without
a memo, so a shared one could take exponential time."""


@fieldwise_init
struct Ctor(ImplicitlyCopyable, Movable):
    var index: UInt32
    """Its record."""
    var name: UInt32
    var fields: Int
    """Its first field in Quick.fields."""
    var nfields: Int
    var recs: Int
    """Its first recursive field in Quick.recs."""
    var nrecs: Int
    var result: UInt32


@fieldwise_init
struct RecField(ImplicitlyCopyable, Movable):
    """A field of type `Pi xs, I params indices`."""

    var field: Int
    """Its number among the constructor's fields."""
    var nargs: Int
    """How many xs."""
    var ind: Int
    """The number of I in the block."""


@fieldwise_init
struct Lift(ImplicitlyCopyable, Movable):
    """How a term's loose variables are renumbered: the first `near` ones,
    counted from the root of the term, go up by `by_near` and the others by
    `by_far`, which is not less."""

    var near: Int
    var by_near: Int
    var by_far: Int

    @always_inline
    def of(self, i: Int, under: Int) -> Int:
        """The number of variable i below `under` binders."""
        if i < under:
            return i
        return i + (self.by_near if i < under + self.near else self.by_far)


struct Quick(Movable):
    var s: SPtr
    var np: Int
    var names: List[UInt32]
    var ll: UInt32
    var nindices: List[Int]
    var index_doms: List[UInt32]
    """The domains of the types' indices, one type after the other."""
    var index_at: List[Int]
    var raw_params: List[UInt32]
    """The parameters' types in the first type."""
    var params: List[UInt32]
    """The same without annotations."""
    var fields: List[UInt32]
    """The types of the constructors' fields, without annotations."""
    var recs: List[RecField]
    var ctors: List[Ctor]
    var first_ctor: List[Int]
    """For each type its first constructor in ctors, and then their number."""
    var fuel: Int
    var notes: SIMD[DType.uint32, 4]
    """The names of outParam, semiOutParam, optParam and autoParam."""

    def __init__(out self, tc: TypeChecker, np: Int, names: List[UInt32]):
        self.s = tc.s
        self.notes = SIMD[DType.uint32, 4](tc.n_out_param, tc.n_semi_out_param, tc.n_opt_param, tc.n_auto_param)
        self.np = np
        self.names = names.copy()
        self.ll = 0
        self.nindices = List[Int]()
        self.index_doms = List[UInt32]()
        self.index_at = List[Int]()
        self.raw_params = List[UInt32](capacity=8)
        self.params = List[UInt32](capacity=8)
        self.fields = List[UInt32](capacity=16)
        self.recs = List[RecField]()
        self.ctors = List[Ctor](capacity=4)
        self.first_ctor = List[Int](capacity=4)
        self.fuel = FUEL

    def ntypes(self) -> Int:
        return len(self.names)

    def plain(self, e0: UInt32) -> UInt32:
        """e0 without type annotations, as `consume_type_annotations`."""
        var s = self.s
        var e = e0
        while kind(s, e) == E_APP:
            var f = s[].a(e)
            var k = kind(s, f)
            if k == E_CONST and (s[].a(f) == self.notes[0] or s[].a(f) == self.notes[1]):
                e = s[].b(e)
                continue
            if k == E_APP:
                var g = s[].a(f)
                if kind(s, g) == E_CONST and (s[].a(g) == self.notes[2] or s[].a(g) == self.notes[3]):
                    e = s[].b(f)
                    continue
            break
        return e

    def transparent(self, tc: TypeChecker, e0: UInt32) -> Bool:
        """Whether e0 unfolds to plain(e0): the annotations on it are defined
        as in Lean, by a term that gives back its first argument."""
        var s = self.s
        var e = e0
        var end = self.plain(e0)
        while e != end:
            var f = s[].a(e)
            var n = 1
            if kind(s, f) == E_APP:
                f = s[].a(f)
                n = 2
            var i = tc.env[].lookup(s[].a(f))
            if i == NONE or i >= tc.cur:
                return False
            var d = tc.env[].decls[Int(i)]
            if d.kind != D_DEF or d.safety != SAFE:
                return False
            var v = d.value
            for _ in range(n):
                if kind(s, v) != E_LAM:
                    return False
                v = s[].b(v)
            if not self.is_var(v, n - 1):
                return False
            e = s[].b(e) if n == 1 else s[].b(s[].a(e))
        return True

    # ------------------------------------------------------------------
    # comparing terms

    def same(mut self, t: UInt32, e: UInt32) -> Bool:
        """Whether t and e are equal but for binder names and infos."""
        return t == e or self.lifted(t, e, 0, Lift(0, 0, 0))

    def lifted(mut self, t0: UInt32, e0: UInt32, under: Int, l: Lift) -> Bool:
        """Whether e0 is t0 with its variables renumbered by l, where both
        stand below `under` binders of the terms that l is about."""
        var s = self.s
        var t = t0
        var e = e0
        while True:
            if t == e and Int(s[].lbr(t)) <= under:
                return True
            var r = self._by_reps(t, e, under, l)
            if r >= 0:
                return r == 1
            self.fuel -= 1
            if self.fuel < 0:
                return False
            var x = s[].node(t)
            var y = s[].node(e)
            var k = x.info & KIND_BITS
            if k != (y.info & KIND_BITS):
                return False
            if k == E_APP:
                if not self.lifted(x.b, y.b, under, l):
                    return False
                t = x.a
                e = y.a
                continue
            if k == E_BVAR:
                return l.of(Int(x.a), under) == Int(y.a)
            if k == E_SORT:
                return x.a == y.a
            if k == E_CONST:
                return x.a == y.a and x.b == y.b
            if k == E_LAM or k == E_PI:
                return self.lifted(x.a, y.a, under, l) and self.lifted(x.b, y.b, under + 1, l)
            if k == E_LET:
                return (
                    (x.info & NONDEP_INFO) == (y.info & NONDEP_INFO)
                    and self.lifted(x.a, y.a, under, l) and self.lifted(x.b, y.b, under, l)
                    and self.lifted(x.c, y.c, under + 1, l)
                )
            if k == E_PROJ:
                return x.b == y.b and x.c == y.c and self.lifted(x.a, y.a, under, l)
            if k == E_NAT or k == E_STR or k == E_BYTES:
                return s[].lit_eq(t, e)
            return False

    @always_inline
    def _by_reps(self, t: UInt32, e: UInt32, under: Int, l: Lift) -> Int:
        """lifted by the variables that the terms read, if they are copies of
        one term (lojok.copies) and these are known: 1 for yes, 0 for no, and
        -1 for don't know. Copies are equal up to a renaming that keeps the
        variables' order, and l keeps it too, so they are what l says if the
        sets of variables are."""
        var s = self.s
        if s[].reps[unsafe_offset=Int(t)] != s[].reps[unsafe_offset=Int(e)]:
            return -1
        var mt = s[].masks[unsafe_offset=Int(t)]
        var me = s[].masks[unsafe_offset=Int(e)]
        if ((mt | me) & MASK_WIDE) != 0 or mt == 0 or me == 0:
            return -1
        var far = under + l.near
        if Int(s[].lbr(t)) + l.by_far > 63 or far > 63:
            return -1
        var low = (UInt64(1) << UInt64(under)) - 1
        var mid = ((UInt64(1) << UInt64(far)) - 1) & ~low
        var want = (mt & low) | ((mt & mid) << UInt64(l.by_near)) | ((mt & ~(low | mid)) << UInt64(l.by_far))
        return 1 if want == me else 0

    def is_var(self, e: UInt32, i: Int) -> Bool:
        var x = self.s[].node(e)
        return (x.info & KIND_BITS) == E_BVAR and Int(x.a) == i

    def vars_down(self, e0: UInt32, n: Int, last: Int) -> UInt32:
        """f, if e0 is f applied to n variables whose numbers go down by one
        each and end with `last`, else NONE."""
        var s = self.s
        var e = e0
        for i in range(n):
            if kind(s, e) != E_APP or not self.is_var(s[].b(e), last + i):
                return NONE
            e = s[].a(e)
        return e

    def indices(mut self, t0: UInt32, e0: UInt32, n: Int, under: Int, l: Lift) -> UInt32:
        """f, if e0 is f applied to the last n arguments of t0, renumbered,
        else NONE."""
        var s = self.s
        var t = t0
        var e = e0
        for _ in range(n):
            if kind(s, e) != E_APP or not self.lifted(s[].b(t), s[].b(e), under, l):
                return NONE
            t = s[].a(t)
            e = s[].a(e)
        return e

    # ------------------------------------------------------------------
    # the types and constructors

    def param_ok(mut self, dom: UInt32, i: Int) -> Bool:
        """Whether dom, the type of parameter i in a later type or in a
        constructor, is the first type's."""
        return dom == self.params[i] or self.same(dom, self.raw_params[i])

    def app_of(mut self, mut tc: TypeChecker, t: UInt32, under: Int) raises -> Int:
        """The number of the type I if t is `I params indices`, `under`
        binders below the parameters, and its indices name no type of the
        block, else -1."""
        var s = self.s
        var n = 0
        var f = t
        while kind(s, f) == E_APP:
            f = s[].a(f)
            n += 1
        if kind(s, f) != E_CONST or s[].b(f) != self.ll:
            return -1
        var ind = -1
        for i in range(self.ntypes()):
            if self.names[i] == s[].a(f):
                ind = i
        if ind < 0 or n != self.np + self.nindices[ind]:
            return -1
        f = t
        for _ in range(self.nindices[ind]):
            if _mentions_any(tc, s[].b(f), self.names):
                return -1
            f = s[].a(f)
        return ind if self.vars_down(f, self.np, under) != NONE else -1

    def read_type(mut self, mut tc: TypeChecker, idx: Int, ty: UInt32) raises -> UInt32:
        """Take in the type of the block's type idx. The universe it lives in,
        or NONE."""
        var s = self.s
        var t = ty
        var i = 0
        self.index_at.append(len(self.index_doms))
        while kind(s, t) == E_PI:
            var dom = s[].a(t)
            if i >= self.np:
                if not self.transparent(tc, dom):
                    return NONE
                self.index_doms.append(self.plain(dom))
            elif idx == 0:
                if not self.transparent(tc, dom):
                    return NONE
                self.raw_params.append(dom)
                self.params.append(self.plain(dom))
            elif not self.param_ok(dom, i):
                return NONE
            t = s[].b(t)
            i += 1
        if i < self.np or kind(s, t) != E_SORT:
            return NONE
        self.nindices.append(i - self.np)
        return s[].a(t)

    def read_ctor(mut self, mut tc: TypeChecker, idx: Int, j: UInt32, level: UInt32, any_level: Bool, sorts: List[UInt32]) raises -> Bool:
        """Take in the constructor of type idx in record j. sorts has the
        level of each domain of its type."""
        var s = self.s
        var d = tc.env[].decls[Int(j)]
        var c = Ctor(j, d.name, len(self.fields), 0, len(self.recs), 0, NONE)
        var t = d.type
        var i = 0
        var good = NONE
        while kind(s, t) == E_PI:
            var dom = s[].a(t)
            var k = i - self.np
            if k < 0:
                if not self.param_ok(dom, i):
                    return False
            else:
                if not any_level and sorts[i] != good:
                    if not is_geq(s, level, sorts[i]):
                        return False
                    good = sorts[i]
                if _mentions_any(tc, dom, self.names):
                    var u = dom
                    var n = 0
                    while kind(s, u) == E_PI:
                        if _mentions_any(tc, s[].a(u), self.names) or not self.transparent(tc, s[].a(u)):
                            return False
                        u = s[].b(u)
                        n += 1
                    var ind = self.app_of(tc, u, k + n)
                    if ind < 0:
                        return False
                    self.recs.append(RecField(k, n, ind))
                    self.fields.append(dom)
                elif self.transparent(tc, dom):
                    self.fields.append(self.plain(dom))
                else:
                    return False
            t = s[].b(t)
            i += 1
        c.nfields = i - self.np
        c.nrecs = len(self.recs) - c.recs
        c.result = t
        self.ctors.append(c)
        return c.nfields >= 0 and self.app_of(tc, t, c.nfields) == idx

    # ------------------------------------------------------------------
    # the recursors

    def motive_ok(mut self, e0: UInt32, idx: Int, elim_level: UInt32) -> Bool:
        """Whether e0 is the type of motive idx: `Pi indices (_ : I params
        indices), Sort elim_level`, under the parameters and idx motives."""
        var s = self.s
        var e = self.indices_and_major(e0, idx, idx)
        return e != NONE and kind(s, e) == E_SORT and s[].a(e) == elim_level

    def indices_and_major(mut self, e0: UInt32, idx: Int, between: Int) -> UInt32:
        """The body of e0 if it is `Pi indices (_ : I params indices), body`
        for type idx, `between` binders below the parameters, else NONE."""
        var s = self.s
        var e = e0
        var n = self.nindices[idx]
        for k in range(n):
            if kind(s, e) != E_PI or not self.lifted(self.index_doms[self.index_at[idx] + k], s[].a(e), 0, Lift(k, 0, between)):
                return NONE
            e = s[].b(e)
        if kind(s, e) != E_PI:
            return NONE
        var f = self.vars_down(s[].a(e), n, 0)
        if f != NONE:
            f = self.vars_down(f, self.np, n + between)
        if f == NONE or kind(s, f) != E_CONST or s[].a(f) != self.names[idx] or s[].b(f) != self.ll:
            return NONE
        return s[].b(e)

    def minor_ok(mut self, e0: UInt32, m: Int, idx: Int) -> Bool:
        """Whether e0 is the type of minor premise m, for a constructor of
        type idx: `Pi fields hyps, C indices (ctor params fields)`, under the
        parameters, the motives and m minor premises."""
        var s = self.s
        var c = self.ctors[m]
        var nf = c.nfields
        var between = self.ntypes() + m
        var e = e0
        for k in range(nf):
            if kind(s, e) != E_PI or not self.lifted(self.fields[c.fields + k], s[].a(e), 0, Lift(k, 0, between)):
                return False
            e = s[].b(e)
        for r in range(c.nrecs):
            if kind(s, e) != E_PI:
                return False
            var rf = self.recs[c.recs + r]
            # the field's type, moved below the later fields and r hypotheses
            var up = nf - rf.field + r
            var l = Lift(rf.field, up, up + between)
            var t = self.fields[c.fields + rf.field]
            var h = s[].a(e)
            for q in range(rf.nargs):
                if kind(s, h) != E_PI or not self.lifted(self.plain(s[].a(t)), s[].a(h), q, l):
                    return False
                t = s[].b(t)
                h = s[].b(h)
            # C indices (field xs)
            if kind(s, h) != E_APP or not self.field_app_ok(s[].b(h), rf, nf + r):
                return False
            var f = self.indices(t, s[].a(h), self.nindices[rf.ind], rf.nargs, l)
            if f == NONE or not self.is_var(f, rf.nargs + r + nf + m + self.ntypes() - 1 - rf.ind):
                return False
            e = s[].b(e)
        var nr = c.nrecs
        if kind(s, e) != E_APP:
            return False
        var f = self.vars_down(s[].b(e), nf, nr)
        if f != NONE:
            f = self.vars_down(f, self.np, nr + nf + between)
        if f == NONE or kind(s, f) != E_CONST or s[].a(f) != c.name or s[].b(f) != self.ll:
            return False
        f = self.indices(c.result, s[].a(e), self.nindices[idx], 0, Lift(nf, nr, nr + between))
        return f != NONE and self.is_var(f, nr + nf + m + self.ntypes() - 1 - idx)

    def field_app_ok(self, e: UInt32, rf: RecField, inside: Int) -> Bool:
        """Whether e is field rf applied to its xs, which are the innermost
        binders, where `inside` binders, the fields first, come before them."""
        var f = self.vars_down(e, rf.nargs, 0)
        return f != NONE and self.is_var(f, rf.nargs + inside - 1 - rf.field)

    def rule_ok(mut self, e0: UInt32, m: Int, idx: Int, binders: List[UInt32], rec_names: List[UInt32], rec_ll: UInt32) -> Bool:
        """Whether e0 is the rule for constructor m, of type idx: `fun params
        motives minors fields, minor fields hyps`, where the hypothesis for a
        recursive field is `fun xs, I.rec params motives minors indices
        (field xs)`. binders has the recursor's types of the first three."""
        var s = self.s
        var c = self.ctors[m]
        var nf = c.nfields
        var between = self.ntypes() + len(self.ctors)
        var e = e0
        for x in binders:
            if kind(s, e) != E_LAM or not self.same(x, s[].a(e)):
                return False
            e = s[].b(e)
        for k in range(nf):
            if kind(s, e) != E_LAM or not self.lifted(self.fields[c.fields + k], s[].a(e), 0, Lift(k, 0, between)):
                return False
            e = s[].b(e)
        var r = c.nrecs
        while r > 0:
            r -= 1
            if kind(s, e) != E_APP:
                return False
            var rf = self.recs[c.recs + r]
            var up = nf - rf.field
            var l = Lift(rf.field, up, up + between)
            var t = self.fields[c.fields + rf.field]
            var h = s[].b(e)
            for q in range(rf.nargs):
                if kind(s, h) != E_LAM or not self.lifted(self.plain(s[].a(t)), s[].a(h), q, l):
                    return False
                t = s[].b(t)
                h = s[].b(h)
            if kind(s, h) != E_APP or not self.field_app_ok(s[].b(h), rf, nf):
                return False
            var f = self.indices(t, s[].a(h), self.nindices[rf.ind], rf.nargs, l)
            if f != NONE:
                f = self.vars_down(f, len(binders), rf.nargs + nf)
            if f == NONE or kind(s, f) != E_CONST or s[].a(f) != rec_names[rf.ind] or s[].b(f) != rec_ll:
                return False
            e = s[].a(e)
        e = self.vars_down(e, nf, 0)
        return e != NONE and self.is_var(e, nf + len(self.ctors) - 1 - m)

    def rec_type_ok(mut self, e0: UInt32, idx: Int, elim_level: UInt32, mut binders: List[UInt32]) -> Bool:
        """Whether e0 is the type of the recursor of type idx: `Pi params
        motives minors indices major, motive indices major`. The first
        recursor's types for the first three go into binders, and the others
        must have the same."""
        var s = self.s
        var nt = self.ntypes()
        var nm = len(self.ctors)
        var e = e0
        for i in range(self.np + nt + nm):
            if kind(s, e) != E_PI:
                return False
            var dom = s[].a(e)
            if idx > 0:
                if not self.same(binders[i], dom):
                    return False
            elif i < self.np:
                if not self.same(self.params[i], dom):
                    return False
            elif i < self.np + nt:
                if not self.motive_ok(dom, i - self.np, elim_level):
                    return False
            else:
                var m = i - self.np - nt
                if not self.minor_ok(dom, m, self.type_of_ctor(m)):
                    return False
            if idx == 0:
                binders.append(dom)
            e = s[].b(e)
        e = self.indices_and_major(e, idx, nt + nm)
        if e == NONE:
            return False
        var n = self.nindices[idx] + 1
        e = self.vars_down(e, n, 0)
        return e != NONE and self.is_var(e, n + nm + nt - 1 - idx)

    def type_of_ctor(self, m: Int) -> Int:
        var idx = 0
        while self.first_ctor[idx + 1] <= m:
            idx += 1
        return idx


def _same_ids(tc: TypeChecker, off: UInt32, n: UInt32, items: List[UInt32]) -> Bool:
    if Int(n) != len(items):
        return False
    for i in range(len(items)):
        if tc.env[].ids[Int(off) + i] != items[i]:
            return False
    return True


def quick_block(mut tc: TypeChecker, d: IndDecl, lparams: List[UInt32], nparams: Int) raises -> Bool:
    """Whether the block being checked, whose types and constructors are d, is
    right and so are its exported recursors. False, or an error, means that
    lojok.inductive must decide. If it is right, its constructors and
    recursors are marked verified, and its recursors, whose types are still to
    be checked, are in tc.deferred_recs."""
    var s = tc.s
    var env = tc.env
    var nt = len(d.names)
    # with the name `_nested` in the export, lojok.inductive looks for uses of
    # the reserved prefix
    if nt == 0 or tc.nested_in_export:
        return False
    var q = Quick(tc, nparams, d.names)
    var levels = List[UInt32](capacity=8)
    for i in range(len(lparams)):
        for j in range(i):
            if lparams[i] == lparams[j]:
                return False
        levels.append(mk_param(s, lparams[i]))
    q.ll = s[].level_list(levels)

    # check_inductive_types
    var rec_names = List[UInt32](capacity=4)
    var level = NONE
    for idx in range(nt):
        var name = d.names[idx]
        for x in range(4):
            if name == q.notes[x]:
                return False
        check_name(tc, name)
        rec_names.append(mk_name_str(s, name, "rec"))
        check_name(tc, rec_names[idx])
        var td = env[].decls[Int(env[].lookup(name))]
        td.kind = D_AXIOM
        td.value = NONE
        fast_check_decl(tc, td)
        var l = q.read_type(tc, idx, td.type)
        if l == NONE:
            return False
        if idx == 0:
            level = l
        elif not is_equivalent(s, l, level):
            return False
    var fl = d.flags[0]
    if fl.impredicative and not normalizes_to_zero(s, level):
        return False

    # check_constructors, where the types are axioms
    for idx in range(nt):
        var td = env[].decls[Int(env[].lookup(d.names[idx]))]
        td.kind = D_AXIOM
        td.value = NONE
        td.block = TMP_BLOCK
        tc.add_tmp(td)
    var sorts = List[UInt32](capacity=16)
    for idx in range(nt):
        q.first_ctor.append(len(q.ctors))
        for c in range(len(d.c_names[idx])):
            var n = d.c_names[idx][c]
            check_name(tc, n)
            var j = env[].lookup(n)
            var cd = env[].decls[Int(j)]
            if (
                cd.kind != D_CTOR or cd.type != d.c_types[idx][c] or cd.n0 != d.names[idx] or cd.n1 != UInt32(c)
                or cd.n2 != UInt32(nparams) or not _same_ids(tc, cd.lparams_off, cd.lparams_len, lparams)
            ):
                return False
            cd.kind = D_AXIOM
            cd.value = NONE
            fast_pi_sorts(tc, cd, sorts)
            if not q.read_ctor(tc, idx, j, level, fl.impredicative, sorts):
                return False
            if cd.n3 != UInt32(q.ctors[len(q.ctors) - 1].nfields):
                return False
    q.first_ctor.append(len(q.ctors))
    var nc = len(q.ctors)
    var is_rec = len(q.recs) > 0

    # the flags: check_projs_eta, check_k_target, check_large_elim, and what
    # _same_inductive compares
    var not_zero = is_not_zero(s, level)
    for idx in range(nt):
        var f = d.flags[idx]
        if f.impredicative != fl.impredicative or f.large_elim != fl.large_elim or f.k != fl.k:
            return False
        if f.has_eta and (not f.has_proj or is_rec):
            return False
        if f.has_proj and (q.first_ctor[idx + 1] - q.first_ctor[idx] != 1 or q.nindices[idx] != 0 or f.impredicative):
            return False
        var td = env[].decls[Int(env[].lookup(d.names[idx]))]
        if td.n1 != UInt32(q.nindices[idx]) or td.n2 != 0 or td.is_rec != is_rec:
            return False
    if fl.k and (nt != 1 or nc != 1 or q.ctors[0].nfields != 0 or not normalizes_to_zero(s, level)):
        return False
    if fl.large_elim:
        if fl.impredicative:
            return False
        if not not_zero and (nt > 1 or nc > 1 or (nc == 1 and not (fl.has_eta or fl.k))):
            return False

    # init_elim_level
    var rec_lparams = List[UInt32](capacity=8)
    var elim_level = UInt32(0)
    var rec_ll = q.ll
    if fl.large_elim:
        var u = intern_name(s, "u")
        var i = 1
        while u in lparams:
            u = name_append_after(s, intern_name(s, "u"), i)
            i += 1
        elim_level = mk_param(s, u)
        rec_lparams.append(u)
        levels.insert(0, elim_level)
        rec_ll = s[].level_list(levels)
    for x in lparams:
        rec_lparams.append(x)

    # the recursors
    var binders = List[UInt32](capacity=16)
    for idx in range(nt):
        var j = env[].lookup(rec_names[idx])
        if j == NONE:
            return False
        var e = env[].decls[Int(j)]
        if (
            e.kind != D_REC or e.safety != SAFE or e.block != tc.cur_block or e.k != fl.k
            or e.n0 != UInt32(nparams) or e.n1 != UInt32(q.nindices[idx]) or e.n2 != UInt32(nt) or e.n3 != UInt32(nc)
            or not _same_ids(tc, e.lparams_off, e.lparams_len, rec_lparams)
            or not _same_ids(tc, e.all_off, e.all_len, d.names)
            or not q.rec_type_ok(e.type, idx, elim_level, binders)
        ):
            return False
        # 4.38 makes no rules for a type that only eliminates to Prop
        var m0 = q.first_ctor[idx]
        var n = q.first_ctor[idx + 1] - m0 if fl.large_elim else 0
        if Int(e.list_len) != n:
            return False
        for r in range(n):
            var rule = tc.rule(e, r)
            ref c = q.ctors[m0 + r]
            if rule[0] != c.name or Int(rule[1]) != c.nfields:
                return False
            if not q.rule_ok(rule[2], m0 + r, idx, binders, rec_names, rec_ll):
                return False
        tc.deferred_recs.append(j)
    if tc.unknown:
        return False
    for x in q.ctors:
        env[].verified[Int(x.index)] = True
    for j in tc.deferred_recs:
        env[].verified[Int(j)] = True
    return True
