"""The reference type checker: a port of the official kernel's
`type_checker.cpp` at nightly-2026-11-14. Function names and the order of
every test follow the C++ source, so the two can be read side by side.

What is not ported yet goes through `unsupported`, which marks the current
declaration's outcome unknown: recursor and quotient reduction, the Nat and
String literal extensions. A declaration whose check reached such a site
is never accepted or rejected (see check.mojo).

Caches are keyed by node id, where the official kernel keys them by
structural equality. Every cached function is pure for a given declaration,
so this only lowers the hit rate. With `verify` set, every cache hit is
recomputed without caches and compared; `mismatches` counts differences.
"""

from std.collections import Dict, Set

from lojok.env import (
    Env, Decl, D_AXIOM, D_DEF, D_THM, D_OPAQUE, D_QUOT, D_INDUCT, D_CTOR, D_REC,
    HINT_OPAQUE, HINT_ABBREV, HINT_REGULAR, SAFE, UNSAFE, PARTIAL,
)
from lojok.expr import (
    kind, is_binder, has_fvar, has_lparam, has_loose_bvars, mk_app, mk_binder,
    mk_let, mk_sort, mk_const, mk_bvar, mk_fvar, mk_proj, mk_app_n, mk_rev_app,
    get_app_fn, get_app_num_args, get_app_args, get_app_rev_args, instantiate_n,
    instantiate_rev_n, instantiate1, instantiate_rev, lower_loose_bvars,
    has_loose_bvar, abstract, level_list_items, instantiate_lparams,
    cheap_beta_reduce, expr_eq,
)
from lojok.level import SPtr, mk_succ, mk_imax, is_equivalent, normalizes_to_zero, has_undef_param
from lojok.store import (
    Store, NONE, E_BVAR, E_SORT, E_CONST, E_APP, E_LAM, E_PI, E_LET, E_NAT,
    E_STR, E_PROJ, E_FVAR,
)

comptime EPtr = Pointer[Env, MutUntrackedOrigin]

comptime L_TRUE = 1
comptime L_FALSE = 0
comptime L_UNDEF = -1

comptime R_CONTINUE = 0
comptime R_UNKNOWN = 1
comptime R_EQUAL = 2
comptime R_DIFF = 3


def intern_name(s: SPtr, dotted: String) raises -> UInt32:
    """The name id of a dotted ASCII name such as "Nat.succ"."""
    var b = dotted.as_bytes()
    var p = Pointer[UInt8, ImmUntrackedOrigin](unsafe_from_address=Int(dotted.unsafe_ptr()))
    var parent = UInt32(0)
    var start = 0
    for i in range(len(b) + 1):
        if i == len(b) or b[i] == 46:
            parent = s[].name_str(parent, p, start, i - start)
            start = i + 1
    return parent


struct TypeChecker(Movable):
    var s: SPtr
    var env: EPtr
    var cur: UInt32
    """Index of the declaration being checked."""
    var unknown: Bool
    var reason: String
    var read_unverified: Bool
    """Set when the check read inductive metadata that replay never
    verifies (numIndices, isRec). A failure after that is not trusted."""
    var forward_refs: Int
    var lps: List[UInt32]
    var check_lps: Bool
    var fv_type: List[UInt32]
    var fv_val: List[UInt32]
    var infer_only_cache: Dict[UInt32, UInt32]
    var infer_check_cache: Dict[UInt32, UInt32]
    var whnf_core_cache: Dict[UInt32, UInt32]
    var whnf_cache: Dict[UInt32, UInt32]
    var unfold_cache: Dict[UInt32, UInt32]
    var success: Set[UInt64]
    var failure: Set[UInt64]
    var eager: Bool
    var verify: Bool
    var nocache: Int
    var mismatches: Int
    var hits: Int
    # names the kernel treats specially
    var n_bool_true: UInt32
    var n_eager: UInt32
    var n_nat_zero: UInt32
    var n_nat_succ: UInt32
    var n_string_of_list: UInt32
    var nat_bin_ops: List[UInt32]

    def __init__(out self, s: SPtr, env: EPtr, verify: Bool) raises:
        self.s = s
        self.env = env
        self.cur = 0
        self.unknown = False
        self.reason = String()
        self.read_unverified = False
        self.forward_refs = 0
        self.lps = List[UInt32]()
        self.check_lps = False
        self.fv_type = List[UInt32]()
        self.fv_val = List[UInt32]()
        self.infer_only_cache = Dict[UInt32, UInt32]()
        self.infer_check_cache = Dict[UInt32, UInt32]()
        self.whnf_core_cache = Dict[UInt32, UInt32]()
        self.whnf_cache = Dict[UInt32, UInt32]()
        self.unfold_cache = Dict[UInt32, UInt32]()
        self.success = Set[UInt64]()
        self.failure = Set[UInt64]()
        self.eager = False
        self.verify = verify
        self.nocache = 0
        self.mismatches = 0
        self.hits = 0
        self.n_bool_true = intern_name(s, "Bool.true")
        self.n_eager = intern_name(s, "eagerReduce")
        self.n_nat_zero = intern_name(s, "Nat.zero")
        self.n_nat_succ = intern_name(s, "Nat.succ")
        self.n_string_of_list = intern_name(s, "String.ofList")
        self.nat_bin_ops = List[UInt32]()
        for op in [
            "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.mod", "Nat.div",
            "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
        ]:
            self.nat_bin_ops.append(intern_name(s, op))

    def begin(mut self, cur: UInt32, lps: List[UInt32]):
        """Start a declaration. Caches belong to one declaration, as in the
        official kernel, where each declaration gets a new checker."""
        self.cur = cur
        self.unknown = False
        self.reason = String()
        self.read_unverified = False
        self.lps = lps.copy()
        self.check_lps = False
        self.fv_type.clear()
        self.fv_val.clear()
        self.infer_only_cache = Dict[UInt32, UInt32]()
        self.infer_check_cache = Dict[UInt32, UInt32]()
        self.whnf_core_cache = Dict[UInt32, UInt32]()
        self.whnf_cache = Dict[UInt32, UInt32]()
        self.unfold_cache = Dict[UInt32, UInt32]()
        self.success = Set[UInt64]()
        self.failure = Set[UInt64]()
        self.eager = False

    def unsupported(mut self, why: String) raises:
        """Mark the declaration unknown and stop checking it: an unknown
        outcome cannot become accept or reject."""
        if not self.unknown:
            self.reason = why
        self.unknown = True
        raise Error("unknown: " + why)

    # ------------------------------------------------------------------
    # environment

    def find_const(mut self, name: UInt32) raises -> UInt32:
        """The declaration index of `name` as the official replay sees it
        while checking declaration `cur`, or NONE when it is absent. Replay
        never adds unsafe or partial constants, and a constant is absent
        while it is itself being checked. A constant declared later in the
        file is present for replay, which checks it first; lojok checks in
        file order, so such a reference makes the outcome unknown."""
        var i = self.env[].lookup(name)
        if i == NONE:
            return NONE
        var d = self.env[].decls[Int(i)]
        if d.safety != SAFE:
            return NONE
        if i == self.cur:
            return NONE
        if i > self.cur:
            self.forward_refs += 1
            self.unsupported("reference to a later declaration")
        return i

    def get_const(mut self, name: UInt32) raises -> Decl:
        var i = self.find_const(name)
        if i == NONE:
            raise Error("kernel: unknown constant '" + self.s[].name_to_string(name) + "'")
        return self.env[].decls[Int(i)]

    def decl_lparams(self, d: Decl) -> List[UInt32]:
        var out = List[UInt32]()
        for i in range(Int(d.lparams_len)):
            out.append(self.env[].ids[Int(d.lparams_off) + i])
        return out^

    def levels(self, ll: UInt32) -> List[UInt32]:
        var out = List[UInt32]()
        level_list_items(self.s, ll, out)
        return out^

    def num_levels(self, ll: UInt32) -> Int:
        return Int(self.s[].ll_len.unsafe_get(Int(ll)))

    def inst_type_lparams(mut self, d: Decl, ll: UInt32) raises -> UInt32:
        if self.num_levels(ll) == 0 or not has_lparam(self.s, d.type):
            return d.type
        return instantiate_lparams(self.s, d.type, self.decl_lparams(d), self.levels(ll))

    def inst_value_lparams(mut self, d: Decl, ll: UInt32) raises -> UInt32:
        if self.num_levels(ll) == 0 or not has_lparam(self.s, d.value):
            return d.value
        return instantiate_lparams(self.s, d.value, self.decl_lparams(d), self.levels(ll))

    def is_non_rec_structure(mut self, name: UInt32) raises -> Bool:
        var d = self.get_const(name)
        if d.kind != D_INDUCT or d.list_len != 1:
            return False
        self.read_unverified = True
        return d.n1 == 0 and not d.is_rec

    # ------------------------------------------------------------------
    # local context

    def mk_local(mut self, ty: UInt32, val: UInt32) raises -> UInt32:
        var i = UInt32(len(self.fv_type))
        self.fv_type.append(ty)
        self.fv_val.append(val)
        return mk_fvar(self.s, i)

    def fvar_value(self, e: UInt32) -> UInt32:
        return self.fv_val[Int(self.s[].a(e))]

    def mk_binding(mut self, fvars: List[UInt32], body: UInt32, is_lambda: Bool, remove_dead_let: Bool) raises -> UInt32:
        """local_ctx::mk_binding: abstract `fvars` out of `body`."""
        var n = len(fvars)
        var r = abstract(self.s, body, fvars, n)
        var i = n
        while i > 0:
            i -= 1
            var fi = Int(self.s[].a(fvars[i]))
            var val = self.fv_val[fi]
            if val != NONE:
                if not remove_dead_let or has_loose_bvar(self.s, r, 0):
                    var ty = abstract(self.s, self.fv_type[fi], fvars, i)
                    var v = abstract(self.s, val, fvars, i)
                    r = mk_let(self.s, ty, v, r)
                else:
                    r = lower_loose_bvars(self.s, r, 1, 1)
            else:
                var ty = abstract(self.s, self.fv_type[fi], fvars, i)
                r = mk_binder(self.s, E_LAM if is_lambda else E_PI, ty, r)
        return r

    # ------------------------------------------------------------------
    # caches

    @always_inline
    def _caching(self) -> Bool:
        return self.nocache == 0

    def _check_hit(mut self, got: UInt32, want: UInt32) raises:
        if not expr_eq(self.s, got, want):
            self.mismatches += 1

    @always_inline
    def _pair(self, t: UInt32, s: UInt32) -> UInt64:
        return (UInt64(min(t, s)) << 32) | UInt64(max(t, s))

    def failed_before(mut self, t: UInt32, s: UInt32) raises -> Bool:
        """Used only by the same-definition shortcut in lazy delta, so a hit
        stands for a failed is_def_eq_levels/is_def_eq_args on the pair."""
        if not self._caching() or not self._pair(t, s) in self.failure:
            return False
        self.hits += 1
        if self.verify:
            self.nocache += 1
            var ft = get_app_fn(self.s, t)
            var fs = get_app_fn(self.s, s)
            var r = self.is_def_eq_levels(self.s[].b(ft), self.s[].b(fs)) and self.is_def_eq_args(t, s)
            self.nocache -= 1
            if r:
                self.mismatches += 1
        return True

    def cache_failure(mut self, t: UInt32, s: UInt32):
        if self._caching():
            self.failure.add(self._pair(t, s))

    def succeeded_before(mut self, t: UInt32, s: UInt32) raises -> Bool:
        if not self._caching() or not self._pair(t, s) in self.success:
            return False
        self.hits += 1
        if self.verify:
            self.nocache += 1
            var r = self.is_def_eq_core(t, s)
            self.nocache -= 1
            if not r:
                self.mismatches += 1
        return True

    def cache_success(mut self, t: UInt32, s: UInt32):
        if self._caching():
            self.success.add(self._pair(t, s))

    # ------------------------------------------------------------------
    # inference

    def ensure_sort_core(mut self, e: UInt32) raises -> UInt32:
        if kind(self.s, e) == E_SORT:
            return e
        var ne = self.whnf(e)
        if kind(self.s, ne) == E_SORT:
            return ne
        raise Error("kernel: type expected")

    def ensure_pi_core(mut self, e: UInt32) raises -> UInt32:
        if kind(self.s, e) == E_PI:
            return e
        var ne = self.whnf(e)
        if kind(self.s, ne) == E_PI:
            return ne
        raise Error("kernel: function expected")

    def check_level(mut self, l: UInt32) raises:
        if self.check_lps and has_undef_param(self.s, l, self.lps):
            raise Error("kernel: invalid reference to undefined universe level parameter")

    def infer_fvar(mut self, e: UInt32) raises -> UInt32:
        return self.fv_type[Int(self.s[].a(e))]

    def infer_constant(mut self, e: UInt32, infer_only: Bool) raises -> UInt32:
        var d = self.get_const(self.s[].a(e))
        var ll = self.s[].b(e)
        if Int(d.lparams_len) != self.num_levels(ll):
            raise Error("kernel: incorrect number of universe levels parameters")
        if not infer_only:
            # get_const already treats unsafe and partial constants as absent
            var ls = self.levels(ll)
            for i in range(len(ls)):
                self.check_level(ls[i])
        return self.inst_type_lparams(d, ll)

    def infer_lambda(mut self, e0: UInt32, infer_only: Bool) raises -> UInt32:
        var fvars = List[UInt32]()
        var e = e0
        while kind(self.s, e) == E_LAM:
            var d = instantiate_rev(self.s, self.s[].a(e), fvars)
            if not infer_only:
                _ = self.ensure_sort_core(self.infer_type_core(d, infer_only))
            fvars.append(self.mk_local(d, NONE))
            e = self.s[].b(e)
        var r = self.infer_type_core(instantiate_rev(self.s, e, fvars), infer_only)
        r = cheap_beta_reduce(self.s, r)
        return self.mk_binding(fvars, r, False, False)

    def infer_pi(mut self, e0: UInt32, infer_only: Bool) raises -> UInt32:
        var fvars = List[UInt32]()
        var us = List[UInt32]()
        var e = e0
        while kind(self.s, e) == E_PI:
            var d = instantiate_rev(self.s, self.s[].a(e), fvars)
            var t1 = self.ensure_sort_core(self.infer_type_core(d, infer_only))
            us.append(self.s[].a(t1))
            fvars.append(self.mk_local(d, NONE))
            e = self.s[].b(e)
        e = instantiate_rev(self.s, e, fvars)
        var srt = self.ensure_sort_core(self.infer_type_core(e, infer_only))
        var r = self.s[].a(srt)
        var i = len(fvars)
        while i > 0:
            i -= 1
            r = mk_imax(self.s, us[i], r)
        return mk_sort(self.s, r)

    def is_eager_reduce(self, e: UInt32) -> Bool:
        var f = get_app_fn(self.s, e)
        return kind(self.s, f) == E_CONST and self.s[].a(f) == self.n_eager and get_app_num_args(self.s, e) == 2

    def infer_app(mut self, e: UInt32, infer_only: Bool) raises -> UInt32:
        if not infer_only:
            var f_type = self.ensure_pi_core(self.infer_type_core(self.s[].a(e), infer_only))
            var a_type = self.infer_type_core(self.s[].b(e), infer_only)
            var d_type = self.s[].a(f_type)
            if self.is_eager_reduce(self.s[].b(e)):
                var saved = self.eager
                self.eager = True
                var ok = self.is_def_eq(a_type, d_type)
                self.eager = saved
                if not ok:
                    raise Error("kernel: application type mismatch")
            elif not self.is_def_eq(a_type, d_type):
                raise Error("kernel: application type mismatch")
            return instantiate1(self.s, self.s[].b(f_type), self.s[].b(e))
        var args = List[UInt32]()
        var f = get_app_args(self.s, e, args)
        var f_type = self.infer_type_core(f, True)
        var j = 0
        var nargs = len(args)
        for i in range(nargs):
            if kind(self.s, f_type) == E_PI:
                f_type = self.s[].b(f_type)
            else:
                f_type = instantiate_rev_n(self.s, f_type, args, j, i - j)
                f_type = self.ensure_pi_core(f_type)
                f_type = self.s[].b(f_type)
                j = i
        return instantiate_rev_n(self.s, f_type, args, j, nargs - j)

    def infer_let(mut self, e0: UInt32, infer_only: Bool) raises -> UInt32:
        var fvars = List[UInt32]()
        var e = e0
        while kind(self.s, e) == E_LET:
            var ty = instantiate_rev(self.s, self.s[].a(e), fvars)
            var val = instantiate_rev(self.s, self.s[].b(e), fvars)
            if not infer_only:
                _ = self.ensure_sort_core(self.infer_type_core(ty, infer_only))
                var val_type = self.infer_type_core(val, infer_only)
                if not self.is_def_eq(val_type, ty):
                    raise Error("kernel: let value type mismatch")
            fvars.append(self.mk_local(ty, val))
            e = self.s[].c(e)
        var r = self.infer_type_core(instantiate_rev(self.s, e, fvars), infer_only)
        r = cheap_beta_reduce(self.s, r)
        return self.mk_binding(fvars, r, False, True)

    def infer_proj(mut self, e: UInt32, infer_only: Bool) raises -> UInt32:
        var struct_ = self.s[].a(e)
        var sname = self.s[].b(e)
        var idx = Int(self.s[].c(e))
        var ty = self.whnf(self.infer_type_core(struct_, infer_only))
        var args = List[UInt32]()
        var I = get_app_args(self.s, ty, args)
        if kind(self.s, I) != E_CONST:
            raise Error("kernel: invalid projection")
        var I_name = self.s[].a(I)
        if I_name != sname:
            raise Error("kernel: invalid projection")
        var I_info = self.get_const(I_name)
        if I_info.kind != D_INDUCT:
            raise Error("kernel: invalid projection")
        if I_info.list_len != 1:
            raise Error("kernel: invalid projection")
        self.read_unverified = True
        if len(args) != Int(I_info.n0 + I_info.n1):
            raise Error("kernel: invalid projection")
        var c_info = self.get_const(self.env[].ids[Int(I_info.list_off)])
        var r = self.inst_type_lparams(c_info, self.s[].b(I))
        for i in range(Int(I_info.n0)):
            r = self.whnf(r)
            if kind(self.s, r) != E_PI:
                raise Error("kernel: invalid projection")
            r = instantiate1(self.s, self.s[].b(r), args[i])
        var is_prop_type = self.is_prop(ty)
        for i in range(idx):
            r = self.whnf(r)
            if kind(self.s, r) != E_PI:
                raise Error("kernel: invalid projection")
            if has_loose_bvars(self.s, self.s[].b(r)):
                if is_prop_type and not self.is_prop(self.s[].a(r)):
                    raise Error("kernel: invalid projection")
                r = instantiate1(self.s, self.s[].b(r), mk_proj(self.s, I_name, UInt32(i), struct_))
            else:
                r = self.s[].b(r)
        r = self.whnf(r)
        if kind(self.s, r) != E_PI:
            raise Error("kernel: invalid projection")
        r = self.s[].a(r)
        if is_prop_type and not self.is_prop(r):
            raise Error("kernel: invalid projection")
        return r

    def infer_lit(mut self, e: UInt32) raises -> UInt32:
        var n = intern_name(self.s, "Nat") if kind(self.s, e) == E_NAT else intern_name(self.s, "String")
        return mk_const(self.s, n, 0)

    def infer_type_core(mut self, e: UInt32, infer_only: Bool) raises -> UInt32:
        if has_loose_bvars(self.s, e):
            raise Error("kernel: type checker does not support loose bound variables")
        if self._caching():
            var hit = self.infer_only_cache.get(e) if infer_only else self.infer_check_cache.get(e)
            if hit:
                self.hits += 1
                if self.verify:
                    self.nocache += 1
                    var want = self._infer_uncached(e, infer_only)
                    self.nocache -= 1
                    self._check_hit(hit.value(), want)
                return hit.value()
        var r = self._infer_uncached(e, infer_only)
        if self._caching():
            if infer_only:
                self.infer_only_cache[e] = r
            else:
                self.infer_check_cache[e] = r
        return r

    def _infer_uncached(mut self, e: UInt32, infer_only: Bool) raises -> UInt32:
        var k = kind(self.s, e)
        if k == E_NAT or k == E_STR:
            return self.infer_lit(e)
        if k == E_PROJ:
            return self.infer_proj(e, infer_only)
        if k == E_FVAR:
            return self.infer_fvar(e)
        if k == E_SORT:
            if not infer_only:
                self.check_level(self.s[].a(e))
            return mk_sort(self.s, mk_succ(self.s, self.s[].a(e)))
        if k == E_CONST:
            return self.infer_constant(e, infer_only)
        if k == E_LAM:
            return self.infer_lambda(e, infer_only)
        if k == E_PI:
            return self.infer_pi(e, infer_only)
        if k == E_APP:
            return self.infer_app(e, infer_only)
        if k == E_LET:
            return self.infer_let(e, infer_only)
        raise Error("unexpected bound variable")

    def infer(mut self, e: UInt32) raises -> UInt32:
        return self.infer_type_core(e, True)

    def check(mut self, e: UInt32) raises -> UInt32:
        """Type-check `e`, requiring its level parameters to be the
        declaration's."""
        var saved = self.check_lps
        self.check_lps = True
        var r = self.infer_type_core(e, False)
        self.check_lps = saved
        return r

    def is_prop(mut self, e: UInt32) raises -> Bool:
        var srt = self.ensure_sort_core(self.infer(e))
        return normalizes_to_zero(self.s, self.s[].a(srt))

    # ------------------------------------------------------------------
    # reduction

    def reduce_recursor(mut self, e: UInt32, cheap_rec: Bool, cheap_proj: Bool) raises -> UInt32:
        var f = get_app_fn(self.s, e)
        if kind(self.s, f) != E_CONST:
            return NONE
        var i = self.env[].lookup(self.s[].a(f))
        if i == NONE:
            return NONE
        var dk = self.env[].decls[Int(i)].kind
        if dk == D_REC or dk == D_QUOT:
            self.unsupported("recursor or quotient reduction")
        return NONE

    def whnf_fvar(mut self, e: UInt32, cheap_rec: Bool, cheap_proj: Bool) raises -> UInt32:
        var v = self.fvar_value(e)
        if v != NONE:
            return self.whnf_core(v, cheap_rec, cheap_proj)
        return e

    def reduce_proj_core(mut self, c: UInt32, sname: UInt32, idx: Int) raises -> UInt32:
        if kind(self.s, c) == E_STR:
            self.unsupported("projection of a string literal")
            return NONE
        var args = List[UInt32]()
        var mk = get_app_args(self.s, c, args)
        if kind(self.s, mk) != E_CONST:
            return NONE
        var info = self.get_const(self.s[].a(mk))
        if info.kind != D_CTOR:
            return NONE
        if info.n0 != sname:
            return NONE
        var nparams = Int(info.n2)
        if nparams + idx < len(args):
            return args[nparams + idx]
        return NONE

    def reduce_proj(mut self, e: UInt32, cheap_rec: Bool, cheap_proj: Bool) raises -> UInt32:
        var c: UInt32
        if cheap_proj:
            c = self.whnf_core(self.s[].a(e), cheap_rec, cheap_proj)
        else:
            c = self.whnf(self.s[].a(e))
        return self.reduce_proj_core(c, self.s[].b(e), Int(self.s[].c(e)))

    def whnf_core(mut self, e: UInt32, cheap_rec: Bool = False, cheap_proj: Bool = False) raises -> UInt32:
        var k = kind(self.s, e)
        if k == E_FVAR:
            if self.fvar_value(e) == NONE:
                return e
        elif k != E_APP and k != E_LET and k != E_PROJ:
            return e
        if self._caching():
            var hit = self.whnf_core_cache.get(e)
            if hit:
                self.hits += 1
                if self.verify:
                    self.nocache += 1
                    # entries are stored by full (non-cheap) calls only
                    var want = self._whnf_core_uncached(e, False, False)
                    self.nocache -= 1
                    self._check_hit(hit.value(), want)
                return hit.value()
        var r = self._whnf_core_uncached(e, cheap_rec, cheap_proj)
        if k != E_FVAR and not cheap_rec and not cheap_proj and self._caching():
            self.whnf_core_cache[e] = r
        return r

    def _whnf_core_uncached(mut self, e: UInt32, cheap_rec: Bool, cheap_proj: Bool) raises -> UInt32:
        var k = kind(self.s, e)
        if k == E_FVAR:
            return self.whnf_fvar(e, cheap_rec, cheap_proj)
        if k == E_PROJ:
            var m = self.reduce_proj(e, cheap_rec, cheap_proj)
            if m != NONE:
                return self.whnf_core(m, cheap_rec, cheap_proj)
            return e
        if k == E_APP:
            var rev = List[UInt32]()
            var f0 = get_app_rev_args(self.s, e, rev)
            var f = self.whnf_core(f0, cheap_rec, cheap_proj)
            if kind(self.s, f) == E_LAM:
                var m = 1
                var num_args = len(rev)
                while kind(self.s, self.s[].b(f)) == E_LAM and m < num_args:
                    f = self.s[].b(f)
                    m += 1
                var body = instantiate_n(self.s, self.s[].b(f), rev, num_args - m, m)
                return self.whnf_core(mk_rev_app(self.s, body, num_args - m, rev), cheap_rec, cheap_proj)
            if f == f0:
                var r = self.reduce_recursor(e, cheap_rec, cheap_proj)
                if r != NONE:
                    return self.whnf_core(r, cheap_rec, cheap_proj)
                return e
            return self.whnf_core(mk_rev_app(self.s, f, len(rev), rev), cheap_rec, cheap_proj)
        # let
        return self.whnf_core(instantiate1(self.s, self.s[].c(e), self.s[].b(e)), cheap_rec, cheap_proj)

    def is_delta(mut self, e: UInt32) raises -> UInt32:
        """The declaration index to unfold at the head of `e`, or NONE."""
        var f = get_app_fn(self.s, e)
        if kind(self.s, f) != E_CONST:
            return NONE
        var i = self.find_const(self.s[].a(f))
        if i == NONE:
            return NONE
        var d = self.env[].decls[Int(i)]
        if (d.kind == D_DEF or d.kind == D_THM) and self.num_levels(self.s[].b(f)) == Int(d.lparams_len):
            return i
        return NONE

    def unfold_definition_core(mut self, e: UInt32) raises -> UInt32:
        if kind(self.s, e) != E_CONST:
            return NONE
        var i = self.is_delta(e)
        if i == NONE:
            return NONE
        var d = self.env[].decls[Int(i)]
        var ll = self.s[].b(e)
        if self.num_levels(ll) > 0:
            if self._caching():
                var hit = self.unfold_cache.get(e)
                if hit:
                    self.hits += 1
                    if self.verify:
                        self._check_hit(hit.value(), self.inst_value_lparams(d, ll))
                    return hit.value()
            var r = self.inst_value_lparams(d, ll)
            if self._caching():
                self.unfold_cache[e] = r
            return r
        return self.inst_value_lparams(d, ll)

    def unfold_definition(mut self, e: UInt32) raises -> UInt32:
        if kind(self.s, e) == E_APP:
            var rev = List[UInt32]()
            var f0 = get_app_rev_args(self.s, e, rev)
            var f = self.unfold_definition_core(f0)
            if f == NONE:
                return NONE
            return mk_rev_app(self.s, f, len(rev), rev)
        return self.unfold_definition_core(e)

    def is_const_named(self, e: UInt32, name: UInt32) -> Bool:
        return kind(self.s, e) == E_CONST and self.s[].a(e) == name

    def reduce_nat(mut self, e: UInt32) raises -> UInt32:
        var nargs = get_app_num_args(self.s, e)
        if nargs == 1:
            var f = self.s[].a(e)
            if self.is_const_named(f, self.n_nat_succ) and self.num_levels(self.s[].b(f)) == 0:
                self.unsupported("Nat literal extension")
        elif nargs == 2:
            var f = self.s[].a(self.s[].a(e))
            if kind(self.s, f) == E_CONST and self.num_levels(self.s[].b(f)) == 0:
                var n = self.s[].a(f)
                for i in range(len(self.nat_bin_ops)):
                    if self.nat_bin_ops[i] == n:
                        self.unsupported("Nat literal extension")
        return NONE

    def whnf(mut self, e: UInt32) raises -> UInt32:
        var k = kind(self.s, e)
        if k == E_BVAR or k == E_SORT or k == E_PI or k == E_NAT or k == E_STR:
            return e
        if k == E_FVAR and self.fvar_value(e) == NONE:
            return e
        if self._caching():
            var hit = self.whnf_cache.get(e)
            if hit:
                self.hits += 1
                if self.verify:
                    self.nocache += 1
                    var want = self._whnf_uncached(e)
                    self.nocache -= 1
                    self._check_hit(hit.value(), want)
                return hit.value()
        var r = self._whnf_uncached(e)
        if self._caching():
            self.whnf_cache[e] = r
        return r

    def _whnf_uncached(mut self, e: UInt32) raises -> UInt32:
        var t = e
        while True:
            var t1 = self.whnf_core(t)
            var v = self.reduce_nat(t1)
            if v != NONE:
                return v
            var next = self.unfold_definition(t1)
            if next == NONE:
                return t1
            t = next

    # ------------------------------------------------------------------
    # definitional equality

    def is_def_eq_binding(mut self, t0: UInt32, s0: UInt32) raises -> Bool:
        var k = kind(self.s, t0)
        var subst = List[UInt32]()
        var t = t0
        var s = s0
        while True:
            var var_s_type = NONE
            if not expr_eq(self.s, self.s[].a(t), self.s[].a(s)):
                var_s_type = instantiate_rev(self.s, self.s[].a(s), subst)
                var var_t_type = instantiate_rev(self.s, self.s[].a(t), subst)
                if not self.is_def_eq(var_t_type, var_s_type):
                    return False
            if has_loose_bvars(self.s, self.s[].b(t)) or has_loose_bvars(self.s, self.s[].b(s)):
                if var_s_type == NONE:
                    var_s_type = instantiate_rev(self.s, self.s[].a(s), subst)
                subst.append(self.mk_local(var_s_type, NONE))
            else:
                subst.append(mk_const(self.s, intern_name(self.s, "dontcare"), 0))
            t = self.s[].b(t)
            s = self.s[].b(s)
            if kind(self.s, t) != k or kind(self.s, s) != k:
                break
        return self.is_def_eq(instantiate_rev(self.s, t, subst), instantiate_rev(self.s, s, subst))

    def is_def_eq_levels(mut self, l1: UInt32, l2: UInt32) raises -> Bool:
        """Level lists, given as level-list ids."""
        var a = self.levels(l1)
        var b = self.levels(l2)
        if len(a) != len(b):
            return False
        for i in range(len(a)):
            if not is_equivalent(self.s, a[i], b[i]):
                return False
        return True

    def quick_is_def_eq(mut self, t: UInt32, s: UInt32) raises -> Int:
        if expr_eq(self.s, t, s) or self.succeeded_before(t, s):
            return L_TRUE
        var k = kind(self.s, t)
        if k == kind(self.s, s):
            if k == E_LAM or k == E_PI:
                return L_TRUE if self.is_def_eq_binding(t, s) else L_FALSE
            if k == E_SORT:
                return L_TRUE if is_equivalent(self.s, self.s[].a(t), self.s[].a(s)) else L_FALSE
            if k == E_NAT or k == E_STR:
                return L_TRUE if self.s[].lit_eq(t, s) else L_FALSE
        return L_UNDEF

    def is_def_eq_args(mut self, t0: UInt32, s0: UInt32) raises -> Bool:
        var t = t0
        var s = s0
        while kind(self.s, t) == E_APP and kind(self.s, s) == E_APP:
            if not self.is_def_eq(self.s[].b(t), self.s[].b(s)):
                return False
            t = self.s[].a(t)
            s = self.s[].a(s)
        return kind(self.s, t) != E_APP and kind(self.s, s) != E_APP

    def try_eta_expansion_core(mut self, t: UInt32, s: UInt32) raises -> Bool:
        if kind(self.s, t) == E_LAM and kind(self.s, s) != E_LAM:
            var s_type = self.whnf(self.infer(s))
            if kind(self.s, s_type) != E_PI:
                return False
            var body = mk_app(self.s, s, mk_bvar(self.s, 0))
            var new_s = mk_binder(self.s, E_LAM, self.s[].a(s_type), body)
            return self.is_def_eq(t, new_s)
        return False

    def try_eta_expansion(mut self, t: UInt32, s: UInt32) raises -> Bool:
        return self.try_eta_expansion_core(t, s) or self.try_eta_expansion_core(s, t)

    def try_eta_struct_core(mut self, t0: UInt32, s0: UInt32) raises -> Bool:
        var t = t0
        var s = s0
        var sf = get_app_fn(self.s, s)
        if kind(self.s, sf) != E_CONST:
            return False
        var sf_info = self.get_const(self.s[].a(sf))
        if sf_info.kind != D_CTOR:
            return False
        if not self.is_non_rec_structure(sf_info.n0):
            return False
        var t_type = self.infer(t)
        var s_type = self.infer(s)
        if not self.is_def_eq(t_type, s_type):
            return False
        var nparams = Int(sf_info.n2)
        var num_ctor_args = nparams + Int(sf_info.n3)
        if get_app_num_args(self.s, s) < num_ctor_args:
            var fvars = List[UInt32]()
            while kind(self.s, s_type) == E_PI:
                var x = self.mk_local(self.s[].a(s_type), NONE)
                fvars.append(x)
                s_type = instantiate1(self.s, self.s[].b(s_type), x)
            t = mk_app_n(self.s, t, fvars, 0, len(fvars))
            s = mk_app_n(self.s, s, fvars, 0, len(fvars))
        var s_args = List[UInt32]()
        _ = get_app_args(self.s, s, s_args)
        for i in range(nparams, len(s_args)):
            var proj = mk_proj(self.s, sf_info.n0, UInt32(i - nparams), t)
            if not self.is_def_eq(proj, s_args[i]):
                return False
        return True

    def try_eta_struct(mut self, t: UInt32, s: UInt32) raises -> Bool:
        return self.try_eta_struct_core(t, s) or self.try_eta_struct_core(s, t)

    def is_def_eq_app(mut self, t: UInt32, s: UInt32) raises -> Bool:
        if kind(self.s, t) == E_APP and kind(self.s, s) == E_APP:
            var t_args = List[UInt32]()
            var s_args = List[UInt32]()
            var t_fn = get_app_args(self.s, t, t_args)
            var s_fn = get_app_args(self.s, s, s_args)
            if self.is_def_eq(t_fn, s_fn) and len(t_args) == len(s_args):
                for i in range(len(t_args)):
                    if not self.is_def_eq(t_args[i], s_args[i]):
                        return False
                return True
        return False

    def is_def_eq_proof_irrel(mut self, t: UInt32, s: UInt32) raises -> Int:
        var t_type = self.infer(t)
        if not self.is_prop(t_type):
            return L_UNDEF
        var s_type = self.infer(s)
        return L_TRUE if self.is_def_eq(t_type, s_type) else L_FALSE

    def try_unfold_proj_app(mut self, e: UInt32) raises -> UInt32:
        var f = get_app_fn(self.s, e)
        if kind(self.s, f) == E_PROJ:
            var e_new = self.whnf_core(e)
            return e_new if e_new != e else NONE
        return NONE

    def _hint_cmp(self, a: Decl, b: Decl) -> Int:
        """compare(reducibility_hints): -1 unfolds a, 1 unfolds b, 0 both.
        Only definitions carry hints; everything else counts as opaque."""
        var ka = a.hint if a.kind == D_DEF else HINT_OPAQUE
        var kb = b.hint if b.kind == D_DEF else HINT_OPAQUE
        if ka == kb:
            if ka == HINT_REGULAR:
                var ha = a.height
                var hb = b.height
                if ha == hb:
                    return 0
                return -1 if ha > hb else 1
            return 0
        if ka == HINT_OPAQUE:
            return 1
        if kb == HINT_OPAQUE:
            return -1
        if ka == HINT_ABBREV:
            return -1
        return 1

    def _unfold_whnf(mut self, e: UInt32) raises -> UInt32:
        var u = self.unfold_definition(e)
        if u == NONE:
            raise Error("internal: unfold failed after is_delta")
        return self.whnf_core(u, False, True)

    def lazy_delta_reduction_step(mut self, mut t_n: UInt32, mut s_n: UInt32) raises -> Int:
        var d_t = self.is_delta(t_n)
        var d_s = self.is_delta(s_n)
        if d_t == NONE and d_s == NONE:
            return R_UNKNOWN
        elif d_t != NONE and d_s == NONE:
            var s_new = self.try_unfold_proj_app(s_n)
            if s_new != NONE:
                s_n = s_new
            else:
                t_n = self._unfold_whnf(t_n)
        elif d_t == NONE and d_s != NONE:
            var t_new = self.try_unfold_proj_app(t_n)
            if t_new != NONE:
                t_n = t_new
            else:
                s_n = self._unfold_whnf(s_n)
        else:
            var dt = self.env[].decls[Int(d_t)]
            var ds = self.env[].decls[Int(d_s)]
            var c = self._hint_cmp(dt, ds)
            if c < 0:
                t_n = self._unfold_whnf(t_n)
            elif c > 0:
                s_n = self._unfold_whnf(s_n)
            else:
                if (
                    kind(self.s, t_n) == E_APP and kind(self.s, s_n) == E_APP and d_t == d_s
                    and dt.kind == D_DEF and dt.hint == HINT_REGULAR
                ):
                    if not self.failed_before(t_n, s_n):
                        var ft = get_app_fn(self.s, t_n)
                        var fs = get_app_fn(self.s, s_n)
                        if self.is_def_eq_levels(self.s[].b(ft), self.s[].b(fs)) and self.is_def_eq_args(t_n, s_n):
                            return R_EQUAL
                        self.cache_failure(t_n, s_n)
                t_n = self._unfold_whnf(t_n)
                s_n = self._unfold_whnf(s_n)
        var r = self.quick_is_def_eq(t_n, s_n)
        if r == L_TRUE:
            return R_EQUAL
        if r == L_FALSE:
            return R_DIFF
        return R_CONTINUE

    def is_nat_zero(self, t: UInt32) -> Bool:
        if self.is_const_named(t, self.n_nat_zero) and self.num_levels(self.s[].b(t)) == 0:
            return True
        var x = self.s[].node(t)
        return (x.info & 0xF) == E_NAT and x.b == 0 and x.a == 0

    def is_nat_succ(mut self, t: UInt32) raises -> UInt32:
        var x = self.s[].node(t)
        if (x.info & 0xF) == E_NAT:
            if x.b == 0:
                if x.a != 0:
                    return self.s[].add_node(E_NAT, x.a - 1, 0, 0)
            else:
                self.unsupported("Nat literal arithmetic")
                return NONE
        var f = get_app_fn(self.s, t)
        if self.is_const_named(f, self.n_nat_succ) and self.num_levels(self.s[].b(f)) == 0 and get_app_num_args(self.s, t) == 1:
            return self.s[].b(t)
        return NONE

    def is_def_eq_offset(mut self, t: UInt32, s: UInt32) raises -> Int:
        if self.is_nat_zero(t) and self.is_nat_zero(s):
            return L_TRUE
        var pt = self.is_nat_succ(t)
        var ps = self.is_nat_succ(s)
        if pt != NONE and ps != NONE:
            return L_TRUE if self.is_def_eq_core(pt, ps) else L_FALSE
        return L_UNDEF

    def lazy_delta_reduction(mut self, mut t_n: UInt32, mut s_n: UInt32) raises -> Int:
        while True:
            var r = self.is_def_eq_offset(t_n, s_n)
            if r != L_UNDEF:
                return r
            if (not has_fvar(self.s, t_n) and not has_fvar(self.s, s_n)) or self.eager:
                var tv = self.reduce_nat(t_n)
                if tv != NONE:
                    return L_TRUE if self.is_def_eq_core(tv, s_n) else L_FALSE
                var sv = self.reduce_nat(s_n)
                if sv != NONE:
                    return L_TRUE if self.is_def_eq_core(t_n, sv) else L_FALSE
            var st = self.lazy_delta_reduction_step(t_n, s_n)
            if st == R_UNKNOWN:
                return L_UNDEF
            if st == R_EQUAL:
                return L_TRUE
            if st == R_DIFF:
                return L_FALSE

    def lazy_delta_proj_reduction(mut self, mut t_n: UInt32, mut s_n: UInt32, sname: UInt32, idx: Int) raises -> Bool:
        while True:
            var st = self.lazy_delta_reduction_step(t_n, s_n)
            if st == R_EQUAL:
                return True
            if st == R_UNKNOWN or st == R_DIFF:
                var t = self.reduce_proj_core(t_n, sname, idx)
                if t != NONE:
                    var s = self.reduce_proj_core(s_n, sname, idx)
                    if s != NONE:
                        return self.is_def_eq_core(t, s)
                return self.is_def_eq_core(t_n, s_n)

    def try_string_lit_expansion_core(mut self, t: UInt32, s: UInt32) raises -> Int:
        if kind(self.s, t) == E_STR and kind(self.s, s) == E_APP and self.is_const_named(self.s[].a(s), self.n_string_of_list):
            self.unsupported("String literal expansion")
        return L_UNDEF

    def try_string_lit_expansion(mut self, t: UInt32, s: UInt32) raises -> Int:
        var r = self.try_string_lit_expansion_core(t, s)
        if r != L_UNDEF:
            return r
        return self.try_string_lit_expansion_core(s, t)

    def is_unit_like(mut self, t: UInt32) raises -> Bool:
        var args = List[UInt32]()
        var I = self.whnf(t)
        while kind(self.s, I) == E_PI:
            var x = self.mk_local(self.s[].a(I), NONE)
            I = self.whnf(instantiate1(self.s, self.s[].b(I), x))
        I = get_app_args(self.s, I, args)
        if kind(self.s, I) != E_CONST:
            return False
        var I_name = self.s[].a(I)
        if not self.is_non_rec_structure(I_name):
            return False
        var I_info = self.get_const(I_name)
        var ctor = self.get_const(self.env[].ids[Int(I_info.list_off)])
        var ctor_ty = instantiate_lparams(self.s, ctor.type, self.decl_lparams(ctor), self.levels(self.s[].b(I)))
        for _ in range(len(args)):
            if not is_binder(self.s, ctor_ty):
                self.unsupported("malformed constructor type in unit-like test")
                return False
            ctor_ty = self.s[].b(ctor_ty)
        ctor_ty = instantiate_rev(self.s, ctor_ty, args)
        while kind(self.s, ctor_ty) == E_PI:
            var hd = self.s[].a(ctor_ty)
            if not self.is_prop(hd) and not self.is_unit_like(hd):
                return False
            var x = self.mk_local(hd, NONE)
            ctor_ty = self.whnf(instantiate1(self.s, self.s[].b(ctor_ty), x))
        return True

    def is_def_eq_unit_like(mut self, t: UInt32, s: UInt32) raises -> Bool:
        var t_type = self.whnf(self.infer(t))
        if not self.is_unit_like(t_type):
            return False
        return self.is_def_eq_core(t_type, self.infer(s))

    def is_def_eq_core(mut self, t: UInt32, s: UInt32) raises -> Bool:
        var r = self.quick_is_def_eq(t, s)
        if r != L_UNDEF:
            return r == L_TRUE
        if (not has_fvar(self.s, t) or self.eager) and self.is_const_named(s, self.n_bool_true):
            if self.is_const_named(self.whnf(t), self.n_bool_true):
                return True
        r = self.is_def_eq_proof_irrel(t, s)
        if r != L_UNDEF:
            return r == L_TRUE
        var t_n = self.whnf_core(t, False, True)
        var s_n = self.whnf_core(s, False, True)
        if t_n != t or s_n != s:
            r = self.quick_is_def_eq(t_n, s_n)
            if r != L_UNDEF:
                return r == L_TRUE
        r = self.lazy_delta_reduction(t_n, s_n)
        if r != L_UNDEF:
            return r == L_TRUE
        if (
            kind(self.s, t_n) == E_CONST and kind(self.s, s_n) == E_CONST
            and self.s[].a(t_n) == self.s[].a(s_n)
            and self.is_def_eq_levels(self.s[].b(t_n), self.s[].b(s_n))
        ):
            return True
        if kind(self.s, t_n) == E_FVAR and kind(self.s, s_n) == E_FVAR and self.s[].a(t_n) == self.s[].a(s_n):
            return True
        if (
            kind(self.s, t_n) == E_PROJ and kind(self.s, s_n) == E_PROJ
            and self.s[].b(t_n) == self.s[].b(s_n) and self.s[].c(t_n) == self.s[].c(s_n)
        ):
            var t_c = self.s[].a(t_n)
            var s_c = self.s[].a(s_n)
            if self.lazy_delta_proj_reduction(t_c, s_c, self.s[].b(t_n), Int(self.s[].c(t_n))):
                return True
        var t_nn = self.whnf_core(t_n)
        var s_nn = self.whnf_core(s_n)
        if t_nn != t_n or s_nn != s_n:
            return self.is_def_eq_core(t_nn, s_nn)
        if self.is_def_eq_app(t_n, s_n):
            return True
        if self.try_eta_expansion(t_n, s_n):
            return True
        if self.try_eta_struct(t_n, s_n):
            return True
        r = self.try_string_lit_expansion(t_n, s_n)
        if r != L_UNDEF:
            return r == L_TRUE
        if self.is_def_eq_unit_like(t_n, s_n):
            return True
        return False

    def is_def_eq(mut self, t: UInt32, s: UInt32) raises -> Bool:
        var r = self.is_def_eq_core(t, s)
        if r:
            self.cache_success(t, s)
        return r
