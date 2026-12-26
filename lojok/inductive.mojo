"""Inductive declarations: a port of the official `inductive.cpp`
(`environment::add_inductive`, `add_inductive_fn` and the nested-inductive
elimination) at v4.36.0, in the same order. With `TypeChecker.v438` it
follows v4.38.0 instead, where a declaration states whether each type is
impredicative, K-like, has projections, eta and large elimination, and the
kernel checks these flags.

Replay sends each inductive block to the kernel and then compares the
constructors and recursors the kernel generates with the exported ones
(`checkPostponedConstructors`, `checkPostponedRecursors`). `check_block`
does both. The generated constants live in `TypeChecker.tmp` while the
block is checked, so lookups see exactly what the official environment
holds at each phase.
"""

from std.collections import Dict, Set

from lojok.env import Decl, D_AXIOM, D_INDUCT, D_CTOR, D_REC, SAFE
from lojok.expr import (
    kind, has_loose_bvars, mk_app, mk_binder, mk_let, mk_sort, mk_const, mk_proj,
    mk_app_n, get_app_fn, get_app_args, instantiate1, instantiate_rev,
    instantiate_rev_n, abstract, instantiate_lparams, expr_eq, let_nondep,
)
from lojok.fast import fast_check_decl
from lojok.kernel import TypeChecker, TMP_BLOCK, intern_name
from lojok.level import SPtr, mk_param, is_not_zero, is_equivalent, is_geq, normalizes_to_zero
from lojok.memo import Memo, MISS
from lojok.names import mk_name_str, name_append_after, name_concat, name_replace_prefix, name_is_prefix_of
from lojok.store import (
    NONE, E_BVAR, E_SORT, E_CONST, E_APP, E_LAM, E_PI, E_LET, E_NAT, E_STR, E_PROJ, E_FVAR,
)


def _kerr(msg: String) -> Error:
    return Error("kernel: " + msg)


@fieldwise_init
struct IndFlags(ImplicitlyCopyable, Movable):
    """What a declaration states about one type (4.38 rules)."""

    var impredicative: Bool
    var k: Bool
    var has_proj: Bool
    var has_eta: Bool
    var large_elim: Bool

    def __init__(out self):
        self = Self(False, False, False, False, False)

    def __init__(out self, d: Decl):
        self = Self(d.impredicative, d.k, d.has_proj, d.has_eta, d.large_elim)


struct IndDecl(Copyable, Movable):
    """A (mutual) inductive declaration: types and their constructors."""

    var names: List[UInt32]
    var types: List[UInt32]
    var c_names: List[List[UInt32]]
    var c_types: List[List[UInt32]]
    var flags: List[IndFlags]

    def __init__(out self):
        self.names = List[UInt32](capacity=8)
        self.types = List[UInt32](capacity=8)
        self.c_names = List[List[UInt32]]()
        self.c_types = List[List[UInt32]]()
        self.flags = List[IndFlags]()

    def add(mut self, name: UInt32, ty: UInt32, var cn: List[UInt32], var ct: List[UInt32], flags: IndFlags):
        self.names.append(name)
        self.types.append(ty)
        self.c_names.append(cn^)
        self.c_types.append(ct^)
        self.flags.append(flags)


# ----------------------------------------------------------------------
# term utilities


def _visit_consts(s: SPtr, e: UInt32, names: List[UInt32], prefix: UInt32) raises -> UInt32:
    """The first constant in `e` named in `names`, or (when prefix is not
    NONE) a constant or projection whose name starts with `prefix`. NONE if
    there is none."""
    var seen = Set[UInt32]()
    var stack = List[UInt32](capacity=32)
    stack.append(e)
    while len(stack) > 0:
        var t = stack.pop()
        if t in seen:
            continue
        seen.add(t)
        var k = kind(s, t)
        if k == E_CONST:
            var n = s[].a(t)
            for i in range(len(names)):
                if names[i] == n:
                    return n
            if prefix != NONE and name_is_prefix_of(s, prefix, n):
                return n
        elif k == E_APP or k == E_LAM or k == E_PI:
            stack.append(s[].b(t))
            stack.append(s[].a(t))
        elif k == E_LET:
            stack.append(s[].c(t))
            stack.append(s[].b(t))
            stack.append(s[].a(t))
        elif k == E_PROJ:
            if prefix != NONE and name_is_prefix_of(s, prefix, s[].b(t)):
                return s[].b(t)
            stack.append(s[].a(t))
    return NONE


def _has_binder(s: SPtr, e: UInt32) -> Bool:
    var seen = Set[UInt32]()
    var stack = List[UInt32](capacity=32)
    stack.append(e)
    while len(stack) > 0:
        var t = stack.pop()
        if t in seen:
            continue
        seen.add(t)
        var k = kind(s, t)
        if k == E_LAM or k == E_PI or k == E_LET:
            return True
        if k == E_APP:
            stack.append(s[].b(t))
            stack.append(s[].a(t))
        elif k == E_PROJ:
            stack.append(s[].a(t))
    return False


def has_let(s: SPtr, e: UInt32) -> Bool:
    var seen = Set[UInt32]()
    var stack = List[UInt32](capacity=32)
    stack.append(e)
    while len(stack) > 0:
        var t = stack.pop()
        if t in seen:
            continue
        seen.add(t)
        var k = kind(s, t)
        if k == E_LET:
            return True
        if k == E_APP or k == E_LAM or k == E_PI:
            stack.append(s[].b(t))
            stack.append(s[].a(t))
        elif k == E_PROJ:
            stack.append(s[].a(t))
    return False


def _rebuild(s: SPtr, e: UInt32, a: UInt32, b: UInt32, c: UInt32) raises -> UInt32:
    var k = kind(s, e)
    if k == E_APP:
        return e if a == s[].a(e) and b == s[].b(e) else mk_app(s, a, b)
    if k == E_LAM or k == E_PI:
        return e if a == s[].a(e) and b == s[].b(e) else mk_binder(s, k, a, b)
    if k == E_LET:
        return e if a == s[].a(e) and b == s[].b(e) and c == s[].c(e) else mk_let(s, a, b, c, let_nondep(s, e))
    if k == E_PROJ:
        return e if a == s[].a(e) else mk_proj(s, s[].b(e), s[].c(e), a)
    return e


def _is_bvar(s: SPtr, e: UInt32, i: Int) -> Bool:
    return kind(s, e) == E_BVAR and Int(s[].a(e)) == i


# ----------------------------------------------------------------------
# environment-level helpers


def _consume_type_annotations(mut tc: TypeChecker, e: UInt32) raises -> UInt32:
    var s = tc.s
    if kind(s, e) == E_APP:
        var f = s[].a(e)
        if kind(s, f) == E_CONST and (s[].a(f) == tc.n_out_param or s[].a(f) == tc.n_semi_out_param):
            return _consume_type_annotations(tc, s[].b(e))
        if kind(s, f) == E_APP:
            var g = s[].a(f)
            if kind(s, g) == E_CONST and (s[].a(g) == tc.n_opt_param or s[].a(g) == tc.n_auto_param):
                return _consume_type_annotations(tc, s[].b(f))
    return e


def _local_for(mut tc: TypeChecker, t: UInt32) raises -> UInt32:
    """mk_local_decl_for: a local for the binder of Pi `t`."""
    return tc.mk_local(_consume_type_annotations(tc, tc.s[].a(t)), NONE)


def _local(mut tc: TypeChecker, ty: UInt32) raises -> UInt32:
    return tc.mk_local(_consume_type_annotations(tc, ty), NONE)


def _raw_local(mut tc: TypeChecker, ty: UInt32) raises -> UInt32:
    """lctx.mk_local_decl without consuming type annotations."""
    return tc.mk_local(ty, NONE)


def _pi(mut tc: TypeChecker, fvars: List[UInt32], e: UInt32) raises -> UInt32:
    return tc.mk_binding(fvars, e, False, False)


def _lam(mut tc: TypeChecker, fvars: List[UInt32], e: UInt32) raises -> UInt32:
    return tc.mk_binding(fvars, e, True, False)


def _concat(a: List[UInt32], b: List[UInt32]) -> List[UInt32]:
    var r = a.copy()
    for i in range(len(b)):
        r.append(b[i])
    return r^


def _close_rec(mut tc: TypeChecker, st: AddInd, fvars: List[UInt32], e: UInt32, k: UInt32) raises -> UInt32:
    """e under binders of kind k for st.prefix, which every recursor type and
    rule starts with, and then for fvars."""
    var s = tc.s
    var n = len(st.prefix)
    var all = _concat(st.prefix, fvars)
    var r = abstract(s, e, all, len(all))
    for i in reversed(range(len(all))):
        var ty = st.prefix_types[i] if i < n else abstract(s, tc.fv_type[Int(s[].a(all[i]))], all, i)
        r = mk_binder(s, k, ty, r)
    return r


def _apps(s: SPtr, f: UInt32, args: List[UInt32]) raises -> UInt32:
    return mk_app_n(s, f, args, 0, len(args))


def check_name(mut tc: TypeChecker, n: UInt32) raises:
    """environment::check_name: `n` must not be declared yet. Records of the
    block being checked are not declared; any other safe record is (replay
    adds it before or after this block, and fails either way)."""
    if n in tc.tmp_by_name:
        raise _kerr("already declared '" + tc.s[].name_to_string(n) + "'")
    var i = tc.env[].lookup(n)
    if i != NONE:
        var d = tc.env[].decls[Int(i)]
        if d.safety == SAFE and (d.block == NONE or d.block != tc.cur_block):
            if not tc.replaying and name_is_prefix_of(tc.s, tc.n_nested, n):
                # Auxiliary names leave the environment once the block is
                # added, so the clash only exists if replay added the other
                # declaration first: reject, or carry on as if it did not.
                tc.order_clashes += 1
                return
            if (d.kind == D_CTOR or d.kind == D_REC) and not tc.env[].verified[Int(i)]:
                # replay never adds such a record itself; the name is taken
                # only if another block generates it
                tc.unsupported("a generated name matches a record of another block")
            raise _kerr("already declared '" + tc.s[].name_to_string(n) + "'")


def _push_ids(mut tc: TypeChecker, items: List[UInt32]) -> Tuple[UInt32, UInt32]:
    return tc.env[].push_ids(items)


def _mk_decl(kind_: UInt8, name: UInt32, mut tc: TypeChecker, lparams: List[UInt32], ty: UInt32) -> Decl:
    var d = Decl.blank(kind_, name)
    var r = _push_ids(tc, lparams)
    d.lparams_off = r[0]
    d.lparams_len = r[1]
    d.type = ty
    d.block = TMP_BLOCK
    d.safety = SAFE
    return d


# ----------------------------------------------------------------------
# check_uniform_ind_occs


def _uniform_occs(
    mut tc: TypeChecker, e: UInt32, offset: Int, names: List[UInt32], nparams: Int, ll: UInt32,
    mut seen: Memo,
) raises:
    var s = tc.s
    if not _mentions_any(tc, e, names):
        return
    var key = (UInt64(e) << 32) | UInt64(offset)
    if seen.get(key) != MISS:
        return
    seen.put(key, 1)
    var args = List[UInt32](capacity=8)
    var f = get_app_args(s, e, args)
    var descend = True
    if kind(s, f) == E_CONST:
        var hit = False
        for i in range(len(names)):
            if names[i] == s[].a(f):
                hit = True
        if hit and len(args) <= nparams:
            var ok = len(args) == nparams and offset >= nparams and s[].b(f) == ll
            for i in range(nparams):
                if ok:
                    ok = _is_bvar(s, args[i], offset - 1 - i)
            if not ok:
                raise _kerr(
                    "invalid occurrence of datatype '" + s[].name_to_string(s[].a(f))
                    + "' being declared: it must be applied to the parameters and universe levels of the mutual declaration"
                )
            descend = False
    if not descend:
        return
    var k = kind(s, e)
    if k == E_APP:
        _uniform_occs(tc, s[].a(e), offset, names, nparams, ll, seen)
        _uniform_occs(tc, s[].b(e), offset, names, nparams, ll, seen)
    elif k == E_LAM or k == E_PI:
        _uniform_occs(tc, s[].a(e), offset, names, nparams, ll, seen)
        _uniform_occs(tc, s[].b(e), offset + 1, names, nparams, ll, seen)
    elif k == E_LET:
        _uniform_occs(tc, s[].a(e), offset, names, nparams, ll, seen)
        _uniform_occs(tc, s[].b(e), offset, names, nparams, ll, seen)
        _uniform_occs(tc, s[].c(e), offset + 1, names, nparams, ll, seen)
    elif k == E_PROJ:
        _uniform_occs(tc, s[].a(e), offset, names, nparams, ll, seen)


def check_uniform_ind_occs(mut tc: TypeChecker, d: IndDecl, nparams: Int, ll: UInt32) raises:
    for i in range(len(d.names)):
        for j in range(len(d.c_types[i])):
            var seen = tc.s[].take_memo()
            _uniform_occs(tc, d.c_types[i][j], 0, d.names, nparams, ll, seen)
            tc.s[].give_memo(seen^)


# ----------------------------------------------------------------------
# add_inductive_fn


struct CtorWalk(Copyable, Movable):
    """A constructor's fields as locals, their types before annotations are
    dropped, and its result type. check_constructors makes them, and the
    recursors use the same ones."""

    var fields: List[UInt32]
    var types: List[UInt32]
    var result: UInt32
    # one entry for each recursive field: the field, its own arguments, the
    # type it is in and that type's indices
    var rec_fields: List[UInt32]
    var rec_args: List[List[UInt32]]
    var rec_types: List[Int]
    var rec_indices: List[List[UInt32]]

    def __init__(out self):
        self.fields = List[UInt32](capacity=8)
        self.types = List[UInt32](capacity=8)
        self.result = NONE
        self.rec_fields = List[UInt32]()
        self.rec_args = List[List[UInt32]]()
        self.rec_types = List[Int]()
        self.rec_indices = List[List[UInt32]]()


struct AddInd(Movable):
    var d: IndDecl
    var lparams: List[UInt32]
    var levels: List[UInt32]
    var ll: UInt32
    var nparams: Int
    var nnested: Int
    var nindices: List[Int]
    var result_level: UInt32
    var is_not_zero: Bool
    var params: List[UInt32]
    var ind_consts: List[UInt32]
    var elim_level: UInt32
    var elim_param: UInt32
    """The elimination level's parameter name, or NONE for Prop."""
    var k_target: Bool
    var C: List[UInt32]
    var indices: List[List[UInt32]]
    var major: List[UInt32]
    var minors: List[List[UInt32]]
    var walks: List[List[CtorWalk]]
    # the parameters, motives and minor premises, and their types with the
    # ones before them abstracted
    var prefix: List[UInt32]
    var prefix_types: List[UInt32]
    var is_rec: Bool
    var is_reflexive: Bool

    def __init__(out self, var d: IndDecl, lparams: List[UInt32], nparams: Int, nnested: Int):
        self.d = d^
        self.lparams = lparams.copy()
        self.levels = List[UInt32](capacity=8)
        self.ll = 0
        self.nparams = nparams
        self.nnested = nnested
        self.nindices = List[Int]()
        self.result_level = 0
        self.is_not_zero = False
        self.params = List[UInt32](capacity=8)
        self.ind_consts = List[UInt32](capacity=8)
        self.elim_level = 0
        self.elim_param = NONE
        self.k_target = False
        self.C = List[UInt32](capacity=8)
        self.indices = List[List[UInt32]]()
        self.major = List[UInt32](capacity=8)
        self.minors = List[List[UInt32]]()
        self.walks = List[List[CtorWalk]]()
        self.prefix = List[UInt32]()
        self.prefix_types = List[UInt32]()
        self.is_rec = False
        self.is_reflexive = False

    def ntypes(self) -> Int:
        return len(self.d.names)


def _param_type(tc: TypeChecker, st: AddInd, i: Int) -> UInt32:
    return tc.fv_type[Int(tc.s[].a(st.params[i]))]


def _has_ind_occ(mut tc: TypeChecker, st: AddInd, e: UInt32) raises -> Bool:
    return _mentions_any(tc, e, st.d.names)


def _mentions_any(mut tc: TypeChecker, e: UInt32, names: List[UInt32]) raises -> Bool:
    """Whether e mentions a constant in names, the block's type names, which
    only grow while a block is checked; memoised for the block."""
    if tc.occ_len != len(names):
        tc.occ_memo.reset()
        tc.occ_len = len(names)
    return _mentions(tc, e, names)


def _mentions(mut tc: TypeChecker, e: UInt32, names: List[UInt32]) raises -> Bool:
    var s = tc.s
    var k = kind(s, e)
    if k == E_CONST:
        var n = s[].a(e)
        for i in range(len(names)):
            if names[i] == n:
                return True
        return False
    if k != E_APP and k != E_LAM and k != E_PI and k != E_LET and k != E_PROJ:
        return False
    var hit = tc.occ_memo.get(UInt64(e))
    if hit != MISS:
        return hit == 1
    var r = _mentions(tc, s[].a(e), names)
    if not r and k != E_PROJ:
        r = _mentions(tc, s[].b(e), names) or (k == E_LET and _mentions(tc, s[].c(e), names))
    tc.occ_memo.put(UInt64(e), UInt32(1) if r else UInt32(0))
    return r


def check_inductive_types(mut tc: TypeChecker, mut st: AddInd) raises:
    var s = tc.s
    st.levels.clear()
    for i in range(len(st.lparams)):
        st.levels.append(mk_param(s, st.lparams[i]))
    st.ll = s[].level_list(st.levels)
    var first = True
    for idx in range(st.ntypes()):
        var ty = st.d.types[idx]
        var name = st.d.names[idx]
        check_name(tc, name)
        check_name(tc, mk_name_str(s, name, "rec"))
        _ = tc.check(ty)
        st.nindices.append(0)
        var i = 0
        ty = tc.whnf(ty)
        while kind(s, ty) == E_PI:
            if i < st.nparams:
                if first:
                    var param = _local_for(tc, ty)
                    st.params.append(param)
                    ty = instantiate1(s, s[].b(ty), param)
                else:
                    if not tc.is_def_eq(s[].a(ty), _param_type(tc, st, i)):
                        raise _kerr("parameters of all inductive datatypes must match")
                    ty = instantiate1(s, s[].b(ty), st.params[i])
                i += 1
            else:
                var local = _local_for(tc, ty)
                ty = instantiate1(s, s[].b(ty), local)
                st.nindices[len(st.nindices) - 1] += 1
            ty = tc.whnf(ty)
        if i != st.nparams:
            raise _kerr("number of parameters mismatch in inductive datatype declaration")
        ty = tc.ensure_sort_core(ty)
        var lvl = s[].a(ty)
        if first:
            st.result_level = lvl
            st.is_not_zero = is_not_zero(s, lvl)
            if st.d.flags[0].impredicative and not normalizes_to_zero(s, lvl):
                raise _kerr("inductive datatype marked as impredicative must always live in Prop")
        elif not is_equivalent(s, lvl, st.result_level):
            raise _kerr("mutually inductive types must live in the same universe")
        elif st.d.flags[idx].impredicative != st.d.flags[0].impredicative:
            raise _kerr("mutually defined inductive types must all have the same impredicativity tag")
        elif st.d.flags[idx].large_elim != st.d.flags[0].large_elim:
            raise _kerr("mutually defined inductive types must all have the same large elimination tag")
        st.ind_consts.append(mk_const(s, name, st.ll))
        first = False


def _compute_is_rec(mut tc: TypeChecker, st: AddInd) raises -> Bool:
    var s = tc.s
    for idx in range(st.ntypes()):
        for j in range(len(st.d.c_types[idx])):
            var t = st.d.c_types[idx][j]
            while kind(s, t) == E_PI:
                if _has_ind_occ(tc, st, s[].a(t)):
                    return True
                t = s[].b(t)
    return False


def _compute_is_reflexive(mut tc: TypeChecker, st: AddInd) raises -> Bool:
    var s = tc.s
    for idx in range(st.ntypes()):
        for j in range(len(st.d.c_types[idx])):
            var t = st.d.c_types[idx][j]
            while kind(s, t) == E_PI:
                var arg_type = s[].a(t)
                if kind(s, arg_type) == E_PI and _has_ind_occ(tc, st, arg_type):
                    return True
                var local = _local_for(tc, t)
                t = instantiate1(s, s[].b(t), local)
    return False


def declare_inductive_types(mut tc: TypeChecker, mut st: AddInd) raises:
    st.is_rec = _compute_is_rec(tc, st)
    if not tc.v438:
        st.is_reflexive = _compute_is_reflexive(tc, st)
    for idx in range(st.ntypes()):
        var n = st.d.names[idx]
        check_name(tc, n)
        var d = _mk_decl(D_INDUCT, n, tc, st.lparams, st.d.types[idx])
        d.n0 = UInt32(st.nparams)
        d.n1 = UInt32(st.nindices[idx])
        d.n2 = UInt32(st.nnested)
        var r = _push_ids(tc, st.d.names)
        d.all_off = r[0]
        d.all_len = r[1]
        var c = _push_ids(tc, st.d.c_names[idx])
        d.list_off = c[0]
        d.list_len = c[1]
        d.is_rec = st.is_rec
        d.is_reflexive = st.is_reflexive
        if tc.v438:
            d.impredicative = st.d.flags[idx].impredicative
            d.k = st.k_target
            d.has_proj = st.d.flags[idx].has_proj
            d.has_eta = st.d.flags[idx].has_eta
            d.large_elim = st.d.flags[idx].large_elim
        tc.add_tmp(d)
    tc.clear_caches()


def _valid_ind_app_at(mut tc: TypeChecker, st: AddInd, t: UInt32, i: Int) raises -> Bool:
    var s = tc.s
    var args = List[UInt32](capacity=8)
    var I = get_app_args(s, t, args)
    if not expr_eq(s, I, st.ind_consts[i]) or len(args) != st.nparams + st.nindices[i]:
        return False
    for j in range(st.nparams):
        if not expr_eq(s, st.params[j], args[j]):
            return False
    for j in range(st.nparams, len(args)):
        if _has_ind_occ(tc, st, args[j]):
            return False
    return True


def _valid_ind_app(mut tc: TypeChecker, st: AddInd, t: UInt32) raises -> Int:
    for i in range(st.ntypes()):
        if _valid_ind_app_at(tc, st, t, i):
            return i
    return -1


def _is_rec_argument(mut tc: TypeChecker, st: AddInd, t0: UInt32) raises -> Int:
    var s = tc.s
    # reduction can't bring in the block's types: earlier constants don't
    # mention them
    if not _has_ind_occ(tc, st, t0):
        return -1
    var t = tc.whnf(t0)
    while kind(s, t) == E_PI:
        var local = _local_for(tc, t)
        t = tc.whnf(instantiate1(s, s[].b(t), local))
    return _valid_ind_app(tc, st, t)


def _arg_msg(tc: TypeChecker, cnstr: UInt32, arg_idx: Int) -> String:
    return "arg #" + String(arg_idx + 1) + " of '" + tc.s[].name_to_string(cnstr) + "' "


def _check_positivity(mut tc: TypeChecker, st: AddInd, t0: UInt32, cnstr: UInt32, arg_idx: Int) raises:
    var s = tc.s
    # as in _is_rec_argument
    if not _has_ind_occ(tc, st, t0):
        return
    var t = tc.whnf(t0)
    if not _has_ind_occ(tc, st, t):
        return
    if kind(s, t) == E_PI:
        if _has_ind_occ(tc, st, s[].a(t)):
            raise _kerr(_arg_msg(tc, cnstr, arg_idx) + "has a non positive occurrence of the datatypes being declared")
        var local = _local_for(tc, t)
        _check_positivity(tc, st, instantiate1(s, s[].b(t), local), cnstr, arg_idx)
    elif _valid_ind_app(tc, st, t) >= 0:
        return
    else:
        raise _kerr(_arg_msg(tc, cnstr, arg_idx) + "contains a non valid occurrence of the datatypes being declared")


def _fast_ctor_type(mut tc: TypeChecker, st: AddInd, n: UInt32, t: UInt32) raises -> Bool:
    """Whether the fast engine accepts t, the type of constructor n, as a
    type, in place of tc.check(t). Only in a block without nested
    occurrences, where t is the exported type up to binder names and binder
    info, which typing ignores; the fast engine then sees loaded terms only."""
    if tc.fast == 0 or tc.engine != 1 or st.nnested != 0 or len(tc.tmp) == 0:
        return False
    var j = tc.env[].lookup(n)
    if j == NONE:
        return False
    var d = tc.env[].decls[Int(j)]
    if d.kind != D_CTOR or d.block != tc.cur_block or d.safety != SAFE or not expr_eq(tc.s, d.type, t):
        return False
    var ax = d
    ax.kind = D_AXIOM
    ax.value = NONE
    ax.lparams_off = tc.tmp[0].lparams_off
    ax.lparams_len = tc.tmp[0].lparams_len
    var fw0 = tc.forward_refs
    var nat0 = tc.nat_ops
    var big0 = tc.nat_big_ops
    var unknown0 = tc.unknown
    var reason0 = tc.reason
    var ru0 = tc.read_unverified
    try:
        fast_check_decl(tc, ax)
        return True
    except e:
        if String(e).startswith("cancel:"):
            raise e^
    tc.forward_refs = fw0
    tc.nat_ops = nat0
    tc.nat_big_ops = big0
    tc.unknown = unknown0
    tc.reason = reason0
    tc.read_unverified = ru0
    return False


def _drop_tmp(mut tc: TypeChecker):
    """Leave the environment that holds the generated constants."""
    tc.tmp_base += len(tc.tmp)
    tc.tmp.clear()
    tc.tmp_by_name = Dict[UInt32, Int]()
    tc.clear_caches()


def _declare_as_axioms(mut tc: TypeChecker, st: AddInd) raises:
    """v4.38.0 checks the constructors where the types are not known to be
    inductive."""
    for idx in range(st.ntypes()):
        check_name(tc, st.d.names[idx])
        tc.add_tmp(_mk_decl(D_AXIOM, st.d.names[idx], tc, st.lparams, st.d.types[idx]))
    tc.clear_caches()


def check_constructors(mut tc: TypeChecker, mut st: AddInd) raises:
    var s = tc.s
    var any_level = st.d.flags[0].impredicative if tc.v438 else normalizes_to_zero(s, st.result_level)
    for idx in range(st.ntypes()):
        var found = Set[UInt32]()
        var walks = List[CtorWalk]()
        for j in range(len(st.d.c_names[idx])):
            var n = st.d.c_names[idx][j]
            if n in found:
                raise _kerr("duplicate constructor name '" + s[].name_to_string(n) + "'")
            found.add(n)
            var t = st.d.c_types[idx][j]
            check_name(tc, n)
            if not _fast_ctor_type(tc, st, n, t):
                _ = tc.check(t)
            var i = 0
            var w = CtorWalk()
            var xs = List[UInt32](capacity=8)
            while kind(s, t) == E_PI:
                var dom = instantiate_rev(s, s[].a(t), xs)
                if i < st.nparams:
                    if not tc.is_def_eq(dom, _param_type(tc, st, i)):
                        raise _kerr(_arg_msg(tc, n, i) + "does not match inductive datatypes parameters'")
                    xs.append(st.params[i])
                else:
                    var srt = tc.ensure_sort_core(tc.infer(dom))
                    if not (any_level or is_geq(s, st.result_level, s[].a(srt))):
                        raise _kerr(
                            "universe level of type_of(arg #" + String(i + 1) + ") of '" + s[].name_to_string(n)
                            + "' is too big for the corresponding inductive datatype"
                        )
                    _check_positivity(tc, st, dom, n, i)
                    var l = _local(tc, dom)
                    w.fields.append(l)
                    w.types.append(dom)
                    xs.append(l)
                t = s[].b(t)
                i += 1
            t = instantiate_rev(s, t, xs)
            if not _valid_ind_app_at(tc, st, t, idx):
                raise _kerr("invalid return type for '" + s[].name_to_string(n) + "'")
            w.result = t
            walks.append(w^)
        st.walks.append(walks^)


def declare_constructors(mut tc: TypeChecker, mut st: AddInd) raises:
    var s = tc.s
    for idx in range(st.ntypes()):
        for j in range(len(st.d.c_names[idx])):
            var n = st.d.c_names[idx][j]
            var t = st.d.c_types[idx][j]
            var arity = 0
            var it = t
            while kind(s, it) == E_PI:
                it = s[].b(it)
                arity += 1
            check_name(tc, n)
            var d = _mk_decl(D_CTOR, n, tc, st.lparams, t)
            d.n0 = st.d.names[idx]
            d.n1 = UInt32(j)
            d.n2 = UInt32(st.nparams)
            d.n3 = UInt32(arity - st.nparams)
            tc.add_tmp(d)
    tc.clear_caches()


def _elim_only_at_universe_zero(mut tc: TypeChecker, st: AddInd) raises -> Bool:
    var s = tc.s
    if st.is_not_zero:
        return False
    if st.ntypes() > 1:
        return True
    var num_intros = len(st.d.c_names[0])
    if num_intros > 1:
        return True
    if num_intros == 0:
        return False
    var ty = st.d.c_types[0][0]
    var i = 0
    var to_check = List[UInt32](capacity=8)
    while kind(s, ty) == E_PI:
        var fvar = _local_for(tc, ty)
        if i >= st.nparams:
            var srt = tc.ensure_sort_core(tc.infer(s[].a(ty)))
            if not normalizes_to_zero(s, s[].a(srt)):
                to_check.append(fvar)
        ty = instantiate1(s, s[].b(ty), fvar)
        i += 1
    var result_args = List[UInt32](capacity=8)
    _ = get_app_args(s, ty, result_args)
    for a in range(len(to_check)):
        var found = False
        for b in range(len(result_args)):
            if expr_eq(s, result_args[b], to_check[a]):
                found = True
                break
        if not found:
            return True
    return False


def check_large_elim(st: AddInd) raises:
    """v4.38.0: whether the declared large elimination is allowed."""
    if not st.d.flags[0].large_elim:
        return
    var what = "type is incorrectly marked as having large elimination: "
    if st.d.flags[0].impredicative:
        raise _kerr(what + "impredicative types only eliminate to Prop")
    if st.is_not_zero:
        return
    if st.ntypes() > 1:
        raise _kerr(what + "mutually recursive inductive predicates only eliminate to Prop")
    var num_intros = len(st.d.c_names[0])
    if num_intros == 0:
        return
    if num_intros > 1:
        raise _kerr(what + "it can live in Prop but has more than one constructor")
    if not (st.d.flags[0].has_eta or st.k_target):
        raise _kerr(what + "it can live in Prop, and is neither K-like nor eta-expandable")


def check_projs_eta(mut tc: TypeChecker, st: AddInd) raises:
    """v4.38.0's init_projs_eta."""
    for idx in range(st.ntypes()):
        var f = st.d.flags[idx]
        if not f.has_proj:
            if f.has_eta:
                raise _kerr("type cannot have eta with no projections")
            continue
        if len(st.d.c_names[idx]) != 1:
            raise _kerr("type cannot have projections: it doesn't have exactly one constructor")
        if st.nindices[idx] != 0:
            raise _kerr("type cannot have projections: it has indices")
        if f.impredicative:
            raise _kerr("impredicative types cannot have projections")
        if f.has_eta and _compute_is_rec(tc, st):
            raise _kerr("recursive types cannot be eta-expandable")


def check_k_target(tc: TypeChecker, mut st: AddInd) raises:
    """v4.38.0's init_K_target: the declared flag must be allowed."""
    if not st.d.flags[0].k:
        for idx in range(1, st.ntypes()):
            if st.d.flags[idx].k:
                raise _kerr("type is incorrectly marked as K-like: the types of the mutual block differ")
        st.k_target = False
        return
    init_k_target(tc, st)
    if not st.k_target:
        raise _kerr("type is incorrectly marked as K-like")


def init_elim_level(mut tc: TypeChecker, mut st: AddInd) raises:
    var s = tc.s
    var only_zero = not st.d.flags[0].large_elim if tc.v438 else _elim_only_at_universe_zero(tc, st)
    if only_zero:
        st.elim_level = 0
        st.elim_param = NONE
    else:
        var u = intern_name(s, "u")
        var i = 1
        while u in st.lparams:
            u = name_append_after(s, intern_name(s, "u"), i)
            i += 1
        st.elim_param = u
        st.elim_level = mk_param(s, u)


def init_k_target(tc: TypeChecker, mut st: AddInd):
    var s = tc.s
    st.k_target = st.ntypes() == 1 and normalizes_to_zero(s, st.result_level) and len(st.d.c_names[0]) == 1
    if not st.k_target:
        return
    var it = st.d.c_types[0][0]
    var i = 0
    while kind(s, it) == E_PI:
        if i < st.nparams:
            it = s[].b(it)
        else:
            st.k_target = False
            break
        i += 1


def _get_I_indices(mut tc: TypeChecker, st: AddInd, t: UInt32, mut indices: List[UInt32]) raises -> Int:
    var r = _valid_ind_app(tc, st, t)
    if r < 0:
        tc.unsupported("internal: expected an application of a type being declared")
    var args = List[UInt32](capacity=8)
    _ = get_app_args(tc.s, t, args)
    for i in range(st.nparams, len(args)):
        indices.append(args[i])
    return r


def _rec_arg_telescope(mut tc: TypeChecker, st: AddInd, u_i: UInt32, mut xs: List[UInt32], mut it_indices: List[UInt32]) raises -> Int:
    var s = tc.s
    var u_i_ty = tc.whnf(tc.infer(u_i))
    while kind(s, u_i_ty) == E_PI:
        var x = _local_for(tc, u_i_ty)
        xs.append(x)
        u_i_ty = tc.whnf(instantiate1(s, s[].b(u_i_ty), x))
    return _get_I_indices(tc, st, u_i_ty, it_indices)


def mk_rec_infos(mut tc: TypeChecker, mut st: AddInd) raises:
    var s = tc.s
    for d_idx in range(st.ntypes()):
        var t = tc.whnf(st.d.types[d_idx])
        var i = 0
        var indices = List[UInt32](capacity=8)
        while kind(s, t) == E_PI:
            if i < st.nparams:
                t = instantiate1(s, s[].b(t), st.params[i])
            else:
                var idx = _local_for(tc, t)
                indices.append(idx)
                t = instantiate1(s, s[].b(t), idx)
            i += 1
            t = tc.whnf(t)
        var major = _local(tc, _apps(s, _apps(s, st.ind_consts[d_idx], st.params), indices))
        var c_ty = mk_sort(s, st.elim_level)
        c_ty = _pi(tc, _concat(indices, [major]), c_ty)
        st.C.append(_local(tc, c_ty))
        st.indices.append(indices^)
        st.major.append(major)
    for d_idx in range(st.ntypes()):
        var minors = List[UInt32](capacity=8)
        for j in range(len(st.d.c_names[d_idx])):
            ref w = st.walks[d_idx][j]
            for k in range(len(w.fields)):
                if _is_rec_argument(tc, st, w.types[k]) >= 0:
                    w.rec_fields.append(w.fields[k])
            var it_indices = List[UInt32](capacity=8)
            var it_idx = _get_I_indices(tc, st, w.result, it_indices)
            var c_app = _apps(s, st.C[it_idx], it_indices)
            var intro_app = _apps(s, _apps(s, mk_const(s, st.d.c_names[d_idx][j], st.ll), st.params), w.fields)
            c_app = mk_app(s, c_app, intro_app)
            var v = List[UInt32](capacity=8)
            for k in range(len(w.rec_fields)):
                var u_k = w.rec_fields[k]
                var xs = List[UInt32](capacity=8)
                var idx2 = List[UInt32](capacity=8)
                var it2 = _rec_arg_telescope(tc, st, u_k, xs, idx2)
                var c2 = mk_app(s, _apps(s, st.C[it2], idx2), _apps(s, u_k, xs))
                v.append(_local(tc, _pi(tc, xs, c2)))
                w.rec_args.append(xs^)
                w.rec_types.append(it2)
                w.rec_indices.append(idx2^)
            var minor_ty = _pi(tc, _concat(w.fields, v), c_app)
            minors.append(_local(tc, minor_ty))
        st.minors.append(minors^)


def _rec_levels(tc: TypeChecker, st: AddInd) -> UInt32:
    if st.elim_param == NONE:
        return st.ll
    var l = List[UInt32](capacity=8)
    l.append(st.elim_level)
    for i in range(len(st.levels)):
        l.append(st.levels[i])
    return tc.s[].level_list(l)


def _rec_lparams(st: AddInd) -> List[UInt32]:
    var l = List[UInt32](capacity=8)
    if st.elim_param != NONE:
        l.append(st.elim_param)
    for i in range(len(st.lparams)):
        l.append(st.lparams[i])
    return l^


def _all_minors(st: AddInd) -> List[UInt32]:
    var ms = List[UInt32](capacity=8)
    for i in range(len(st.minors)):
        for j in range(len(st.minors[i])):
            ms.append(st.minors[i][j])
    return ms^


def _mk_rec_rules(mut tc: TypeChecker, st: AddInd, d_idx: Int, minors: List[UInt32], mut minor_idx: Int) raises -> List[UInt32]:
    """The rules of recursor d_idx as (ctor, nfields, rhs) triples."""
    var s = tc.s
    var lvls = _rec_levels(tc, st)
    var rules = List[UInt32](capacity=8)
    if tc.v438 and not st.d.flags[0].large_elim:
        return rules^
    for j in range(len(st.d.c_names[d_idx])):
        ref w = st.walks[d_idx][j]
        var v = List[UInt32](capacity=8)
        for k in range(len(w.rec_fields)):
            var rec_app = mk_const(s, mk_name_str(s, st.d.names[w.rec_types[k]], "rec"), lvls)
            rec_app = _apps(s, _apps(s, _apps(s, _apps(s, rec_app, st.params), st.C), minors), w.rec_indices[k])
            rec_app = mk_app(s, rec_app, _apps(s, w.rec_fields[k], w.rec_args[k]))
            v.append(_lam(tc, w.rec_args[k], rec_app))
        var e_app = _apps(s, _apps(s, minors[minor_idx], w.fields), v)
        var rhs = _close_rec(tc, st, w.fields, e_app, E_LAM)
        rules.append(st.d.c_names[d_idx][j])
        rules.append(UInt32(len(w.fields)))
        rules.append(rhs)
        minor_idx += 1
    return rules^


def declare_recursors(mut tc: TypeChecker, mut st: AddInd) raises:
    var s = tc.s
    var minors = _all_minors(st)
    st.prefix = _concat(_concat(st.params, st.C), minors)
    for i in range(len(st.prefix)):
        st.prefix_types.append(abstract(s, tc.fv_type[Int(s[].a(st.prefix[i]))], st.prefix, i))
    var minor_idx = 0
    var rec_lps = _rec_lparams(st)
    for d_idx in range(st.ntypes()):
        var c_app = mk_app(s, _apps(s, st.C[d_idx], st.indices[d_idx]), st.major[d_idx])
        var rec_ty = _close_rec(tc, st, _concat(st.indices[d_idx], [st.major[d_idx]]), c_app, E_PI)
        var rules = _mk_rec_rules(tc, st, d_idx, minors, minor_idx)
        var rec_name = mk_name_str(s, st.d.names[d_idx], "rec")
        check_name(tc, rec_name)
        var d = _mk_decl(D_REC, rec_name, tc, rec_lps, rec_ty)
        var r = _push_ids(tc, st.d.names)
        d.all_off = r[0]
        d.all_len = r[1]
        d.n0 = UInt32(st.nparams)
        d.n1 = UInt32(st.nindices[d_idx])
        d.n2 = UInt32(len(st.C))
        d.n3 = UInt32(len(minors))
        d.list_off = UInt32(len(tc.env[].rules) // 3)
        d.list_len = UInt32(len(rules) // 3)
        for i in range(len(rules)):
            tc.env[].rules.append(rules[i])
        d.k = st.k_target
        tc.add_tmp(d)
    tc.clear_caches()


def _with_lps(mut tc: TypeChecker, lps: List[UInt32]):
    tc.lps = lps.copy()
    tc.clear_caches()


def _exported(tc: TypeChecker, name: UInt32, what: UInt8) -> UInt32:
    """The record of a generated constant if the export declares it in this
    block, else NONE."""
    var j = tc.env[].lookup(name)
    if j == NONE:
        return NONE
    var d = tc.env[].decls[Int(j)]
    if d.kind != what or d.block != tc.cur_block or d.safety != SAFE:
        return NONE
    return j


def _defer(mut tc: TypeChecker, name: UInt32, what: UInt8) -> Bool:
    """With the fast engine, a constructor or recursor that the export
    declares in this block is checked once the block is published:
    _same_generated finds it equal to the generated one, and the fast engine
    then sees only published constants. False if it must be checked now."""
    var j = _exported(tc, name, what)
    if tc.fast == 0 or j == NONE:
        return False
    if j not in tc.deferred_recs:
        tc.deferred_recs.append(j)
    return True


def check_recursors(mut tc: TypeChecker, mut st: AddInd) raises:
    var s = tc.s
    var minors = _all_minors(st)
    var saved = tc.lps.copy()
    var rec_lps = _rec_lparams(st)
    for d_idx in range(st.ntypes()):
        var rec_name = mk_name_str(s, st.d.names[d_idx], "rec")
        var rec_ci = tc.get_const(rec_name)
        _with_lps(tc, rec_lps)
        if not _defer(tc, rec_name, D_REC):
            _ = tc.check(rec_ci.type)
        var rec_pre = _apps(s, _apps(s, _apps(s, mk_const(s, rec_name, _rec_levels(tc, st)), st.params), st.C), minors)
        for j in range(len(st.d.c_names[d_idx])):
            ref w = st.walks[d_idx][j]
            var it_indices = List[UInt32](capacity=8)
            _ = _get_I_indices(tc, st, w.result, it_indices)
            var intro_app = _apps(s, _apps(s, mk_const(s, st.d.c_names[d_idx][j], st.ll), st.params), w.fields)
            var lhs = mk_app(s, _apps(s, rec_pre, it_indices), intro_app)
            tc.clear_caches()
            var expected = tc.infer(lhs)
            var reduct = tc.whnf(lhs)
            var actual = tc.infer(reduct)
            if not tc.is_def_eq(actual, expected):
                raise _kerr(
                    "generated recursor computation rule for '" + s[].name_to_string(st.d.c_names[d_idx][j])
                    + "' is not type-preserving"
                )
    _with_lps(tc, saved)


def add_inductive_fn(mut tc: TypeChecker, mut st: AddInd) raises:
    for i in range(len(st.lparams)):
        for j in range(i + 1, len(st.lparams)):
            if st.lparams[i] == st.lparams[j]:
                raise _kerr("failed to add declaration to environment, duplicate universe level parameter")
    check_inductive_types(tc, st)
    if tc.v438:
        check_projs_eta(tc, st)
        check_k_target(tc, st)
        check_large_elim(st)
        init_elim_level(tc, st)
        _declare_as_axioms(tc, st)
        check_constructors(tc, st)
        _drop_tmp(tc)
        declare_inductive_types(tc, st)
        declare_constructors(tc, st)
    else:
        declare_inductive_types(tc, st)
        check_constructors(tc, st)
        declare_constructors(tc, st)
        init_elim_level(tc, st)
        init_k_target(tc, st)
    mk_rec_infos(tc, st)
    declare_recursors(tc, st)
    check_recursors(tc, st)


# ----------------------------------------------------------------------
# nested inductives


struct Elim(Movable):
    var params: List[UInt32]
    var nested_exprs: List[UInt32]
    var nested_names: List[UInt32]
    var lvls: UInt32
    var new: IndDecl
    var next_idx: Int
    var nparams: Int

    def __init__(out self, d: IndDecl, nparams: Int, lvls: UInt32):
        self.params = List[UInt32](capacity=8)
        self.nested_exprs = List[UInt32]()
        self.nested_names = List[UInt32]()
        self.lvls = lvls
        self.new = d.copy()
        self.next_idx = 1
        self.nparams = nparams


def _count_params(s: SPtr, ty0: UInt32, nparams: Int) raises:
    var ty = ty0
    for _ in range(nparams):
        if kind(s, ty) != E_PI:
            raise _kerr("invalid inductive datatype declaration, incorrect number of parameters")
        ty = s[].b(ty)


def _get_params(mut tc: TypeChecker, ty0: UInt32, nparams: Int, mut params: List[UInt32]) raises -> UInt32:
    var s = tc.s
    var ty = ty0
    var xs = List[UInt32](capacity=8)
    for _ in range(nparams):
        if kind(s, ty) != E_PI:
            raise _kerr("invalid inductive datatype declaration, incorrect number of parameters")
        var p = _raw_local(tc, instantiate_rev(s, s[].a(ty), xs))
        params.append(p)
        xs.append(p)
        ty = s[].b(ty)
    return instantiate_rev(s, ty, xs)


def _replace_params(mut tc: TypeChecker, el: Elim, e: UInt32, As: List[UInt32]) raises -> UInt32:
    return instantiate_rev(tc.s, abstract(tc.s, e, As, len(As)), el.params)


def _instantiate_pi_params(mut tc: TypeChecker, e0: UInt32, nparams: Int, args: List[UInt32]) raises -> UInt32:
    var s = tc.s
    var e = e0
    for _ in range(nparams):
        if kind(s, e) != E_PI:
            raise _kerr("invalid nested inductive datatype, ill-formed declaration")
        e = s[].b(e)
    return instantiate_rev_n(s, e, args, 0, nparams)


def _is_nested_inductive_app(mut tc: TypeChecker, el: Elim, e: UInt32) raises -> UInt32:
    """The index of the previously declared inductive `I` when `e` is
    `I Ds is` whose parameters `Ds` mention a type of the declaration."""
    var s = tc.s
    if kind(s, e) != E_APP:
        return NONE
    var f = get_app_fn(s, e)
    if kind(s, f) != E_CONST:
        return NONE
    var i = tc.find_const(s[].a(f))
    if i == NONE:
        return NONE
    var info = tc.decl(i)
    if info.kind != D_INDUCT:
        return NONE
    var args = List[UInt32](capacity=8)
    _ = get_app_args(s, e, args)
    var nparams = Int(info.n0)
    if nparams > len(args):
        return NONE
    var is_nested = False
    var loose = False
    for j in range(nparams):
        if has_loose_bvars(s, args[j]):
            loose = True
        if _mentions_any(tc, args[j], el.new.names):
            is_nested = True
    if not is_nested:
        return NONE
    if loose:
        raise _kerr(
            "invalid nested inductive datatype '" + s[].name_to_string(s[].a(f))
            + "', nested inductive datatypes parameters cannot contain local variables."
        )
    return i


def _mk_unique_name(mut tc: TypeChecker, mut el: Elim, n: UInt32) raises -> UInt32:
    while True:
        var r = name_append_after(tc.s, n, el.next_idx)
        el.next_idx += 1
        if tc.env[].lookup(r) == NONE and not r in tc.tmp_by_name:
            return r


def _replace_if_nested(mut tc: TypeChecker, mut el: Elim, As: List[UInt32], e: UInt32) raises -> UInt32:
    var s = tc.s
    var ii = _is_nested_inductive_app(tc, el, e)
    if ii == NONE:
        return NONE
    var I_val = tc.decl(ii)
    var args = List[UInt32](capacity=8)
    var f = get_app_args(s, e, args)
    var I_name = s[].a(f)
    var I_lvls = s[].b(f)
    var I_nparams = Int(I_val.n0)
    var IAs = mk_app_n(s, f, args, 0, I_nparams)
    var Iparams = _replace_params(tc, el, IAs, As)
    for j in range(len(el.nested_exprs)):
        if expr_eq(s, el.nested_exprs[j], Iparams):
            if tc.v438 and _has_binder(s, Iparams):
                # v4.38.0 also compares binder names and binder info, which
                # the loader drops
                tc.binder_match = True
            var auxI = _apps(s, mk_const(s, el.nested_names[j], el.lvls), As)
            return mk_app_n(s, auxI, args, I_nparams, len(args) - I_nparams)
    var result = NONE
    var I_lvl_items = tc.levels(I_lvls)
    for a in range(Int(I_val.all_len)):
        var J_name = tc.env[].ids[Int(I_val.all_off) + a]
        var J_info = tc.get_const(J_name)
        if J_info.kind != D_INDUCT:
            tc.unsupported("`all` of a nested inductive names a non-inductive")
        var JAs = mk_app_n(s, mk_const(s, J_name, I_lvls), args, 0, I_nparams)
        var auxJ_name = _mk_unique_name(tc, el, name_concat(s, tc.n_nested, J_name))
        var auxJ_type = instantiate_lparams(s, J_info.type, tc.decl_lparams(J_info), I_lvl_items)
        auxJ_type = _instantiate_pi_params(tc, auxJ_type, I_nparams, args)
        auxJ_type = _pi(tc, As, auxJ_type)
        el.nested_exprs.append(_replace_params(tc, el, JAs, As))
        el.nested_names.append(auxJ_name)
        if J_name == I_name:
            var auxI = _apps(s, mk_const(s, auxJ_name, el.lvls), As)
            result = mk_app_n(s, auxI, args, I_nparams, len(args) - I_nparams)
        var cn = List[UInt32](capacity=8)
        var ct = List[UInt32](capacity=8)
        for c in range(Int(J_info.list_len)):
            var J_cnstr_name = tc.env[].ids[Int(J_info.list_off) + c]
            var J_cnstr_info = tc.get_const(J_cnstr_name)
            cn.append(name_replace_prefix(s, J_cnstr_name, J_name, auxJ_name))
            var t = instantiate_lparams(s, J_cnstr_info.type, tc.decl_lparams(J_cnstr_info), I_lvl_items)
            t = _instantiate_pi_params(tc, t, I_nparams, args)
            ct.append(_pi(tc, As, t))
        var fl = IndFlags(el.new.flags[0].impredicative, J_info.k, J_info.has_proj, False, el.new.flags[0].large_elim)
        el.new.add(auxJ_name, auxJ_type, cn^, ct^, fl)
    if result == NONE:
        tc.unsupported("nested inductive is not in its own `all` list")
    return result


def _replace_all_nested(mut tc: TypeChecker, mut el: Elim, As: List[UInt32], e: UInt32, mut memo: Memo) raises -> UInt32:
    # a nested occurrence mentions a type of the declaration
    if not _mentions_any(tc, e, el.new.names):
        return e
    var hit = memo.get(UInt64(e))
    if hit != MISS:
        return hit
    var s = tc.s
    var r = _replace_if_nested(tc, el, As, e)
    if r == NONE:
        var k = kind(s, e)
        if k == E_APP or k == E_LAM or k == E_PI:
            var a = _replace_all_nested(tc, el, As, s[].a(e), memo)
            var b = _replace_all_nested(tc, el, As, s[].b(e), memo)
            r = _rebuild(s, e, a, b, NONE)
        elif k == E_LET:
            var a = _replace_all_nested(tc, el, As, s[].a(e), memo)
            var b = _replace_all_nested(tc, el, As, s[].b(e), memo)
            var c = _replace_all_nested(tc, el, As, s[].c(e), memo)
            r = _rebuild(s, e, a, b, c)
        elif k == E_PROJ:
            r = _rebuild(s, e, _replace_all_nested(tc, el, As, s[].a(e), memo), NONE, NONE)
        else:
            r = e
    memo.put(UInt64(e), r)
    return r


def _may_nest(mut tc: TypeChecker, e: UInt32, names: List[UInt32], mut seen: Memo) raises -> Bool:
    """False only if _replace_all_nested would leave e as it is: no
    inductive type outside names has an argument that mentions one of them."""
    if not _mentions_any(tc, e, names) or seen.get(UInt64(e)) != MISS:
        return False
    seen.put(UInt64(e), 1)
    var s = tc.s
    var k = kind(s, e)
    if k == E_CONST:
        return False
    if k != E_APP:
        return (
            _may_nest(tc, s[].a(e), names, seen)
            or (k != E_PROJ and _may_nest(tc, s[].b(e), names, seen))
            or (k == E_LET and _may_nest(tc, s[].c(e), names, seen))
        )
    var args = List[UInt32](capacity=8)
    var f = get_app_args(s, e, args)
    var ind = False
    if kind(s, f) == E_CONST and s[].a(f) not in names:
        var i = tc.find_const(s[].a(f))
        ind = i != NONE and tc.decl(i).kind == D_INDUCT
    for a in args:
        if _mentions_any(tc, a, names) and (ind or _may_nest(tc, a, names, seen)):
            return True
    return _may_nest(tc, f, names, seen)


def elim_nested(mut tc: TypeChecker, mut el: Elim) raises:
    if len(el.new.names) == 0:
        raise _kerr("invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type.")
    _ = _get_params(tc, el.new.types[0], el.nparams, el.params)
    var qhead = 0
    while qhead < len(el.new.names):
        var n = len(el.new.c_types[qhead])
        for j in range(n):
            var seen = tc.s[].take_memo()
            var nests = _may_nest(tc, el.new.c_types[qhead][j], el.new.names, seen)
            tc.s[].give_memo(seen^)
            if not nests:
                _count_params(tc.s, el.new.c_types[qhead][j], el.nparams)
                continue
            var As = List[UInt32](capacity=8)
            var t = _get_params(tc, el.new.c_types[qhead][j], el.nparams, As)
            var memo = tc.s[].take_memo()
            var nt = _replace_all_nested(tc, el, As, t, memo)
            tc.s[].give_memo(memo^)
            if nt != t:
                el.new.c_types[qhead][j] = _pi(tc, As, nt)
        qhead += 1


struct Restore(Movable):
    var aux: List[Decl]
    var aux_by_name: Dict[UInt32, Int]
    var rec_old: List[UInt32]
    var rec_new: List[UInt32]
    # the locals for the parameters, their types, and what was restored under
    # them with rec_map
    var locals: List[UInt32]
    var local_types: List[UInt32]
    var memo: Memo

    def __init__(out self):
        self.locals = List[UInt32]()
        self.local_types = List[UInt32]()
        self.memo = Memo()
        self.aux = List[Decl]()
        self.aux_by_name = Dict[UInt32, Int]()
        self.rec_old = List[UInt32]()
        self.rec_new = List[UInt32]()

    def get(self, n: UInt32) raises -> Decl:
        var i = self.aux_by_name.get(n)
        if not i:
            raise Error("internal: unknown constant in the auxiliary environment")
        return self.aux[i.value()]

    def find(self, n: UInt32) -> Int:
        var i = self.aux_by_name.get(n)
        return i.value() if i else -1

    def rec_map(self, n: UInt32) -> UInt32:
        for i in range(len(self.rec_old)):
            if self.rec_old[i] == n:
                return self.rec_new[i]
        return NONE


def _nested_of_aux(el: Elim, auxI: UInt32) -> Int:
    for j in range(len(el.nested_names)):
        if el.nested_names[j] == auxI:
            return j
    return -1


def _nested_if_aux_ctor(rs: Restore, el: Elim, c: UInt32) -> Int:
    """For a constructor `c` of an auxiliary type, the index of its nested
    occurrence in el, else -1."""
    var i = rs.find(c)
    if i < 0 or rs.aux[i].kind != D_CTOR:
        return -1
    return _nested_of_aux(el, rs.aux[i].n0)


def _restore_ctor_name(mut tc: TypeChecker, rs: Restore, el: Elim, c: UInt32) raises -> UInt32:
    var j = _nested_if_aux_ctor(rs, el, c)
    if j < 0:
        raise _kerr("failed to restore nested inductive types, '" + tc.s[].name_to_string(c) + "' is not a constructor of an auxiliary type")
    var I = get_app_fn(tc.s, el.nested_exprs[j])
    if kind(tc.s, I) != E_CONST:
        raise _kerr("failed to restore nested inductive types, nested occurrence is not an inductive type application")
    return name_replace_prefix(tc.s, c, el.nested_names[j], tc.s[].a(I))


def _restore_replace(
    mut tc: TypeChecker, rs: Restore, el: Elim, As: List[UInt32], use_rec_map: Bool, e: UInt32,
    mut memo: Memo,
) raises -> UInt32:
    var hit = memo.get(UInt64(e))
    if hit != MISS:
        return hit
    var s = tc.s
    var np = len(el.params)
    var r = NONE
    if kind(s, e) == E_CONST and use_rec_map:
        var nn = rs.rec_map(s[].a(e))
        if nn != NONE:
            r = mk_const(s, nn, s[].b(e))
    if r == NONE:
        var hf = get_app_fn(s, e)
        if kind(s, hf) == E_CONST:
            var j = _nested_of_aux(el, s[].a(hf))
            if j >= 0:
                var args = List[UInt32](capacity=8)
                _ = get_app_args(s, e, args)
                if len(args) < np:
                    raise _kerr("failed to restore nested inductive types, auxiliary type is not applied to all parameters")
                var new_t = instantiate_rev(s, abstract(s, el.nested_exprs[j], el.params, np), As)
                r = mk_app_n(s, new_t, args, np, len(args) - np)
            else:
                var jc = _nested_if_aux_ctor(rs, el, s[].a(hf))
                if jc >= 0:
                    var args = List[UInt32](capacity=8)
                    _ = get_app_args(s, e, args)
                    if len(args) < np:
                        raise _kerr("failed to restore nested inductive types, auxiliary constructor is not applied to all parameters")
                    var new_nested = instantiate_rev(s, abstract(s, el.nested_exprs[jc], el.params, np), As)
                    var I_args = List[UInt32](capacity=8)
                    var I = get_app_args(s, new_nested, I_args)
                    if kind(s, I) != E_CONST:
                        raise _kerr("failed to restore nested inductive types, nested occurrence is not an inductive type application")
                    var new_fn_name = name_replace_prefix(s, s[].a(hf), el.nested_names[jc], s[].a(I))
                    var new_fn = mk_const(s, new_fn_name, s[].b(I))
                    r = mk_app_n(s, _apps(s, new_fn, I_args), args, np, len(args) - np)
    if r == NONE:
        var k = kind(s, e)
        if k == E_APP or k == E_LAM or k == E_PI:
            var a = _restore_replace(tc, rs, el, As, use_rec_map, s[].a(e), memo)
            var b = _restore_replace(tc, rs, el, As, use_rec_map, s[].b(e), memo)
            r = _rebuild(s, e, a, b, NONE)
        elif k == E_LET:
            var a = _restore_replace(tc, rs, el, As, use_rec_map, s[].a(e), memo)
            var b = _restore_replace(tc, rs, el, As, use_rec_map, s[].b(e), memo)
            var c = _restore_replace(tc, rs, el, As, use_rec_map, s[].c(e), memo)
            r = _rebuild(s, e, a, b, c)
        elif k == E_PROJ:
            r = _rebuild(s, e, _restore_replace(tc, rs, el, As, use_rec_map, s[].a(e), memo), NONE, NONE)
        else:
            r = e
    memo.put(UInt64(e), r)
    return r


def _restore_nested(mut tc: TypeChecker, mut rs: Restore, el: Elim, e0: UInt32, use_rec_map: Bool) raises -> UInt32:
    var s = tc.s
    var e = e0
    var As = List[UInt32](capacity=8)
    var is_pi = kind(s, e) == E_PI
    for i in range(len(el.params)):
        var k = kind(s, e)
        if k != E_PI and k != E_LAM:
            raise _kerr("failed to restore nested inductive types, fewer binders than parameters")
        # The recursors' types and rules have the same parameters, motives
        # and minor premises: under the same locals the memo knows them.
        var ty = s[].a(e)
        if i == len(rs.locals) or rs.local_types[i] != ty:
            rs.locals.shrink(i)
            rs.local_types.shrink(i)
            rs.locals.append(_raw_local(tc, ty))
            rs.local_types.append(ty)
            rs.memo.reset()
        var a = rs.locals[i]
        As.append(a)
        e = instantiate1(s, s[].b(e), a)
    if use_rec_map:
        var memo = rs.memo^
        rs.memo = Memo()
        e = _restore_replace(tc, rs, el, As, use_rec_map, e, memo)
        rs.memo = memo^
    else:
        var memo = s[].take_memo()
        e = _restore_replace(tc, rs, el, As, use_rec_map, e, memo)
        s[].give_memo(memo^)
    return _pi(tc, As, e) if is_pi else _lam(tc, As, e)


def _process_rec(mut tc: TypeChecker, mut rs: Restore, el: Elim, rec_name: UInt32, all_names: List[UInt32], mut out: List[Decl]) raises:
    var new_name = rs.rec_map(rec_name)
    if new_name == NONE:
        new_name = rec_name
    var ri = rs.get(rec_name)
    var d = ri
    d.name = new_name
    d.type = _restore_nested(tc, rs, el, ri.type, True)
    var r = _push_ids(tc, all_names)
    d.all_off = r[0]
    d.all_len = r[1]
    var rules = List[UInt32](capacity=8)
    for j in range(Int(ri.list_len)):
        var rl = tc.rule(ri, j)
        var c = rl[0]
        if new_name != rec_name:
            c = _restore_ctor_name(tc, rs, el, c)
        rules.append(c)
        rules.append(rl[1])
        rules.append(_restore_nested(tc, rs, el, rl[2], True))
    d.list_off = UInt32(len(tc.env[].rules) // 3)
    for i in range(len(rules)):
        tc.env[].rules.append(rules[i])
    check_name(tc, new_name)
    tc.add_tmp(d)
    out.append(d)


def _add_restored_type(mut tc: TypeChecker, rs: Restore, d: IndDecl, i: Int, mut out: List[Decl]) raises:
    var nd = rs.get(d.names[i])
    check_name(tc, nd.name)
    var r = _push_ids(tc, d.names)
    nd.all_off = r[0]
    nd.all_len = r[1]
    tc.add_tmp(nd)
    out.append(nd)


def _check_nested_args(mut tc: TypeChecker, el: Elim) raises:
    """The parametric arguments of the nested occurrences escape the
    auxiliary declaration, so check them here."""
    tc.clear_caches()
    for j in range(len(el.nested_exprs)):
        _ = tc.check(el.nested_exprs[j])
    tc.clear_caches()


def add_inductive(mut tc: TypeChecker, d: IndDecl, lparams: List[UInt32], nparams: Int) raises -> List[Decl]:
    """environment::add_inductive. Returns the constants it adds, in order:
    the types, then each type's constructors and recursor, then the
    auxiliary recursors."""
    var s = tc.s
    tc.binder_match = False
    if tc.v438:
        for i in range(len(d.names)):
            var loose = has_loose_bvars(s, d.types[i])
            for t in d.c_types[i]:
                loose = loose or has_loose_bvars(s, t)
            if loose:
                raise _kerr("declaration '" + s[].name_to_string(d.names[i]) + "' has loose bound variables")
    elif tc.replaying:
        # v4.36.0 binds such variables anew when it puts the parameters back.
        # The constructor then differs from its record, but only a safe record
        # is compared.
        for types in d.c_types:
            for t in types:
                if has_loose_bvars(s, t):
                    tc.unsupported("a constructor's type has loose bound variables")
    for i in range(len(d.names)):
        if not tc.nested_in_export:
            break
        if _visit_consts(s, d.types[i], List[UInt32](), tc.n_nested) != NONE:
            raise _kerr("invalid declaration '" + s[].name_to_string(d.names[i]) + "', it uses the reserved prefix '_nested'")
        for j in range(len(d.c_names[i])):
            if _visit_consts(s, d.c_types[i][j], List[UInt32](), tc.n_nested) != NONE:
                raise _kerr("invalid declaration '" + s[].name_to_string(d.c_names[i][j]) + "', it uses the reserved prefix '_nested'")
    var lvls = List[UInt32](capacity=8)
    for i in range(len(lparams)):
        lvls.append(mk_param(s, lparams[i]))
    var ll = s[].level_list(lvls)
    check_uniform_ind_occs(tc, d, nparams, ll)
    var el = Elim(d, nparams, ll)
    elim_nested(tc, el)
    var nnested = len(el.nested_names)
    var st = AddInd(el.new.copy(), lparams, nparams, nnested)
    add_inductive_fn(tc, st)
    var out = List[Decl]()
    if nnested == 0:
        for i in range(len(tc.tmp)):
            out.append(tc.tmp[i])
        return out^
    # restore nested inductives
    var rs = Restore()
    for i in range(len(tc.tmp)):
        rs.aux_by_name[tc.tmp[i].name] = i
        rs.aux.append(tc.tmp[i])
    var ntypes = len(d.names)
    var main_name = d.names[0]
    var main_info = rs.get(main_name)
    var next_idx = 1
    for a in range(Int(main_info.all_len)):
        if a >= ntypes:
            var ind_name = tc.env[].ids[Int(main_info.all_off) + a]
            rs.rec_old.append(mk_name_str(s, ind_name, "rec"))
            rs.rec_new.append(name_append_after(s, mk_name_str(s, main_name, "rec"), next_idx))
            next_idx += 1
    _drop_tmp(tc)
    var new_recs = List[UInt32](capacity=8)
    if tc.v438:
        for i in range(ntypes):
            _add_restored_type(tc, rs, d, i, out)
        _check_nested_args(tc, el)
    for i in range(ntypes):
        var ind = rs.get(d.names[i])
        if not tc.v438:
            _add_restored_type(tc, rs, d, i, out)
        for c in range(Int(ind.list_len)):
            var cn = tc.env[].ids[Int(ind.list_off) + c]
            var ci = rs.get(cn)
            var cd = ci
            cd.type = _restore_nested(tc, rs, el, ci.type, False)
            check_name(tc, cd.name)
            tc.add_tmp(cd)
            out.append(cd)
        var rn = mk_name_str(s, d.names[i], "rec")
        _process_rec(tc, rs, el, rn, d.names, out)
        new_recs.append(out[len(out) - 1].name)
    for i in range(len(rs.rec_old)):
        _process_rec(tc, rs, el, rs.rec_old[i], d.names, out)
        new_recs.append(out[len(out) - 1].name)
    if not tc.v438:
        _check_nested_args(tc, el)
    tc.clear_caches()
    # the rules may name every constant of the block, so nothing waits when
    # the export lacks one
    var later = tc.v438
    for i in range(ntypes):
        for c in range(len(d.c_names[i])):
            later = later and _exported(tc, d.c_names[i][c], D_CTOR) != NONE
    for name in new_recs:
        later = later and _exported(tc, name, D_REC) != NONE
    for i in range(ntypes):
        for c in range(len(d.c_names[i])):
            if not (later and _defer(tc, d.c_names[i][c], D_CTOR)):
                _ = tc.check(tc.get_const(d.c_names[i][c]).type)
    var saved = tc.lps.copy()
    for i in range(len(new_recs)):
        if later and _defer(tc, new_recs[i], D_REC):
            tc.deferred_rules = True
            continue
        var ri = tc.get_const(new_recs[i])
        _with_lps(tc, tc.decl_lparams(ri))
        _ = tc.check(ri.type)
        for j in range(Int(ri.list_len)):
            _ = tc.check(tc.rule(ri, j)[2])
    _with_lps(tc, saved)
    return out^
