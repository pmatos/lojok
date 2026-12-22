"""The quotient declaration: a port of the official `quot.cpp` plus the
post-check in LeanChecker, which compares the exported `Quot`, `Quot.mk`,
`Quot.lift` and `Quot.ind` with the constants the kernel adds."""

from lojok.env import Decl, D_INDUCT, D_QUOT, SAFE, QUOT_TYPE, QUOT_CTOR, QUOT_LIFT, QUOT_IND
from lojok.expr import kind, mk_app, mk_binder, mk_sort, mk_const, expr_eq
from lojok.kernel import TypeChecker, intern_name
from lojok.level import mk_max, mk_param, mk_succ
from lojok.store import NONE, E_PI


def _kerr(msg: String) -> Error:
    return Error("kernel: " + msg)


def _arrow(mut tc: TypeChecker, a: UInt32, b: UInt32) raises -> UInt32:
    return mk_binder(tc.s, E_PI, a, b)


def _pi(mut tc: TypeChecker, fvars: List[UInt32], e: UInt32) raises -> UInt32:
    return tc.mk_binding(fvars, e, False, False)


def _ll(mut tc: TypeChecker, l: UInt32) -> UInt32:
    var items = List[UInt32]()
    items.append(l)
    return tc.s[].level_list(items)


def _check_eq_type(mut tc: TypeChecker) raises:
    var s = tc.s
    var eq = tc.get_const(tc.n_eq)
    if eq.kind != D_INDUCT:
        raise _kerr("failed to initialize quot module, environment does not have 'Eq' type")
    if eq.lparams_len != 1:
        raise _kerr("failed to initialize quot module, unexpected number of universe params at 'Eq' type")
    if eq.list_len != 1:
        raise _kerr("failed to initialize quot module, unexpected number of constructors for 'Eq' type")
    var prop = mk_sort(s, 0)
    var u = mk_param(s, tc.decl_lparams(eq)[0])
    var alpha = tc.mk_local(mk_sort(s, u), NONE)
    var fv = List[UInt32]()
    fv.append(alpha)
    var expected = _pi(tc, fv, _arrow(tc, alpha, _arrow(tc, alpha, prop)))
    if not expr_eq(s, expected, eq.type):
        raise _kerr("failed to initialize quot module, 'Eq' has an expected type")
    var refl = tc.get_const(tc.env[].ids[Int(eq.list_off)])
    if refl.lparams_len == 0:
        tc.unsupported("Eq constructor without universe parameters")
    var u2 = mk_param(s, tc.decl_lparams(refl)[0])
    var alpha2 = tc.mk_local(mk_sort(s, u2), NONE)
    var a = tc.mk_local(alpha2, NONE)
    var body = mk_app(s, mk_app(s, mk_app(s, mk_const(s, tc.n_eq, _ll(tc, u2)), alpha2), a), a)
    var fv2 = List[UInt32]()
    fv2.append(alpha2)
    fv2.append(a)
    if not expr_eq(s, refl.type, _pi(tc, fv2, body)):
        raise _kerr("failed to initialize quot module, unexpected type for 'Eq' type constructor")


def _compare(mut tc: TypeChecker, g: Decl) raises:
    """LeanChecker's quotient post-check for one constant."""
    var i = tc.env[].lookup(g.name)
    if i == NONE and tc.v438:
        # replay compares only the exported ones; find_const answers a use
        return
    if i == NONE:
        # the kernel's constant exists but the export never names it
        tc.unsupported("the export lacks the quotient constant '" + tc.s[].name_to_string(g.name) + "'")
    var d = tc.env[].decls[Int(i)]
    if tc.v438 and d.safety != SAFE:
        # replay drops the record, and the kernel's constant takes the name
        tc.unsupported("an unsafe declaration has the name of a quotient constant")
    var same = d.kind == D_QUOT and d.quot_kind == g.quot_kind and tc.decl_lparams(d) == tc.decl_lparams(g)
    if same and expr_eq(tc.s, d.type, g.type):
        tc.env[].verified[Int(i)] = True
        return
    raise _kerr("Quotient constant mismatch on: " + tc.s[].name_to_string(g.name))

def _quot_decl(mut tc: TypeChecker, name: UInt32, lparams: List[UInt32], ty: UInt32, qkind: UInt8) -> Decl:
    var d = Decl.blank(D_QUOT, name)
    var offsets = tc.env[].push_ids(lparams)
    d.lparams_off = offsets[0]
    d.lparams_len = offsets[1]
    d.type = ty
    d.quot_kind = qkind
    return d


def add_quot(mut tc: TypeChecker) raises -> List[Decl]:
    """The constants created by environment::add_quot."""
    var s = tc.s
    _check_eq_type(tc)
    var prop = mk_sort(s, 0)
    var un = intern_name(s, "u")
    var vn = intern_name(s, "v")
    var u = mk_param(s, un)
    var v = mk_param(s, vn)
    var lu = List[UInt32]()
    lu.append(un)
    var luv = List[UInt32]()
    luv.append(un)
    luv.append(vn)
    var sort_u = mk_sort(s, u)
    var alpha = tc.mk_local(sort_u, NONE)
    var r = tc.mk_local(_arrow(tc, alpha, _arrow(tc, alpha, prop)), NONE)
    var fv = List[UInt32]()
    fv.append(alpha)
    fv.append(r)
    # v4.38.0: Quot lives in Sort (max 1 u)
    var quot_sort = mk_sort(s, mk_max(s, mk_succ(s, 0), u)) if tc.v438 else sort_u
    var quot_ty = _pi(tc, fv, quot_sort)
    var quot_r = mk_app(s, mk_app(s, mk_const(s, tc.n_quot, _ll(tc, u)), alpha), r)
    var a = tc.mk_local(alpha, NONE)
    fv.append(a)
    var mk_ty = _pi(tc, fv, quot_r)
    # Quot.lift
    var beta = tc.mk_local(mk_sort(s, v), NONE)
    var f = tc.mk_local(_arrow(tc, alpha, beta), NONE)
    var b = tc.mk_local(alpha, NONE)
    var r_a_b = mk_app(s, mk_app(s, r, a), b)
    var eq_v = mk_app(s, mk_const(s, tc.n_eq, _ll(tc, v)), beta)
    var f_a_eq_f_b = mk_app(s, mk_app(s, eq_v, mk_app(s, f, a)), mk_app(s, f, b))
    var ab = List[UInt32]()
    ab.append(a)
    ab.append(b)
    var sanity = _pi(tc, ab, _arrow(tc, r_a_b, f_a_eq_f_b))
    var lift_fv = List[UInt32]()
    lift_fv.append(alpha)
    lift_fv.append(r)
    lift_fv.append(beta)
    lift_fv.append(f)
    var lift_ty = _pi(tc, lift_fv, _arrow(tc, sanity, _arrow(tc, quot_r, beta)))
    # Quot.ind
    var beta2 = tc.mk_local(_arrow(tc, quot_r, prop), NONE)
    var quot_mk_a = mk_app(s, mk_app(s, mk_app(s, mk_const(s, tc.n_quot_mk, _ll(tc, u)), alpha), r), a)
    var fa = List[UInt32]()
    fa.append(a)
    var all_quot = _pi(tc, fa, mk_app(s, beta2, quot_mk_a))
    var q = tc.mk_local(quot_r, NONE)
    var fq = List[UInt32]()
    fq.append(q)
    var ind_fv = List[UInt32]()
    ind_fv.append(alpha)
    ind_fv.append(r)
    ind_fv.append(beta2)
    var ind_ty = _pi(tc, ind_fv, mk_binder(s, E_PI, all_quot, _pi(tc, fq, mk_app(s, beta2, q))))
    return [
        _quot_decl(tc, tc.n_quot, lu, quot_ty, QUOT_TYPE),
        _quot_decl(tc, tc.n_quot_mk, lu, mk_ty, QUOT_CTOR),
        _quot_decl(tc, tc.n_quot_lift, luv, lift_ty, QUOT_LIFT),
        _quot_decl(tc, tc.n_quot_ind, lu, ind_ty, QUOT_IND),
    ]


def check_quot(mut tc: TypeChecker) raises:
    """environment::add_quot, then the post-check."""
    for g in add_quot(tc):
        _compare(tc, g)
