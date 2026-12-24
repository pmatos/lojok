"""Term construction, substitution and structural equality for the type
checker, following the official kernel's `instantiate.cpp`, `abstract.cpp`
and `expr_eq_fn.cpp`.

New nodes go into the store's scratch region (see Store.add_node). A
function that changes nothing returns its input id, so callers can use id
equality where the official kernel uses pointer equality (`is_eqp`).
Structural equality is `expr_eq`.
"""

from lojok.memo import Memo, MISS

from lojok.level import SPtr, lkind, la
from lojok.level import instantiate as level_instantiate
from lojok.store import (
    NONE, KIND_BITS, NONDEP_INFO, E_BVAR, E_SORT, E_CONST, E_APP, E_LAM, E_PI, E_LET, E_NAT, E_STR, E_BYTES,
    E_PROJ, E_FVAR, F_LPARAM, F_FVAR, L_PARAM, NodeError,
)


@always_inline
def kind(s: SPtr, e: UInt32) -> UInt32:
    return s[].kind(e)


@always_inline
def is_binder(s: SPtr, e: UInt32) -> Bool:
    var k = kind(s, e)
    return k == E_LAM or k == E_PI


@always_inline
def has_fvar(s: SPtr, e: UInt32) -> Bool:
    return (s[].flags(e) & F_FVAR) != 0


@always_inline
def has_lparam(s: SPtr, e: UInt32) -> Bool:
    return (s[].flags(e) & F_LPARAM) != 0


@always_inline
def has_loose_bvars(s: SPtr, e: UInt32) -> Bool:
    return s[].lbr(e) > 0


# ----------------------------------------------------------------------
# construction


def mk_app(s: SPtr, f: UInt32, x: UInt32) raises -> UInt32:
    return s[].add_node(E_APP, f, x, 0)


def mk_binder(s: SPtr, k: UInt32, ty: UInt32, body: UInt32) raises -> UInt32:
    return s[].add_node(k, ty, body, 0)


def mk_let(s: SPtr, ty: UInt32, val: UInt32, body: UInt32, nondep: Bool = False) raises -> UInt32:
    return s[].add_node(E_LET | (NONDEP_INFO if nondep else 0), ty, val, body)


def let_nondep(s: SPtr, e: UInt32) -> Bool:
    return (s[].node(e).info & NONDEP_INFO) != 0


def mk_sort(s: SPtr, l: UInt32) raises -> UInt32:
    return s[].add_node(E_SORT, l, 0, 0)


def mk_const(s: SPtr, name: UInt32, ll: UInt32) raises -> UInt32:
    return s[].add_node(E_CONST, name, ll, 0)


def mk_bvar(s: SPtr, i: UInt32) raises -> UInt32:
    return s[].add_node(E_BVAR, i, 0, 0)


def mk_fvar(s: SPtr, i: UInt32) raises -> UInt32:
    return s[].add_node(E_FVAR, i, 0, 0)


def mk_proj(s: SPtr, sname: UInt32, idx: UInt32, e: UInt32) raises -> UInt32:
    return s[].add_node(E_PROJ, e, sname, idx)


def mk_app_n(s: SPtr, f: UInt32, args: List[UInt32], start: Int, n: Int) raises -> UInt32:
    """f args[start] ... args[start + n - 1]"""
    var r = f
    for i in range(start, start + n):
        r = mk_app(s, r, args[i])
    return r


def mk_rev_app(s: SPtr, f: UInt32, n: Int, rev: List[UInt32]) raises -> UInt32:
    """f rev[n-1] ... rev[0]"""
    var r = f
    var i = n
    while i > 0:
        i -= 1
        r = mk_app(s, r, rev[i])
    return r


# ----------------------------------------------------------------------
# applications


def get_app_fn(s: SPtr, e: UInt32) -> UInt32:
    var x = e
    while kind(s, x) == E_APP:
        x = s[].a(x)
    return x


def get_app_num_args(s: SPtr, e: UInt32) -> Int:
    var x = e
    var n = 0
    while kind(s, x) == E_APP:
        x = s[].a(x)
        n += 1
    return n


def get_app_args(s: SPtr, e: UInt32, mut out: List[UInt32]) -> UInt32:
    """Clear `out`, fill it with the arguments in order, return the head."""
    out.clear()
    var n = 0
    var x = e
    while kind(s, x) == E_APP:
        n += 1
        x = s[].a(x)
    if n == 0:
        return x
    out.resize(n, 0)
    x = e
    var i = n
    while i > 0:
        i -= 1
        out.unsafe_set(i, s[].b(x))
        x = s[].a(x)
    return x


def get_app_arg(s: SPtr, e: UInt32, i: Int) -> UInt32:
    """The argument i places from the end: 0 is the last argument."""
    var x = e
    for _ in range(i):
        x = s[].a(x)
    return s[].b(x)


def replace_app_fn(s: SPtr, e: UInt32, f: UInt32) raises -> UInt32:
    """`e` with its head replaced by `f`."""
    if kind(s, e) != E_APP:
        return f
    return mk_app(s, replace_app_fn(s, s[].a(e), f), s[].b(e))


def get_app_rev_args(s: SPtr, e: UInt32, mut out: List[UInt32]) -> UInt32:
    """Like get_app_args, but the last argument comes first."""
    out.clear()
    var x = e
    while kind(s, x) == E_APP:
        out.append(s[].b(x))
        x = s[].a(x)
    return x


# ----------------------------------------------------------------------
# substitution


@always_inline
def _key(e: UInt32, offset: UInt32) -> UInt64:
    return (UInt64(e) << 32) | UInt64(offset)


def _rebuild(s: SPtr, e: UInt32, a: UInt32, b: UInt32, c: UInt32) raises NodeError -> UInt32:
    """`e` with new operands, or `e` itself if they did not change."""
    var x = s[].node(e)
    if x.a == a and x.b == b and x.c == c:
        return e
    var k = x.info & KIND_BITS
    if k == E_LET:
        k |= x.info & NONDEP_INFO
    # an application's c is not an operand: finish() counts it
    return s[].make_node(k, a, b, 0 if k == E_APP else c)


def rebuild(s: SPtr, e: UInt32, a: UInt32, b: UInt32, c: UInt32) raises -> UInt32:
    """_rebuild for callers that raise an Error."""
    try:
        return _rebuild(s, e, a, b, c)
    except why:
        raise why.error()


struct Subst(TrivialRegisterPassable):
    """Arguments of one instantiate call. Bound variable i (counted from
    the innermost binder at the starting depth) becomes `one` when n is 1
    and `use_one` is set, else items[base + i], or items[base + n - 1 - i]
    when `rev` is set."""

    var base: Int
    var n: Int
    var rev: Bool
    var use_one: Bool
    var one: UInt32

    def __init__(out self, base: Int, n: Int, rev: Bool, use_one: Bool = False, one: UInt32 = 0):
        self.base = base
        self.n = n
        self.rev = rev
        self.use_one = use_one
        self.one = one


def _inst(s: SPtr, e: UInt32, offset: UInt32, sub: Subst, items: List[UInt32], mut memo: Memo) raises NodeError -> UInt32:
    if offset >= s[].lbr(e):
        return e
    var k = kind(s, e)
    var x = s[].node(e)
    if k == E_BVAR:
        var idx = Int(x.a) - Int(offset)
        if idx < sub.n:
            var v = sub.one if sub.use_one else items[sub.base + (sub.n - 1 - idx if sub.rev else idx)]
            if not has_loose_bvars(s, v):
                return v
    var key = _key(e, offset)
    var hit = memo.get(key)
    if hit != MISS:
        return hit
    var r: UInt32
    if k == E_BVAR:
        var idx = Int(x.a) - Int(offset)
        if idx < sub.n:
            var v = sub.one if sub.use_one else items[sub.base + (sub.n - 1 - idx if sub.rev else idx)]
            r = _lift_all(s, v, offset)
        else:
            r = s[].make_node(E_BVAR, x.a - UInt32(sub.n), 0, 0)
    elif k == E_APP:
        r = _rebuild(s, e, _inst(s, x.a, offset, sub, items, memo), _inst(s, x.b, offset, sub, items, memo), x.c)
    elif k == E_LAM or k == E_PI:
        r = _rebuild(s, e, _inst(s, x.a, offset, sub, items, memo), _inst(s, x.b, offset + 1, sub, items, memo), x.c)
    elif k == E_LET:
        r = _rebuild(
            s, e, _inst(s, x.a, offset, sub, items, memo), _inst(s, x.b, offset, sub, items, memo),
            _inst(s, x.c, offset + 1, sub, items, memo),
        )
    elif k == E_PROJ:
        r = _rebuild(s, e, _inst(s, x.a, offset, sub, items, memo), x.b, x.c)
    else:
        r = e
    memo.put(key, r)
    return r


def instantiate_n(s: SPtr, e: UInt32, items: List[UInt32], base: Int, n: Int) raises -> UInt32:
    """Replace bvar i (i < n) by items[base + i] and lower the others by n."""
    if n == 0 or not has_loose_bvars(s, e):
        return e
    var memo = s[].take_memo()
    var r: UInt32
    try:
        r = _inst(s, e, 0, Subst(base, n, False), items, memo)
    except why:
        raise why.error()
    s[].give_memo(memo^)
    return r


def instantiate_rev_n(s: SPtr, e: UInt32, items: List[UInt32], base: Int, n: Int) raises -> UInt32:
    """Replace bvar i (i < n) by items[base + n - 1 - i]."""
    if n == 0 or not has_loose_bvars(s, e):
        return e
    var memo = s[].take_memo()
    var r: UInt32
    try:
        r = _inst(s, e, 0, Subst(base, n, True), items, memo)
    except why:
        raise why.error()
    s[].give_memo(memo^)
    return r


def instantiate1(s: SPtr, e: UInt32, v: UInt32) raises -> UInt32:
    if not has_loose_bvars(s, e):
        return e
    var memo = s[].take_memo()
    var r: UInt32
    try:
        r = _inst(s, e, 0, Subst(0, 1, False, True, v), List[UInt32](), memo)
    except why:
        raise why.error()
    s[].give_memo(memo^)
    return r


def instantiate_rev(s: SPtr, e: UInt32, items: List[UInt32]) raises -> UInt32:
    return instantiate_rev_n(s, e, items, 0, len(items))


def _lift(s: SPtr, e: UInt32, offset: UInt32, d: UInt32, mut memo: Memo) raises NodeError -> UInt32:
    if offset >= s[].lbr(e):
        return e
    var key = _key(e, offset)
    var hit = memo.get(key)
    if hit != MISS:
        return hit
    var k = kind(s, e)
    var x = s[].node(e)
    var r: UInt32
    if k == E_BVAR:
        r = s[].make_node(E_BVAR, x.a + d, 0, 0)
    elif k == E_APP:
        r = _rebuild(s, e, _lift(s, x.a, offset, d, memo), _lift(s, x.b, offset, d, memo), x.c)
    elif k == E_LAM or k == E_PI:
        r = _rebuild(s, e, _lift(s, x.a, offset, d, memo), _lift(s, x.b, offset + 1, d, memo), x.c)
    elif k == E_LET:
        r = _rebuild(
            s, e, _lift(s, x.a, offset, d, memo), _lift(s, x.b, offset, d, memo),
            _lift(s, x.c, offset + 1, d, memo),
        )
    elif k == E_PROJ:
        r = _rebuild(s, e, _lift(s, x.a, offset, d, memo), x.b, x.c)
    else:
        r = e
    memo.put(key, r)
    return r


def _lift_all(s: SPtr, e: UInt32, d: UInt32) raises NodeError -> UInt32:
    if d == 0 or not has_loose_bvars(s, e):
        return e
    var memo = s[].take_memo()
    var r = _lift(s, e, 0, d, memo)
    s[].give_memo(memo^)
    return r


def lift_loose_bvars(s: SPtr, e: UInt32, d: UInt32) raises -> UInt32:
    try:
        return _lift_all(s, e, d)
    except why:
        raise why.error()


def _lower(s: SPtr, e: UInt32, offset: UInt32, st: UInt32, d: UInt32, mut memo: Memo) raises NodeError -> UInt32:
    if st + offset >= s[].lbr(e):
        return e
    var key = _key(e, offset)
    var hit = memo.get(key)
    if hit != MISS:
        return hit
    var k = kind(s, e)
    var x = s[].node(e)
    var r: UInt32
    if k == E_BVAR:
        r = s[].make_node(E_BVAR, x.a - d, 0, 0) if x.a >= st + offset else e
    elif k == E_APP:
        r = _rebuild(s, e, _lower(s, x.a, offset, st, d, memo), _lower(s, x.b, offset, st, d, memo), x.c)
    elif k == E_LAM or k == E_PI:
        r = _rebuild(s, e, _lower(s, x.a, offset, st, d, memo), _lower(s, x.b, offset + 1, st, d, memo), x.c)
    elif k == E_LET:
        r = _rebuild(
            s, e, _lower(s, x.a, offset, st, d, memo), _lower(s, x.b, offset, st, d, memo),
            _lower(s, x.c, offset + 1, st, d, memo),
        )
    elif k == E_PROJ:
        r = _rebuild(s, e, _lower(s, x.a, offset, st, d, memo), x.b, x.c)
    else:
        r = e
    memo.put(key, r)
    return r


def lower_loose_bvars(s: SPtr, e: UInt32, st: UInt32, d: UInt32) raises -> UInt32:
    """Lower loose bvars with index >= st by d."""
    if st >= s[].lbr(e) or d == 0:
        return e
    var memo = s[].take_memo()
    var r: UInt32
    try:
        r = _lower(s, e, 0, st, d, memo)
    except why:
        raise why.error()
    s[].give_memo(memo^)
    return r


def _has_bvar(s: SPtr, e: UInt32, i: UInt32, mut memo: Memo) -> Bool:
    if i >= s[].lbr(e):
        return False
    var key = _key(e, i)
    var hit = memo.get(key)
    if hit != MISS:
        return hit == 1
    var k = kind(s, e)
    var x = s[].node(e)
    var r = False
    if k == E_BVAR:
        r = x.a == i
    elif k == E_APP:
        r = _has_bvar(s, x.a, i, memo) or _has_bvar(s, x.b, i, memo)
    elif k == E_LAM or k == E_PI:
        r = _has_bvar(s, x.a, i, memo) or _has_bvar(s, x.b, i + 1, memo)
    elif k == E_LET:
        r = _has_bvar(s, x.a, i, memo) or _has_bvar(s, x.b, i, memo) or _has_bvar(s, x.c, i + 1, memo)
    elif k == E_PROJ:
        r = _has_bvar(s, x.a, i, memo)
    memo.put(key, UInt32(1) if r else UInt32(0))
    return r


def has_loose_bvar(s: SPtr, e: UInt32, i: UInt32) -> Bool:
    var memo = s[].take_memo()
    var r = _has_bvar(s, e, i, memo)
    s[].give_memo(memo^)
    return r


def _abstract(s: SPtr, e: UInt32, offset: UInt32, fvars: List[UInt32], n: Int, mut memo: Memo) raises NodeError -> UInt32:
    if not has_fvar(s, e):
        return e
    var key = _key(e, offset)
    var hit = memo.get(key)
    if hit != MISS:
        return hit
    var k = kind(s, e)
    var x = s[].node(e)
    var r = e
    if k == E_FVAR:
        var i = n
        while i > 0:
            i -= 1
            if s[].a(fvars[i]) == x.a:
                r = s[].make_node(E_BVAR, offset + UInt32(n - i - 1), 0, 0)
                break
    elif k == E_APP:
        r = _rebuild(s, e, _abstract(s, x.a, offset, fvars, n, memo), _abstract(s, x.b, offset, fvars, n, memo), x.c)
    elif k == E_LAM or k == E_PI:
        r = _rebuild(
            s, e, _abstract(s, x.a, offset, fvars, n, memo), _abstract(s, x.b, offset + 1, fvars, n, memo), x.c
        )
    elif k == E_LET:
        r = _rebuild(
            s, e, _abstract(s, x.a, offset, fvars, n, memo), _abstract(s, x.b, offset, fvars, n, memo),
            _abstract(s, x.c, offset + 1, fvars, n, memo),
        )
    elif k == E_PROJ:
        r = _rebuild(s, e, _abstract(s, x.a, offset, fvars, n, memo), x.b, x.c)
    memo.put(key, r)
    return r


def abstract(s: SPtr, e: UInt32, fvars: List[UInt32], n: Int) raises -> UInt32:
    """Replace fvars[i] (i < n) by bvar (n - 1 - i), counted from depth 0."""
    if n == 0 or not has_fvar(s, e):
        return e
    var memo = s[].take_memo()
    var r: UInt32
    try:
        r = _abstract(s, e, 0, fvars, n, memo)
    except why:
        raise why.error()
    s[].give_memo(memo^)
    return r


def level_list_items(s: SPtr, ll: UInt32, mut out: List[UInt32]):
    var o = Int(s[].ll_off.unsafe_get(Int(ll)))
    var n = Int(s[].ll_len.unsafe_get(Int(ll)))
    out.resize(n, 0)
    for i in range(n):
        out.unsafe_set(i, s[].ll_items.unsafe_get(o + i))


def _inst_lp(
    s: SPtr, e: UInt32, ps: List[UInt32], ls: List[UInt32], mut memo: Memo
) raises -> UInt32:
    if not has_lparam(s, e):
        return e
    var hit = memo.get(UInt64(e))
    if hit != MISS:
        return hit
    var k = kind(s, e)
    var x = s[].node(e)
    var r = e
    if k == E_CONST:
        var items = List[UInt32](capacity=8)
        level_list_items(s, x.b, items)
        var changed = False
        for i in range(len(items)):
            var l = level_instantiate(s, items[i], ps, ls)
            if l != items[i]:
                changed = True
                items[i] = l
        if changed:
            r = mk_const(s, x.a, s[].level_list(items))
    elif k == E_SORT:
        var l = level_instantiate(s, x.a, ps, ls)
        if l != x.a:
            r = mk_sort(s, l)
    elif k == E_APP:
        r = rebuild(s, e, _inst_lp(s, x.a, ps, ls, memo), _inst_lp(s, x.b, ps, ls, memo), x.c)
    elif k == E_LAM or k == E_PI:
        r = rebuild(s, e, _inst_lp(s, x.a, ps, ls, memo), _inst_lp(s, x.b, ps, ls, memo), x.c)
    elif k == E_LET:
        r = rebuild(
            s, e, _inst_lp(s, x.a, ps, ls, memo), _inst_lp(s, x.b, ps, ls, memo), _inst_lp(s, x.c, ps, ls, memo)
        )
    elif k == E_PROJ:
        r = rebuild(s, e, _inst_lp(s, x.a, ps, ls, memo), x.b, x.c)
    memo.put(UInt64(e), r)
    return r


def instantiate_lparams(s: SPtr, e: UInt32, ps: List[UInt32], ls: List[UInt32]) raises -> UInt32:
    if not has_lparam(s, e):
        return e
    # most blocks instantiate a declaration at its own parameters
    var same = True
    for i in range(min(len(ps), len(ls))):
        if lkind(s, ls[i]) != L_PARAM or la(s, ls[i]) != ps[i]:
            same = False
            break
    if same:
        return e
    var memo = s[].take_memo()
    var r = _inst_lp(s, e, ps, ls, memo)
    s[].give_memo(memo^)
    return r


def cheap_beta_reduce(s: SPtr, e: UInt32) raises -> UInt32:
    if kind(s, e) != E_APP:
        return e
    var head = get_app_fn(s, e)
    if kind(s, head) != E_LAM:
        return e
    var args = List[UInt32](capacity=8)
    _ = get_app_args(s, e, args)
    var i = 0
    while kind(s, head) == E_LAM and i < len(args):
        i += 1
        head = s[].b(head)
    if not has_loose_bvars(s, head):
        return mk_app_n(s, head, args, i, len(args) - i)
    if kind(s, head) == E_BVAR:
        var j = i - Int(s[].a(head)) - 1
        return mk_app_n(s, args[j], args, i, len(args) - i)
    return e


# ----------------------------------------------------------------------
# structural equality


def _eq(s: SPtr, a: UInt32, b: UInt32, mut memo: Memo) raises NodeError -> Bool:
    if a == b:
        return True
    if s[].hash(a) != s[].hash(b):
        return False
    var xa = s[].node(a)
    var xb = s[].node(b)
    var k = xa.info & KIND_BITS
    if k != (xb.info & KIND_BITS):
        return False
    if k == E_BVAR or k == E_FVAR or k == E_SORT:
        return xa.a == xb.a
    if k == E_CONST:
        return xa.a == xb.a and xa.b == xb.b
    if k == E_NAT or k == E_STR or k == E_BYTES:
        return s[].lit_eq(a, b)
    var key = (UInt64(min(a, b)) << 32) | UInt64(max(a, b))
    if memo.get(key) != MISS:
        return True
    var r: Bool
    if k == E_APP or k == E_LAM or k == E_PI:
        r = _eq(s, xa.a, xb.a, memo) and _eq(s, xa.b, xb.b, memo)
    elif k == E_LET:
        r = (
            (xa.info & NONDEP_INFO) == (xb.info & NONDEP_INFO)
            and _eq(s, xa.a, xb.a, memo) and _eq(s, xa.b, xb.b, memo) and _eq(s, xa.c, xb.c, memo)
        )
    elif k == E_PROJ:
        r = xa.b == xb.b and xa.c == xb.c and _eq(s, xa.a, xb.a, memo)
    else:
        raise NodeError(NodeError.CORRUPT)
    if r:
        memo.put(key, 1)
    return r


def expr_eq(s: SPtr, a: UInt32, b: UInt32) raises -> Bool:
    """Structural equality ignoring binder names and binder info (the
    official kernel's `operator==` on expressions)."""
    if a == b:
        return True
    if s[].hash(a) != s[].hash(b):
        return False
    var memo = s[].take_memo()
    var r: Bool
    try:
        r = _eq(s, a, b, memo)
    except why:
        raise why.error()
    s[].give_memo(memo^)
    return r


def expr_eq_known(s: SPtr, a: UInt32, b: UInt32, mut known: Memo) raises -> Bool:
    """expr_eq, with the pairs found equal so far in known. Their nodes must
    stay in the store as long as known is used."""
    try:
        return _eq(s, a, b, known)
    except why:
        raise why.error()


def show(s: SPtr, e: UInt32, depth: Int = 8) -> String:
    """A compact rendering of `e` for debugging."""
    if depth == 0:
        return "…"
    var k = kind(s, e)
    if k == E_BVAR:
        return "#" + String(s[].a(e))
    if k == E_FVAR:
        return "%" + String(s[].a(e))
    if k == E_SORT:
        return "Sort(" + String(s[].a(e)) + ")"
    if k == E_CONST:
        return s[].name_to_string(s[].a(e))
    if k == E_APP:
        return "(" + show(s, s[].a(e), depth - 1) + " " + show(s, s[].b(e), depth - 1) + ")"
    if k == E_LAM:
        return "(λ " + show(s, s[].a(e), depth - 1) + ", " + show(s, s[].b(e), depth - 1) + ")"
    if k == E_PI:
        return "(Π " + show(s, s[].a(e), depth - 1) + ", " + show(s, s[].b(e), depth - 1) + ")"
    if k == E_LET:
        return "(let " + show(s, s[].b(e), depth - 1) + "; " + show(s, s[].c(e), depth - 1) + ")"
    if k == E_NAT:
        if s[].b(e) == 0:
            return String(s[].a(e))
        return "<bignat>"
    if k == E_STR:
        return "<str>"
    if k == E_BYTES:
        return "<bytes>"
    if k == E_PROJ:
        return show(s, s[].a(e), depth - 1) + "." + String(s[].c(e))
    return "?"
