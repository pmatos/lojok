"""Universe levels, ported from the official kernel's `level.cpp`.

Levels are interned in the Store, so two level ids are equal exactly when
the levels are structurally equal (the official `operator==`). The loader
interns exported levels as they are. Levels built here use the official
simplifying constructors `mk_max` and `mk_imax`.

The normalisation order compares parameters by name id instead of by name.
Normal forms are only ever compared with each other, so any fixed total
order gives the same equivalences.

The 4.38 kernel (Store.v438) also decides what normalisation leaves open,
with a complete procedure ported from `Level.lean` (Canonical below).
"""

from lojok.store import Store, NONE, L_ZERO, L_SUCC, L_MAX, L_IMAX, L_PARAM

comptime SPtr = Pointer[Store, MutUntrackedOrigin]


@fieldwise_init
struct Offset(TrivialRegisterPassable):
    var base: UInt32
    var k: Int


@always_inline
def lkind(s: SPtr, l: UInt32) -> UInt8:
    return s[].l_kind.unsafe_get(Int(l))


@always_inline
def la(s: SPtr, l: UInt32) -> UInt32:
    return s[].l_a.unsafe_get(Int(l))


@always_inline
def lb(s: SPtr, l: UInt32) -> UInt32:
    return s[].l_b.unsafe_get(Int(l))


@always_inline
def has_param(s: SPtr, l: UInt32) -> Bool:
    return s[].l_has_param.unsafe_get(Int(l))


def mk_succ(s: SPtr, l: UInt32) -> UInt32:
    return s[].level(L_SUCC, l, NONE)


def mk_succ_n(s: SPtr, l: UInt32, k: Int) -> UInt32:
    var r = l
    for _ in range(k):
        r = mk_succ(s, r)
    return r


def mk_param(s: SPtr, name: UInt32) -> UInt32:
    return s[].level(L_PARAM, name, NONE)


def is_explicit(s: SPtr, l: UInt32) -> Bool:
    var x = l
    while lkind(s, x) == L_SUCC:
        x = la(s, x)
    return lkind(s, x) == L_ZERO


def to_offset(s: SPtr, l: UInt32) -> Offset:
    var x = l
    var k = 0
    while lkind(s, x) == L_SUCC:
        x = la(s, x)
        k += 1
    return Offset(x, k)


def mk_max(s: SPtr, l1: UInt32, l2: UInt32) -> UInt32:
    if is_explicit(s, l1) and is_explicit(s, l2):
        return l1 if to_offset(s, l1).k >= to_offset(s, l2).k else l2
    if l1 == l2:
        return l1
    if l1 == 0:
        return l2
    if l2 == 0:
        return l1
    if lkind(s, l2) == L_MAX and (la(s, l2) == l1 or lb(s, l2) == l1):
        return l2
    if lkind(s, l1) == L_MAX and (la(s, l1) == l2 or lb(s, l1) == l2):
        return l1
    var p1 = to_offset(s, l1)
    var p2 = to_offset(s, l2)
    if p1.base == p2.base:
        return l1 if p1.k > p2.k else l2
    return s[].level(L_MAX, l1, l2)


def is_one(s: SPtr, l: UInt32) -> Bool:
    return lkind(s, l) == L_SUCC and la(s, l) == 0


def mk_imax(s: SPtr, l1: UInt32, l2: UInt32) -> UInt32:
    if is_not_zero(s, l2):
        return mk_max(s, l1, l2)
    if l2 == 0:
        return l2
    if l1 == 0 or is_one(s, l1):
        return l2
    if l1 == l2:
        return l1
    return s[].level(L_IMAX, l1, l2)


def is_not_zero(s: SPtr, l: UInt32) -> Bool:
    var k = lkind(s, l)
    if k == L_SUCC:
        return True
    if k == L_MAX:
        return is_not_zero(s, la(s, l)) or is_not_zero(s, lb(s, l))
    if k == L_IMAX:
        return is_not_zero(s, lb(s, l))
    return False


def normalizes_to_zero(s: SPtr, l: UInt32) -> Bool:
    var k = lkind(s, l)
    if k == L_ZERO:
        return True
    if k == L_MAX:
        return normalizes_to_zero(s, la(s, l)) and normalizes_to_zero(s, lb(s, l))
    if k == L_IMAX:
        return normalizes_to_zero(s, lb(s, l))
    return False


def _norm_lt(s: SPtr, a: UInt32, b: UInt32) -> Bool:
    if a == b:
        return False
    var p1 = to_offset(s, a)
    var p2 = to_offset(s, b)
    var l1 = p1.base
    var l2 = p2.base
    if l1 != l2:
        var k1 = lkind(s, l1)
        var k2 = lkind(s, l2)
        if k1 != k2:
            return k1 < k2
        if k1 == L_PARAM:
            return la(s, l1) < la(s, l2)
        if la(s, l1) != la(s, l2):
            return _norm_lt(s, la(s, l1), la(s, l2))
        return _norm_lt(s, lb(s, l1), lb(s, l2))
    return p1.k < p2.k


def _push_max_args(s: SPtr, l: UInt32, mut out: List[UInt32]):
    if lkind(s, l) == L_MAX:
        _push_max_args(s, la(s, l), out)
        _push_max_args(s, lb(s, l), out)
    else:
        out.append(l)


def _mk_max_list(s: SPtr, args: List[UInt32]) -> UInt32:
    var n = len(args)
    if n == 1:
        return args[0]
    var r = mk_max(s, args[n - 2], args[n - 1])
    var i = n - 2
    while i > 0:
        i -= 1
        r = mk_max(s, args[i], r)
    return r


def normalize(s: SPtr, l: UInt32) -> UInt32:
    """Memoised per level id: levels are immutable and never freed. Under
    cache verification every hit is recomputed without the memo."""
    var m = s[].l_norm.unsafe_get(Int(l))
    if m != NONE:
        if s[].verify_levels and _normalize[False](s, l) != m:
            s[].level_mismatches += 1
        return m
    var r = _normalize[True](s, l)
    s[].l_norm.unsafe_set(Int(l), r)
    return r


@always_inline
def _norm_sub[memo: Bool](s: SPtr, l: UInt32) -> UInt32:
    comptime if memo:
        return normalize(s, l)
    else:
        return _normalize[False](s, l)


def _normalize[memo: Bool](s: SPtr, l: UInt32) -> UInt32:
    var p = to_offset(s, l)
    var r = p.base
    var k = lkind(s, r)
    if k == L_ZERO or k == L_PARAM:
        return l
    if k == L_IMAX:
        var l1 = _norm_sub[memo](s, la(s, r))
        var l2 = _norm_sub[memo](s, lb(s, r))
        return mk_succ_n(s, mk_imax(s, l1, l2), p.k)
    var todo = List[UInt32](capacity=8)
    var args = List[UInt32](capacity=8)
    _push_max_args(s, r, todo)
    for i in range(len(todo)):
        _push_max_args(s, _norm_sub[memo](s, todo[i]), args)
    # insertion sort: argument lists are short
    for i in range(1, len(args)):
        var x = args[i]
        var j = i
        while j > 0 and _norm_lt(s, x, args[j - 1]):
            args[j] = args[j - 1]
            j -= 1
        args[j] = x
    var rargs = List[UInt32](capacity=len(args))
    var i = 0
    if is_explicit(s, args[i]):
        while i + 1 < len(args) and is_explicit(s, args[i + 1]):
            i += 1
        var kk = to_offset(s, args[i]).k
        var j = i + 1
        while j < len(args):
            if to_offset(s, args[j]).k >= kk:
                break
            j += 1
        if j < len(args):
            i += 1
    rargs.append(args[i])
    var p_prev = to_offset(s, args[i])
    i += 1
    while i < len(args):
        var p_curr = to_offset(s, args[i])
        if p_prev.base == p_curr.base:
            if p_prev.k < p_curr.k:
                p_prev = p_curr
                rargs[len(rargs) - 1] = args[i]
        else:
            p_prev = p_curr
            rargs.append(args[i])
        i += 1
    for q in range(len(rargs)):
        rargs[q] = mk_succ_n(s, rargs[q], p.k)
    return _mk_max_list(s, rargs)


def is_equivalent(s: SPtr, a: UInt32, b: UInt32) -> Bool:
    if a == b or normalize(s, a) == normalize(s, b):
        return True
    return s[].v438 and _complete_equiv(s, a, b)


def _is_geq_core(s: SPtr, l1: UInt32, l2: UInt32) -> Bool:
    if l1 == l2 or l2 == 0:
        return True
    if lkind(s, l2) == L_MAX:
        return _is_geq_norm(s, l1, la(s, l2)) and _is_geq_norm(s, l1, lb(s, l2))
    if lkind(s, l1) == L_MAX and (_is_geq_norm(s, la(s, l1), l2) or _is_geq_norm(s, lb(s, l1), l2)):
        return True
    if lkind(s, l2) == L_IMAX:
        return _is_geq_norm(s, l1, la(s, l2)) and _is_geq_norm(s, l1, lb(s, l2))
    if lkind(s, l1) == L_IMAX:
        return _is_geq_norm(s, lb(s, l1), l2)
    var p1 = to_offset(s, l1)
    var p2 = to_offset(s, l2)
    if p1.base == p2.base or p2.base == 0:
        return p1.k >= p2.k
    if p1.k == p2.k and p1.k > 0:
        return _is_geq_norm(s, p1.base, p2.base)
    return False


def _is_geq_norm(s: SPtr, l1: UInt32, l2: UInt32) -> Bool:
    return _is_geq_core(s, normalize(s, l1), normalize(s, l2))


def is_geq(s: SPtr, l1: UInt32, l2: UInt32) -> Bool:
    if _is_geq_norm(s, l1, l2):
        return True
    if not s[].v438 or not (has_param(s, l1) or has_param(s, l2)):
        return False
    for salt in range(_PROBES):
        if _eval(s, l1, salt) < _eval(s, l2, salt):
            return False
    return Canonical(s, l2).le(Canonical(s, l1))


# ----------------------------------------------------------------------
# the complete comparison of the 4.38 kernel

comptime _PROBES = 4


def _eval(s: SPtr, l: UInt32, salt: Int) -> Int:
    """The value of `l` when each parameter has a small value that depends
    on its name and `salt`, and is 0 for salt 0. Two levels with different
    values are not equivalent, which settles most failing comparisons."""
    var k = lkind(s, l)
    if k == L_ZERO:
        return 0
    if k == L_PARAM:
        if salt == 0:
            return 0
        return ((Int(la(s, l)) * 0x9E3779B1) >> (7 + 5 * salt)) & 3
    if k == L_SUCC:
        return _eval(s, la(s, l), salt) + 1
    var b = _eval(s, lb(s, l), salt)
    if k == L_IMAX and b == 0:
        return 0
    return max(_eval(s, la(s, l), salt), b)


def _complete_equiv(s: SPtr, a: UInt32, b: UInt32) -> Bool:
    if not (has_param(s, a) or has_param(s, b)):
        return False
    for salt in range(_PROBES):
        if _eval(s, a, salt) != _eval(s, b, salt):
            return False
    var ca = Canonical(s, a)
    var cb = Canonical(s, b)
    return ca.le(cb) and cb.le(ca)


@fieldwise_init
struct _VarNode(TrivialRegisterPassable):
    var name: UInt32
    var k: Int


struct _Sublevels(Copyable, Movable):
    """The sublevels under one condition set `path`, the parameters that
    must be nonzero: the constant `k` (0 for none) and each `name + k`."""

    var path: List[UInt32]
    var k: Int
    var vars: List[_VarNode]

    def __init__(out self, path: List[UInt32]):
        self.path = path.copy()
        self.k = 0
        self.vars = List[_VarNode]()

    def add_var(mut self, name: UInt32, k: Int):
        for i in range(len(self.vars)):
            if self.vars[i].name == name:
                self.vars[i].k = max(self.vars[i].k, k)
                return
        self.vars.append(_VarNode(name, k))


def _subset(a: List[UInt32], b: List[UInt32]) -> Bool:
    """Whether the sorted list a is a subset of the sorted list b."""
    var j = 0
    for x in a:
        while j < len(b) and b[j] < x:
            j += 1
        if j == len(b) or b[j] != x:
            return False
        j += 1
    return True


struct Canonical(Movable):
    """A level as the maximum of sublevels, after Yoan Géran, "A Canonical
    Form for Universe Levels in Impredicative Type Theory"
    (`Lean.Level.Canonical`). Dominated sublevels stay in: `le` holds with or
    without them, and equivalence is `le` both ways."""

    var nodes: List[_Sublevels]

    def __init__(out self, s: SPtr, l: UInt32):
        self.nodes = List[_Sublevels]()
        self._add(s, l, List[UInt32](), 0)

    def _node(mut self, path: List[UInt32]) -> Int:
        for i in range(len(self.nodes)):
            if self.nodes[i].path == path:
                return i
        self.nodes.append(_Sublevels(path))
        return len(self.nodes) - 1

    def _add_const(mut self, k: Int, path: List[UInt32]):
        if k == 0 or (k == 1 and len(path) > 0):
            return
        var i = self._node(path)
        self.nodes[i].k = max(self.nodes[i].k, k)

    def _add_param(mut self, name: UInt32, path: List[UInt32], k: Int) -> List[UInt32]:
        """Add `name + k` under `path`, and return `path` with `name`."""
        var at = 0
        while at < len(path) and path[at] < name:
            at += 1
        if at < len(path) and path[at] == name:
            if k != 0:
                var i = self._node(path)
                self.nodes[i].add_var(name, k)
            return path.copy()
        self._add_const(k, path)
        var wider = List[UInt32](capacity=len(path) + 1)
        for i in range(at):
            wider.append(path[i])
        wider.append(name)
        for i in range(at, len(path)):
            wider.append(path[i])
        var i = self._node(wider)
        self.nodes[i].add_var(name, k)
        return wider^

    def _add(mut self, s: SPtr, l: UInt32, path: List[UInt32], k: Int):
        """Add `l + k` under `path`."""
        var kd = lkind(s, l)
        if kd == L_ZERO:
            self._add_const(k, path)
        elif kd == L_SUCC:
            self._add(s, la(s, l), path, k + 1)
        elif kd == L_MAX:
            self._add(s, la(s, l), path, k)
            self._add(s, lb(s, l), path, k)
        elif kd == L_PARAM:
            _ = self._add_param(la(s, l), path, k)
        else:
            self._add_imax(s, [la(s, l)], lb(s, l), path, k)

    def _add_imax(mut self, s: SPtr, var us: List[UInt32], v: UInt32, path: List[UInt32], k: Int):
        """Add `imax u v + k` under `path`, for the maximum u of `us`.
        `imax u (imax a b)` is `imax (max u a) b`: splitting it into `imax u b`
        and `imax a b` would double the work with every arrow of a chain."""
        var last = v
        while lkind(s, last) == L_IMAX:
            us.append(la(s, last))
            last = lb(s, last)
        var kd = lkind(s, last)
        if kd == L_ZERO:
            self._add_const(k, path)
        elif kd == L_SUCC:
            for u in us:
                self._add(s, u, path, k)
            self._add(s, la(s, last), path, k + 1)
        elif kd == L_MAX:
            self._add_imax(s, us.copy(), la(s, last), path, k)
            self._add_imax(s, us^, lb(s, last), path, k)
        else:
            var wider = self._add_param(la(s, last), path, k)
            for u in us:
                self._add(s, u, wider, k)

    def le(self, o: Self) -> Bool:
        """Whether every sublevel here is dominated by some sublevel of
        `o` with a weaker condition set."""
        for i in range(len(self.nodes)):
            ref n = self.nodes[i]
            var k = n.k
            var left = n.vars.copy()
            for j in range(len(o.nodes)):
                if k == 0 and len(left) == 0:
                    break
                ref m = o.nodes[j]
                if not _subset(m.path, n.path):
                    continue
                if k <= m.k:
                    k = 0
                var keep = List[_VarNode]()
                for x in left:
                    var dominated = False
                    for y in m.vars:
                        dominated = dominated or (x.name == y.name and x.k <= y.k)
                    if not dominated:
                        keep.append(x)
                for y in m.vars:
                    # a parameter of the condition set is at least 1
                    if k <= y.k + 1:
                        k = 0
                left = keep^
            if k != 0 or len(left) > 0:
                return False
        return True


def instantiate(s: SPtr, l: UInt32, ps: List[UInt32], ls: List[UInt32]) -> UInt32:
    """Replace level parameters (name ids in `ps`) by the levels in `ls`."""
    if not has_param(s, l):
        return l
    var k = lkind(s, l)
    if k == L_PARAM:
        var n = la(s, l)
        for i in range(min(len(ps), len(ls))):
            if ps[i] == n:
                return ls[i]
        return l
    if k == L_SUCC:
        var a = instantiate(s, la(s, l), ps, ls)
        return l if a == la(s, l) else mk_succ(s, a)
    var a = instantiate(s, la(s, l), ps, ls)
    var b = instantiate(s, lb(s, l), ps, ls)
    if a == la(s, l) and b == lb(s, l):
        return l
    if k == L_MAX:
        return mk_max(s, a, b)
    return mk_imax(s, a, b)


@always_inline
def _param_at(s: SPtr, l: UInt32, ps: List[UInt32], p_off: Int, n: Int, l_off: Int) -> UInt32:
    """instantiate_at for a parameter."""
    var nm = la(s, l)
    for i in range(n):
        if ps.unsafe_get(p_off + i) == nm:
            return s[].ll_items.unsafe_get(l_off + i)
    return l


@always_inline
def _part_at(s: SPtr, l: UInt32, ps: List[UInt32], p_off: Int, n: Int, l_off: Int) -> UInt32:
    """instantiate_at without a call for a parameter or a closed level."""
    if not has_param(s, l):
        return l
    if lkind(s, l) == L_PARAM:
        return _param_at(s, l, ps, p_off, n, l_off)
    return instantiate_at(s, l, ps, p_off, n, l_off)


def instantiate_at(s: SPtr, l: UInt32, ps: List[UInt32], p_off: Int, n: Int, l_off: Int) -> UInt32:
    """instantiate with the names ps[p_off:p_off + n] and the levels
    s.ll_items[l_off:l_off + n], read in place."""
    if not has_param(s, l):
        return l
    var k = lkind(s, l)
    if k == L_PARAM:
        return _param_at(s, l, ps, p_off, n, l_off)
    if k == L_SUCC:
        var a = _part_at(s, la(s, l), ps, p_off, n, l_off)
        return l if a == la(s, l) else mk_succ(s, a)
    var a = _part_at(s, la(s, l), ps, p_off, n, l_off)
    var b = _part_at(s, lb(s, l), ps, p_off, n, l_off)
    if a == la(s, l) and b == lb(s, l):
        return l
    if k == L_MAX:
        return mk_max(s, a, b)
    return mk_imax(s, a, b)


@always_inline
def undef_param(s: SPtr, l: UInt32, ps: List[UInt32]) -> Bool:
    """has_undef_param without a call for a parameter or a closed level."""
    if not has_param(s, l):
        return False
    if lkind(s, l) == L_PARAM:
        var n = la(s, l)
        for i in range(len(ps)):
            if ps.unsafe_get(i) == n:
                return False
        return True
    return has_undef_param(s, l, ps)


def has_undef_param(s: SPtr, l0: UInt32, ps: List[UInt32]) -> Bool:
    """Whether `l0` mentions a parameter whose name is not in `ps`."""
    var l = l0
    while has_param(s, l):
        var k = lkind(s, l)
        if k == L_PARAM:
            var n = la(s, l)
            for i in range(len(ps)):
                if ps.unsafe_get(i) == n:
                    return False
            return True
        if k != L_SUCC and has_undef_param(s, lb(s, l), ps):
            return True
        l = la(s, l)
    return False
