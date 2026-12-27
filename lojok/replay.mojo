"""Replay's traversal order, for exports whose inductive `all` lists
disagree with their records.

Replay (`src/Lean/Replay.lean`) visits constants in `NameSet` order, which
sorts by `Name.hash`, and replays the constants each one uses first. An
inductive type builds its block from its own `all` list, so with forged
lists the verdict depends on which type replay reaches first. The plan
separates traversal of export records from checking them in the kernel
environment as it exists at each step.
"""

from lojok.env import D_AXIOM, D_DEF, D_THM, D_OPAQUE, D_QUOT, D_INDUCT, D_CTOR, D_REC, SAFE
from lojok.expr import mk_const
from lojok.inductive import IndDecl, IndFlags
from lojok.kernel import TypeChecker, EPtr
from lojok.level import SPtr
from lojok.names import name_is_prefix_of
from lojok.store import node_number, NONE, N_NUM, BIG_NUM, E_CONST, E_APP, E_LAM, E_PI, E_LET, E_PROJ

comptime _M: UInt64 = 0xC6A4A7935BD1E995


def _mix(h: UInt64, k0: UInt64) -> UInt64:
    """lean_uint64_mix_hash."""
    var k = k0 * _M
    k ^= k >> 47
    k ^= _M
    return (h ^ k) * _M


def _murmur(b: List[UInt8], off: Int, n: Int, seed: UInt64) -> UInt64:
    """MurmurHash64A, as lean_string_hash computes it with seed 11."""
    var h = seed ^ (UInt64(n) * _M)
    var nb = (n // 8) * 8
    var i = 0
    while i < nb:
        var k: UInt64 = 0
        for j in range(8):
            k |= UInt64(b[off + i + j]) << UInt64(8 * j)
        k *= _M
        k ^= k >> 47
        k *= _M
        h ^= k
        h *= _M
        i += 8
    var rem = n & 7
    if rem != 0:
        for j in range(rem):
            h ^= UInt64(b[off + nb + j]) << UInt64(8 * j)
        h *= _M
    h ^= h >> 47
    h *= _M
    h ^= h >> 47
    return h


@fieldwise_init
struct ReplayAction(Movable):
    var record: UInt32
    var inductive: Optional[IndDecl]


struct ReplayPlan(Movable):
    var actions: List[ReplayAction]
    var constructors: List[UInt32]
    var recursors: List[UInt32]

    def __init__(out self):
        self.actions = List[ReplayAction]()
        self.constructors = List[UInt32]()
        self.recursors = List[UInt32]()


struct _Replay:
    var s: SPtr
    var env: EPtr
    var h: List[UInt64]
    var hdone: List[Bool]
    var remaining: List[Bool]
    var pending: List[Bool]
    var estamp: List[UInt32]
    var nstamp: List[UInt32]
    var epoch: UInt32
    var n_quot_mk: UInt32
    var n_quot_lift: UInt32
    var n_quot_ind: UInt32
    var n_eq: UInt32
    var n_quot: UInt32
    var first: List[UInt32]
    """The constants 4.38 replays before all others."""
    var v438: Bool
    var n_dummy: UInt32
    var dummy_type: UInt32

    def __init__(out self, s: SPtr, env: EPtr, tc: TypeChecker) raises:
        self.s = s
        self.env = env
        var nn = s[].num_names()
        self.h = List[UInt64](length=nn, fill=0)
        self.hdone = List[Bool](length=nn, fill=False)
        self.remaining = List[Bool](length=nn, fill=False)
        self.pending = List[Bool](length=nn, fill=False)
        self.n_dummy = tc.n_inhabited_dummy
        self.dummy_type = mk_const(s, self.n_dummy, 0)
        self.estamp = List[UInt32](length=s[].num_exprs(), fill=0)
        self.nstamp = List[UInt32](length=nn, fill=0)
        self.epoch = 0
        self.n_quot_mk = tc.n_quot_mk
        self.n_quot_lift = tc.n_quot_lift
        self.n_quot_ind = tc.n_quot_ind
        self.n_eq = tc.n_eq
        self.n_quot = tc.n_quot
        self.first = [tc.n_string, tc.n_bytes, tc.n_uint8_of_nat]
        self.v438 = tc.v438

    def hash(mut self, n: UInt32) -> UInt64:
        """Name.hash."""
        if n == 0:
            return 1723
        if self.hdone[Int(n)]:
            return self.h[Int(n)]
        ref nm = self.s[].nm[]
        var p = self.hash(nm.recs[Int(n)].parent)
        var r: UInt64
        if nm.recs[Int(n)].kind == N_NUM:
            # hash on Nat: the value below 2^64, else 17
            var v = nm.num(Int(n))
            if v >= BIG_NUM:
                var t = nm.num_text(v)
                v = 17
                if t.byte_length() <= 20:
                    var x = UInt128(0)
                    for c in t.as_bytes():
                        x = x * 10 + UInt128(c - 48)
                    if x <= UInt128(UInt64.MAX):
                        v = UInt64(x)
            r = _mix(p, v)
        else:
            r = _mix(p, _murmur(nm.n_bytes, Int(nm.recs[Int(n)].off), Int(nm.recs[Int(n)].len), 11))
        self.h[Int(n)] = r
        self.hdone[Int(n)] = True
        return r

    def _aux(self, a0: UInt32, b0: UInt32) -> Int:
        """Name.quickCmpAux: last components first."""
        var a = a0
        var b = b0
        ref nm = self.s[].nm[]
        while True:
            if a == b:
                return 0
            if a == 0:
                return -1
            if b == 0:
                return 1
            var ka = nm.recs[Int(a)].kind == N_NUM
            var kb = nm.recs[Int(b)].kind == N_NUM
            if ka and kb:
                var x = nm.num(Int(a))
                var y = nm.num(Int(b))
                if x != y:
                    if x < BIG_NUM and y < BIG_NUM:
                        return -1 if x < y else 1
                    var tx = nm.num_text(x)
                    var ty = nm.num_text(y)
                    if tx.byte_length() != ty.byte_length():
                        return -1 if tx.byte_length() < ty.byte_length() else 1
                    return -1 if tx < ty else 1
            elif ka:
                return -1
            elif kb:
                return 1
            else:
                var oa = Int(nm.recs[Int(a)].off)
                var ob = Int(nm.recs[Int(b)].off)
                var la = Int(nm.recs[Int(a)].len)
                var lb = Int(nm.recs[Int(b)].len)
                for i in range(min(la, lb)):
                    var x = nm.n_bytes[oa + i]
                    var y = nm.n_bytes[ob + i]
                    if x != y:
                        return -1 if x < y else 1
                if la != lb:
                    return -1 if la < lb else 1
            a = nm.recs[Int(a)].parent
            b = nm.recs[Int(b)].parent

    def less(mut self, a: UInt32, b: UInt32) -> Bool:
        var ha = self.hash(a)
        var hb = self.hash(b)
        if ha != hb:
            return ha < hb
        return self._aux(a, b) < 0

    def sort(mut self, mut xs: List[UInt32]):
        """Merge sort in Name.quickCmp order."""
        var n = len(xs)
        if n < 2:
            return
        var tmp = List[UInt32](length=n, fill=0)
        var w = 1
        while w < n:
            var lo = 0
            while lo < n:
                var mid = min(lo + w, n)
                var hi = min(lo + 2 * w, n)
                var i = lo
                var j = mid
                var k = lo
                while i < mid and j < hi:
                    if self.less(xs[j], xs[i]):
                        tmp[k] = xs[j]
                        j += 1
                    else:
                        tmp[k] = xs[i]
                        i += 1
                    k += 1
                while i < mid:
                    tmp[k] = xs[i]
                    i += 1
                    k += 1
                while j < hi:
                    tmp[k] = xs[j]
                    j += 1
                    k += 1
                lo = hi
            for t in range(n):
                xs[t] = tmp[t]
            w *= 2

    def lookup(self, n: UInt32) -> UInt32:
        """The record replay's constant map holds for n: LeanChecker drops
        the three quotient names, and since 4.38 replay drops the unsafe and
        partial constants instead."""
        if self.v438:
            var i = self.env[].lookup(n)
            return i if i != NONE and self.env[].decls[Int(i)].safety == SAFE else NONE
        if n == self.n_quot_mk or n == self.n_quot_lift or n == self.n_quot_ind:
            return NONE
        return self.env[].lookup(n)

    def is_plain(self, i: UInt32) -> Bool:
        """Replay adds record i as it is, right after the constants it uses."""
        var d = self.env[].decls[Int(i)]
        var plain = d.kind == D_AXIOM or d.kind == D_DEF or d.kind == D_THM or d.kind == D_OPAQUE
        return plain and d.safety == SAFE and self.lookup(d.name) == i

    def _name(mut self, n: UInt32, mut out: List[UInt32]):
        if self.nstamp[Int(n)] != self.epoch:
            self.nstamp[Int(n)] = self.epoch
            out.append(n)

    def _consts(mut self, e0: UInt32, mut out: List[UInt32]):
        """The constants of e0 not yet in out (Expr.getUsedConstants)."""
        var stack = List[UInt32]()
        stack.append(e0)
        while len(stack) > 0:
            var e = stack.pop()
            if self.estamp[node_number(Int(e))] == self.epoch:
                continue
            self.estamp[node_number(Int(e))] = self.epoch
            var k = self.s[].kind(e)
            if k == E_CONST:
                self._name(self.s[].a(e), out)
            elif k == E_APP or k == E_LAM or k == E_PI:
                stack.append(self.s[].a(e))
                stack.append(self.s[].b(e))
            elif k == E_LET:
                stack.append(self.s[].a(e))
                stack.append(self.s[].b(e))
                stack.append(self.s[].c(e))
            elif k == E_PROJ:
                self._name(self.s[].b(e), out)
                stack.append(self.s[].a(e))

    def _begin(mut self):
        self.epoch += 1

    def used(mut self, i: UInt32) -> List[UInt32]:
        """ConstantInfo.getUsedConstantsAsSet, in NameSet order."""
        var d = self.env[].decls[Int(i)]
        var out = List[UInt32]()
        self._begin()
        self._consts(d.type, out)
        if d.kind == D_DEF or d.kind == D_THM or d.kind == D_OPAQUE:
            self._consts(d.value, out)
        elif d.kind == D_INDUCT:
            for c in range(Int(d.list_len)):
                self._name(self.env[].ids[Int(d.list_off) + c], out)
        elif d.kind == D_CTOR:
            self._name(d.name, out)
        elif d.kind == D_REC:
            for c in range(Int(d.all_len)):
                self._name(self.env[].ids[Int(d.all_off) + c], out)
        self.sort(out)
        return out^

    def replay(mut self, n: UInt32, mut plan: ReplayPlan) raises:
        if not self.remaining[Int(n)]:
            return
        self.remaining[Int(n)] = False
        self.pending[Int(n)] = True
        var i = self.lookup(n)
        for u in self.used(i):
            self.replay(u, plan)
        if not self.pending[Int(n)]:
            return
        var d = self.env[].decls[Int(i)]
        if d.kind == D_INDUCT:
            var block = self._induct(d.all_off, d.all_len, plan, n)
            plan.actions.append(ReplayAction(i, block^))
        elif d.kind == D_CTOR:
            plan.constructors.append(n)
        elif d.kind == D_REC:
            plan.recursors.append(n)
        else:
            if d.kind == D_QUOT:
                if self.v438:
                    var names = [self.n_quot, self.n_quot_mk, self.n_quot_lift, self.n_quot_ind]
                    if n not in names:
                        raise Error("kernel: '" + self.s[].name_to_string(n) + "' is not a quotient constant")
                    for q in names:
                        self.remaining[Int(q)] = False
                        self.pending[Int(q)] = False
                self.replay(self.n_eq, plan)
            plan.actions.append(ReplayAction(i, None))
        self.pending[Int(n)] = False

    def _induct(mut self, off: UInt32, count: UInt32, mut plan: ReplayPlan, reached: UInt32) raises -> IndDecl:
        var env = self.env
        if self.v438:
            self._check_lists(off, count, reached)
        var types = List[UInt32](capacity=Int(count))
        for k in range(Int(count)):
            var j = self.lookup(env[].ids[Int(off) + k])
            # Lean's failing map lookup yields Inhabited.default:
            # an anonymous axiom whose type is _inhabitedExprDummy.
            var n = 0 if j == NONE else env[].decls[Int(j)].name
            self.remaining[Int(n)] = False
            self.pending[Int(n)] = False
            types.append(j)

        var block = IndDecl()
        for j in types:
            var names = List[UInt32]()
            var exprs = List[UInt32]()
            if j == NONE:
                block.add(0, self.dummy_type, names^, exprs^, IndFlags())
                continue
            var d = env[].decls[Int(j)]
            # Its name and type come from ConstantInfo. Lean's
            # inductiveVal! supplies an empty constructor list on other kinds.
            if d.kind == D_INDUCT:
                if self.v438:
                    for u in self.used(j):
                        self.replay(u, plan)
                for c in range(Int(d.list_len)):
                    var ctor = self.lookup(env[].ids[Int(d.list_off) + c])
                    if ctor == NONE:
                        self.replay(self.n_dummy, plan)
                        names.append(0)
                        exprs.append(self.dummy_type)
                    else:
                        for u in self.used(ctor):
                            self.replay(u, plan)
                        var cd = env[].decls[Int(ctor)]
                        names.append(cd.name)
                        exprs.append(cd.type)
            block.add(d.name, d.type, names^, exprs^, IndFlags(d) if self.v438 else IndFlags())
        return block^

    def _check_lists(self, off: UInt32, count: UInt32, reached: UInt32) raises:
        """v4.38.0: an inductive type is in its own `all`, whose members are
        stored inductive types, whose constructors are stored constructors."""
        ref env = self.env[]
        var found = False
        for k in range(Int(count)):
            var n = env.ids[Int(off) + k]
            found = found or n == reached
            var j = self.lookup(n)
            if j == NONE or env.decls[Int(j)].kind != D_INDUCT:
                raise Error("kernel: '" + self.s[].name_to_string(n) + "', listed in an `all` field, is not a stored inductive type")
            var d = env.decls[Int(j)]
            for c in range(Int(d.list_len)):
                var cn = env.ids[Int(d.list_off) + c]
                var i = self.lookup(cn)
                if i == NONE or env.decls[Int(i)].kind != D_CTOR:
                    raise Error("kernel: '" + self.s[].name_to_string(cn) + "', listed as a constructor, is not a stored constructor")
        if not found:
            raise Error("kernel: inductive type '" + self.s[].name_to_string(reached) + "' is not listed in its own `all` field")


def needs_replay(s: SPtr, env: EPtr, tc: TypeChecker) -> Bool:
    """Whether grouping by line can change what replay sees."""
    var block_types = List[List[UInt32]]()
    for _ in range(Int(env[].num_blocks)):
        block_types.append(List[UInt32]())
    for i in range(len(env[].decls)):
        var d = env[].decls[i]
        if d.kind == D_INDUCT and d.safety == SAFE:
            block_types[Int(d.block)].append(d.name)
    for i in range(len(env[].decls)):
        var d = env[].decls[i]
        if tc.nested_in_export and d.safety == SAFE and name_is_prefix_of(s, tc.n_nested, d.name):
            return True
        if d.kind != D_INDUCT:
            continue
        ref line = block_types[Int(d.block)]
        if d.safety != SAFE:
            if len(line) > 0:
                return True
            continue
        if Int(d.all_len) != len(line):
            return True
        if not tc.v438 and i > 0 and env[].decls[i - 1].kind == D_INDUCT and env[].decls[i - 1].block == d.block:
            # the type that replay reaches first gives the parameters
            var before = env[].decls[i - 1]
            if d.n0 != before.n0 or tc.decl_lparams(d) != tc.decl_lparams(before):
                return True
        for k in range(len(line)):
            if env[].ids[Int(d.all_off) + k] != line[k]:
                return True
        for k in range(Int(d.list_len)):
            var j = env[].lookup(env[].ids[Int(d.list_off) + k])
            if j != NONE:
                var c = env[].decls[Int(j)]
                if c.kind != D_CTOR or c.safety != SAFE or c.block != d.block:
                    return True
            elif not tc.v438 and env[].lookup(tc.n_inhabited_dummy) != NONE:
                return True
    return False


def used_in_a_circle(s: SPtr, env: EPtr, tc: TypeChecker) raises -> UInt32:
    """A definition, theorem, axiom or opaque constant that depends on itself
    through others of these, or NONE. Replay always rejects a file with such
    a circle: it adds one of the constants before one that it names."""
    var r = _Replay(s, env, tc)
    var n = len(env[].decls)
    var state = List[UInt8](length=n, fill=0)  # 1: on the path, 2: done
    var path = List[UInt32]()
    var uses = List[List[UInt32]]()
    for first in range(n):
        if state[first] != 0 or not r.is_plain(UInt32(first)):
            continue
        path.append(UInt32(first))
        uses.append(r.used(UInt32(first)))
        state[first] = 1
        while len(path) > 0:
            if len(uses[len(uses) - 1]) == 0:
                state[Int(path.pop())] = 2
                _ = uses.pop()
                continue
            var i = r.lookup(uses[len(uses) - 1].pop())
            if i == NONE or not r.is_plain(i) or state[Int(i)] == 2:
                continue
            if state[Int(i)] == 1:
                return i
            state[Int(i)] = 1
            path.append(i)
            uses.append(r.used(i))
    return NONE


def replay_plan(s: SPtr, env: EPtr, tc: TypeChecker) raises -> ReplayPlan:
    var r = _Replay(s, env, tc)
    var plan = ReplayPlan()
    var names = List[UInt32]()
    for i in range(len(env[].decls)):
        var d = env[].decls[i]
        if r.lookup(d.name) != UInt32(i) or d.safety != SAFE:
            continue
        r.remaining[Int(d.name)] = True
        names.append(d.name)
    r.sort(names)
    if r.v438:
        for n in r.first.copy():
            r.replay(n, plan)
    for n in names:
        r.replay(n, plan)
    r.sort(plan.constructors)
    r.sort(plan.recursors)
    return plan^
