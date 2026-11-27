"""Checking an environment, following the official checker's replay
(`Lean.Kernel.Environment.replay`), LeanChecker's quotient post-check and
`environment.cpp`.

Replay never checks unsafe or partial constants, and treats them as absent
when another declaration uses them. Every other declaration, inductive
block and the quotient ends ok, failed or unknown. It is unknown when its
check used something that lojok cannot decide (see
TypeChecker.unsupported). The verdict is reject if anything failed,
decline if anything is unknown, and accept otherwise.

An inductive block is checked at its first record. Its constructors and
recursors are compared with the generated ones there; a constructor,
recursor or quotient record that nothing generated fails at the end, as
in replay's postponed checks.
"""

from std.atomic import Atomic
from std.ffi import external_call, c_int
from std.os import getenv
from std.sys import size_of

from lojok.env import (
    Env, Decl, D_AXIOM, D_DEF, D_THM, D_OPAQUE, D_QUOT, D_INDUCT, D_CTOR, D_REC, SAFE, QUOT_TYPE,
)
from lojok.expr import expr_eq, show
from lojok.inductive import IndDecl, add_inductive
from lojok.kernel import TypeChecker, EPtr
from lojok.level import SPtr
from lojok.quot import check_quot
from lojok.store import Store, NONE, E_SORT
from lojok.threads import Pool, CHECKER_STACK_BYTES, nap_us

comptime OK = 0
comptime FAILED = 1
comptime UNKNOWN = 2
comptime SKIPPED = 3
comptime PENDING = 4
comptime ERROR = 5
comptime NOT_RUN = 6
comptime CANCELLED = 7


struct CheckResult(Movable):
    var verdict: Int
    """0 accept, 1 reject, 2 decline."""
    var message: String
    var checked: Int
    var unknown: Int
    var skipped: Int
    var forward_refs: Int
    var unverified_failures: Int
    var cache_hits: Int
    var cache_mismatches: Int
    var cache_verified: Int
    var cache_abandoned: Int
    var nat_ops: Int
    var nat_big_ops: Int
    var peak_nodes: Int
    """The most scratch nodes one declaration used, and which one."""
    var peak_decl: String

    def __init__(out self):
        self.verdict = 0
        self.message = String()
        self.checked = 0
        self.unknown = 0
        self.skipped = 0
        self.forward_refs = 0
        self.unverified_failures = 0
        self.cache_hits = 0
        self.cache_mismatches = 0
        self.cache_verified = 0
        self.cache_abandoned = 0
        self.nat_ops = 0
        self.nat_big_ops = 0
        self.peak_nodes = 0
        self.peak_decl = String()


def _check_decl(mut tc: TypeChecker, d: Decl) raises:
    var lps = tc.decl_lparams(d)
    for i in range(len(lps)):
        for j in range(i + 1, len(lps)):
            if lps[i] == lps[j]:
                raise Error("kernel: duplicate universe level parameter")
    # check_constant_val
    var srt = tc.check(d.type)
    _ = tc.ensure_sort_core(srt)
    if d.kind == D_AXIOM:
        return
    if d.kind == D_THM:
        if not tc.is_prop(d.type):
            raise Error("kernel: theorem type is not Prop")
    var val_type = tc.check(d.value)
    if not tc.is_def_eq(val_type, d.type):
        raise Error("kernel: declaration type mismatch")


def _same_term(mut tc: TypeChecker, a: UInt32, b: UInt32) raises -> Bool:
    """Replay's `==` on expressions: structural, ignoring binder names and
    binder info, comparing `let` nondep flags."""
    return expr_eq(tc.s, a, b)


def _ids(env: EPtr, off: UInt32, n: UInt32) -> List[UInt32]:
    var out = List[UInt32]()
    for i in range(Int(n)):
        out.append(env[].ids[Int(off) + i])
    return out^


def _same_generated(mut tc: TypeChecker, g: Decl, e: Decl) raises -> Bool:
    """ConstructorVal / RecursorVal equality, as derived by `deriving BEq`."""
    if e.kind != g.kind or tc.decl_lparams(e) != tc.decl_lparams(g):
        return False
    if e.n0 != g.n0 or e.n1 != g.n1 or e.n2 != g.n2 or e.n3 != g.n3:
        return False
    if g.kind == D_REC:
        if e.k != g.k or e.list_len != g.list_len:
            return False
        if _ids(tc.env, e.all_off, e.all_len) != _ids(tc.env, g.all_off, g.all_len):
            return False
    if not _same_term(tc, g.type, e.type):
        return False
    if g.kind == D_REC:
        for j in range(Int(g.list_len)):
            var rg = tc.rule(g, j)
            var re = tc.rule(e, j)
            if rg[0] != re[0] or rg[1] != re[1]:
                return False
            if not _same_term(tc, rg[2], re[2]):
                return False
    return True


def _check_block(mut tc: TypeChecker, b0: Int, b1: Int) raises -> Int:
    """Check the inductive block in records [b0, b1). Returns OK or SKIPPED,
    or raises like _check_decl."""
    var env = tc.env
    var s = tc.s
    var types = List[Int]()
    var unsafe_types = 0
    for i in range(b0, b1):
        if env[].decls[i].kind == D_INDUCT:
            types.append(i)
            if env[].decls[i].safety != SAFE:
                unsafe_types += 1
    if len(types) == 0:
        return SKIPPED
    if unsafe_types == len(types):
        return SKIPPED
    var first = env[].decls[types[0]]
    var block = first.block
    var lparams = tc.decl_lparams(first)
    var nparams = Int(first.n0)
    tc.begin(UInt32(b0), lparams, block)
    if unsafe_types > 0:
        tc.unsupported("a block with both safe and unsafe types")
    # replay builds the declaration from the first type's `all`, its
    # numParams and level parameters, and each type's constructor list
    var all = _ids(env, first.all_off, first.all_len)
    if len(all) != len(types):
        tc.unsupported("`all` differs from the types of the block")
    var d = IndDecl()
    for k in range(len(types)):
        var t = env[].decls[types[k]]
        if all[k] != t.name or _ids(env, t.all_off, t.all_len) != all:
            tc.unsupported("`all` differs from the types of the block")
        if t.n0 != first.n0 or tc.decl_lparams(t) != lparams:
            tc.unsupported("types of a block disagree on parameters")
        var cn = List[UInt32]()
        var ct = List[UInt32]()
        for c in range(Int(t.list_len)):
            var name = env[].ids[Int(t.list_off) + c]
            var j = env[].lookup(name)
            if j == NONE:
                # replay's `newConstants[n]!` panics and yields a default
                # constant whose type is the undeclared `_inhabitedExprDummy`
                if env[].lookup(tc.n_inhabited_dummy) != NONE:
                    tc.unsupported("a listed constructor has no record")
                raise Error("kernel: unknown constant '_inhabitedExprDummy'")
            var cd = env[].decls[Int(j)]
            if cd.kind != D_CTOR or cd.safety != SAFE or cd.block != block:
                tc.unsupported("a listed constructor is not a safe constructor of the block")
            cn.append(name)
            ct.append(cd.type)
        d.add(t.name, t.type, cn^, ct^)
    var gen = add_inductive(tc, d, lparams, nparams)
    var missing = String()
    for i in range(len(gen)):
        var g = gen[i]
        if g.kind == D_INDUCT:
            continue
        var j = env[].lookup(g.name)
        if j == NONE or env[].decls[Int(j)].safety != SAFE:
            # the official environment has it, lojok's does not
            if Int(g.name) >= len(env[].missing_at):
                env[].missing_at.resize(Int(g.name) + 1, NONE)
            if env[].missing_at[Int(g.name)] == NONE:
                env[].missing_at[Int(g.name)] = tc.cur
                tc.missing_log.append(g.name)
            missing = s[].name_to_string(g.name)
            continue
        var e = env[].decls[Int(j)]
        var what = "constructor" if g.kind == D_CTOR else "recursor"
        if e.kind != g.kind:
            raise Error("kernel: No such " + what + " " + s[].name_to_string(g.name))
        if not _same_generated(tc, g, e):
            if getenv("LOJOK_DEBUG_IND").byte_length() > 0:
                print("generated:", show(s, g.type, 40))
                print("exported: ", show(s, e.type, 40))
                for j in range(Int(g.list_len)):
                    print("g rule", s[].name_to_string(tc.rule(g, j)[0]), tc.rule(g, j)[1], show(s, tc.rule(g, j)[2], 40))
                for j in range(Int(e.list_len)):
                    print("e rule", s[].name_to_string(tc.rule(e, j)[0]), tc.rule(e, j)[1], show(s, tc.rule(e, j)[2], 40))
                print("g", g.n0, g.n1, g.n2, g.n3, g.k, "e", e.n0, e.n1, e.n2, e.n3, e.k)
            raise Error("kernel: Invalid " + what + " " + s[].name_to_string(g.name))
        env[].verified[Int(j)] = True
    # the official environment holds the computed metadata
    for i in range(len(gen)):
        var g = gen[i]
        if g.kind != D_INDUCT:
            continue
        var j = Int(env[].lookup(g.name))
        env[].decls[j].n1 = g.n1
        env[].decls[j].n2 = g.n2
        env[].decls[j].is_rec = g.is_rec
        env[].decls[j].is_reflexive = g.is_reflexive
    env[].block_ok[Int(block)] = True
    env[].block_ok_at[Int(block)] = tc.cur
    if missing.byte_length() > 0:
        tc.unsupported("the export lacks the generated constant '" + missing + "'")
    return OK


def _block_end(env: EPtr, b0: Int) -> Int:
    var block = env[].decls[b0].block
    var j = b0
    while j < len(env[].decls):
        var k = env[].decls[j].kind
        if env[].decls[j].block != block or (k != D_INDUCT and k != D_CTOR and k != D_REC):
            break
        j += 1
    return j


def _is_quot_part(tc: TypeChecker, d: Decl) -> Bool:
    return d.name == tc.n_quot_mk or d.name == tc.n_quot_lift or d.name == tc.n_quot_ind


struct Outcome(Copyable, Movable):
    """What checking one declaration, block or quotient produced."""

    var status: Int
    var err: String
    var reason: String
    var unverified_fail: Bool
    var peak: Int
    var hits: Int
    var mismatches: Int
    var verified: Int
    var abandoned: Int
    var nat_ops: Int
    var nat_big_ops: Int
    var forward_refs: Int

    def __init__(out self, status: Int = NOT_RUN):
        self.status = status
        self.err = String()
        self.reason = String()
        self.unverified_fail = False
        self.peak = 0
        self.hits = 0
        self.mismatches = 0
        self.verified = 0
        self.abandoned = 0
        self.nat_ops = 0
        self.nat_big_ops = 0
        self.forward_refs = 0


def _check_item(mut tc: TypeChecker, i: Int, next: Int, d: Decl, shared_env: Bool) raises -> Outcome:
    """Check the item at record i: a block [i, next), the quotient or a
    declaration. Resource and internal errors become ERROR. With shared_env,
    other threads read the environment, so it must not change."""
    var s = tc.s
    var env = tc.env
    var is_block = d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC
    var mark = s[].mark()
    var ids_len = len(env[].ids)
    var rules_len = len(env[].rules)
    var nat0 = tc.nat_ops
    var big0 = tc.nat_big_ops
    var fw0 = tc.forward_refs
    var status = OK
    var err = String()
    tc.begin(UInt32(i), tc.decl_lparams(d))
    try:
        if is_block:
            status = _check_block(tc, i, next)
        elif d.kind == D_QUOT:
            if d.name != tc.n_quot or d.quot_kind != QUOT_TYPE:
                tc.unsupported("a quotient declaration with an unexpected name or kind")
            check_quot(tc)
        else:
            _check_decl(tc, d)
    except e:
        err = String(e)
        if err.startswith("cancel:"):
            status = CANCELLED
        elif err.startswith("unknown:"):
            status = UNKNOWN
        elif err.startswith("kernel: "):
            # an error the official kernel itself throws
            status = FAILED
        else:
            # resource exhaustion or an internal error: never a rejection
            status = ERROR
    if status != ERROR and status != CANCELLED:
        if tc.unknown:
            status = UNKNOWN
        elif status == FAILED and tc.read_unverified:
            status = UNKNOWN
            tc.reason = "failure depends on unverified inductive metadata"
    var o = Outcome(status)
    o.err = err^
    o.reason = tc.reason
    o.unverified_fail = tc.read_unverified and not tc.unknown
    tc.end_block()
    o.peak = s[].count - mark.count
    if len(env[].ids) != ids_len or len(env[].rules) != rules_len:
        if shared_env:
            o.status = ERROR
            o.err = "internal: a declaration check changed the shared environment"
        else:
            env[].ids.resize(ids_len, 0)
            env[].rules.resize(rules_len, 0)
    s[].reset(mark)
    o.hits = tc.hits
    o.mismatches = tc.mismatches
    o.verified = tc.verified
    o.abandoned = tc.abandoned
    tc.hits = 0
    tc.mismatches = 0
    tc.verified = 0
    tc.abandoned = 0
    o.nat_ops = tc.nat_ops - nat0
    o.nat_big_ops = tc.nat_big_ops - big0
    o.forward_refs = tc.forward_refs - fw0
    return o^


comptime SEL_CHECK = 0
comptime SEL_SILENT = 1
comptime SEL_SKIP = 2


struct _Selection:
    var only: String
    var blocks_only: Bool
    var shard_k: Int
    var shard_n: Int

    def __init__(out self, only: String) raises:
        self.only = only
        # debugging aid: check only inductive blocks and the quotient
        self.blocks_only = getenv("LOJOK_BLOCKS_ONLY").byte_length() > 0
        # verification aid: with K/N, check every block and the quotient but
        # only the other declarations whose index is K mod N. Caches live for
        # one declaration, so N such runs together verify the hits of one run.
        self.shard_k = 0
        self.shard_n = 1
        var shard = getenv("LOJOK_SHARD")
        if shard.byte_length() > 0:
            var parts = shard.split("/")
            if len(parts) != 2:
                raise Error("LOJOK_SHARD must be K/N")
            self.shard_k = Int(String(parts[0]))
            self.shard_n = Int(String(parts[1]))
            if self.shard_n < 1 or self.shard_k < 0 or self.shard_k >= self.shard_n:
                raise Error("LOJOK_SHARD must be K/N with 0 <= K < N")

    def select(self, tc: TypeChecker, i: Int, d: Decl, is_block: Bool) -> Int:
        if self.only.byte_length() > 0 and d.kind != D_QUOT and tc.s[].name_to_string(d.name) != self.only:
            return SEL_SILENT
        if _is_quot_part(tc, d):
            # LeanChecker removes these names from replay; the quotient
            # post-check compares them when `Quot` is checked
            return SEL_SILENT
        if not is_block and d.safety != SAFE:
            return SEL_SKIP
        if self.blocks_only and not is_block and d.kind != D_QUOT:
            return SEL_SKIP
        if self.shard_n > 1 and not is_block and d.kind != D_QUOT and i % self.shard_n != self.shard_k:
            return SEL_SKIP
        return SEL_CHECK


def _record(mut tc: TypeChecker, d: Decl, status: Int, mut block_status: List[UInt8], mut quot_status: Int):
    if d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC:
        block_status[Int(d.block)] = UInt8(status)
    if d.kind == D_QUOT:
        quot_status = status
        if status == OK:
            tc.quot_init = True


def _absorb(
    mut res: CheckResult, o: Outcome, s: SPtr, d: Decl, i: Int, next: Int, keep_going: Bool, mut failures: Int
) raises -> Bool:
    """Add one outcome to the result, in file order. True when checking
    stops here."""
    if o.status == ERROR:
        raise Error(o.err + " (while checking '" + s[].name_to_string(d.name) + "')")
    if o.status == NOT_RUN or o.status == CANCELLED:
        raise Error("internal: '" + s[].name_to_string(d.name) + "' was not checked")
    if o.peak > res.peak_nodes:
        res.peak_nodes = o.peak
        res.peak_decl = s[].name_to_string(d.name)
    if o.status == SKIPPED:
        res.skipped += next - i
    else:
        res.checked += 1
    res.nat_ops += o.nat_ops
    res.nat_big_ops += o.nat_big_ops
    res.cache_hits += o.hits
    res.cache_mismatches += o.mismatches
    res.cache_verified += o.verified
    res.cache_abandoned += o.abandoned
    res.forward_refs += o.forward_refs
    if o.status == FAILED:
        res.verdict = 1
        res.message = "'" + s[].name_to_string(d.name) + "': " + o.err.removeprefix("kernel: ")
        if not keep_going:
            return True
        print("failed:", res.message)
        failures += 1
    if o.status == UNKNOWN:
        res.unknown += 1
        if o.unverified_fail:
            res.unverified_failures += 1
        if res.message.byte_length() == 0:
            res.message = "'" + s[].name_to_string(d.name) + "': " + o.reason
    return False


comptime DROP_NODES = 1 << 22
"""A worker returns the pages of its scratch nodes above this many after a
declaration that used more."""


struct _ParJob:
    var tcs: Int
    var outs: Int
    var tasks: Int
    var ntasks: Int
    var next: Atomic[Int64]
    var stop: Atomic[Int64]
    """The lowest index known to end the check. Only ever lowered, to such
    an index, so every item before the first one runs."""
    var frontier: Int64
    """The first block or quotient record the main thread has not finished.
    A declaration runs only below it, so it sees every block before it."""
    var quot_ok_at: Int64
    var keep_going: Bool

    def __init__(out self, tcs: Int, outs: Int, tasks: Int, ntasks: Int, n: Int, keep_going: Bool, frontier: Int):
        self.tcs = tcs
        self.outs = outs
        self.tasks = tasks
        self.ntasks = ntasks
        self.next = Atomic[Int64](0)
        self.stop = Atomic[Int64](Int64(n))
        self.frontier = Int64(frontier)
        self.quot_ok_at = Int64(n)
        self.keep_going = keep_going


comptime I64Ptr = Pointer[Int64, MutUntrackedOrigin]


@always_inline
def _addr(ref x: Int64) -> I64Ptr:
    return I64Ptr(unsafe_from_address=Int(Pointer(to=x)))


def _lower_stop(job: Pointer[_ParJob, MutUntrackedOrigin], i: Int):
    _ = job[].stop.min(Int64(i))


def _par_worker(ctx: Int, t: Int):
    var job = Pointer[_ParJob, MutUntrackedOrigin](unsafe_from_address=ctx)
    var tc = Pointer[TypeChecker, MutUntrackedOrigin](unsafe_from_address=job[].tcs).unsafe_offset(t)
    var outs = Pointer[Outcome, MutUntrackedOrigin](unsafe_from_address=job[].outs)
    var tasks = Pointer[Int, MutUntrackedOrigin](unsafe_from_address=job[].tasks)
    var frontier = _addr(job[].frontier)
    var quot_ok_at = _addr(job[].quot_ok_at)
    var base = tc[].s[].count
    while True:
        var k = Int(job[].next.fetch_add(1))
        if k >= job[].ntasks:
            return
        var i = tasks[unsafe_offset=k]
        while i >= Int(Atomic[Int64].load(frontier)) and i <= Int(job[].stop.load()):
            nap_us(20)
        if i > Int(job[].stop.load()):
            continue
        tc[].quot_init = Int(Atomic[Int64].load(quot_ok_at)) < i
        var d = tc[].env[].decls[i]
        var o: Outcome
        try:
            o = _check_item(tc[], i, i + 1, d, True)
        except e:
            o = Outcome(ERROR)
            o.err = String(e)
        if o.peak > DROP_NODES:
            tc[].s[].drop_scratch_above(base + DROP_NODES, base + o.peak)
            tc[].s[].shrink_scratch_table(2 * DROP_NODES)
            _ = external_call["malloc_trim", c_int](c_int(0))
        var st = o.status
        outs.unsafe_offset(i)[] = o^
        if st == ERROR or (st == FAILED and not job[].keep_going):
            _lower_stop(job, i)


def _publish(env: EPtr, penv: EPtr, mut mtc: TypeChecker, b: Int, next: Int, d: Decl):
    """Copy what checking the block or quotient at b decided from the main
    thread's environment to the shared one, before the frontier passes b."""
    if d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC:
        for j in range(b, next):
            if penv[].decls[j].kind == D_INDUCT:
                env[].decls[j].n1 = penv[].decls[j].n1
                env[].decls[j].n2 = penv[].decls[j].n2
                env[].decls[j].is_rec = penv[].decls[j].is_rec
                env[].decls[j].is_reflexive = penv[].decls[j].is_reflexive
        var blk = Int(d.block)
        env[].block_ok[blk] = penv[].block_ok[blk]
        env[].block_ok_at[blk] = penv[].block_ok_at[blk]
    for k in range(len(mtc.missing_log)):
        var nm = Int(mtc.missing_log[k])
        # a name the main thread made is in no term the workers see
        if nm < len(env[].missing_at):
            env[].missing_at[nm] = penv[].missing_at[nm]
    mtc.missing_log.clear()


def check_env(
    s: SPtr, env: EPtr, verify: Bool, trace: Bool = False, only: String = String(),
    verify_every: Int = 1, vmode: Int = 0, verify_budget: Int = 0, threads: Int = 1,
) raises -> CheckResult:
    """Check every item in file order and report the first failure. With
    threads > 1, worker threads check the declarations while this thread
    checks the inductive blocks and the quotient in file order, on its own
    copy of the environment and names. A declaration starts only once every
    block before it is done, and nothing after a known failure keeps
    running. The outcomes are then combined in file order, so the result
    does not depend on the thread count."""
    var res = CheckResult()
    var n = len(env[].decls)
    env[].block_ok = List[Bool](length=Int(env[].num_blocks), fill=False)
    env[].block_ok_at = List[UInt32](length=Int(env[].num_blocks), fill=NONE)
    env[].verified = List[Bool](length=n, fill=False)
    env[].missing_at = List[UInt32](length=s[].num_names(), fill=NONE)
    var block_status = List[UInt8](length=Int(env[].num_blocks), fill=UInt8(PENDING))
    var quot_status = PENDING
    # debugging aid: report every failure instead of stopping at the first
    var keep_going = getenv("LOJOK_KEEP_GOING").byte_length() > 0
    var sel = _Selection(only)
    var failures = 0
    var tc = TypeChecker(s, env, verify)
    tc.verify_every = verify_every
    tc.shallow = vmode == 1
    tc.fresh = vmode == 2
    tc.verify_budget = verify_budget
    tc.slow_tick = verify_budget > 0
    if threads > 1 and not trace and only.byte_length() == 0:
        return _check_parallel(s, env, tc, sel, threads, keep_going)
    var i = 0
    while i < n:
        var d = env[].decls[i]
        var next = i + 1
        var is_block = d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC
        if is_block:
            next = _block_end(env, i)
        var how = sel.select(tc, i, d, is_block)
        if how == SEL_SILENT:
            i = next
            continue
        if how == SEL_SKIP:
            res.skipped += 1
            i = next
            continue
        if trace:
            print("check", i, s[].name_to_string(d.name), "nodes", s[].count)
        var o = _check_item(tc, i, next, d, False)
        _record(tc, d, o.status, block_status, quot_status)
        if _absorb(res, o, s, d, i, next, keep_going, failures):
            return res^
        i = next
    return _finish(res^, s, env, tc, block_status, quot_status, only.byte_length() == 0, keep_going, failures)


def _finish(
    var res: CheckResult, s: SPtr, env: EPtr, tc: TypeChecker, block_status: List[UInt8], quot_status: Int,
    postponed: Bool, keep_going: Bool, var failures: Int,
) -> CheckResult:
    var n = len(env[].decls)
    if postponed:
        # replay's postponed checks and the quotient post-check
        for j in range(n):
            var d = env[].decls[j]
            var quot_part = _is_quot_part(tc, d)
            if env[].verified[j]:
                continue
            if quot_part:
                # whatever its kind or safety, it must equal the kernel's
                if quot_status == UNKNOWN:
                    continue
            else:
                if (d.kind != D_CTOR and d.kind != D_REC) or d.safety != SAFE:
                    continue
                # a record of a block whose generated constants are all
                # known is an orphan even if the block's outcome is unknown
                var st = Int(block_status[Int(d.block)])
                if st == UNKNOWN and not env[].block_ok[Int(d.block)]:
                    continue
            res.verdict = 1
            res.message = "'" + s[].name_to_string(d.name) + "': no such constant was generated"
            if not keep_going:
                return res^
            print("failed:", res.message)
            failures += 1
    if failures > 0:
        return res^
    res.verdict = 2 if res.unknown > 0 else 0
    if tc.order_clashes > 0:
        res.verdict = 2
        res.message = "a temporary nested-inductive name clashes with a declaration; the official verdict depends on replay order"
    return res^


def _check_parallel(
    s: SPtr, env: EPtr, tc: TypeChecker, sel: _Selection, threads: Int, keep_going: Bool,
) raises -> CheckResult:
    var res = CheckResult()
    var n = len(env[].decls)
    var failures = 0
    var block_status = List[UInt8](length=Int(env[].num_blocks), fill=UInt8(PENDING))
    var quot_status = PENDING
    var tasks = List[Int]()
    var mains = List[Int]()
    var main_next = List[Int]()
    var i = 0
    while i < n:
        var d = env[].decls[i]
        var next = i + 1
        var is_block = d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC
        if is_block:
            next = _block_end(env, i)
        if sel.select(tc, i, d, is_block) == SEL_CHECK:
            if is_block or d.kind == D_QUOT:
                mains.append(i)
                main_next.append(next)
            else:
                tasks.append(i)
        i = next
    var outs = List[Outcome](length=n, fill=Outcome())
    var loaded = s[].count
    var w = max(min(threads, len(tasks)), 1)
    var region = (s[].limit - loaded) // (w + 1)
    # the workers' stores share the names, so they are made first: the main
    # thread's copy then holds every name a worker can see, with the same id
    var stores = List[Store](capacity=w)
    for k in range(w):
        stores.append(Store(fork_of=s[], base=loaded + (k + 1) * region, size=region))
    var tcs = List[TypeChecker](capacity=w)
    for k in range(w):
        var sp = SPtr(unsafe_from_address=Int(stores.unsafe_ptr()) + k * size_of[Store]())
        var t = TypeChecker(sp, env, tc.verify)
        t.verify_every = tc.verify_every
        t.shallow = tc.shallow
        t.fresh = tc.fresh
        t.verify_budget = tc.verify_budget
        tcs.append(t^)
    var pstore = Store(fork_of=s[], base=loaded, size=region, copy_names=True)
    var penv = env[].copy()
    var psp = SPtr(unsafe_from_address=Int(Pointer(to=pstore)))
    var pep = EPtr(unsafe_from_address=Int(Pointer(to=penv)))
    var mtc = TypeChecker(psp, pep, tc.verify)
    mtc.verify_every = tc.verify_every
    mtc.shallow = tc.shallow
    mtc.fresh = tc.fresh
    mtc.verify_budget = tc.verify_budget
    var job = _ParJob(
        Int(tcs.unsafe_ptr()), Int(outs.unsafe_ptr()), Int(tasks.unsafe_ptr()), len(tasks), n, keep_going,
        mains[0] if len(mains) > 0 else n,
    )
    var jp = Pointer[_ParJob, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=job)))
    # Atomic[Int64] holds just its value, so its address reads as an Int64
    var stop_addr = Int(Pointer(to=job.stop))
    var frontier = _addr(job.frontier)
    mtc.cancel_at = stop_addr
    mtc.slow_tick = True
    for k in range(w):
        tcs[k].cancel_at = stop_addr
        tcs[k].slow_tick = True
    s[].nm[].frozen = True
    var failure = String()
    try:
        var pool = Pool(w, w, Int(Pointer(to=job)), _par_worker, CHECKER_STACK_BYTES)
        try:
            for k in range(len(mains)):
                var b = mains[k]
                if b > Int(jp[].stop.load()):
                    break
                var d = penv.decls[b]
                var o: Outcome
                try:
                    o = _check_item(mtc, b, main_next[k], d, False)
                except e:
                    o = Outcome(ERROR)
                    o.err = String(e)
                _record(mtc, d, o.status, block_status, quot_status)
                if d.kind == D_QUOT and o.status == OK and Int(job.quot_ok_at) == n:
                    Atomic[Int64].store(_addr(job.quot_ok_at), Int64(b))
                _publish(env, pep, mtc, b, main_next[k], d)
                var st = o.status
                outs[b] = o^
                if st == CANCELLED:
                    break
                if st == ERROR or (st == FAILED and not keep_going):
                    _lower_stop(jp, b)
                    break
                Atomic[Int64].store(frontier, Int64(mains[k + 1] if k + 1 < len(mains) else n))
        except e:
            failure = String(e)
            # stop every worker: the run ends with this error
            _lower_stop(jp, -1)
        Atomic[Int64].store(frontier, Int64(n))
        pool.join()
    except e:
        if failure.byte_length() == 0:
            failure = String(e)
    s[].nm[].frozen = False
    if failure.byte_length() > 0:
        raise Error(failure)
    _ = job.next.load()
    i = 0
    while i < n:
        var d = env[].decls[i]
        var next = i + 1
        var is_block = d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC
        if is_block:
            next = _block_end(env, i)
        var how = sel.select(tc, i, d, is_block)
        if how == SEL_SKIP:
            res.skipped += 1
        elif how == SEL_CHECK:
            if _absorb(res, outs[i], s, d, i, next, keep_going, failures):
                return res^
        i = next
    var r = _finish(res^, s, pep, mtc, block_status, quot_status, True, keep_going, failures)
    _ = tasks^
    _ = tcs^
    _ = stores^
    _ = mtc^
    _ = penv^
    _ = pstore^
    return r^
