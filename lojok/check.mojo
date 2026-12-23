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

from lojok.copies import find_copies, verify_copies
from lojok.env import (
    Env, Decl, D_AXIOM, D_DEF, D_THM, D_OPAQUE, D_QUOT, D_INDUCT, D_CTOR, D_REC, SAFE, QUOT_TYPE,
)
from lojok.expr import expr_eq, expr_eq_known, show
from lojok.fast import FastChecker, TPtr
from lojok.memo import Memo
from lojok.inductive import IndDecl, IndFlags, add_inductive, check_name
from lojok.kernel import TypeChecker, EPtr
from lojok.level import SPtr
from lojok.prelude import inspect
from lojok.quot import add_quot, check_quot
from lojok.replay import needs_replay, replay_plan
from lojok.env import DEP_NAME
from lojok.store import Store, NONE, E_SORT, E_APP, E_LAM, E_PI, E_LET, E_PROJ, E_COPY, E_CONST
from lojok.threads import Pool, CHECKER_STACK_BYTES, nap_us

comptime OK = 0
comptime FAILED = 1
comptime UNKNOWN = 2
comptime SKIPPED = 3
comptime PENDING = 4
comptime ERROR = 5
comptime NOT_RUN = 6
comptime CANCELLED = 7

comptime FPtr = Pointer[FastChecker[False], MutUntrackedOrigin]
comptime FPtrV = Pointer[FastChecker[True], MutUntrackedOrigin]
comptime FAST_ACCEPTED = 1
comptime FAST_FELL_BACK = 2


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
    var fast_accepts: Int
    var fast_fallbacks: Int
    var missing_ref: Bool
    """An item used a generated constant the export lacks (see check_env)."""

    def __init__(out self):
        self.missing_ref = False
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
        self.fast_accepts = 0
        self.fast_fallbacks = 0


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


def _ids(env: EPtr, off: UInt32, n: UInt32) -> List[UInt32]:
    var out = List[UInt32]()
    for i in range(Int(n)):
        out.append(env[].ids[Int(off) + i])
    return out^


def _same_generated(mut tc: TypeChecker, g: Decl, e: Decl, mut known: Memo) raises -> Bool:
    """ConstructorVal / RecursorVal equality, as derived by `deriving BEq`.
    Terms are compared as replay's `==` does: structurally, ignoring binder
    names and binder info, but not `let` nondep flags. known holds the equal
    pairs of terms from earlier calls for the same block."""
    if e.kind != g.kind or tc.decl_lparams(e) != tc.decl_lparams(g):
        return False
    if e.n0 != g.n0 or e.n1 != g.n1 or e.n2 != g.n2 or e.n3 != g.n3:
        return False
    if g.kind == D_REC:
        if e.k != g.k or e.list_len != g.list_len:
            return False
        if _ids(tc.env, e.all_off, e.all_len) != _ids(tc.env, g.all_off, g.all_len):
            return False
    if not expr_eq_known(tc.s, g.type, e.type, known):
        return False
    if g.kind == D_REC:
        for j in range(Int(g.list_len)):
            var rg = tc.rule(g, j)
            var re = tc.rule(e, j)
            if rg[0] != re[0] or rg[1] != re[1]:
                return False
            if not expr_eq_known(tc.s, rg[2], re[2], known):
                return False
    return True


def _same_inductive(tc: TypeChecker, g: Decl, e: Decl) raises -> Bool:
    """InductiveVal equality: from 4.38 on, replay compares the exported
    record with the one the kernel adds."""
    if e.kind != D_INDUCT or tc.decl_lparams(e) != tc.decl_lparams(g) or not expr_eq(tc.s, g.type, e.type):
        return False
    if e.n0 != g.n0 or e.n1 != g.n1 or e.n2 != g.n2 or e.is_rec != g.is_rec:
        return False
    if (
        e.impredicative != g.impredicative or e.k != g.k or e.has_proj != g.has_proj
        or e.has_eta != g.has_eta or e.large_elim != g.large_elim
    ):
        return False
    return (
        _ids(tc.env, e.all_off, e.all_len) == _ids(tc.env, g.all_off, g.all_len)
        and _ids(tc.env, e.list_off, e.list_len) == _ids(tc.env, g.list_off, g.list_len)
    )


def _differs(mut tc: TypeChecker, msg: String) raises:
    """An exported record of a block differs from the generated one."""
    if tc.binder_match:
        tc.unsupported("the block may nest one type under binders with different names")
    raise Error("kernel: " + msg)


def _check_replay(s: SPtr, export: EPtr, setup: TypeChecker, trace: Bool) raises -> CheckResult:
    """Run the exceptional plan against a kernel environment containing
    only the declarations published so far."""
    var published = Env()
    published.ids = export[].ids.copy()
    published.rules = export[].rules.copy()
    published.prelude = export[].prelude.types_only()
    var env = EPtr(unsafe_from_address=Int(Pointer(to=published)))
    var tc = TypeChecker(s, env, setup.verify)
    tc.replaying = True
    tc.verify_every = setup.verify_every
    tc.shallow = setup.shallow
    tc.fresh = setup.fresh
    tc.verify_budget = setup.verify_budget
    tc.slow_tick = setup.slow_tick
    var res = CheckResult()
    var name: UInt32 = 0
    var quot_added = False
    try:
        var plan = replay_plan(s, export, setup)
        for i in range(len(plan.actions)):
            ref action = plan.actions[i]
            var d = export[].decls[Int(action.record)]
            name = d.name
            var cur = UInt32(len(published.decls))
            if trace:
                print("replay", s[].name_to_string(name))
            if action.inductive:
                var block = UInt32(len(published.block_ok))
                var lparams = tc.decl_lparams(d)
                tc.begin(cur, lparams, block)
                var generated = add_inductive(tc, action.inductive.value(), lparams, Int(d.n0))
                if tc.v438:
                    for g in generated:
                        if g.kind == D_INDUCT and not _same_inductive(tc, g, export[].decls[Int(export[].lookup(g.name))]):
                            _differs(tc, "Invalid inductive type " + s[].name_to_string(g.name))
                    if tc.binder_match:
                        tc.unsupported("the block may nest one type under binders with different names")
                for g in generated:
                    var checked = g
                    checked.block = block
                    _ = published.add(checked)
                    published.verified.append(True)
                published.block_ok.append(True)
                published.block_ok_at.append(cur)
                tc.end_block()
            elif d.kind == D_QUOT:
                tc.begin_decl(cur, d)
                for g in add_quot(tc):
                    check_name(tc, g.name)
                    _ = published.add(g)
                    published.verified.append(True)
                tc.quot_init = True
                quot_added = True
            else:
                var mark = s[].mark()
                tc.begin_decl(cur, d)
                check_name(tc, name)
                _check_decl(tc, d)
                _ = published.add(d)
                published.verified.append(True)
                s[].reset(mark)
            res.checked += 1
        var known = Memo()
        for kind_id in range(2):
            ref names = plan.constructors if kind_id == 0 else plan.recursors
            var what = "constructor" if kind_id == 0 else "recursor"
            for n in names:
                name = n
                var j = published.lookup(n)
                var e = export[].decls[Int(export[].lookup(n))]
                if j == NONE or published.decls[Int(j)].kind != e.kind:
                    raise Error("kernel: No such " + what + " " + s[].name_to_string(n))
                if not _same_generated(tc, published.decls[Int(j)], e, known):
                    raise Error("kernel: Invalid " + what + " " + s[].name_to_string(n))
        for n in [tc.n_quot, tc.n_quot_mk, tc.n_quot_lift, tc.n_quot_ind]:
            var i = export[].lookup(n)
            if i == NONE:
                continue
            if tc.v438 and (not quot_added or export[].decls[Int(i)].safety != SAFE):
                continue
            name = n
            var j = published.lookup(n)
            if j == NONE:
                raise Error("kernel: could not find quotient constant")
            var e = export[].decls[Int(i)]
            var g = published.decls[Int(j)]
            if e.quot_kind != g.quot_kind or not _same_generated(tc, g, e, known):
                raise Error("kernel: Quotient constant mismatch")
    except err:
        var m = String(err)
        if m.startswith("kernel: "):
            res.verdict = 1
            res.message = "'" + s[].name_to_string(name) + "': " + m.removeprefix("kernel: ")
        elif m.startswith("unknown: "):
            res.verdict = 2
            res.unknown = 1
            res.message = String(m.removeprefix("unknown: "))
        else:
            raise err^
    res.cache_hits = tc.hits
    res.cache_mismatches = tc.mismatches
    res.cache_verified = tc.verified
    res.cache_abandoned = tc.abandoned
    res.nat_ops = tc.nat_ops
    res.nat_big_ops = tc.nat_big_ops
    return res^


def _check_block(mut tc: TypeChecker, b0: Int, b1: Int) raises -> Int:
    """Check the inductive block in records [b0, b1). Returns OK or SKIPPED,
    or raises like _check_decl."""
    var env = tc.env
    var s = tc.s
    var block = env[].decls[b0].block
    var types = List[Int]()
    var unsafe_types = 0
    for i in range(b0, b1):
        if env[].decls[i].kind == D_INDUCT:
            types.append(i)
            if env[].decls[i].safety != SAFE:
                unsafe_types += 1
    if len(types) == 0 or unsafe_types == len(types):
        return SKIPPED
    var first = env[].decls[types[0]]
    var lparams = tc.decl_lparams(first)
    var nparams = Int(first.n0)
    tc.begin(UInt32(b0), lparams, block)
    if unsafe_types > 0:
        tc.unsupported("a block with both safe and unsafe types")
    # replay builds the declaration from the `all` of the type it reaches
    # first, that type's numParams and level parameters, and each listed
    # type's constructor list
    var all = _ids(env, first.all_off, first.all_len)
    if len(all) != len(types):
        tc.unsupported("`all` differs from the types of the block")
    var d = IndDecl()
    for k in range(len(types)):
        var t = env[].decls[types[k]]
        if all[k] != t.name or _ids(env, t.all_off, t.all_len) != all:
            tc.unsupported("`all` differs from the types of the block")
        if t.n0 != first.n0 or tc.decl_lparams(t) != lparams:
            if tc.v438:
                raise Error("kernel: Invalid inductive type " + s[].name_to_string(t.name))
            tc.unsupported("types of a block disagree on parameters")
        var cn = List[UInt32]()
        var ct = List[UInt32]()
        for c in range(Int(t.list_len)):
            var name = env[].ids[Int(t.list_off) + c]
            var j = env[].lookup(name)
            if j == NONE and tc.v438:
                raise Error("kernel: '" + s[].name_to_string(name) + "' is not a stored constructor")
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
        d.add(t.name, t.type, cn^, ct^, IndFlags(t) if tc.v438 else IndFlags())
    var gen = add_inductive(tc, d, lparams, nparams)
    var missing = String()
    var keep = List[Decl]()
    var known = s[].take_memo()
    for i in range(len(gen)):
        var g = gen[i]
        if g.kind == D_INDUCT:
            if tc.v438 and not _same_inductive(tc, g, env[].decls[Int(env[].lookup(g.name))]):
                _differs(tc, "Invalid inductive type " + s[].name_to_string(g.name))
            continue
        var j = env[].lookup(g.name)
        if j == NONE or env[].decls[Int(j)].safety != SAFE:
            # the official environment has it, lojok's does not
            if Int(g.name) >= len(env[].missing_at):
                env[].missing_at.resize(Int(g.name) + 1, NONE)
            if env[].missing_at[Int(g.name)] == NONE:
                env[].missing_at[Int(g.name)] = tc.cur
                tc.missing_log.append(g.name)
            if j == NONE:
                # replay only compares exported constants, so the block is
                # fine; a use of this one is decided in find_const
                if tc.persist:
                    keep.append(g)
            else:
                missing = s[].name_to_string(g.name)
            continue
        var e = env[].decls[Int(j)]
        var what = "constructor" if g.kind == D_CTOR else "recursor"
        if e.kind != g.kind:
            _differs(tc, "No such " + what + " " + s[].name_to_string(g.name))
        if not _same_generated(tc, g, e, known):
            if getenv("LOJOK_DEBUG_IND").byte_length() > 0:
                print("generated:", show(s, g.type, 40))
                print("exported: ", show(s, e.type, 40))
                for j in range(Int(g.list_len)):
                    print("g rule", s[].name_to_string(tc.rule(g, j)[0]), tc.rule(g, j)[1], show(s, tc.rule(g, j)[2], 40))
                for j in range(Int(e.list_len)):
                    print("e rule", s[].name_to_string(tc.rule(e, j)[0]), tc.rule(e, j)[1], show(s, tc.rule(e, j)[2], 40))
                print("g", g.n0, g.n1, g.n2, g.n3, g.k, "e", e.n0, e.n1, e.n2, e.n3, e.k)
            _differs(tc, "Invalid " + what + " " + s[].name_to_string(g.name))
        env[].verified[Int(j)] = True
    s[].give_memo(known^)
    # the official environment holds the computed metadata
    for i in range(len(gen)):
        var g = gen[i]
        if g.kind != D_INDUCT:
            continue
        var j = Int(env[].lookup(g.name))
        env[].decls[j].n0 = first.n0
        env[].decls[j].lparams_off = first.lparams_off
        env[].decls[j].lparams_len = first.lparams_len
        env[].decls[j].all_off = first.all_off
        env[].decls[j].all_len = first.all_len
        env[].decls[j].n1 = g.n1
        env[].decls[j].n2 = g.n2
        env[].decls[j].is_rec = g.is_rec
        env[].decls[j].is_reflexive = g.is_reflexive
    # keep what the official environment holds: the generated constants
    # the export lacks, with the nodes and pool entries they use
    for k in range(len(keep)):
        var g = keep[k]
        g.block = block
        g.safety = SAFE
        env[].generated[g.name] = UInt32(len(env[].decls))
        env[].decls.append(g)
    if len(keep) > 0:
        tc.keep_scratch = True
    env[].block_ok[Int(block)] = True
    env[].block_ok_at[Int(block)] = tc.cur
    if len(tc.deferred_recs) > 0:
        var deferred = tc.deferred_recs.copy()
        tc.end_block()
        for j in deferred:
            _check_rec_type(tc, Int(j))
    if missing.byte_length() > 0:
        tc.unsupported("the export lacks the generated constant '" + missing + "'")
    return OK


def _check_rec_type(mut tc: TypeChecker, j: Int) raises:
    """check_recursors' type check of a published recursor j: its type is
    the generated one (_same_generated), and now names only published
    constants. The fast engine checks it as the type of an axiom; when it
    does not accept, the reference engine checks it."""
    var e = tc.env[].decls[j]
    if not tc.env[].verified[j]:
        raise Error("internal: a deferred recursor was not verified")
    var lps = tc.decl_lparams(e)
    var ax = e
    ax.kind = D_AXIOM
    ax.value = NONE
    tc.begin(UInt32(j), lps)
    var accepted = False
    try:
        if tc.verify:
            FPtrV(unsafe_from_address=tc.fast)[].check_decl(ax)
        else:
            FPtr(unsafe_from_address=tc.fast)[].check_decl(ax)
        accepted = True
    except err:
        if String(err).startswith("cancel:"):
            raise err^
    if accepted and tc.engine == 1:
        return
    tc.begin(UInt32(j), lps)
    _ = tc.check(e.type)


def _block_end(env: EPtr, b0: Int) -> Int:
    var block = env[].decls[b0].block
    var j = b0
    while j < len(env[].decls):
        var k = env[].decls[j].kind
        if env[].decls[j].block != block or (k != D_INDUCT and k != D_CTOR and k != D_REC):
            break
        j += 1
    return j


def _is_quot_part(tc: TypeChecker, d: Decl, i: Int) -> Bool:
    """Whether record i is checked with the quotient, not by itself."""
    if tc.v438:
        return d.kind == D_QUOT and UInt32(i) != tc.quot_index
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
    var fast: Int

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
        self.fast = 0


def _check_decl_fast(mut tc: TypeChecker, d: Decl, i: Int) raises -> Int:
    """Check d with the fast engine and fall back to the reference engine
    when it does not accept. With engine 2 both run, and a fast accept that
    the reference does not share is an internal error."""
    var s = tc.s
    var mark = s[].mark()
    var fw0 = tc.forward_refs
    var nat0 = tc.nat_ops
    var big0 = tc.nat_big_ops
    var accepted = False
    var why = String()
    try:
        if tc.verify:
            FPtrV(unsafe_from_address=tc.fast)[].check_decl(d)
        else:
            FPtr(unsafe_from_address=tc.fast)[].check_decl(d)
        accepted = True
    except e:
        why = String(e)
        if why.startswith("cancel:"):
            raise e^
    if accepted and tc.engine == 1:
        return FAST_ACCEPTED
    if tc.fast_log and not accepted:
        print("fast fallback", s[].name_to_string(d.name), why)
    s[].reset(mark)
    tc.forward_refs = fw0
    tc.nat_ops = nat0
    tc.nat_big_ops = big0
    tc.begin_decl(UInt32(i), d)
    if accepted:
        try:
            _check_decl(tc, d)
        except e:
            var m = String(e)
            if m.startswith("cancel:"):
                raise e^
            raise Error("internal: the fast engine accepted what the reference does not: " + m)
        if tc.unknown:
            raise Error("internal: the fast engine accepted what the reference leaves unknown: " + tc.reason)
        return FAST_ACCEPTED
    _check_decl(tc, d)
    return FAST_FELL_BACK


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
    var fast = 0
    tc.begin_decl(UInt32(i), d)
    try:
        if is_block:
            status = _check_block(tc, i, next)
        elif d.kind == D_QUOT:
            if tc.v438:
                if not tc.is_quot_name(d.name):
                    raise Error("kernel: not a quotient constant")
            elif d.name != tc.n_quot or d.quot_kind != QUOT_TYPE:
                tc.unsupported("a quotient declaration with an unexpected name or kind")
            check_quot(tc)
        elif tc.fast != 0:
            fast = _check_decl_fast(tc, d, i)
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
    o.fast = fast
    o.err = err^
    o.reason = tc.reason
    o.unverified_fail = tc.read_unverified and not tc.unknown
    tc.end_block()
    o.peak = s[].count - mark.count
    if tc.keep_scratch:
        tc.keep_scratch = False
        ids_len = len(env[].ids)
        rules_len = len(env[].rules)
        mark = s[].mark()
    if len(env[].ids) != ids_len or len(env[].rules) != rules_len:
        if shared_env:
            o.status = ERROR
            o.err = "internal: a declaration check changed the shared environment"
        else:
            env[].ids.resize(ids_len, 0)
            env[].rules.resize(rules_len, 0)
    s[].reset(mark)
    o.hits = tc.hits
    o.mismatches = tc.mismatches + s[].level_mismatches
    s[].level_mismatches = 0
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
        if self.only.byte_length() > 0 and d.kind != D_QUOT:
            var nm = tc.s[].name_to_string(d.name)
            if self.only.endswith("*"):
                if not nm.startswith(self.only[byte = 0 : self.only.byte_length() - 1]):
                    return SEL_SILENT
            elif nm != self.only:
                return SEL_SILENT
        if _is_quot_part(tc, d, i):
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
    if o.fast == FAST_ACCEPTED:
        res.fast_accepts += 1
    elif o.fast == FAST_FELL_BACK:
        res.fast_fallbacks += 1
    if o.status == FAILED:
        res.verdict = 1
        res.message = "'" + s[].name_to_string(d.name) + "': " + o.err.removeprefix("kernel: ")
        if not keep_going:
            return True
        print("failed:", res.message)
        failures += 1
    if o.status == UNKNOWN:
        res.unknown += 1
        if o.reason.startswith("reference to a generated constant the export lacks"):
            res.missing_ref = True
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
                env[].decls[j].n0 = penv[].decls[j].n0
                env[].decls[j].lparams_off = penv[].decls[j].lparams_off
                env[].decls[j].lparams_len = penv[].decls[j].lparams_len
                env[].decls[j].all_off = penv[].decls[j].all_off
                env[].decls[j].all_len = penv[].decls[j].all_len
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
    env[].n_file = n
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
    env[].prelude = inspect(s, env, tc)
    tc.use_prelude()
    s[].verify_levels = verify
    tc.verify_every = verify_every
    tc.shallow = vmode == 1
    tc.fresh = vmode == 2
    tc.verify_budget = verify_budget
    tc.slow_tick = verify_budget > 0
    var eng = String(getenv("LOJOK_ENGINE"))
    tc.engine = 0 if eng == "ref" else (2 if eng == "both" else 1)
    tc.fast_log = getenv("LOJOK_FAST_LOG").byte_length() > 0
    s[].track_masks = False
    if only.byte_length() == 0 and needs_replay(s, env, tc):
        return _check_replay(s, env, tc, trace)
    var bad_copies = 0
    if tc.engine != 0:
        find_copies(s)
        if verify:
            bad_copies = verify_copies(s)
    if threads > 1 and not trace and only.byte_length() == 0:
        if tc.verify:
            var rv = _check_parallel[True](s, env, tc, sel, threads, keep_going)
            if not rv.missing_ref:
                rv.cache_mismatches += bad_copies
                return rv^
        else:
            var r = _check_parallel[False](s, env, tc, sel, threads, keep_going)
            if not r.missing_ref:
                return r^
        # only the sequential checker adds the generated constants the
        # export lacks, which some item uses: check again on one thread
        return check_env(s, env, verify, trace, only, verify_every, vmode, verify_budget, 1)
    if tc.verify:
        res.cache_mismatches += bad_copies
        return _check_seq[True](s, env, tc, sel, trace, keep_going, res^, block_status^, quot_status, failures, only.byte_length() == 0)
    return _check_seq[False](s, env, tc, sel, trace, keep_going, res^, block_status^, quot_status, failures, only.byte_length() == 0)


def _check_seq[V: Bool](
    s: SPtr, env: EPtr, mut tc: TypeChecker, mut sel: _Selection, trace: Bool, keep_going: Bool,
    var res: CheckResult, var block_status: List[UInt8], var quot_status: Int, var failures: Int,
    only_given: Bool,
) raises -> CheckResult:
    """The sequential loop of check_env, with the fast engine's cache
    verification compiled in only when V."""
    var n = len(env[].decls)
    var fc = FastChecker[V](TPtr(unsafe_from_address=Int(Pointer(to=tc))))
    if tc.engine != 0:
        tc.fast = Int(Pointer(to=fc))
    tc.persist = True
    var i = 0
    if String(getenv("LOJOK_REORDER")) != "0" and sel.only.byte_length() == 0 and not sel.blocks_only and sel.shard_n == 1:
        var order = _dep_order(s, env, tc)
        env[].deps = List[UInt32]()
        env[].dep_end = List[UInt32]()
        if len(order) > 0:
            if _check_ordered(s, env, tc, sel, trace, keep_going, res, block_status, quot_status, failures, order):
                if tc.fast_log:
                    fc.report()
                _ = fc.accepts
                return res^
            i = n
    env[].deps = List[UInt32]()
    env[].dep_end = List[UInt32]()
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
            _ = fc.accepts
            return res^
        i = next
    if tc.fast_log:
        fc.report()
    _ = fc.accepts
    return _finish(res^, s, env, tc, block_status, quot_status, only_given, keep_going, failures)


comptime _MANY: UInt32 = 1 << 31


comptime _U32Ptr = Pointer[UInt32, MutUntrackedOrigin]


@always_inline
def _dep_mark(dv: Int, u: Int, stp: _U32Ptr, mut deps: List[UInt32]) -> Bool:
    if dv > u:
        return False
    if dv != u and stp[dv] != UInt32(u):
        stp[dv] = UInt32(u)
        deps.append(UInt32(dv))
    return True


@always_inline
def _dep_kid(c: UInt32, e: Int, lo: Int, u: Int, sp: _U32Ptr, up: _U32Ptr, stp: _U32Ptr, mut deps: List[UInt32], mut acc: UInt32) -> Bool:
    """Join child c's summary into acc and record what an older child
    reaches. False when that is a later item."""
    if Int(c) >= e:
        acc = _MANY
        return True
    var sm = sp[Int(c)]
    if sm == 0:
        return True
    acc = sm if (acc == 0 or acc == sm) else _MANY
    if Int(c) >= lo:
        return True
    return _dep_mark(Int(up[Int(sm & ~_MANY if (sm & _MANY) != 0 else sm - 1)]), u, stp, deps)


@always_inline
def _dep_name(name: UInt32, u: Int, bnp: _U32Ptr, nb: Int, up: _U32Ptr, stp: _U32Ptr, mut deps: List[UInt32], mut acc: UInt32) -> Bool:
    var j = bnp[Int(name)] if Int(name) < nb else NONE
    if j == NONE:
        acc = _MANY
        return True
    acc = j + 1 if (acc == 0 or acc == j + 1) else _MANY
    return _dep_mark(Int(up[Int(j)]), u, stp, deps)


def _dep_order(s: SPtr, env: EPtr, tc: TypeChecker) raises -> List[Int]:
    """The start of every item (declaration, block or the quotient) in
    dependency order: each item soon after the last item it uses, as
    nano-lean orders them. Empty when some item uses a later one.

    One pass over the loaded nodes, which come after their children, gives
    each node a summary of the constants under it: none, the one
    declaration j as j + 1, or _MANY | r for the declaration r whose lines
    built it, which uses all of them. An item depends on the declarations
    its own nodes name and on the summaries of the older nodes it reaches.
    Everything up to the constants the kernel knows by name keeps its place."""
    var n = len(env[].decls)
    var starts = List[Int]()
    var unit_of = List[UInt32](length=n, fill=0)
    var i = 0
    while i < n:
        var d = env[].decls[i]
        var nx = i + 1
        if d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC:
            nx = _block_end(env, i)
        for j in range(i, nx):
            unit_of[j] = UInt32(len(starts))
        starts.append(i)
        i = nx
    var m = len(starts)
    var pin = 0
    var known = List[UInt32]()
    for nm in [tc.n_bool_true, tc.n_bool_false, tc.n_eager, tc.n_nat_zero, tc.n_nat_succ, tc.n_string_of_list,
               tc.n_nat, tc.n_string, tc.n_char, tc.n_char_of_nat, tc.n_list_cons, tc.n_list_nil, tc.n_quot, tc.n_eq]:
        known.append(nm)
    if tc.v438:
        for nm in [tc.n_bytes, tc.n_uint8, tc.n_uint8_of_nat, tc.n_array_mk]:
            known.append(nm)
        if tc.quot_index != NONE:
            pin = Int(unit_of[Int(tc.quot_index)]) + 1
    for nm in tc.nat_bin_ops:
        known.append(nm)
    for nm in known:
        var j = env[].lookup(nm)
        if j != NONE:
            pin = max(pin, Int(unit_of[Int(j)]) + 1)

    var deps = List[UInt32]()
    var dstart = List[Int](length=m + 1, fill=0)
    var stamp = List[UInt32](length=m, fill=NONE)
    if len(env[].dep_end) == n:
        var q0 = 0
        for u in range(m):
            dstart[u] = len(deps)
            var last = starts[u + 1] if u + 1 < m else n
            for k in range(starts[u], last):
                var q1 = Int(env[].dep_end[k])
                for q in range(q0, q1):
                    var x = env[].deps[q]
                    var j = x
                    if (x & DEP_NAME) != 0:
                        j = env[].lookup(x & ~DEP_NAME)
                        if j == NONE:
                            continue
                    var dv = Int(unit_of[Int(j)])
                    if dv > u:
                        return List[Int]()
                    if dv != u and stamp[dv] != UInt32(u):
                        stamp[dv] = UInt32(u)
                        deps.append(UInt32(dv))
                q0 = q1
        dstart[m] = len(deps)
        return _topo_order(starts, deps, dstart, pin)
    var cnt = s[].count
    var bound = List[Int](length=n + 1, fill=-1)
    var hi = -1
    for k in range(n):
        var d = env[].decls[k]
        if d.type != NONE and Int(d.type) < cnt:
            hi = max(hi, Int(d.type))
        if d.value != NONE and Int(d.value) < cnt:
            hi = max(hi, Int(d.value))
        if d.kind == D_REC:
            for r in range(Int(d.list_len)):
                var rhs = env[].rules[3 * (Int(d.list_off) + r) + 2]
                if Int(rhs) < cnt:
                    hi = max(hi, Int(rhs))
        bound[k + 1] = hi
    # bound[k + 1] is the last node of declaration k's lines; its nodes are
    # those after bound[k]

    var sum = List[UInt32](length=cnt, fill=0)
    var nb = len(env[].by_name)
    var bnp = _U32Ptr(unsafe_from_address=Int(env[].by_name.unsafe_ptr()))
    var np = s[].nodes
    var sp = _U32Ptr(unsafe_from_address=Int(sum.unsafe_ptr()))
    var up = _U32Ptr(unsafe_from_address=Int(unit_of.unsafe_ptr()))
    var stp = _U32Ptr(unsafe_from_address=Int(stamp.unsafe_ptr()))
    var cur_u = 0
    var r = -1
    var lo = 0
    var next_bound = bound[0] if n > 0 else -1
    var e = 0
    while e < cnt:
        if next_bound < e:
            if r >= n - 1:
                break
            r += 1
            next_bound = bound[r + 1]
            var u = Int(up[r])
            while cur_u < u:
                cur_u += 1
                dstart[cur_u] = len(deps)
            lo = bound[r] + 1
            var d = env[].decls[r]
            var nroots = 2 + (Int(d.list_len) if d.kind == D_REC else 0)
            for q in range(nroots):
                var c: UInt32
                if q == 0:
                    c = d.type
                elif q == 1:
                    c = d.value
                else:
                    c = env[].rules[3 * (Int(d.list_off) + q - 2) + 2]
                if c != NONE and Int(c) < lo:
                    var sm = sp[Int(c)]
                    if sm != 0:
                        var dv = Int(up[Int(sm & ~_MANY if (sm & _MANY) != 0 else sm - 1)])
                        if dv > u:
                            return List[Int]()
                        if dv != u and stp[dv] != UInt32(u):
                            stp[dv] = UInt32(u)
                            deps.append(UInt32(dv))
            continue
        var nd = np[unsafe_offset=e]
        var k = nd.info & 0xF
        var acc: UInt32 = 0
        var ok = True
        if k == E_APP or k == E_LAM or k == E_PI:
            ok = _dep_kid(nd.a, e, lo, cur_u, sp, up, stp, deps, acc) and _dep_kid(nd.b, e, lo, cur_u, sp, up, stp, deps, acc)
        elif k == E_CONST:
            ok = _dep_name(nd.a, cur_u, bnp, nb, up, stp, deps, acc)
        elif k == E_LET:
            ok = (
                _dep_kid(nd.a, e, lo, cur_u, sp, up, stp, deps, acc)
                and _dep_kid(nd.b, e, lo, cur_u, sp, up, stp, deps, acc)
                and _dep_kid(nd.c, e, lo, cur_u, sp, up, stp, deps, acc)
            )
        elif k == E_PROJ:
            ok = _dep_kid(nd.a, e, lo, cur_u, sp, up, stp, deps, acc) and _dep_name(nd.b, cur_u, bnp, nb, up, stp, deps, acc)
        elif k == E_COPY:
            ok = _dep_kid(nd.a, e, lo, cur_u, sp, up, stp, deps, acc)
        if not ok:
            return List[Int]()
        sp[e] = (_MANY | UInt32(r)) if (acc & _MANY) != 0 else acc
        e += 1
    while cur_u < m:
        cur_u += 1
        dstart[cur_u] = len(deps)
    _ = len(sum)
    _ = len(stamp)
    _ = len(unit_of)
    _ = len(env[].by_name)

    return _topo_order(starts, deps, dstart, pin)


def _topo_order(starts: List[Int], deps: List[UInt32], dstart: List[Int], pin: Int) raises -> List[Int]:
    """Items [0, pin) in file order, then the rest so that each comes right
    after the last item it depends on: a depth-first topological order."""
    var m = len(starts)
    var indeg = List[UInt32](length=m, fill=0)
    var ustart = List[Int](length=m + 1, fill=0)
    for u in range(pin, m):
        for q in range(dstart[u], dstart[u + 1]):
            var dv = Int(deps[q])
            if dv >= pin:
                indeg[u] += 1
                ustart[dv + 1] += 1
    for u in range(m):
        ustart[u + 1] += ustart[u]
    var fill = ustart.copy()
    var users = List[UInt32](length=ustart[m], fill=0)
    for u in range(pin, m):
        for q in range(dstart[u], dstart[u + 1]):
            var dv = Int(deps[q])
            if dv >= pin:
                users[fill[dv]] = UInt32(u)
                fill[dv] += 1
    var order = List[Int](capacity=m)
    for u in range(pin):
        order.append(starts[u])
    var ready = List[UInt32]()
    var u2 = m - 1
    while u2 >= pin:
        if indeg[u2] == 0:
            ready.append(UInt32(u2))
        u2 -= 1
    while len(ready) > 0:
        var u = Int(ready.pop())
        order.append(starts[u])
        var q = ustart[u + 1] - 1
        while q >= ustart[u]:
            var w = Int(users[q])
            indeg[w] -= 1
            if indeg[w] == 0:
                ready.append(UInt32(w))
            q -= 1
    if len(order) != m:
        raise Error("internal: dependency cycle")
    return order^


def _check_ordered(
    s: SPtr, env: EPtr, mut tc: TypeChecker, mut sel: _Selection, trace: Bool, keep_going: Bool,
    mut res: CheckResult, mut block_status: List[UInt8], mut quot_status: Int, mut failures: Int, order: List[Int],
) raises -> Bool:
    """Check the items in the given order and absorb their outcomes in file
    order, so the verdict is the first failure in file order. An outcome
    other than OK waits until every item has run; an OK outcome only adds
    counts. Without keep_going, an item after a failure is not checked.
    True when checking stops."""
    var n = len(env[].decls)
    var held_at = List[Int]()
    var held_next = List[Int]()
    var held = List[Outcome]()
    var stop = n
    for k in order:
        if k > stop:
            continue
        var d = env[].decls[k]
        var is_block = d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC
        var next = _block_end(env, k) if is_block else k + 1
        var how = sel.select(tc, k, d, is_block)
        if how == SEL_SILENT:
            continue
        if how == SEL_SKIP:
            res.skipped += 1
            continue
        if trace:
            print("check", k, s[].name_to_string(d.name), "nodes", s[].count)
        var o = _check_item(tc, k, next, d, False)
        _record(tc, d, o.status, block_status, quot_status)
        if o.status == OK:
            _ = _absorb(res, o, s, d, k, next, keep_going, failures)
            continue
        if o.status == FAILED and not keep_going:
            stop = min(stop, k)
        held_at.append(k)
        held_next.append(next)
        held.append(o^)
    var keys = List[Int]()
    for j in range(len(held_at)):
        keys.append((held_at[j] << 32) | j)
    sort(keys)
    for key in keys:
        var j = key & 0xFFFF_FFFF
        var k = held_at[j]
        if _absorb(res, held[j], s, env[].decls[k], k, held_next[j], keep_going, failures):
            return True
    return False

def _finish(
    var res: CheckResult, s: SPtr, env: EPtr, tc: TypeChecker, block_status: List[UInt8], quot_status: Int,
    postponed: Bool, keep_going: Bool, var failures: Int,
) -> CheckResult:
    var n = env[].n_file
    if postponed:
        # replay's postponed checks and the quotient post-check
        for j in range(n):
            var d = env[].decls[j]
            var quot_part = _is_quot_part(tc, d, j)
            if env[].verified[j]:
                continue
            if quot_part:
                # whatever its kind or safety, it must equal the kernel's
                if quot_status == UNKNOWN and (not tc.v438 or tc.is_quot_name(d.name)):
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


def _check_parallel[V: Bool](
    s: SPtr, env: EPtr, tc: TypeChecker, sel: _Selection, threads: Int, keep_going: Bool,
) raises -> CheckResult:
    var res = CheckResult()
    var n = len(env[].decls)
    env[].deps = List[UInt32]()
    env[].dep_end = List[UInt32]()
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
    s[].hash_all(0, loaded)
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
        t.engine = tc.engine
        t.fast_log = tc.fast_log
        tcs.append(t^)
    var fcs = List[FastChecker[V]](capacity=w)
    for k in range(w):
        fcs.append(FastChecker[V](TPtr(unsafe_from_address=Int(tcs.unsafe_ptr()) + k * size_of[TypeChecker]()), w))
    for k in range(w):
        if tc.engine != 0:
            tcs[k].fast = Int(fcs.unsafe_ptr()) + k * size_of[FastChecker[V]]()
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
    _ = fcs^
    _ = tcs^
    _ = stores^
    _ = mtc^
    _ = penv^
    _ = pstore^
    return r^
