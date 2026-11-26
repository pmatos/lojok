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

from std.os import getenv

from lojok.env import (
    Env, Decl, D_AXIOM, D_DEF, D_THM, D_OPAQUE, D_QUOT, D_INDUCT, D_CTOR, D_REC, SAFE, QUOT_TYPE,
)
from lojok.expr import expr_eq, show
from lojok.inductive import IndDecl, add_inductive
from lojok.kernel import TypeChecker, EPtr
from lojok.level import SPtr
from lojok.quot import check_quot
from lojok.store import Store, NONE, E_SORT

comptime OK = 0
comptime FAILED = 1
comptime UNKNOWN = 2
comptime SKIPPED = 3
comptime PENDING = 4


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
            tc.missing_generated.add(g.name)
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


def check_env(
    s: SPtr, env: EPtr, verify: Bool, trace: Bool = False, only: String = String(),
    verify_every: Int = 1, vmode: Int = 0, verify_budget: Int = 0,
) raises -> CheckResult:
    var res = CheckResult()
    var n = len(env[].decls)
    env[].block_ok = List[Bool](length=Int(env[].num_blocks), fill=False)
    env[].verified = List[Bool](length=n, fill=False)
    var block_status = List[UInt8](length=Int(env[].num_blocks), fill=UInt8(PENDING))
    var quot_status = PENDING
    # debugging aid: report every failure instead of stopping at the first
    var keep_going = getenv("LOJOK_KEEP_GOING").byte_length() > 0
    # debugging aid: check only inductive blocks and the quotient
    var blocks_only = getenv("LOJOK_BLOCKS_ONLY").byte_length() > 0
    # verification aid: with K/N, check every block and the quotient but
    # only the other declarations whose index is K mod N. Caches live for
    # one declaration, so N such runs together verify the hits of one run.
    var shard_k = 0
    var shard_n = 1
    var shard = getenv("LOJOK_SHARD")
    if shard.byte_length() > 0:
        var parts = shard.split("/")
        if len(parts) != 2:
            raise Error("LOJOK_SHARD must be K/N")
        shard_k = Int(String(parts[0]))
        shard_n = Int(String(parts[1]))
        if shard_n < 1 or shard_k < 0 or shard_k >= shard_n:
            raise Error("LOJOK_SHARD must be K/N with 0 <= K < N")
    var failures = 0
    var tc = TypeChecker(s, env, verify)
    tc.verify_every = verify_every
    tc.shallow = vmode == 1
    tc.fresh = vmode == 2
    tc.verify_budget = verify_budget
    var i = 0
    while i < n:
        var d = env[].decls[i]
        var next = i + 1
        var is_block = d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC
        if is_block:
            next = _block_end(env, i)
        if only.byte_length() > 0 and d.kind != D_QUOT and s[].name_to_string(d.name) != only:
            i = next
            continue
        if _is_quot_part(tc, d):
            # LeanChecker removes these names from replay; the quotient
            # post-check compares them when `Quot` is checked
            i = next
            continue
        if not is_block and d.safety != SAFE:
            res.skipped += 1
            i = next
            continue
        if blocks_only and not is_block and d.kind != D_QUOT:
            res.skipped += 1
            i = next
            continue
        if shard_n > 1 and not is_block and d.kind != D_QUOT and i % shard_n != shard_k:
            res.skipped += 1
            i = next
            continue
        if trace:
            print("check", i, s[].name_to_string(d.name), "nodes", s[].count)
        var mark = s[].mark()
        var ids_len = len(env[].ids)
        var rules_len = len(env[].rules)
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
            if err.startswith("unknown:"):
                status = UNKNOWN
            elif err.startswith("kernel: "):
                # an error the official kernel itself throws
                status = FAILED
            else:
                # resource exhaustion or an internal error: never a rejection
                raise Error(err + " (while checking '" + s[].name_to_string(d.name) + "')")
        if tc.unknown:
            status = UNKNOWN
        elif status == FAILED and tc.read_unverified:
            status = UNKNOWN
            tc.reason = "failure depends on unverified inductive metadata"
        tc.end_block()
        if s[].count - mark.count > res.peak_nodes:
            res.peak_nodes = s[].count - mark.count
            res.peak_decl = s[].name_to_string(d.name)
        env[].ids.resize(ids_len, 0)
        env[].rules.resize(rules_len, 0)
        s[].reset(mark)
        if is_block:
            block_status[Int(d.block)] = UInt8(status)
        if d.kind == D_QUOT:
            quot_status = status
            if status == OK:
                tc.quot_init = True
        if status == SKIPPED:
            res.skipped += next - i
        else:
            res.checked += 1
        res.nat_ops = tc.nat_ops
        res.nat_big_ops = tc.nat_big_ops
        res.cache_hits += tc.hits
        res.cache_mismatches += tc.mismatches
        res.cache_verified += tc.verified
        tc.verified = 0
        res.cache_abandoned += tc.abandoned
        tc.abandoned = 0
        tc.hits = 0
        tc.mismatches = 0
        if status == FAILED:
            res.verdict = 1
            res.message = "'" + s[].name_to_string(d.name) + "': " + err.removeprefix("kernel: ")
            res.forward_refs = tc.forward_refs
            if not keep_going:
                return res^
            print("failed:", res.message)
            failures += 1
        if status == UNKNOWN:
            res.unknown += 1
            if tc.read_unverified and not tc.unknown:
                res.unverified_failures += 1
            if res.message.byte_length() == 0:
                res.message = "'" + s[].name_to_string(d.name) + "': " + tc.reason
        i = next
    if only.byte_length() == 0:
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
            res.forward_refs = tc.forward_refs
            if not keep_going:
                return res^
            print("failed:", res.message)
            failures += 1
    res.forward_refs = tc.forward_refs
    if failures > 0:
        return res^
    res.verdict = 2 if res.unknown > 0 else 0
    if tc.order_clashes > 0:
        res.verdict = 2
        res.message = "a temporary nested-inductive name clashes with a declaration; the official verdict depends on replay order"
    return res^
