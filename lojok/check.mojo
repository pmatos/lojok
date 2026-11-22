"""Checking an environment, following the official checker's replay
(`Lean.Kernel.Environment.replay`) and `environment.cpp`.

Replay never checks unsafe or partial constants, and treats them as absent
when another declaration uses them. Every other declaration ends ok,
failed or unknown. It is unknown when its check used something that lojok
does not implement yet (see TypeChecker.unsupported), or when it is a kind
that is not checked yet. The verdict is reject if any declaration failed,
decline if any is unknown, and accept otherwise.
"""

from lojok.env import Env, Decl, D_AXIOM, D_DEF, D_THM, D_OPAQUE, D_QUOT, D_INDUCT, D_CTOR, D_REC, SAFE
from lojok.kernel import TypeChecker, EPtr
from lojok.level import SPtr
from lojok.store import Store, NONE, E_SORT

comptime OK = 0
comptime FAILED = 1
comptime UNKNOWN = 2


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


def check_env(s: SPtr, env: EPtr, verify: Bool, trace: Bool = False, only: String = String()) raises -> CheckResult:
    var res = CheckResult()
    env[].block_ok = List[Bool](length=Int(env[].num_blocks), fill=False)
    var tc = TypeChecker(s, env, verify)
    for i in range(len(env[].decls)):
        var d = env[].decls[i]
        if only.byte_length() > 0 and s[].name_to_string(d.name) != only:
            continue
        if d.safety != SAFE:
            res.skipped += 1
            continue
        if d.kind == D_INDUCT or d.kind == D_CTOR or d.kind == D_REC or d.kind == D_QUOT:
            res.unknown += 1
            if res.message.byte_length() == 0:
                res.message = "inductive types and quotients are not checked yet"
            continue
        if trace:
            print("check", i, s[].name_to_string(d.name), "nodes", s[].count)
        tc.begin(UInt32(i), tc.decl_lparams(d))
        var mark = s[].mark()
        var status = OK
        var err = String()
        try:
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
        s[].reset(mark)
        res.checked += 1
        res.cache_hits += tc.hits
        res.cache_mismatches += tc.mismatches
        tc.hits = 0
        tc.mismatches = 0
        if status == FAILED:
            res.verdict = 1
            res.message = "'" + s[].name_to_string(d.name) + "': " + err.removeprefix("kernel: ")
            res.forward_refs = tc.forward_refs
            return res^
        if status == UNKNOWN:
            res.unknown += 1
            if tc.read_unverified and not tc.unknown:
                res.unverified_failures += 1
            if res.message.byte_length() == 0:
                res.message = "'" + s[].name_to_string(d.name) + "': " + tc.reason
    res.forward_refs = tc.forward_refs
    res.verdict = 2 if res.unknown > 0 else 0
    return res^
