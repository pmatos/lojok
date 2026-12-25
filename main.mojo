from std.sys import argv, exit

from lojok.dump import dump_decls
from lojok.check import CheckResult, check_env
from lojok.exit_codes import ACCEPT, REJECT, DECLINE, ERROR
from lojok.fast import FastChecker, SMALL
from lojok.io import MappedFile, max_rss_bytes, monotonic_ns, restart
from lojok.env import Env
from lojok.loader import Parser
from lojok.prelude import print_digests
from lojok.copysearch import CopySearch
from lojok.pload import CHUNK_BYTES, LoadStats, SearchPtr, load_parallel
from lojok.metadata import block_with_metadata
from lojok.store import Store, FIRST_NODE, MAX_NODES
from lojok.threads import Pool, CHECKER_STACK_BYTES

# Room for terms built while checking, above the loaded ones. It is
# reserved address space; only the pages used cost memory.
comptime SCRATCH_NODES = 1 << 28
comptime NAME_ROOM = SCRATCH_NODES if SMALL == 0 else 0
"""Test builds start with a small table of names, which takes most of the time
on a small file."""


def _capacity(size: Int, workers: Int) -> Int:
    """Node slots to reserve: the loaded terms, then one scratch range for
    the main checker and one per worker."""
    var scratch = SCRATCH_NODES if workers <= 1 else SCRATCH_NODES * (workers + 1)
    return min(size // 16 + 1024 + scratch, MAX_NODES)


def usage():
    print("usage: lojok [-j N] [--stats] FILE.ndjson\n"
          "\n"
          "Checks a Lean export (from leanexport or lean4export) and prints the verdict.\n"
          "Exit codes: 0 accepted, 1 rejected, 2 declined, 3 error.\n"
          "To check a proof in a Lean project, use check_proof.py.\n"
          "\n"
          "  -j N                threads (default 1)\n"
          "  --stats             also print sizes, times and counts\n"
          "  --only NAME         check one declaration\n"
          "  --trace             print each declaration as it is checked\n"
          "\n"
          "For work on lojok itself (see AGENTS.md):\n"
          "  --dump  --no-check  --prelude-digests  --verify-caches  --verify-sample N\n"
          "  --verify-shallow N  --verify-fresh N  --verify-budget STEPS")


def main():
    var args = argv()
    var path = String()
    var workers = 1
    var stats = False
    var dump = False
    var digests = False
    var check = True
    var verify = False
    var verify_every = 1
    var vmode = 0
    var verify_budget = 0
    var trace = False
    var only = String()
    var chunk = CHUNK_BYTES
    var i = 1
    while i < len(args):
        var arg = String(args[i])
        if arg == "-j":
            if i + 1 >= len(args):
                usage()
                exit(ERROR)
            try:
                workers = Int(String(args[i + 1]))
            except:
                usage()
                exit(ERROR)
            i += 2
            continue
        if arg == "--chunk":
            if i + 1 >= len(args):
                usage()
                exit(ERROR)
            try:
                chunk = Int(String(args[i + 1]))
            except:
                usage()
                exit(ERROR)
            i += 2
            continue
        if arg == "--verify-sample" or arg == "--verify-shallow" or arg == "--verify-fresh":
            if i + 1 >= len(args):
                usage()
                exit(ERROR)
            try:
                verify_every = Int(String(args[i + 1]))
            except:
                usage()
                exit(ERROR)
            if verify_every < 1:
                usage()
                exit(ERROR)
            verify = True
            vmode = 1 if arg == "--verify-shallow" else (2 if arg == "--verify-fresh" else 0)
            i += 2
            continue
        if arg == "--verify-budget":
            if i + 1 >= len(args):
                usage()
                exit(ERROR)
            try:
                verify_budget = Int(String(args[i + 1]))
            except:
                usage()
                exit(ERROR)
            if verify_budget < 0:
                usage()
                exit(ERROR)
            i += 2
            continue
        if arg == "--only":
            if i + 1 >= len(args):
                usage()
                exit(ERROR)
            only = String(args[i + 1])
            i += 2
            continue
        if arg == "--stats":
            stats = True
        elif arg == "--dump":
            dump = True
        elif arg == "--prelude-digests":
            digests = True
        elif arg == "--no-check":
            check = False
        elif arg == "--verify-caches":
            verify = True
        elif arg == "--trace":
            trace = True
        elif path.byte_length() > 0 or arg.startswith("-"):
            usage()
            exit(ERROR)
        else:
            path = arg
        i += 1
    if path.byte_length() == 0 or workers < 1:
        usage()
        exit(ERROR)

    var t0 = monotonic_ns()
    var file: MappedFile
    try:
        file = MappedFile(path)
    except e:
        print("error:", e)
        exit(ERROR)
    var store: Store
    try:
        store = Store(_capacity(file.size, workers), file.size // 16 + 1024 + NAME_ROOM)
        # needed with threads too: they may leave the file to one checker
        if verify:
            FastChecker[True, True].claim()
        else:
            FastChecker[False, True].claim()
    except e:
        restart()
        print("error:", e)
        exit(ERROR)
    var sp = Pointer[Store, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=store)))
    var ls = LoadStats()
    var fallback = String()
    if workers > 1:
        var env = Env()
        var search = CopySearch(sp)
        var sr = SearchPtr(unsafe_from_address=Int(Pointer(to=search)))
        try:
            load_parallel(file.data(), file.size, sp, workers, max(chunk, 1), env, ls, sr)
            finish(file, store, env, ls, t0, stats, dump, digests, fallback, check, verify, trace, only, verify_every, vmode, verify_budget, workers, Int(sr))
        except e:
            fallback = String(e)
        end_search(Int(sr))
        _ = search^
        store.leave_nodes()
        try:
            store = Store(_capacity(file.size, workers), file.size // 16 + 1024 + NAME_ROOM, nodes_ready=True)
        except e:
            print("error:", e)
            exit(ERROR)
        ls = LoadStats()
    var loader = Parser[False](file.data(), file.size, sp, 0, file.size)
    try:
        loader.run()
        store.loading = False
    except e:
        var msg = String(e)
        if msg.startswith("resource:"):
            print("error:", msg)
            exit(ERROR)
        if msg.startswith("decline:"):
            print("declined:", msg, "(line", String(loader.line_no) + ")")
            exit(DECLINE)
        print("rejected:", msg, "(line", String(loader.line_no) + ")")
        exit(REJECT)
    ls.lines = loader.lines
    ls.fast_lines = loader.fast_lines
    finish(file, store, loader.env, ls, t0, stats, dump, digests, fallback, check, verify, trace, only, verify_every, vmode, verify_budget, workers)


struct _CheckJob:
    var store: Int
    var env: Int
    var verify: Bool
    var trace: Bool
    var only: String
    var verify_every: Int
    var vmode: Int
    var verify_budget: Int
    var threads: Int
    var search: Int
    var result: CheckResult
    var error: String
    var done: Bool
    """Set when check_env returned; the default result must never be read."""

    def __init__(out self, store: Int, env: Int, verify: Bool, trace: Bool):
        self.store = store
        self.env = env
        self.verify = verify
        self.trace = trace
        self.only = String()
        self.verify_every = 1
        self.vmode = 0
        self.verify_budget = 0
        self.threads = 1
        self.search = 0
        self.result = CheckResult()
        self.error = String()
        self.done = False


def _run_check(ctx: Int, t: Int):
    var job = Pointer[_CheckJob, MutUntrackedOrigin](unsafe_from_address=ctx)
    try:
        job[].result = check_env(
            Pointer[Store, MutUntrackedOrigin](unsafe_from_address=job[].store),
            Pointer[Env, MutUntrackedOrigin](unsafe_from_address=job[].env),
            job[].verify,
            job[].trace,
            job[].only,
            job[].verify_every,
            job[].vmode,
            job[].verify_budget,
            job[].threads,
            job[].search,
        )
        job[].done = True
    except e:
        job[].error = String(e)


def end_search(search: Int):
    """Stop the search for copies if it still runs: nothing needs it any
    more."""
    ref c = SearchPtr(unsafe_from_address=search)[]
    c.end(False)
    try:
        c.join()
    except:
        pass


def finish(
    file: MappedFile, store: Store, env: Env, ls: LoadStats, t0: Int, stats: Bool, dump: Bool, digests: Bool, fallback: String,
    check: Bool, verify: Bool, trace: Bool, only: String, verify_every: Int, vmode: Int,
    verify_budget: Int, threads: Int, search: Int = 0,
):
    var t1 = monotonic_ns()
    if stats:
        if fallback.byte_length() > 0:
            print("parallel load failed:", fallback)
        print("lines", ls.lines, "fast", ls.fast_lines, "chunks", ls.chunks)
        print("names", store.num_names(), "levels", store.num_levels(), "exprs", store.num_exprs())
        print("decls", len(env.decls), "blocks", env.num_blocks)
        print("store_bytes", store.memory_bytes(), "max_rss", max_rss_bytes())
        print("load_ms", (t1 - t0) // 1_000_000)
        if len(ls.phase_ns) > 0:
            var line = String("phases_ms")
            for i in range(len(ls.phase_ns)):
                line += " " + String(ls.phase_ns[i] // 1_000_000)
            print(line, "(total names operands finish decls waiting)")
            print("commit_cpu_ms", ls.commit_cpu_ns // 1_000_000)
    if search != 0 and (dump or digests or not check):
        end_search(search)
    if dump:
        store.hash_all(FIRST_NODE, store.count)
        dump_decls(store, env)
        print("declined: checking skipped with --dump")
        exit(DECLINE)
    if digests:
        try:
            print_digests(
                Pointer[Store, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=store))),
                Pointer[Env, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=env))),
            )
        except e:
            print("error:", e)
            exit(ERROR)
        print("declined: checking skipped with --prelude-digests")
        exit(DECLINE)
    if not check:
        print("declined: checking skipped with --no-check")
        exit(DECLINE)
    # The checker recurses deeply, so it runs on a thread with a large stack.
    var job = _CheckJob(Int(Pointer(to=store)), Int(Pointer(to=env)), verify, trace)
    job.only = only
    job.verify_every = verify_every
    job.vmode = vmode
    job.verify_budget = verify_budget
    job.threads = threads
    job.search = search
    try:
        var pool = Pool(1, 1, Int(Pointer(to=job)), _run_check, CHECKER_STACK_BYTES)
        pool.join()
    except e:
        print("error:", e)
        exit(ERROR)
    if search != 0:
        end_search(search)
    var t2 = monotonic_ns()
    if job.error.byte_length() > 0:
        print("error:", job.error)
        exit(ERROR)
    if not job.done:
        print("error: the checker did not run")
        exit(ERROR)
    ref r = job.result
    if stats:
        print("checked", r.checked, "unknown", r.unknown, "skipped", r.skipped, "forward_refs", r.forward_refs,
              "unverified_failures", r.unverified_failures)
        print("cache_hits", r.cache_hits, "cache_verified", r.cache_verified, "cache_abandoned", r.cache_abandoned,
              "cache_mismatches", r.cache_mismatches,
              "check_ms", (t2 - t1) // 1_000_000)
        if len(r.par_ms) > 0:
            var line = String("threads_ms")
            for i in range(len(r.par_ms)):
                line += " " + String(r.par_ms[i])
            print(line, "(setup blocks check waited idle cpu)")
        print("prelude", env.prelude.summary())
        print("nat_ops", r.nat_ops, "nat_big_ops", r.nat_big_ops)
        print("peak_scratch_nodes", r.peak_nodes, "in", r.peak_decl)
        print("fast_accepts", r.fast_accepts, "fast_fallbacks", r.fast_fallbacks)
    if verify and r.cache_mismatches > 0:
        print("error: cache verification found", r.cache_mismatches, "mismatches")
        exit(ERROR)
    if r.verdict == 1:
        print("rejected:", r.message)
        exit(REJECT)
    if r.verdict == 2:
        print("declined:", r.message)
        exit(DECLINE)
    if store.metadata:
        try:
            var line = block_with_metadata(file.data(), file.size, store.v438)
            if line > 0:
                print("declined: metadata in an inductive type (line", String(line) + ")")
                exit(DECLINE)
        except e:
            print("error:", e)
            exit(ERROR)
    print("accepted")
    exit(ACCEPT)
