from std.sys import argv, exit

from lojok.dump import dump_decls
from lojok.exit_codes import REJECT, DECLINE, ERROR
from lojok.io import MappedFile, max_rss_bytes, monotonic_ns
from lojok.env import Env
from lojok.loader import Parser
from lojok.pload import CHUNK_BYTES, LoadStats, load_parallel
from lojok.store import Store


def usage():
    print("usage: lojok [-j N] [--stats] [--dump] FILE.ndjson")


def main():
    var args = argv()
    var path = String()
    var workers = 1
    var stats = False
    var dump = False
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
        if arg == "--stats":
            stats = True
        elif arg == "--dump":
            dump = True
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
        store = Store(file.size // 16 + 1024)
    except e:
        print("error:", e)
        exit(ERROR)
    var sp = Pointer[Store, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=store)))
    var ls = LoadStats()
    var fallback = String()
    if workers > 1:
        var env = Env()
        try:
            load_parallel(file.data(), file.size, sp, workers, max(chunk, 1), env, ls)
            finish(store, env, ls, t0, stats, dump, fallback)
        except e:
            fallback = String(e)
        try:
            store = Store(file.size // 16 + 1024)
        except e:
            print("error:", e)
            exit(ERROR)
        ls = LoadStats()
    var loader = Parser[False](file.data(), file.size, sp, 0, file.size)
    try:
        loader.run()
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
    finish(store, loader.env, ls, t0, stats, dump, fallback)


def finish(store: Store, env: Env, ls: LoadStats, t0: Int, stats: Bool, dump: Bool, fallback: String):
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
    if dump:
        dump_decls(store, env)
    print("declined: checking is not implemented yet")
    exit(DECLINE)
