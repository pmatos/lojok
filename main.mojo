from std.sys import argv, exit

from lojok.dump import dump_decls
from lojok.exit_codes import REJECT, DECLINE, ERROR
from lojok.io import MappedFile, max_rss_bytes, monotonic_ns
from lojok.loader import Loader


def usage():
    print("usage: lojok [-j N] [--stats] [--dump] FILE.ndjson")


def main():
    var args = argv()
    var path = String()
    var workers = 1
    var stats = False
    var dump = False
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
    var loader = Loader(file.data(), file.size)
    try:
        loader.run()
    except e:
        var msg = String(e)
        if msg.startswith("decline:"):
            print("declined:", msg, "(line", String(loader.line_no) + ")")
            exit(DECLINE)
        print("rejected:", msg, "(line", String(loader.line_no) + ")")
        exit(REJECT)
    var t1 = monotonic_ns()

    if stats:
        var s = Pointer(to=loader.store)
        print("lines", loader.lines, "fast", loader.fast_lines)
        print("names", s[].num_names(), "levels", s[].num_levels(), "exprs", s[].num_exprs())
        print("decls", len(loader.env.decls), "blocks", loader.env.num_blocks)
        print("store_bytes", s[].memory_bytes(), "max_rss", max_rss_bytes())
        print("load_ms", (t1 - t0) // 1_000_000)
    if dump:
        dump_decls(loader.store, loader.env)
    print("declined: checking is not implemented yet")
    exit(DECLINE)
