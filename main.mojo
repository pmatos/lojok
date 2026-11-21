from std.sys import argv, exit

from lojok.exit_codes import DECLINE, ERROR


def usage():
    print("usage: lojok [-j N] FILE.ndjson")


def main():
    var args = argv()
    var path = String()
    var workers = 1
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
        if path.byte_length() > 0:
            usage()
            exit(ERROR)
        path = arg
        i += 1
    if path.byte_length() == 0 or workers < 1:
        usage()
        exit(ERROR)
    try:
        with open(path, "r") as f:
            _ = f.read_bytes(1)
    except e:
        print("error: cannot read", path, ":", e)
        exit(ERROR)
    print("declined: checking is not implemented yet")
    exit(DECLINE)
