#!/usr/bin/env python3
"""Give every size of the processes' checker the profile of the one that was trained.

    share_profile.py IN.profdata OUT.profdata

The processes of `-j N` have a FastChecker whose caches are 2^LESS times smaller
than those of a single process, LESS being 1, 2 or 3 by their number
(forked_less in lojok/fast.mojo). The three are the same code with other sizes,
so one of them is trained, the smallest (`LOJOK_X_LESS=3`, see pgo.sh), and its
counts are written here under the names of the other two as well. A function
that has no counts would be compiled as code that never runs. Only the trained
size has the code that shares its values (`SH=true`), which is not copied.

Needs llvm-profdata of the LLVM that reads the profile.
"""
import re
import subprocess
import sys
import tempfile

TRAINED = 3
OTHERS = [1, 2]


def size(less):
    """Matches the names of the functions of that size."""
    return re.compile(rf",LESS={less}(?=,|$)")


def records(text):
    """The header lines and the records of a profile in text form. A record
    is its lines: the function's name first."""
    lines = text.split("\n")
    at = 0
    while at < len(lines) and (lines[at].startswith("#") or lines[at].startswith(":")):
        at += 1
    head, recs, cur = lines[:at], [], []
    for line in lines[at:]:
        if line.strip():
            cur.append(line)
        elif cur:
            recs.append(cur)
            cur = []
    if cur:
        recs.append(cur)
    return head, recs


def shared(text):
    """The profile with the records of the trained size also under the names
    of the others, in place of what it has for those."""
    head, recs = records(text)
    out = [r for r in recs if not any(size(o).search(r[0]) for o in OTHERS)]
    copies = 0
    for r in recs:
        if size(TRAINED).search(r[0]) and ",SH=true" not in r[0]:
            for o in OTHERS:
                out.append([size(TRAINED).sub(f",LESS={o}", r[0])] + r[1:])
                copies += 1
    return "\n".join(head) + "\n" + "".join("\n".join(r) + "\n\n" for r in out), copies


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    source, dest = sys.argv[1:]
    text = subprocess.run(
        ["llvm-profdata", "merge", "-text", source, "-o", "-"], check=True, capture_output=True, text=True
    ).stdout
    new, copies = shared(text)
    if copies == 0:
        sys.exit("share_profile: no function of the trained size in " + source)
    with tempfile.NamedTemporaryFile("w", suffix=".proftext") as f:
        f.write(new)
        f.flush()
        subprocess.run(["llvm-profdata", "merge", f.name, "-o", dest], check=True)
    print(f"share_profile: {copies} records copied", file=sys.stderr)


if __name__ == "__main__":
    main()
