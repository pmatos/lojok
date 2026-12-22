#!/usr/bin/env python3
"""Add Lean's own prelude to lojok/prelude_table.mojo.

    scripts/prelude_table.py EXPORT...

lojok computes `Nat.add` and the like natively only when the export defines
them the way some Lean release does; the table holds the digests of those
definitions. Each EXPORT must come from an unmodified toolchain, whose version
is read from the file. Make one with (leanexport ships with Lean 4.35 and
later; before that, build lean4export at the toolchain's tag):

    elan run leanprover/lean4:vX.Y.Z leanexport Init -- Nat.add Nat.sub \\
        Nat.mul Nat.pow Nat.gcd Nat.mod Nat.div Nat.beq Nat.ble Nat.land \\
        Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Char.ofNat \\
        String.ofList UInt8.ofNat ByteArray.size ByteArray.getAsNat! > X.ndjson

(the last two exist from 4.38 on). Entries of other versions are kept. A
version that lacks an entry is still checked correctly, but slowly: look at
the `prelude` line of `lojok --stats`.
"""

import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TABLE = ROOT / "lojok" / "prelude_table.mojo"
ENTRY = re.compile(r'^        "([0-9a-f]{64})",  # (\S+) (.*)$', re.M)
HEAD = '''"""Digests of the definitions lojok replaces by native code, as Lean's own
releases have them. Written by scripts/prelude_table.py; see prelude.mojo."""


def known_digests() -> List[String]:
    return [
'''


def version_key(v):
    m = re.match(r"(\d+)\.(\d+)\.(\d+)(?:-rc(\d+))?$", v)
    return (*map(int, m.group(1, 2, 3)), int(m.group(4) or 1000)) if m else (0, 0, 0, 0)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    entries = {}
    if TABLE.exists():
        for digest, name, versions in ENTRY.findall(TABLE.read_text()):
            entries[name, digest] = set(versions.split())
    for path in sys.argv[1:]:
        with open(path) as f:
            version = json.loads(f.readline())["meta"]["lean"]["version"]
        out = subprocess.run([ROOT / "build" / "lojok", "--prelude-digests", path], capture_output=True, text=True)
        if out.returncode != 2:
            sys.exit(f"{path}: {out.stdout}{out.stderr}")
        for versions in entries.values():
            versions.discard(version)
        for line in out.stdout.splitlines():
            m = re.fullmatch(r"(\S+) ([0-9a-f]{64})", line)
            if m:
                entries.setdefault(m.groups(), set()).add(version)
    lines = [
        f'        "{digest}",  # {name} {" ".join(sorted(versions, key=version_key))}\n'
        for (name, digest), versions in sorted(
            entries.items(), key=lambda e: (e[0][0], min(map(version_key, e[1]), default=(0,)))
        )
        if versions
    ]
    TABLE.write_text(HEAD + "".join(lines) + "    ]\n")
    print(f"{len(lines)} digests in {TABLE}")


if __name__ == "__main__":
    main()
