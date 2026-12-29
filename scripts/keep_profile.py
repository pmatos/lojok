#!/usr/bin/env python3
"""Train only the functions that changed, and keep the old profile for the rest.

    keep_profile.py OLD.profdata FRESH.profdata OUT.profdata

A profile that is trained anew differs from the old one in every function, and
the compiled code with it: the count of one process moves by half a percent
either way, which hides what a change to the source does. So OUT has, for
every function of FRESH, the record of OLD if OLD has one for the same code
(LLVM keeps a hash of a function's control flow with its record), and the
record of FRESH otherwise. The counts of FRESH are scaled to those of OLD,
by what the functions that both know say, for each checker by itself.

pgo.sh calls it for both stages when KEEP names the old profile.

Needs llvm-profdata of the LLVM that reads the profile.
"""
import collections
import re
import subprocess
import sys
import tempfile

from share_profile import records

# the context-sensitive records of a function have this bit in their hash
CS = 1 << 60
PARAMS = [re.compile(rf",{p}=(\w+)") for p in ("V", "ONE", "LESS", "SH")]


def text_of(path):
    return subprocess.run(
        ["llvm-profdata", "merge", "-text", path, "-o", "-"], check=True, capture_output=True, text=True
    ).stdout


def parts(rec):
    """A record's hash, its counts, and the lines after them."""
    assert rec[1] == "# Func Hash:" and rec[3] == "# Num Counters:" and rec[5] == "# Counter Values:", rec[:6]
    n = int(rec[4])
    return int(rec[2]), [int(c) for c in rec[6 : 6 + n]], rec[6 + n :]


def group(name, func_hash):
    """Which checker a function belongs to, and which stage its record."""
    return tuple(m[1] if (m := p.search(name)) else None for p in PARAMS) + (bool(func_hash & CS),)


def scaled(rec, by):
    def scale(count):
        return max(1, round(count * by)) if count else 0

    func_hash, counts, rest = parts(rec)
    out = rec[:6] + [str(scale(c)) for c in counts]
    for line in rest:
        # a value seen at a site, and how often
        if not line.startswith("#") and ":" in line:
            value, count = line.rsplit(":", 1)
            line = f"{value}:{scale(int(count))}"
        out.append(line)
    return out


def kept(old_text, fresh_text):
    _, old_recs = records(old_text)
    head, fresh_recs = records(fresh_text)
    old = {}
    for r in old_recs:
        func_hash, counts, _ = parts(r)
        old[(r[0], func_hash, len(counts))] = r
    sums = collections.defaultdict(lambda: [0, 0])
    picked = []
    for r in fresh_recs:
        func_hash, counts, _ = parts(r)
        g = group(r[0], func_hash)
        o = old.get((r[0], func_hash, len(counts)))
        if o is not None:
            sums[g][0] += sum(parts(o)[1])
            sums[g][1] += sum(counts)
        picked.append((r, o, g))

    def factor(g):
        """Of the group, else of the unshared checker of that size, else of
        the stage: a group says something once it has a thousandth of the
        stage's counts."""
        stage = [s for k, s in sums.items() if k[4] == g[4]]
        total_old, total_fresh = sum(s[0] for s in stage), sum(s[1] for s in stage)
        for t in [g, g[:3] + ("false",) + g[4:]]:
            if sums[t][0] > 0 and sums[t][1] * 1000 > total_fresh:
                return sums[t][0] / sums[t][1]
        return total_old / total_fresh if total_old and total_fresh else 1.0

    out, new = [], collections.Counter()
    for r, o, g in picked:
        if o is not None:
            out.append(o)
        else:
            out.append(scaled(r, factor(g)))
            new[g] += 1
    for g in sorted(new, key=str):
        print(f"keep_profile: {new[g]} fresh records for {g}, scaled by {factor(g):.3f}", file=sys.stderr)
    print(f"keep_profile: {len(out) - sum(new.values())} records kept, {sum(new.values())} fresh", file=sys.stderr)
    return "\n".join(head) + "\n" + "".join("\n".join(r) + "\n\n" for r in out)


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    old, fresh, dest = sys.argv[1:]
    text = kept(text_of(old), text_of(fresh))
    with tempfile.NamedTemporaryFile("w", suffix=".proftext") as f:
        f.write(text)
        f.flush()
        subprocess.run(["llvm-profdata", "merge", f.name, "-o", dest], check=True)


if __name__ == "__main__":
    main()
