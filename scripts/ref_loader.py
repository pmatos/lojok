#!/usr/bin/env python3
r"""Independent reference for lojok's loader.

    scripts/ref_loader.py FILE.ndjson > ref.txt
    build/lojok --dump FILE.ndjson | head -n -1 |
      sed -E 's/^(induct .*) impred=[01] k=[01] proj=[01] eta=[01] large=[01]/\1/' > ours.txt
    diff ref.txt ours.txt

It parses the export with Python's json module and prints one line per
declaration in the format of lojok/dump.mojo, using the same structural
hashes (see lojok/store.mojo). It shares no code with the Mojo loader, so
agreement on every declaration of a corpus is strong evidence that the loader
reads that corpus correctly. Malformed input is not diagnosed here.
"""

import json
import sys
from array import array

M64 = (1 << 64) - 1


def mix(h, v):
    x = ((h ^ v) * 0x9E3779B97F4A7C15) & M64
    return x ^ (x >> 29)


def sat(n):
    """Counts and indices are kept in 32 bits, saturated."""
    return min(n, 0xFFFFFFFF)


def fold(h):
    x = h ^ (h >> 32)
    x = (x * 0xD6E8FEB86659FD93) & M64
    return (x ^ (x >> 32)) & 0xFFFFFFFF


CRC = [0] * 256
for _i in range(256):
    _r = _i
    for _ in range(8):
        _r = (_r >> 1) ^ (0x82F63B78 if _r & 1 else 0)
    CRC[_i] = _r


def crc(h, data):
    """The CRC-32C h with more bytes, without the usual inversions."""
    for x in data:
        h = (h >> 8) ^ CRC[(h ^ x) & 0xFF]
    return h


def str_hash(parent, b):
    return crc(parent ^ len(b), b + bytes(-len(b) % 32))


def num_hash(parent, v):
    return crc(parent, v.to_bytes(8, "little"))


class Tab:
    """Dense id -> hash table that grows as needed."""

    def __init__(self):
        self.a = array("I")

    def set(self, i, v):
        if i >= len(self.a):
            self.a.extend([0] * (i + 1 - len(self.a) + len(self.a)))
        self.a[i] = v

    def __getitem__(self, i):
        return self.a[i]


def expr_hash(h):
    """A computed hash has its top bit set: store.HASHED."""
    return fold(h) | 1 << 31


def level_list_hash(lh, us):
    if not us:
        return fold(mix(0, 0x4C4C4953))
    h = mix(0x4C4C4953, len(us))
    for u in us:
        h = mix(h, lh[u])
    return fold(h)


def nat_limbs(s):
    v = int(s)
    limbs = []
    while v:
        limbs.append(v & M64)
        v >>= 64
    return limbs


def main():
    nh, lh, eh = Tab(), Tab(), Tab()
    lp = Tab()  # level has a parameter
    lp.set(0, 0)
    lb, fl, ih = Tab(), Tab(), Tab()  # loose bvar range, flags, info digest per expression

    def info(i, lbr, flags, *kids):
        lb.set(i, lbr)
        fl.set(i, flags)
        h = mix(eh[i], flags | (lbr << 7))
        for k in kids:
            h = mix(h, ih[k])
        ih.set(i, fold(h))
    names = {0: None}
    nh.set(0, fold(mix(0, 0x4E414D45)))
    lh.set(0, fold(mix(0, 0x4C564C30)))
    out = sys.stdout
    kinds = ["axiom", "def", "thm", "opaque", "quot", "induct", "ctor", "rec"]

    def name_str(n):
        parts = []
        while n:
            parts.append(names[n])
            n = names_parent[n]
        return ".".join(str(p) for p in reversed(parts)) if parts else "[anonymous]"

    names_parent = {0: 0}

    def names_of(ids):
        return "[" + ",".join(name_str(n) for n in ids) + "]"

    def b01(v):
        return "1" if v else "0"

    def emit(kind, d, safety=None, all_=False, extra=""):
        line = f"{kinds[kind]} {name_str(d['name'])} lps={names_of(d['levelParams'])} type={hex(eh[d['type']])}"
        if "value" in d:
            line += f" value={hex(eh[d['value']])}"
        if safety is not None:
            line += f" safety={safety}"
        if all_:
            line += f" all={names_of(d['all'])}"
        line += extra + f" ih={hex(ih[d['type']])}"
        if "value" in d:
            line += f"/{hex(ih[d['value']])}"
        out.write(line + "\n")

    def unsafe(d):
        return 1 if d["isUnsafe"] else 0

    with open(sys.argv[1], "rb") as f:
        f.readline()
        for raw in f:
            o = json.loads(raw)
            if "ie" in o:
                i = o["ie"]
                if "app" in o:
                    a = o["app"]
                    eh.set(i, expr_hash(mix(mix(mix(0xB0, 3), eh[a["fn"]]), eh[a["arg"]])))
                    f, x = a["fn"], a["arg"]
                    info(i, max(lb[f], lb[x]), (fl[f] | fl[x]) & 3, f, x)
                elif "lam" in o or "forallE" in o:
                    k, b = (4, o["lam"]) if "lam" in o else (5, o["forallE"])
                    eh.set(i, expr_hash(mix(mix(mix(0xB0, k), eh[b["type"]]), eh[b["body"]])))
                    t, y = b["type"], b["body"]
                    info(i, max(lb[t], max(lb[y] - 1, 0)), (fl[t] | fl[y]) & 3, t, y)
                elif "const" in o:
                    c = o["const"]
                    h = mix(mix(0xB0, 2), nh[c["name"]])
                    eh.set(i, expr_hash(mix(h, level_list_hash(lh, c["us"]))))
                    info(i, 0, 1 if any(lp[u] for u in c["us"]) else 0)
                elif "bvar" in o:
                    eh.set(i, expr_hash(mix(mix(0xB0, 0), o["bvar"])))
                    info(i, o["bvar"] + 1, 0)
                elif "sort" in o:
                    eh.set(i, expr_hash(mix(mix(0xB0, 1), lh[o["sort"]])))
                    info(i, 0, lp[o["sort"]])
                elif "letE" in o:
                    l = o["letE"]
                    h = mix(mix(0xB0, 8), eh[l["type"]])
                    h = mix(mix(h, eh[l["value"]]), eh[l["body"]])
                    # nondep is the let's own flag (4) and is not inherited
                    nd = 4 if l["nondep"] else 0
                    if nd:
                        h = mix(h, 1)
                    eh.set(i, expr_hash(h))
                    t, v, y = l["type"], l["value"], l["body"]
                    info(i, max(lb[t], lb[v], max(lb[y] - 1, 0)), ((fl[t] | fl[v] | fl[y]) & 3) | nd, t, v, y)
                elif "proj" in o:
                    p = o["proj"]
                    h = mix(mix(0xB0, 17), nh[p["typeName"]])
                    eh.set(i, expr_hash(mix(mix(h, sat(p["idx"])), eh[p["struct"]])))
                    info(i, lb[p["struct"]], fl[p["struct"]] & 3, p["struct"])
                elif "natVal" in o:
                    limbs = nat_limbs(o["natVal"])
                    h = mix(mix(0xB0, 9), len(limbs))
                    for x in limbs:
                        h = mix(h, x)
                    eh.set(i, expr_hash(h))
                    info(i, 0, 0)
                elif "strVal" in o:
                    b = o["strVal"].encode("utf-8")
                    h = mix(mix(0xB0, 16), len(b))
                    for x in b:
                        h = mix(h, x)
                    eh.set(i, expr_hash(h))
                    info(i, 0, 0)
                elif "mdata" in o:
                    x = o["mdata"]["expr"]
                    eh.set(i, eh[x])
                    lb.set(i, lb[x])
                    fl.set(i, fl[x])
                    ih.set(i, ih[x])
            elif "in" in o:
                i = o["in"]
                if "str" in o:
                    s = o["str"]
                    b = s["str"].encode("utf-8")
                    nh.set(i, str_hash(nh[s["pre"]], b))
                    names[i] = s["str"]
                    names_parent[i] = s["pre"]
                else:
                    s = o["num"]
                    nh.set(i, num_hash(nh[s["pre"]], s["i"]))
                    names[i] = s["i"]
                    names_parent[i] = s["pre"]
            elif "il" in o:
                i = o["il"]
                if "succ" in o:
                    lh.set(i, fold(mix(mix(1 + 0x100, 0), lh[o["succ"]])))
                    lp.set(i, lp[o["succ"]])
                elif "max" in o or "imax" in o:
                    k, (a, b) = (2, o["max"]) if "max" in o else (3, o["imax"])
                    lh.set(i, fold(mix(mix(mix(k + 0x100, 0), lh[a]), lh[b])))
                    lp.set(i, lp[a] | lp[b])
                else:
                    lh.set(i, fold(mix(mix(4 + 0x100, 0), nh[o["param"]])))
                    lp.set(i, 1)
            elif "axiom" in o:
                emit(0, o["axiom"], unsafe(o["axiom"]))
            elif "def" in o:
                d = o["def"]
                h = d["hints"]
                hint = "0/0" if h == "opaque" else "1/0" if h == "abbrev" else f"2/{h['regular']}"
                safety = {"safe": 0, "unsafe": 1, "partial": 2}[d["safety"]]
                emit(1, d, safety, True, f" hint={hint}")
            elif "thm" in o:
                emit(2, o["thm"], None, True)
            elif "opaque" in o:
                emit(3, o["opaque"], unsafe(o["opaque"]), True)
            elif "quot" in o:
                d = o["quot"]
                emit(4, d, None, False, f" qkind={['type', 'ctor', 'lift', 'ind'].index(d['kind'])}")
            elif "inductive" in o:
                ind = o["inductive"]
                for t in ind["types"]:
                    emit(5, t, unsafe(t), True,
                         f" params={sat(t['numParams'])} indices={sat(t['numIndices'])} nested={sat(t['numNested'])}"
                         f" rec={b01(t['isRec'])}"
                         + (f" refl={b01(t['isReflexive'])}" if "isReflexive" in t else "")
                         + f" ctors={names_of(t['ctors'])}")
                for c in ind["ctors"]:
                    emit(6, c, unsafe(c), False,
                         f" induct={name_str(c['induct'])} cidx={sat(c['cidx'])}"
                         f" params={sat(c['numParams'])} fields={sat(c['numFields'])}")
                for r in ind["recs"]:
                    rules = ",".join(
                        f"{name_str(x['ctor'])}/{sat(x['nfields'])}/{hex(eh[x['rhs']])}/{hex(ih[x['rhs']])}" for x in r["rules"]
                    )
                    emit(7, r, unsafe(r), True,
                         f" params={sat(r['numParams'])} indices={sat(r['numIndices'])} motives={sat(r['numMotives'])}"
                         f" minors={sat(r['numMinors'])} k={b01(r['k'])} rules=[{rules}]")

if __name__ == "__main__":
    main()
