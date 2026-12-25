"""A textual dump of every declaration, for checking the loader against
scripts/ref_loader.py. One line per declaration:

    KIND NAME lps=[NAMES] type=HASH [value=HASH] [kind-specific fields] ih=DIGESTS

Hashes are the store's structural hashes in hex.
"""

from lojok.env import Env, D_DEF, D_THM, D_OPAQUE, D_INDUCT, D_CTOR, D_REC, D_QUOT
from lojok.store import Store, node_id, node_number, NONE, KIND_BITS, E_APP, E_LAM, E_PI, E_LET, E_PROJ, F_INHERITED, F_NONDEP, mix, fold

def _kind(k: UInt8) -> String:
    if k == 0:
        return "axiom"
    if k == 1:
        return "def"
    if k == 2:
        return "thm"
    if k == 3:
        return "opaque"
    if k == 4:
        return "quot"
    if k == 5:
        return "induct"
    if k == 6:
        return "ctor"
    return "rec"


def _hx(v: UInt32) -> String:
    return hex(Int(v))


def _names(store: Store, env: Env, off: UInt32, n: UInt32) -> String:
    var out = String("[")
    for i in range(Int(n)):
        if i > 0:
            out += ","
        out += store.name_to_string(env.ids[Int(off) + i])
    return out + "]"


def _b(v: Bool) -> String:
    return "1" if v else "0"


def _info_digests(store: Store) -> List[UInt32]:
    """A hash per node that also covers the flags and loose bound-variable
    range of every node below it, so the dump checks the info words too."""
    var ih = List[UInt32](length=store.num_exprs(), fill=0)
    for i in range(store.num_exprs()):
        var e = UInt32(node_id(i))
        var x = store.node(e)
        var k = x.info & KIND_BITS
        # an application's own flags count its uses
        var flags = store.flags(e) & (F_INHERITED | (F_NONDEP if k == E_LET else 0))
        var h = mix(UInt64(store.hash(e)), UInt64(flags | store.lbr(e) << 7))
        if k == E_APP or k == E_LAM or k == E_PI:
            h = mix(mix(h, UInt64(ih[node_number(Int(x.a))])), UInt64(ih[node_number(Int(x.b))]))
        elif k == E_LET:
            h = mix(mix(mix(h, UInt64(ih[node_number(Int(x.a))])), UInt64(ih[node_number(Int(x.b))])), UInt64(ih[node_number(Int(x.c))]))
        elif k == E_PROJ:
            h = mix(h, UInt64(ih[node_number(Int(x.a))]))
        ih[i] = fold(h)
    return ih^


def dump_decls(store: Store, env: Env):
    var ih = _info_digests(store)
    for i in range(len(env.decls)):
        var d = env.decls[i]
        var k = d.kind
        var line = _kind(k) + " " + store.name_to_string(d.name)
        line += " lps=" + _names(store, env, d.lparams_off, d.lparams_len)
        line += " type=" + _hx(store.hash(d.type))
        if d.value != NONE:
            line += " value=" + _hx(store.hash(d.value))
        if k != D_THM and k != D_QUOT:
            line += " safety=" + String(d.safety)
        if k == D_DEF or k == D_THM or k == D_OPAQUE or k == D_INDUCT or k == D_REC:
            line += " all=" + _names(store, env, d.all_off, d.all_len)
        if k == D_DEF:
            line += " hint=" + String(d.hint) + "/" + String(d.height)
        elif k == D_QUOT:
            line += " qkind=" + String(d.quot_kind)
        elif k == D_INDUCT:
            line += " params=" + String(d.n0) + " indices=" + String(d.n1) + " nested=" + String(d.n2)
            line += " rec=" + _b(d.is_rec)
            if store.v438:
                line += " impred=" + _b(d.impredicative) + " k=" + _b(d.k) + " proj=" + _b(d.has_proj)
                line += " eta=" + _b(d.has_eta) + " large=" + _b(d.large_elim)
            else:
                line += " refl=" + _b(d.is_reflexive)
            line += " ctors=" + _names(store, env, d.list_off, d.list_len)
        elif k == D_CTOR:
            line += " induct=" + store.name_to_string(d.n0) + " cidx=" + String(d.n1)
            line += " params=" + String(d.n2) + " fields=" + String(d.n3)
        elif k == D_REC:
            line += " params=" + String(d.n0) + " indices=" + String(d.n1)
            line += " motives=" + String(d.n2) + " minors=" + String(d.n3) + " k=" + _b(d.k)
            line += " rules=["
            for r in range(Int(d.list_len)):
                var o = (Int(d.list_off) + r) * 3
                if r > 0:
                    line += ","
                line += store.name_to_string(env.rules[o]) + "/" + String(env.rules[o + 1])
                line += "/" + _hx(store.hash(env.rules[o + 2])) + "/" + _hx(ih[node_number(Int(env.rules[o + 2]))])
            line += "]"
        line += " ih=" + _hx(ih[node_number(Int(d.type))])
        if d.value != NONE:
            line += "/" + _hx(ih[node_number(Int(d.value))])
        print(line)
