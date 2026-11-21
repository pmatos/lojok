"""A textual dump of every declaration, for checking the loader against
scripts/ref_loader.py. One line per declaration:

    KIND NAME lps=[NAMES] type=HASH [value=HASH] [kind-specific fields]

Hashes are the store's structural hashes in hex.
"""

from lojok.env import Env, D_DEF, D_THM, D_OPAQUE, D_INDUCT, D_CTOR, D_REC, D_QUOT
from lojok.store import Store, NONE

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


def dump_decls(store: Store, env: Env):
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
            line += " rec=" + _b(d.is_rec) + " refl=" + _b(d.is_reflexive)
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
                line += "/" + _hx(store.hash(env.rules[o + 2]))
            line += "]"
        print(line)
