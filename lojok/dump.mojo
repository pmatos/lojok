"""A textual dump of every declaration, for checking the loader against
scripts/ref_loader.py. One line per declaration:

    KIND NAME lparams=N type=HASH value=HASH [kind-specific fields]

Hashes are the store's structural hashes in hex.
"""

from lojok.env import Env, D_DEF, D_INDUCT, D_CTOR, D_REC, D_QUOT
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


def dump_decls(store: Store, env: Env):
    for i in range(len(env.decls)):
        var d = env.decls[i]
        var line = _kind(d.kind) + " " + store.name_to_string(d.name)
        line += " lparams=" + String(d.lparams_len)
        line += " type=" + _hx(store.hash(d.type))
        if d.value != NONE:
            line += " value=" + _hx(store.hash(d.value))
        if d.kind == D_DEF:
            line += " hint=" + String(d.hint) + "/" + String(d.height) + " safety=" + String(d.safety)
        elif d.kind == D_QUOT:
            line += " qkind=" + String(d.quot_kind)
        elif d.kind == D_INDUCT:
            line += " params=" + String(d.n0) + " indices=" + String(d.n1) + " ctors=" + String(d.list_len)
        elif d.kind == D_CTOR:
            line += " cidx=" + String(d.n1) + " fields=" + String(d.n3)
        elif d.kind == D_REC:
            line += " motives=" + String(d.n2) + " minors=" + String(d.n3) + " rules=" + String(d.list_len)
            for r in range(Int(d.list_len)):
                var o = (Int(d.list_off) + r) * 3
                line += " " + _hx(store.hash(env.rules[o + 2]))
        print(line)
