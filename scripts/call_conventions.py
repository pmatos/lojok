#!/usr/bin/env python3
"""Lets the fast engine's hot functions skip saving registers.

Mojo gives every function a calling convention with six registers that a
callee saves. The functions below call each other so deeply that most of them
save and restore all six. LLVM's preserve_none leaves that to the callers,
which often have nothing to keep. The names were chosen one at a time by
instruction counts. Only the checker of runs with one worker changes.

    call_conventions.py IN.ll OUT.ll
"""

import re
import sys

NAMES = """
_abstract _app_on _arg_other _const_line _eq _eval _eval_app _eval_binder
_eval_miss _hash_lazy _infer_app _infer_call _infer_const _infer_miss
_infer_pi _inst _inst_ll_miss _lam_walk _level_list _mentions _proj_end
_rest_on _try_probe _type_of_miss _unfold_new _value _whnf_core_miss
_whnf_miss _wide_on apply_at fire has_undef_param infer_redex inst
instantiate_at neu_append_at sub unfold_step zeta
""".split()

# Rare calls in the loader's hottest loop. Its vectors have no register that a
# callee saves, so for these the loop would store them each time around.
RARE = re.compile(r"[^(]*::TermTables::(?:fill|odd_app|odd_binder)[\[(]")

SYMBOL = re.compile(r'@"((?:[^"\\]|\\.)*)"\(')
HOT = re.compile(r"[^(]*::(?:%s)[\[(]" % "|".join(NAMES))


def convention(symbol: str) -> str:
    if RARE.match(symbol):
        return "preserve_allcc"
    if "V=true" in symbol or "ONE=false" in symbol or not HOT.match(symbol):
        return "fastcc"
    return "preserve_nonecc"


def main() -> None:
    conventions: dict[str, str] = {}
    with open(sys.argv[1]) as src, open(sys.argv[2], "w") as out:
        for line in src:
            if "fastcc" in line and (m := SYMBOL.search(line)):
                name = m[1]
                if name not in conventions:
                    conventions[name] = convention(name)
                line = line.replace("fastcc", conventions[name], 1)
            out.write(line)


if __name__ == "__main__":
    main()
