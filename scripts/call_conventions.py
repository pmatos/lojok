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
_abstract _arg_other _eq _eval_app _eval_binder _hash_lazy _infer_app
_infer_const _inst _inst_ll_miss _lam_walk _mentions _mk_on _napp _nother
_proj_end
_remap_build _trim_build _type_of_miss _unfold_new _whnf_core_miss _whnf_miss
apply_at instantiate_at
""".split()

SYMBOL = re.compile(r'@"((?:[^"\\]|\\.)*)"\(')
HOT = re.compile(r"[^(]*::(?:%s)[\[(]" % "|".join(NAMES))


def is_hot(symbol: str) -> bool:
    if "V=true" in symbol or "ONE=false" in symbol:
        return False
    return HOT.match(symbol) is not None


def main() -> None:
    hot: dict[str, bool] = {}
    with open(sys.argv[1]) as src, open(sys.argv[2], "w") as out:
        for line in src:
            if "fastcc" in line and (m := SYMBOL.search(line)):
                name = m[1]
                if name not in hot:
                    hot[name] = is_hot(name)
                if hot[name]:
                    line = line.replace("fastcc", "preserve_nonecc", 1)
            out.write(line)


if __name__ == "__main__":
    main()
