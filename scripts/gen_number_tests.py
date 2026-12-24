#!/usr/bin/env python3
"""Proofs by computation on numbers of one and two limbs, right and wrong.

    scripts/gen_number_tests.py [DIR]       (default: tests)

Files of up to 100 KB go to DIR/numbers and are in the repository, larger ones
to DIR/generated/numbers.

right.ndjson has true equations about reduce_nat's operations at the ends of
the ranges that lojok computes in registers. Each other file has one false
equation, mostly what an overflow, a shift by the full width or a mixed-up
literal would give. Needs elan's Lean v4.38.0-rc1, whose leanchecker gives the
same verdicts (scripts/diff_oracle.py tests/numbers tests/generated/numbers).
"""

import math
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.38.0-rc1/bin"
W = 1 << 64
D = 1 << 128

OPS = {
    "add": lambda x, y: x + y, "sub": lambda x, y: max(x - y, 0), "mul": lambda x, y: x * y,
    "pow": lambda x, y: x**y, "gcd": math.gcd, "mod": lambda x, y: x % y if y else x,
    "div": lambda x, y: x // y if y else 0, "beq": lambda x, y: x == y, "ble": lambda x, y: x <= y,
    "land": lambda x, y: x & y, "lor": lambda x, y: x | y, "xor": lambda x, y: x ^ y,
    "shiftLeft": lambda x, y: x << y, "shiftRight": lambda x, y: x >> y,
}
SMALL_Y = {"pow", "shiftLeft"}

WRONG = [
    ("add", W - 1, 1, 0), ("add", D - 1, 1, 0), ("add", W - 1, W - 1, W - 2), ("sub", 0, 1, W - 1),
    ("sub", 1, W, D - W + 1), ("mul", 1 << 32, 1 << 32, 0), ("mul", W, W, 0), ("mul", W - 1, W - 1, 1),
    ("pow", 2, 64, 0), ("pow", 2, 128, 0), ("pow", 0, 0, 0), ("gcd", 6, 4, 1), ("mod", 5, 0, 0),
    ("mod", W + 3, W, W + 3), ("mod", W + 3, W + 1, 3), ("div", 5, 0, 5), ("div", D - 1, W, W),
    ("beq", 1 << 32, W, True), ("beq", 0, W, True), ("beq", W + 1, 1, True), ("ble", W, 1, True), ("ble", 1, W, False),
    ("land", W + 1, 1, W + 1), ("lor", W, 1, 1), ("xor", W + 1, W, W + 1), ("shiftLeft", 1, 64, 1),
    ("shiftLeft", 1, 128, 1), ("shiftLeft", 3, 63, 1 << 63), ("shiftRight", 1, 64, 1), ("shiftRight", 1, 128, 1),
    ("shiftRight", W, 64, W),
]

# A theorem that Lean's own kernel is not asked about.
HEAD = """import Lean
open Lean Meta Elab Command Term
set_option debug.skipKernelTC true
elab "eqn " n:ident " : " s:term " := " p:term : command => liftTermElabM do
  let type ← elabTerm s (some (mkSort 0))
  let value ← elabTerm p none
  synthesizeSyntheticMVarsNoPostponing
  addDecl <| .thmDecl {
    name := `T ++ n.getId, levelParams := []
    type := ← instantiateMVars type, value := ← instantiateMVars value }
"""


def lit(v):
    return ("true" if v else "false") if isinstance(v, bool) else f"(nat_lit {v})"


def forms(op, x, y):
    """The operation applied at once, one argument at a time, to variables,
    and to terms that are not numbers yet."""
    x, y = lit(x), lit(y)
    yield f"Nat.{op} {x} {y}"
    yield f"(fun f => f {y}) (Nat.{op} {x})"
    yield f"(fun a b => Nat.{op} a b) {x} {y}"
    yield f"(fun a b => Nat.{op} a b) (Nat.sub {x} (nat_lit 0)) (Nat.add (nat_lit 0) {y})"


def equation(lhs, v):
    return f"{lhs} = {lit(v)}", f"Eq.refl {lit(v)}"


def right():
    ends = [0, 1, 2, 63, (1 << 32) - 1, 1 << 32, W - 1, W, W + 1, D - 1, D]
    for op, f in OPS.items():
        for x in ends:
            for y in ([0, 1, 2, 63, 64, 65, 127, 128] if op in SMALL_Y else ends):
                if op == "pow" and x.bit_length() * y > 1024:
                    continue
                # one form for each pair, all of them for each operation
                yield equation(list(forms(op, x, y))[(ends.index(x) + y) % 4], f(x, y))
    for x in ends:
        yield equation(f"Nat.succ {lit(x)}", x + 1)
        yield equation(f"Nat.succ (Nat.add {lit(x)} {lit(1)})", x + 2)
        yield equation(f"Nat.pred {lit(x)}", max(x - 1, 0))


def wrong():
    for i, (op, x, y, v) in enumerate(WRONG):
        yield f"{op}_{i}", equation(list(forms(op, x, y))[i % 4], v)
    yield "succ", equation(f"Nat.succ {lit(W - 1)}", 0)
    yield "pred", equation(f"Nat.pred {lit(W)}", W)
    yield "pred_word", equation(f"Nat.pred {lit(1 << 32)}", 1 << 32)
    yield "literal", equation(lit(1 << 32), W)
    yield "literal_zero", equation(lit(0), W)
    yield "literal_wide", equation(lit(W), D)


def main():
    top = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "tests"
    env = {**os.environ, "PATH": f"{BIN}{os.pathsep}{os.environ['PATH']}"}
    good = [(f"r{i}", e) for i, e in enumerate(right())]
    bad = list(wrong())
    with tempfile.TemporaryDirectory() as tmp:
        source = HEAD + "".join(f"eqn {name} : {statement} := {proof}\n" for name, (statement, proof) in good + bad)
        pathlib.Path(tmp, "Numbers.lean").write_text(source)
        subprocess.run(["lean", "-o", "Numbers.olean", "Numbers.lean"], cwd=tmp, env=env, check=True)
        env["LEAN_PATH"] = tmp
        for file, names, outcome in [("right", [n for n, _ in good], "accept")] + [(n, [n], "reject") for n, _ in bad]:
            text = subprocess.run(["leanexport", "Numbers", "--", *(f"T.{n}" for n in names)],
                                  cwd=tmp, env=env, check=True, stdout=subprocess.PIPE).stdout
            dest = top / "numbers" if len(text) <= 100_000 else top / "generated" / "numbers"
            dest.mkdir(parents=True, exist_ok=True)
            (dest / f"{file}.ndjson").write_bytes(text)
            (dest / f"{file}.yaml").write_text(f"outcome: {outcome}\n")
    print(f"{len(good)} right equations and {len(bad)} wrong ones in {top}")


if __name__ == "__main__":
    main()
