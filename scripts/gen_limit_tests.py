#!/usr/bin/env python3
"""Write tests/limits: proofs with numbers that Lean's kernel refuses to
compute because of their size.

    scripts/gen_limit_tests.py

Lean computes an operation on closed numbers before it compares arguments, so
it rejects 2 ^ 33554432 = 2 ^ (33554431 + 1), a true statement. The expected
verdicts are those of leanchecker. Needs the elan toolchains v4.36.0 (export
format 3.1) and v4.38.0-rc1 (3.2).
"""

import os
import pathlib
import re
import subprocess
import tempfile

OUT = pathlib.Path(__file__).resolve().parent.parent / "tests" / "limits"
TOOLCHAINS = {"31": "v4.36.0", "32": "v4.38.0-rc1"}
SOURCE = """
import Lean
set_option linter.all false
set_option exponentiation.threshold 100
namespace B
open Lean Elab Command Term Meta in
/-- A theorem whose proof only the exported file's checker looks at. -/
elab "claim " n:ident " : " t:term " := " v:term : command => liftTermElabM do
  let ty ← elabType t
  let e ← elabTerm v none
  synthesizeSyntheticMVarsNoPostponing
  withOptions (fun o => o.setBool `debug.skipKernelTC true) do
    addDecl (.thmDecl {
      name := `B ++ n.getId, levelParams := [], type := ← instantiateMVars ty, value := ← instantiateMVars e })
axiom P : Nat → Prop
axiom h : ∀ n, P n
def e : Nat := 25
def first (a _ : Nat) : Nat := a
def Wrap (n : Nat) : Prop := P n
/- 2 ^ 33554432 has 4 MB, but Lean estimates 8 bytes for each factor. -/
claim same : P (2 ^ 33554432) := h (2 ^ 33554432)
claim fits : P (2 ^ 16777216) := h (2 ^ (16777215 + 1))
claim exponent : P (2 ^ 33554432) := h (2 ^ (33554431 + 1))
claim base : P (2 ^ 33554432) := h ((1 + 1) ^ 33554432)
claim nested : P (2 ^ 2 ^ 25) := h (2 ^ 2 ^ e)
claim tower : P (10 ^ 10 ^ 10) := h (10 ^ 10 ^ (9 + 1))
claim shift : P (1 <<< 1073741824) := h (1 <<< (1073741823 + 1))
claim shift_count : P (1 <<< 4294967296) := h (1 <<< (4294967295 + 1))
claim sum : P (2 ^ 33554432 + 1) := h (2 ^ 33554432 + (0 + 1))
claim plain : P (Nat.pow 2 33554432) := h (Nat.pow 2 (Nat.add 33554431 1))
claim index : Fin (2 ^ 33554432) = Fin (2 ^ (33554431 + 1)) := Eq.refl (Fin (2 ^ 33554432))
claim wrapped : Wrap (2 ^ 33554432) := h (2 ^ (33554431 + 1))
claim binder : ∀ n : Nat, P (n + 2 ^ 33554432) := fun n => h (n + 2 ^ (33554431 + 1))
claim unused : P (first 1 (2 ^ 33554432)) := h (first 1 7)
claim wrong_fits : P (2 ^ 1048576) := h (2 ^ (1048576 + 1))
claim wrong_exponent : P (2 ^ 33554432) := h (2 ^ (33554432 + 1))
claim wrong_base : P (2 ^ 33554432) := h (3 ^ 33554432)
claim wrong_shift : P (1 <<< 1073741824) := h (1 <<< (1073741824 + 1))
/- Sums of bare literals that lojok computes early. -/
claim raw : P (Nat.pow (nat_lit 2) (nat_lit 33554432)) := h (Nat.pow (nat_lit 2) (Nat.add (nat_lit 33554431) (nat_lit 1)))
claim raw_edge : P (Nat.pow (nat_lit 2) (nat_lit 16777216)) := h (Nat.pow (nat_lit 2) (Nat.add (nat_lit 16777215) (nat_lit 1)))
claim raw_literal : P (Nat.pow (nat_lit 36893488147419103232) (nat_lit 8388609)) := h (Nat.pow (nat_lit 36893488147419103232) (Nat.add (nat_lit 8388608) (nat_lit 1)))
claim raw_nested : P (Nat.pow (Nat.pow (nat_lit 2) (nat_lit 100)) (nat_lit 8388609)) := h (Nat.pow (Nat.pow (nat_lit 2) (nat_lit 100)) (Nat.add (nat_lit 8388608) (nat_lit 1)))
claim raw_shift : P (Nat.shiftLeft (nat_lit 1) (nat_lit 1073741824)) := h (Nat.shiftLeft (nat_lit 1) (Nat.add (nat_lit 1073741823) (nat_lit 1)))
claim raw_product : P (Nat.mul (Nat.shiftLeft (nat_lit 1) (nat_lit 1073741700)) (nat_lit 340282366920938463463374607431768211456)) := h (Nat.mul (Nat.shiftLeft (nat_lit 1) (Nat.add (nat_lit 1073741699) (nat_lit 1))) (nat_lit 340282366920938463463374607431768211456))
claim raw_open : ∀ n : Nat, P (Nat.pow n (nat_lit 33554432)) := fun n => h (Nat.pow n (Nat.add (nat_lit 33554431) (nat_lit 1)))
claim raw_order : P (Nat.pow (nat_lit 2) (nat_lit 33554432)) := h (Nat.pow (Nat.add (nat_lit 1) (nat_lit 1)) (nat_lit 33554432))
end B
"""


def lean(fmt, folder, *cmd):
    env = {**os.environ, "LEAN_PATH": folder}
    env.pop("LEAN_NAT_MAX_SIZE", None)
    full = ["elan", "run", f"leanprover/lean4:{TOOLCHAINS[fmt]}", *cmd]
    return subprocess.run(full, cwd=folder, env=env, capture_output=True, text=True)


def main():
    OUT.mkdir(exist_ok=True)
    for fmt in TOOLCHAINS:
        with tempfile.TemporaryDirectory() as folder:
            pathlib.Path(folder, "Limits.lean").write_text(SOURCE)
            r = lean(fmt, folder, "lean", "-o", "Limits.olean", "Limits.lean")
            if r.returncode:
                raise SystemExit(r.stdout + r.stderr)
            for name in re.findall(r"^claim (\w+)", SOURCE, re.M):
                r = lean(fmt, folder, "leanexport", "Limits", "--", "B." + name)
                r.check_returncode()
                path = OUT / f"{name}_{fmt}.ndjson"
                path.write_text(r.stdout)
                r = lean(fmt, folder, "leanchecker", "--from-export", str(path))
                why = re.search(r"\(kernel\) (.*)", r.stdout + r.stderr)
                if (r.returncode != 0) != bool(why):
                    raise SystemExit(f"{path.name}: {r.stdout}{r.stderr}")
                outcome = f"reject\n# Lean: {why[1]}\n" if why else "accept\n"
                path.with_suffix(".yaml").write_text("outcome: " + outcome)


if __name__ == "__main__":
    main()
