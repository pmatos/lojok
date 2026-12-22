#!/usr/bin/env python3
"""Export the Lean Kernel Challenge (Stage 2) examples as lojok benchmarks.

    scripts/gen_challenge.py [PROBLEM ...]      (default: all nine)

Builds the organizers' example submission of each problem with Lean 4.37.0,
as their quick start does, and writes to tests/generated/challenge/PROBLEM/:

    main.ndjson     a proof problem's theorem and its closure
    correct.ndjson  a computation problem's proof of impl n = spec n
    GROUP-K.ndjson  `impl n = v` by Eq.refl, for case K of an official group
    base.ndjson     the closure of impl alone; GROUP-K minus base is the cost
                    of the computation, which is what the challenge ranks

The inputs n are the evaluator's public (unseeded) plan and the answers v come
from its reference implementation. The case theorems are exported without
checking them first, so a wrong answer or a slow kernel shows up in the
benchmark and not here. scripts/run_tests.py checks the verdicts and
scripts/bench_challenge.py compares the cost with the official kernel.

The challenge checkout defaults to ~/dev/lean-kernel-stage2 (LOJOK_CHALLENGE)
and the toolchain to elan's v4.37.0 (LOJOK_CHALLENGE_LEAN, a bin directory).
Work files go to build/challenge/. The three cslib-frontier problems download
the whole Mathlib cache and compile CSLib modules (13 GB in all).
"""

import argparse
import json
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPO = "https://github.com/SAIRcompetition/lean-kernel-stage2"
REV = "03d976f8317ecdd1053d91c0f0747f0571709764"
CHALLENGE = pathlib.Path(os.environ.get(
    "LOJOK_CHALLENGE", pathlib.Path.home() / "dev" / "lean-kernel-stage2"))
LEAN_BIN = pathlib.Path(os.environ.get(
    "LOJOK_CHALLENGE_LEAN",
    pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.0/bin"))
WORK = ROOT / "build" / "challenge"
DEST = ROOT / "tests" / "generated" / "challenge"
ENV = {**os.environ, "PATH": f"{LEAN_BIN}{os.pathsep}{os.environ['PATH']}"}
CORRECTNESS_TIMEOUT = 300  # the evaluator's limit for replaying a closure

# Prints the public plan of a computation problem with its reference answers.
PLAN = """
import json, sys
sys.path.insert(0, sys.argv[1])
import judge, reference_answers
sys.set_int_max_str_digits(0)
cfg = json.load(open(sys.argv[2]))
print(json.dumps([
    {"id": f"{c['group']}-{c['case']}", "n": str(c["n"]),
     "v": str(reference_answers.compute_answer(sys.argv[3], c["n"])),
     "timeout": c["limits"]["timeout_seconds"]}
    for c in judge.performance_plan(cfg, sys.argv[3])]))
"""

CASES = """import Submission
import Lean
set_option debug.skipKernelTC true
open Lean Meta in
run_meta
  let nat (n : Nat) := mkRawNatLit n
  let add (name : Name) (n : Nat) (rhs : Option Int) : MetaM Unit := do
    let lhs := mkApp (mkConst `Submission.impl) (nat n)
    let ty ← whnf (← inferType lhs)
    let rhs := match rhs with
      | none => lhs
      | some v =>
        if ty.isConstOf ``Nat then nat v.toNat
        else match v with
          | .ofNat k => mkApp (mkConst ``Int.ofNat) (nat k)
          | .negSucc k => mkApp (mkConst ``Int.negSucc) (nat k)
    addDecl <| .thmDecl {
      name, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) ty lhs rhs
      value := mkApp2 (mkConst ``Eq.refl [1]) ty rhs }
  add `Challenge.base 0 none
"""


def run(cmd, cwd, **kw):
    return subprocess.run([str(c) for c in cmd], cwd=cwd, env=ENV, check=True, **kw)


def checkout():
    if not CHALLENGE.is_dir():
        run(["git", "clone", "-q", REPO, CHALLENGE], ROOT)
        run(["git", "checkout", "-q", REV], CHALLENGE)
    head = run(["git", "rev-parse", "HEAD"], CHALLENGE, capture_output=True,
               text=True).stdout.strip()
    if head != REV:
        sys.exit(f"{CHALLENGE} is at {head}, expected {REV}")


def workspace(problem):
    """A copy of the participant package holding the example submission.
    Packages with the same pins share one set of dependencies."""
    src = CHALLENGE / "problems" / problem
    work = WORK / problem
    work.mkdir(parents=True, exist_ok=True)
    for f in src.iterdir():
        if f.is_file():
            (work / f.name).write_bytes(f.read_bytes())
    # As in the evaluator's own package: an example may use a deprecated lemma.
    lakefile = work / "lakefile.toml"
    lakefile.write_text(lakefile.read_text().replace("warningAsError = true\n", ""))
    example = CHALLENGE / "examples" / problem / "Submission.lean"
    (work / "Submission.lean").write_bytes(example.read_bytes())
    if (src / "setup.py").exists():
        manifest = json.loads((src / "lake-manifest.json").read_text())
        top = "cslib-frontier" if "cslib-frontier" in json.dumps(manifest) else "mathlib"
        shared = WORK / f"packages-{top}"
        shared.mkdir(exist_ok=True)
        (work / ".lake").mkdir(exist_ok=True)
        link = work / ".lake" / "packages"
        if not link.is_symlink():
            link.symlink_to(shared)
        run([sys.executable, "setup.py"], work)
    run(["lake", "build"], work)
    return work


def export(work, module, name, out, timeout):
    out.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(".tmp")
    with tmp.open("wb") as f:
        run(["lake", "env", "leanexport", module, "--", name], work, stdout=f)
    tmp.rename(out)
    out.with_suffix(".yaml").write_text(f"outcome: accept\ntimeout: {timeout}\n")
    print(f"{out.relative_to(ROOT)}  {out.stat().st_size / 1e6:.1f} MB", flush=True)


def generate(problem):
    work = workspace(problem)
    dest = DEST / problem
    cfg = CHALLENGE / "evaluation" / "problems" / problem / "config.json"
    if "main" in json.loads(cfg.read_text())["theorem_names"]:
        export(work, "Submission", "Submission.main", dest / "main.ndjson",
               CORRECTNESS_TIMEOUT)
        return
    export(work, "Submission", "Submission.impl_correct", dest / "correct.ndjson",
           CORRECTNESS_TIMEOUT)
    plan = json.loads(run(
        [sys.executable, "-c", PLAN, CHALLENGE / "evaluation" / "judge", cfg, problem],
        work, capture_output=True, text=True).stdout)
    source = CASES + "".join(
        f"  add `Challenge.«{c['id']}» {c['n']} (some ({c['v']}))\n" for c in plan)
    (work / "Cases.lean").write_text(source)
    olean = work / ".lake" / "build" / "lib" / "lean" / "Cases.olean"
    run(["lake", "env", "lean", "-o", olean, "Cases.lean"], work)
    export(work, "Cases", "Challenge.base", dest / "base.ndjson", CORRECTNESS_TIMEOUT)
    for c in plan:
        export(work, "Cases", f"Challenge.«{c['id']}»", dest / f"{c['id']}.ndjson",
               CORRECTNESS_TIMEOUT + c["timeout"])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("problems", nargs="*", metavar="PROBLEM")
    a = ap.parse_args()
    if not (LEAN_BIN / "leanexport").exists():
        sys.exit(f"no Lean toolchain in {LEAN_BIN}; run: elan toolchain install "
                 "leanprover/lean4:v4.37.0")
    checkout()
    known = sorted(p.name for p in (CHALLENGE / "problems").iterdir())
    for p in a.problems:
        if p not in known:
            sys.exit(f"unknown problem {p}; choose from {', '.join(known)}")
    for p in a.problems or known:
        print(f"== {p}", flush=True)
        generate(p)


if __name__ == "__main__":
    main()
