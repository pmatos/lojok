# lojok

lojok is a Lean 4 kernel written in Mojo. It checks declarations in
`lean4export` NDJSON and targets the verdicts of `leanchecker`: v4.38.0-rc1
for export format 3.2, and v4.36.0 for format 3.1.
It uses an evaluating checker for common declarations and a substitution
checker for the full range of rules it implements.

## Build and run

On Linux x86-64, install [uv](https://docs.astral.sh/uv/), a C toolchain,
and the GMP development library (`libgmp-dev` on Ubuntu).
`scripts/build.sh` installs the locked Mojo and MAX nightly toolchain with uv.
Run it from the lojok checkout and keep the binary's path for the steps below.

```sh
scripts/build.sh
LOJOK="$PWD/build/lojok"
```

If you already have an NDJSON export, pass its path to lojok. You can try
this with a fixture from the checkout.

```sh
MODULAR_THREAD_BUSY_WAIT_US=0 build/lojok -j 1 tests/loader/json_escaped_key.ndjson
```

Exit codes are `0` for accept, `1` for reject, `2` for decline, and `3`
for a checker error.

## Verify a Lean proof

Start with a Lean theorem and its proof. Lean compiles the source to an
`.olean` module, and the bundled `leanexport` tool writes the theorem and
its dependencies to NDJSON for lojok to check. Use the same Lean version,
v4.36.0 or v4.38.0-rc1, for both steps. The example uses v4.38.0-rc1.

With [Elan](https://github.com/leanprover/elan) installed, save this example
as `Proof.lean` in a scratch directory.

```lean
theorem swapAnd (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.2, h.1⟩

#print axioms swapAnd
```

From that directory, in the same shell where you set `LOJOK`, run

```sh
elan toolchain install leanprover/lean4:v4.38.0-rc1 &&
elan run leanprover/lean4:v4.38.0-rc1 lean -o Proof.olean Proof.lean &&
LEAN_PATH="$PWD" elan run leanprover/lean4:v4.38.0-rc1 leanexport Proof -- swapAnd > proof.ndjson &&
MODULAR_THREAD_BUSY_WAIT_US=0 "$LOJOK" -j 1 proof.ndjson
```

Lean reports that `swapAnd` uses no axioms, and lojok prints `accepted`.

For a proof in an existing Lake project pinned to one of these versions, run
from the project's root. Replace `MyProject.Proof` with the module containing
your theorem and `MyNamespace.theoremName` with its fully qualified name.

```sh
lake build +MyProject.Proof &&
lake env leanexport MyProject.Proof -- MyNamespace.theoremName > proof.ndjson &&
MODULAR_THREAD_BUSY_WAIT_US=0 "$LOJOK" -j 1 proof.ndjson
```

An `accepted` verdict means the exported proof type-checks under the
axioms it uses. Check that the Lean statement says what you intend to
prove, and use `#print axioms` to review those assumptions. If the output
lists `sorryAx`, the proof or one of its dependencies is incomplete.
[Lean's proof-validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
explains how to interpret the axiom list.

## Development

```sh
uv tool install pre-commit
pre-commit install --install-hooks
pre-commit run --all-files
python3 scripts/run_tests.py --jobs 2 tests/copies tests/inductive tests/loader tests/parallel tests/prelude tests/v438
```

Use Conventional Commit messages and PR titles. Changes to `main` go
through squash-merged pull requests with green checks. [AGENTS.md](AGENTS.md)
records the development rules, including the verifier checks for soundness
changes.

## Lean Kernel Arena

[The Arena configuration](arena/checker.yaml) is ready to copy into the arena
as `checkers/lojok.yaml`, once `rev` names a commit on `main`. The LLVM 23
profile-guided build accepts the arena's mathlib export (Lean 4.38.0-rc1) at
one thread with a peak of 10.1 GB of memory. The older mathlib export (Lean
4.36.0) took 365.37 billion user-space instructions on the development machine.
[Profiling notes](docs/m7-instructions.md) describe the measurements and
[Roadmap.md](Roadmap.md) tracks Arena submission.

## License

Original lojok work is available under the [MIT license](LICENSE).
[Third-party notices](THIRD_PARTY_NOTICES.md) cover the material adapted
from Lean 4 and its Arena.
