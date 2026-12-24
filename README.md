# lojok

lojok is a second kernel for Lean 4, written in Mojo. Lean exports your theorem
with everything it depends on, and lojok checks all of it again, so that you
need not rely on Lean's own kernel alone. It checks all of mathlib in the
[Lean Kernel Arena](https://arena.lean-lang.org).

## What you need

- **Linux on x86-64**, with glibc 2.35 or newer and the libstdc++ of GCC 12 or
  newer. Ubuntu 22.04 and 24.04, Debian 12 and Fedora 43 are tested. RHEL 9 and
  its relatives are too old. There is no macOS or Windows version; WSL 2 should
  work, but is not tested.
- **git, a C toolchain and [uv](https://docs.astral.sh/uv/)** to build it. On
  Ubuntu or Debian, `sudo apt install git build-essential` covers the first two.
- **Lean 4.35.0 to 4.38.0-rc2**, installed with
  [elan](https://github.com/leanprover/elan). Your project picks the version.
- **Memory**: the mathlib theorem below takes 1.7 GB, all of mathlib 8.7 GB.
- **Disk**: about 550 MB for the Mojo toolchain, inside the checkout.

## Build it

```sh
git clone https://github.com/pmatos/lojok
cd lojok
scripts/build.sh
build/lojok tests/loader/json_escaped_key.ndjson
```

The build takes a minute or two and fetches the pinned Mojo toolchain the first
time. The last command checks a small file from the tests and prints `accepted`.

Mojo's compiler reports usage to Modular, its maker. `export
MODULAR_TELEMETRY_ENABLED=false` before the build turns that off. lojok itself
never uses the network.

## Check your proof

Go to the root of your Lean project and name the module and the theorem. Use
the theorem's full name, with its namespace, and the path of your lojok
checkout:

```sh
cd ~/my-project
~/lojok/scripts/check_proof.py MyProject.Proof MyNamespace.theoremName
```

A theorem of mathlib, run from a mathlib checkout with its cache, gives

```text
$ ~/lojok/scripts/check_proof.py Mathlib.Data.Nat.Prime.Infinite Nat.exists_infinite_primes
Lean 4.38.0-rc2, 3653 declarations, axioms: Classical.choice, Quot.sound, propext
accepted
```

The script builds the module, exports the theorem and runs lojok on the export.

**No project?** A single file works too. Save this as `Proof.lean`

```lean
theorem swapAnd (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.2, h.1⟩
```

and run `~/lojok/scripts/check_proof.py Proof.lean swapAnd`. If elan says that
no default toolchain is configured, run `elan default stable` first.

## What the answer means

| lojok prints | Exit code | Meaning |
|---|---|---|
| `accepted` | 0 | Every declaration in the export type-checks. |
| `rejected: ...` | 1 | A declaration is wrong, or the file is malformed. |
| `declined: ...` | 2 | lojok can't tell, for example for an export format newer than 3.2. |
| `error: ...` | 3 | Something else went wrong, such as a missing file. |

`accepted` is about the proof, not about what it proves. Three things are left
to you:

- **The statement.** Check that it says what you mean.
- **The axioms.** The script lists them. `propext`, `Classical.choice` and
  `Quot.sound` are the usual ones of Lean. If it lists `sorryAx`, the proof is
  incomplete, and the script says so and exits with 1.
- **The source file.** lojok checks what Lean compiled, not the text you wrote.
  [Lean's guide to validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
  explains what else can go wrong.

If lojok rejects a proof that Lean accepts, or the other way round, please
[open an issue](https://github.com/pmatos/lojok/issues) with the export; the
script writes it to a file with `--keep export.ndjson`.

## Lean versions

Exports of Lean 4.38 (format 3.2) are checked by the rules of its kernel,
v4.38.0-rc1, which rc2 did not change. Exports of Lean 4.35 to 4.37 (format 3.1)
are checked by the rules of v4.36.0. The kernel of 4.37 differs from that in a
few corner cases, listed in
[docs/lean-kernel-challenge.md](docs/lean-kernel-challenge.md).

Lean before 4.35 does not come with `leanexport`. Build
[lean4export](https://github.com/leanprover/lean4export) for your version and
give its output to lojok. lojok is not tested with those versions.

## Run it by hand

lojok reads the NDJSON that `leanexport` and `lean4export` write. In a project:

```sh
lake build +MyProject.Proof
lake env leanexport MyProject.Proof -- MyNamespace.theoremName > proof.ndjson
~/lojok/build/lojok proof.ndjson
```

If `leanexport` prints `PANIC ... not found in environment`, the name is wrong.
It still writes a file, with nothing to check in it, and lojok accepts that
file. The script above catches this.

Without `-- name`, `leanexport` writes the whole module and all that it
imports. `-j 8` checks such a large export with 8 threads.
`MODULAR_THREAD_BUSY_WAIT_US=0` saves some processor time at the start, which
only matters for measurements.

## Development

```sh
uv tool install pre-commit
pre-commit install --install-hooks
pre-commit run --all-files
python3 scripts/run_tests.py --jobs 2 tests/copies tests/inductive tests/loader tests/numbers tests/opaque tests/parallel tests/prelude tests/v438
```

Use Conventional Commit messages and PR titles. Changes to `main` go
through squash-merged pull requests with green checks. [AGENTS.md](AGENTS.md)
records the development rules, including the verifier checks for soundness
changes.

`scripts/package.sh VERSION` packs a prebuilt lojok that needs no Mojo
toolchain. It takes LLVM 23 and an x86-64 processor with AVX2.

## Lean Kernel Arena

[The Arena configuration](arena/checker.yaml) is ready to copy into the arena
as `checkers/lojok.yaml`, once `rev` names a commit on `main`. The LLVM 23
profile-guided build accepts the arena's mathlib export (Lean 4.38.0-rc1) at
one thread with a peak of 8.7 GiB of memory. The older mathlib export (Lean
4.36.0) took 365.37 billion user-space instructions on the development machine.
[Profiling notes](docs/m7-instructions.md) describe the measurements and
[Roadmap.md](Roadmap.md) tracks Arena submission.

## License

Original lojok work is available under the [MIT license](LICENSE).
[Third-party notices](THIRD_PARTY_NOTICES.md) cover the material adapted
from Lean 4 and its Arena.
