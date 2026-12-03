# lojok

lojok is a Lean 4 kernel written in Mojo. It checks declarations in
`lean4export` NDJSON and targets the verdicts of `leanchecker` v4.36.0.
It uses an evaluating checker for common declarations and a substitution
checker for the full range of rules it implements.

## Build and run

On Linux x86-64, install [uv](https://docs.astral.sh/uv/), a C toolchain,
and the GMP development library (`libgmp-dev` on Ubuntu).
`scripts/build.sh` installs the locked Mojo and MAX nightly toolchain with uv.

```sh
scripts/build.sh
MODULAR_THREAD_BUSY_WAIT_US=0 build/lojok -j 1 tests/loader/json_escaped_key.ndjson
python3 scripts/run_tests.py --jobs 2 tests/inductive tests/loader tests/parallel
```

Exit codes are `0` for accept, `1` for reject, `2` for decline, and `3`
for a checker error.

## Development

```sh
uv tool install pre-commit
pre-commit install --install-hooks
pre-commit run --all-files
```

Use Conventional Commit messages and PR titles. Changes to `main` go
through squash-merged pull requests with green checks. [AGENTS.md](AGENTS.md)
records the development rules, including the verifier checks for soundness
changes.

## Lean Kernel Arena

[The Arena configuration](arena/checker.yaml) is a draft. The local
LLVM 23 profile-guided build accepted mathlib in 365.37 billion user-space
instructions at one thread on the development machine.
[Profiling notes](docs/m7-instructions.md) describe the measurement and
[Roadmap.md](Roadmap.md) tracks Arena submission.

## License

Original lojok work is available under the [MIT license](LICENSE).
[Third-party notices](THIRD_PARTY_NOTICES.md) cover the material adapted
from Lean 4 and its Arena.
