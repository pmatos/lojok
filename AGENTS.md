# lojok

**lojok** (Lean + mOJO + Kernel) is a Lean 4 kernel written in Mojo. It reads
`lean4export` NDJSON and checks that every declaration is well-typed. The
repository directory is `mojok`; the project, binary and docs are called lojok.
Use `pmatos/lojok` for GitHub operations.

Goal: the expected verdict on every
[Lean Kernel Arena](https://arena.lean-lang.org) test, and the verdict of
`leanchecker` on its `either` tests (v4.38.0-rc1 for export format 3.2,
v4.36.0 for format 3.1), at a lower instruction
count on mathlib than any other checker. See [Roadmap.md](Roadmap.md) for
milestones and the definition of parity.

## Impossible is nothing

That is our mantra. We are ambitious: we do not shy away from large amounts of
work, and we set out to achieve what looks impossible. In practice:

- Ambition means completing the agreed scope. Finish everything the ticket
  asks for. File additional work separately and obtain the human's ruling
  before widening the ticket.
- Size is never a reason to cut scope. Never call a task "too large", and never
  take "the simple road" when it gives up part of the goal.
- Large work gets a plan, not a smaller target. Break it into issues and a
  sequence of reviewable PRs, then deliver all of them.
- No stubs, placeholder implementations or "out of scope for now" to make work
  look finished. Anything left is tracked in an issue that says what remains.
- A real blocker is a contradiction in the spec, a missing direction call, or
  a technical limit you have evidence for. Name it, with what would unblock
  it. Effort is never a blocker.
- Ambition does not relax rigour: every change still passes every check below.

## Key documents

| File | Contents |
|---|---|
| [Roadmap.md](Roadmap.md) | Plan, milestones, exit criteria, open decisions |
| [docs/prior-art.md](docs/prior-art.md) | How the fastest arena kernels work |
| [docs/lessons-from-vow.md](docs/lessons-from-vow.md) | What the Vow kernel taught us; read before touching whnf, def-eq or caches |
| [docs/m1-loader.md](docs/m1-loader.md) | Loader design, malformed-input rules, measurements |
| [docs/m2-kernel.md](docs/m2-kernel.md) | Type checker: replay rules, the three outcomes, failure rules |
| [docs/m3-inductive.md](docs/m3-inductive.md) | Inductive blocks and the quotient as replay checks them, literal reduction, D3 |
| [docs/m4-parity.md](docs/m4-parity.md) | Parity on every non-corpus test, the cache-verification modes, the substitution memo |
| [docs/m5-scale.md](docs/m5-scale.md) | Speed tiers 1 and 2 on every corpus, allocation work, fresh cache verification |
| [docs/m6-parallel.md](docs/m6-parallel.md) | Parallel checking: the block frontier, cancellation, worker stores, D4 |
| [docs/m7-instructions.md](docs/m7-instructions.md) | The fast engine, mathlib instruction counts against nano-lean, PGO, open decisions |
| [docs/m8-hunting.md](docs/m8-hunting.md) | Looking for wrong verdicts every night: the nets, what to do with a finding, differences that stay |
| [docs/lean-kernel-challenge.md](docs/lean-kernel-challenge.md) | The Lean Kernel Challenge problems as benchmarks, and how the 4.37.0 kernel differs from 4.36.0 |
| `scripts/arena_baseline.py` | Prints the current arena numbers we compete against |

## How the arena scores us

- Ranking order: bad tests accepted, then good tests rejected, then **mathlib instruction count** (user space, all threads summed), then declines.
- Wall time only matters for the per-test timeouts. Threads lower wall time but add instructions, so they never help the ranking.
- Runners have 8 vCPUs, 16 GB RAM and no GPU.
- Exit codes: `0` accept, `1` reject, `2` decline, anything else is an error. Resource exhaustion must exit `3`, never `1`.

## Soundness rules

These are not negotiable. A false accept is the worst possible outcome.

- The behavioural reference is the kernel source (`src/kernel/`) of `leanprover/lean4`, at a tag chosen by the export's `meta.format.version`: `v4.38.0-rc1` for 3.2 (`Store.v438`), `v4.36.0` for 3.1 or a file without a version. A newer format is declined. The two kernels differ in many places, so a change to a shared path needs the verdict of both. Follow the "Rules for matching the reference's verdicts" in [docs/prior-art.md](docs/prior-art.md).
- When in doubt, decline (exit 2). Never reject a declaration that you merely failed to check.
- Before changing whnf, def-eq, inductive or cache code, get the official verdict with `leanchecker --from-export FILE` from the pinned toolchain (`elan toolchain install leanprover/lean4:v4.38.0-rc1`, and `v4.36.0` for format 3.1). `scripts/diff_oracle.py` picks the right one for each file.
- Every cache needs a verify mode that recomputes each hit without the cache and counts mismatches. Mismatches must be zero over all of `tests/` and the large corpora. On the corpora use `--verify-fresh 1` (recomputation against empty caches) together with `--verify-shallow 1`, and on `tests/` also `--verify-caches` (recomputation without caches). Where a fresh run cannot finish (reachability, a few mathlib declarations), add `--verify-budget 10000` and report the abandoned count. With `-j N` the verify modes run on N checker threads; `LOJOK_SHARD=K/N` can still split a run across processes. Each mode misses a kind of bug that another finds; see [docs/m4-parity.md](docs/m4-parity.md) and [docs/m5-scale.md](docs/m5-scale.md).
- Every soundness change runs the full reject suite. A false accept only shows up on input that must be rejected.
- Treat the input as untrusted. Bounds-check every id, count and offset.
- A wrong digit in `lojok/nat.mojo`, `lojok/bignum.mojo` or `lojok/transform.mojo` can prove anything. Run `scripts/test_nat.py` after every change there, and with several `--seed`s after a change to an algorithm.
- Do not add native reduction for anything the official kernel does not accelerate. The official kernel accelerates only Nat, String and ByteArray literals.
- Never trust a constant by its name alone. lojok uses literals and native operations only when the file's own definitions justify them, and so deliberately rejects some files that `leanchecker` accepts. See "Trusted names" in [docs/m3-inductive.md](docs/m3-inductive.md).

## Parallelism rules

- The verdict is the first failing declaration in file order. It must not depend on the thread count or on scheduling.
- With `-j N` one thread reads the file, as with `-j 1`; `LOJOK_READ=threads` or `--chunk` makes N threads read it, and anything irregular there starts the reading again on one thread.
- A file with 65,536 items or more is checked in the order of names (`lojok/order.mojo`), in which every item comes after all it uses: at `-j 1` one after the other, at `-j N` by N processes that each take runs of neighbours and go forward only (`_check_forked` in `lojok/check.mojo`). `find_const` finds no declaration whose place in the order has not come yet, whatever the order says. Other files are checked in file order, at `-j N` by threads. If anything does not pass, lojok starts again in file order, so the verdict and the message are always those of file order.
- Cached facts flow only forward: a cache entry made while checking an item may only serve items that are checked after it, or that item itself.
- The shared environment is immutable once published. Mutable state is per worker. The one exception is `LOJOK_SHARE=1`: more than four processes then build one set of values together. A record there is published whole and never changes, and what a checker finds out about a value carries the run that found it, so that the rule above holds for it ([docs/m6-parallel.md](docs/m6-parallel.md), "One set of values"). Anything new that processes share has to say how it keeps that rule.
- `ulimit -s` only sets the main thread's stack. Worker threads need an explicit stack size.
- Every parallel feature has a `-j 1` mode, and CI compares verdicts between `-j 1` and `-j N`.

## Toolchain

- Use the pinned Mojo nightly: `mojo==1.3.0.dev2026112105` and `max==26.8.0.dev2026112105`, installed into the project venv with `uv`. `parallelize` lives in `max.algorithm`, which is why `max` is needed.
- The nightly wheels come from `https://whl.modular.com/nightly/simple`. That index must take priority over PyPI for `mojo` and `max`, because PyPI only has releases:

  ```sh
  uv pip install --index-url https://pypi.org/simple \
      --extra-index-url https://whl.modular.com/nightly/simple \
      mojo==1.3.0.dev2026112105 max==26.8.0.dev2026112105
  ```

- The wheels need glibc 2.34 or newer (`manylinux_2_34`). The arena's Ubuntu 22.04 runner has 2.35.
- Bump the pinned nightly on purpose, never implicitly, and re-run the full suite after a bump.
- Do not use `~/.local/bin/mojo`. It is a private source build of Mojo whose language and library differ from the published release, and the arena cannot install it.
- Load the `mojo-syntax` skill before writing Mojo. Pretrained Mojo knowledge is out of date: no `fn`, no `alias`, no `let`, `std.` import prefixes, closures with capture lists.
- The arena builds the checker in the same job that runs it, so tuning for the build machine's CPU is allowed (gruszka does this). Confirm it in the M0 clean-room build.

## Commands

```sh
scripts/build.sh                    # build/lojok from main.mojo; MOJO_WARNINGS=1 shows the compiler's warnings
scripts/check_proof.py MODULE NAME...  # build, export and check a theorem; for users, run in their Lean project
scripts/package.sh [VERSION]        # dist/lojok-VERSION-linux-x86_64.tar.gz: PGO build with Modular's runtime libraries
scripts/fetch_tests.sh              # arena tarball -> tests/arena/{good,bad}
scripts/run_tests.py [--perf] [DIR] # verdicts vs expected outcomes (default: tests/), with arena timeouts; tests/must_decide.txt must not decline
build/lojok --verify-caches FILE    # recompute every cache hit; exits 3 on a mismatch
build/lojok --verify-sample N --verify-budget STEPS FILE  # every Nth hit, abandoned past STEPS steps
build/lojok --verify-shallow N FILE # every Nth hit, recomputed one level deep
build/lojok --verify-fresh N FILE   # every Nth hit, recomputed against empty caches
build/lojok --trace FILE            # print each declaration as it is checked
build/lojok --only NAME FILE        # check one declaration (and the quotient)
LOJOK_KEEP_GOING=1 build/lojok FILE # report every failing declaration, not just the first
LOJOK_BLOCKS_ONLY=1 build/lojok FILE # check only inductive blocks and the quotient
LOJOK_SHARD=K/N build/lojok FILE   # blocks, the quotient, and declarations whose index is K mod N
scripts/pgo.sh build [OUT]          # profile-guided build for this processor, AVX-512 or x86-64-v3 (arena-build.sh does this)
scripts/pgo-train.sh                # retrain the profiles in pgo/ with nixpkgs' LLVM 23 (D7), in Docker
KEEP=1 scripts/pgo-train.sh         # the same, but unchanged functions keep their counts: `-j 1` then stays where it was
build/lojok --prelude-digests FILE  # digests of the file's native operations
scripts/test_nat.py                 # big-number arithmetic vs Python's integers
scripts/prelude_table.py            # add the digests of Lean releases to lojok/prelude_table.mojo
scripts/gen_prelude_tests.py        # rewrite tests/prelude
scripts/gen_limit_tests.py          # rewrite tests/limits
scripts/gen_order_tests.py tests/order  # rewrite tests/order
scripts/check_fixtures.sh           # what CI runs: tracked fixtures, and the cache tests with every hit recomputed
scripts/gen_key_tests.py tests/keys  # rewrite tests/keys
scripts/gen_reuse_tests.py tests/reuse  # rewrite tests/reuse
scripts/gen_number_tests.py         # rewrite tests/numbers, proofs by computation on 64 and 128 bit numbers
scripts/gen_block_tests.py tests/blocks      # inductive blocks and quotients
scripts/gen_recursor_tests.py tests/recursors # types of rare forms with their recursors, one place wrong
scripts/gen_compare_tests.py tests/compare   # comparisons and type inference
scripts/gen_level_tests.py tests/levels       # universe levels that differ for few values
scripts/gen_reader_tests.py tests/reader     # damaged lines; --all DIR writes some thousands to compare with leanchecker
scripts/gen_v436_tests.py tests/v436         # copies of tests/blocks and tests/compare in format 3.1
LOJOK_X_HASH=6 LOJOK_X_SESSION=6 build/lojok --verify-shallow 1 FILE # record hashes of 6 bits, a new session for each declaration
MOJO_FLAGS="-D LOJOK_SMALL=13" scripts/build.sh build/lojok-small # tiny lossy caches, for --verify-shallow 1
scripts/diff_oracle.py PATH...      # verdicts vs leanchecker for the file's format (cached)
scripts/gen_challenge.py [PROBLEM...]    # Lean Kernel Challenge examples -> tests/generated/challenge
scripts/bench_challenge.py [PROBLEM...]  # their cost in lojok and in leanchecker v4.37.0
scripts/compare_jobs.py [PATH...]   # -j 1 vs -j N verdicts, dumps and --stats counts, tiny chunks included
scripts/compare_orders.py [PATH...] # the order of names vs file order: verdicts and messages
LOJOK_ORDER=file build/lojok FILE   # check in file order; `names` forces the order of names on small files
LOJOK_READ=threads build/lojok -j N FILE  # read with N threads too: faster, more instructions (docs/m6-parallel.md, "One reader")
LOJOK_SHARE=1 build/lojok -j 8 FILE # more than four processes build one set of values; off by default (docs/m6-parallel.md, "One set of values")
scripts/hunt.py --seconds 60 --seed N  # new files on which lojok and Lean disagree, cut down; docs/m8-hunting.md
scripts/hunt_proofs.py --seconds 60 # the same with changed theorems of Lean's library
scripts/hunt_arena.py               # the arena's small tests as they are today, open pull requests included
scripts/ref_loader.py FILE          # independent Python loader; diff with `lojok --dump`
scripts/cleanroom.sh [ARENA_REV]    # build HEAD in Ubuntu 22.04 + the arena's nix shell
scripts/arena_baseline.py           # the arena numbers we compete against
```

## Runtime facts (from the M0 spikes, docs/m0-spikes.md)

- Every Mojo `main()` starts the runtime's worker pool. Run with `MODULAR_THREAD_BUSY_WAIT_US=0`, or idle workers spin and add about 16 M instructions at startup.
- `max.algorithm.parallelize` workers have small fixed stacks. lojok uses its own pthread pool, created through `external_call` with `abi("C")` worker functions and an explicit stack size. Rechecked on 2026-12-22 with the pinned nightly: `parallelize` still crashes between 30k and 40k frames, and Mojo's library cannot start a thread with a given stack size.
- lojok is pure Mojo: the pthread calls in `lojok/threads.mojo` are its only calls into C, and it links no C library of its own. Do not add others. Linux system calls go through `lojok/syscall.mojo`.
- Inside the arena's nix shell the binary links against nix's glibc loader. `scripts/build.sh` adds the RPATH it needs; keep that logic when changing the build.
- For the nightly's stdlib API, read `Mojo/stdlib/std/` in `github.com/modular/modular` at a commit from the nightly's date. Older local sources differ.

## Testing and measurement

- The arena tarball (`lean-arena-tests.tar.gz` on the arena site) has 225 small tests under `good/` and `bad/`. It holds only one corner-case test and none of the large corpora. Generate the rest with the arena's `lka.py build-test`. Our own fixtures go under `tests/`.
- The large corpora (`init`, `std`, `mathlib`, ...) are regenerated with `lean4export` and are never committed.
- Measure instructions with `perf stat -e instructions:u`. `perf record` is not permitted here; profile with callgrind on a build made with `MOJO_FLAGS="--target-cpu x86-64-v3 --debug-level line-tables" scripts/build.sh OUT` (valgrind rejects the AVX-512 code of a native build). Also record wall time, CPU time and max RSS with `/usr/bin/time -v`.
- The runner has 16 GB of RAM and no address-space cap. Do not cap address space (`ulimit -v`): mapping mathlib and reserving id ranges need far more address space than RAM. `scripts/run_tests.py` records peak RSS instead; the target is under 24 GB on mathlib (decision D6), but the runner itself has only 16 GB.
- Optimise by measure, change, re-measure. Report the delta after each change.
- Never compare timings of a run that skipped ahead to a declaration with a full run. Caches start cold in the first.

## Workflow

- Install the local hooks with `pre-commit install --install-hooks` after
  cloning. The hooks check staged changes and Conventional Commit messages.
  Run `pre-commit run --all-files` for the same build and tracked fixture
  checks as CI.
- Start work from up-to-date `main` on a topic branch. Use Conventional
  Commits for commits and PR titles, in the form `type(scope)!: summary`.
  The scope and breaking-change marker are optional. Write a short,
  imperative summary. Commit, push or open PRs only when asked.
- Changes reach `main` through squash-merged pull requests after
  `pre-commit` and `PR title` pass. The PR title becomes the squash commit
  message. The ruleset also blocks direct pushes, force pushes and deletion
  of `main`.
- Issues, PRs or comments on repositories the user does not own (for example `leanprover/lean-kernel-arena`) need explicit permission first. Registering lojok will need an arena PR that adds `mojo` to the language list.
- Use comments sparingly. Only comment complex code.
