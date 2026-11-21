# lojok roadmap

## Goal

Build a Lean 4 kernel in Mojo that:

1. gives the same verdict as `official-nightly` on every arena test, and
2. checks mathlib with fewer instructions than any other arena checker, using
   threads to keep wall time low.

## The arena today

Snapshot of 2026-11-21 (arena commit `dbb57ce5`). Regenerate with
`scripts/arena_baseline.py`.

### Scoring

The leaderboard sorts by bad tests accepted, then good tests rejected, then
**mathlib instruction count**, then declines. Instructions are counted in user
space and summed over all threads. Threads therefore lower wall time but never
lower the ranking metric. Each test also has a wall-clock timeout, derived from
the official checker's time (mathlib 5680 s, init 500 s).

Runners have 8 vCPUs, 16 GB RAM and no GPU.

### Numbers to beat

Instruction counts are in billions; wall times in seconds.

| Test | official-nightly | nano-lean | gruszka | sokonanoda |
|---|---:|---:|---:|---:|
| init | 326 G / 50 s | 24 G / 2.8 s | 25 G / 1.2 s | 29 G / 3.0 s |
| std | 538 G / 81 s | 40 G / 4.7 s | 40 G / 2.0 s | 49 G / 5.0 s |
| cslib | 2800 G / 525 s | 142 G / 18 s | 164 G / 9.9 s | 191 G / 21 s |
| mathlib | 9816 G / 2575 s | **395 G** / 50 s | 460 G / **26 s** | 528 G / 54 s |
| grind-ring-5 | 10.5 G / 1.5 s | 1.3 G / 0.3 s | 1.5 G / 0.2 s | 1.6 G / 0.4 s |

nano-lean leads on instructions and gruszka leads on wall time. Both use four
threads. gruszka peaks at 2.6 GB on mathlib, nano-lean at 5.4 GB.

### Correctness bar

The suite has 265 tests: 141 tutorial, 44 perf, 31 corner-case, 30 bug
regressions, 10 other and 9 real-world corpora. `official-nightly` gets all
235 accept/reject tests right, with no declines, timeouts or errors. The 30
`outcome: either` tests are listed by `scripts/arena_baseline.py`.

## Definition of done

**Required:** every accept/reject test is correct, with no decline, timeout or
error, and no verdict changes with the thread count.

**Parity (required, per D1):** on every `either` test we give the same verdict as
`official-nightly`. No fast kernel does this today. On the 30 `either` tests,
the number that disagree with nightly is:

| Checker | Disagreements |
|---|---:|
| nano-lean | 12 |
| sokonanoda | 12 |
| official v4.35.0 | 9 |
| gruszka | 7 |
| pestka | 7 |

Most disagreements are eta rules (unit-like structures, `eta-ctor`, structure
eta on recursor majors) that changed in the kernel after v4.35.0. Nightly may
change again, so the parity target is pinned to a nightly tag. See decision D1.

**Speed tiers**, each a milestone of its own:

1. Within every timeout, single-threaded.
2. Fewer instructions than `official-nightly` on every corpus.
3. Fewer instructions than every other checker on mathlib (under 395 G today), and a lower mathlib wall time than every other checker (under 26 s today). See decision D0.

**Memory:** under 8 GB peak on mathlib, half the runner's RAM.

## Architecture (provisional)

The details depend on M0 measurements and on [docs/prior-art.md](docs/prior-art.md).

This follows the pattern shared by the three instruction leaders. See
[docs/prior-art.md](docs/prior-art.md) for sources.

- **Loader.**
  - `mmap` the input and parse it with a scanner specialised for lean4export line shapes. It compares 8-byte words and parses 8 digits at a time.
  - A strict general-JSON fallback handles keys in any order and sparse or out-of-order ids.
  - Parallel parsing is used only if it pays for its extra instructions.
  - A walk back from the last expression finds proof-private subterms. These stay unparsed byte ranges until their theorem is checked.
- **Term store.**
  - Columnar nodes indexed by 32-bit id in one reserved address range, so reading a term is one load.
  - Each node caches its hash, loose-bvar range, used-bvar mask and flags.
  - Binder names do not affect identity.
  - Names carry their declaration index and a primitive tag, so lookups do not hash.
  - The store is read-only during checking.
- **Checker.** Two engines over the same term store:
  - A **reference engine** follows the official kernel's substitution algorithm closely. It checks inductives, recursors and quotients, and is the oracle when differential-testing the fast engine.
  - A **fast engine** does whnf, inference and conversion by NbE over hash-consed values and environments, with trimmed closures and inline memo slots. It applies the "what not to compute" rules: unread arguments, untaken `casesOn` branches, Prop argument positions, budgeted refutation and a failed-pair cache.
  - Both use the same Nat (bignum) and String literal extensions, with nightly's exact reduction rules and guards.
- **Parallelism.**
  - Every declaration is checked against the declarations before it in the file, so workers never wait for each other.
  - Each worker keeps a session of caches that only moves forward in file order. Shared facts carry the index of the declaration that produced them.
  - Work is handed out in contiguous chunks grouped for cache locality, and idle workers steal.
  - The verdict is deterministic: the first failure in file order.
- **Memory.** Bump arenas per worker, reset between sessions. Bounded direct-mapped caches cleared by bumping an epoch. Pages go back to the OS with `madvise`. No teardown at exit.

## Milestones

Each milestone ends with its exit criteria met and measured.

### M0: Toolchain, harness and feasibility

- uv-managed project with the pinned nightly `mojo==1.3.0.dev2026112105` and `max==26.8.0.dev2026112105` (see CLAUDE.md for the index setup); `scripts/build.sh` produces the `lojok` binary.
- A clean-room build that mirrors the arena: Ubuntu 22.04 inside the arena's `nix develop` shell, no sudo. Exit: the binary builds and runs there.
- Test harness: fetch the arena tarball (225 small tests), and generate the corner-case tests and large corpora with the arena's `lka.py build-test`. Run every test with outcome checking and write a summary table.
- Oracle: install `leanprover/lean4:nightly-2026-11-14` and a differential runner that compares our verdicts with its `leanchecker --from-export` on any NDJSON.
- Spikes, each with a short written result:
  - `mmap` and `madvise` through FFI;
  - a worker pool with an explicit thread stack size;
  - arbitrary-precision Nat, either our own limbs or libgmp through FFI if the runner has it;
  - per-process instruction counting with `perf` (needs `perf` installed locally);
  - startup cost of a Mojo binary. First reading (2026-11-21): a program that only prints costs about 27 M user-space instructions on the pinned nightly (23.5 M on release 1.2.0), against 0.2 M for the same program in C. A `parallelize` over 8 workers adds about 1.5 M. This is noise on mathlib but about 15% of the leaders' whole budget on `init-prelude` (160 M). Find where it goes (likely runtime initialisation in the shared libraries) and whether a build option avoids it;
  - instruction cost of an idle `max.algorithm` worker pool, since spinning workers would inflate the ranked metric, and whether its thread stack size can be set. If either fails, use our own pthread pool through FFI.
- Exit: an empty checker that parses arguments, reads the file and exits 2 builds in the clean room, and the harness reports a decline for every test.

### M1: Loader and term store

- NDJSON loader for the record types of lean4export 3.1.0: names, levels, expressions, `axiom`, `def`, `thm`, `opaque`, `quot`, `inductive`. It has a fast positional scanner and a strict fallback. Measure whether parallel parsing pays for its instructions.
- Interning, hash-consing and cached node metadata.
- Lazy proof bodies.
- Exit: loads mathlib (5.9 GB) correctly. Load time and memory are recorded, and the loader is fast enough to fit inside speed tier 3.

### M2: Core type theory

- Levels: normalisation, equivalence and `≤` as in the official kernel.
- `infer`, `whnf` (beta, delta, zeta, projection) and def-eq with lazy delta reduction.
- Declaration checks for axioms, definitions, theorems and opaques, with duplicate and universe-parameter checks.
- Exit: the tutorial tests up to inductive types pass.

### M3: Inductives and the rest of the theory

- Inductive families, mutual and nested inductives, positivity, universe constraints, recursor generation and comparison with the exported recursor, iota, K-like reduction.
- Quotients, projections, structure eta, unit-like eta, proof irrelevance.
- Nat and String literal extensions with every official Nat operation in bignum arithmetic.
- Exit: all of `tutorial/`, `bugs/` and `other/` pass.

### M4: Parity

- All `corner-cases/` give official-nightly's verdict.
- All `perf/` tests pass within their timeouts, single-threaded.
- `init-prelude` and `init` accept.
- Exit: every test except the seven corpora left for M5 matches official-nightly on a local run, within its timeout.

### M5: Scale

- `std`, `cedar`, `cslib`, `con-leche`, `reachability`, `navier-stokes-euler` and `mathlib` accept single-threaded within their timeouts and under 8 GB.
- Exit: speed tier 1 and 2 on every corpus.

### M6: Parallel checking

This milestone builds engine-agnostic infrastructure. The NbE engine in M7 plugs into the same sessions.

- Worker pool, file-order partitioning, work stealing, per-worker arenas and caches, and forward-only sharing of facts.
- Exit: identical verdicts for `-j 1`, `-j 4` and `-j 8` on the whole suite; mathlib wall time and instruction overhead of threading recorded.

### M7: Instruction count

- Build the NbE fast engine and move whnf, inference and conversion onto it one feature at a time. Each step is differentially tested against the reference engine over the whole suite and the corpora.
- Add the "what not to compute" rules and the cache-locality scheduling from [docs/prior-art.md](docs/prior-art.md), one at a time, each with before and after instruction counts and a verify mode.
- Profile-guided work on the loader and hashing.
- Exit: speed tier 3.

### M8: Arena submission

- A `checkers/lojok.yaml` that builds in the arena's environment, plus an arena PR that adds `mojo` to the language list and a logo.
- Both PRs need the user's explicit go-ahead.

## GPU research track

The arena runners have no GPU, so GPU work cannot change our arena numbers.
Kernel checking is also branchy pointer-chasing, which suits CPUs. This track
is optional and starts only after M5.

Candidates, in order of plausibility:

1. Parsing and hashing the NDJSON stream on the GPU, for machines that have one.
2. Batched checks of independent leaf obligations, such as level comparisons or closed Nat arithmetic.

Stop condition: drop the track unless a prototype beats the multithreaded CPU
path on this machine's Radeon 890M by a clear margin on a real corpus.

## Open decisions

D3, D4 and D5 are settled by measurement, not by preference (decided 2026-11-21). Each candidate is timed on a real corpus, and the one with fewer mathlib instructions and lower wall time wins (D0). If the two disagree, instructions come first, because they decide the arena rank, unless the instruction difference is within measurement noise. Record each result and its numbers in this table.

| # | Question | Recommendation |
|---|---|---|
| D0 | What does "fastest" mean: arena rank (mathlib instructions, where threads cannot help), wall time (where threads help), or both? | **Decided 2026-11-21: both.** Instructions decide the rank. Wall time is what users feel and where threads and Mojo help. Report both for every measurement. |
| D1 | Must `either` tests match official-nightly, or is any verdict fine? | **Decided 2026-11-21: match nightly**, pinned to one nightly tag (now `nightly-2026-11-14`) and re-checked whenever the arena bumps it. No other fast kernel does this. |
| D2 | Reduction engine: official substitution algorithm, NbE, or both? | Both. Build the reference engine first (M2–M4) for parity and as a test oracle. Then build the NbE engine (M7) and switch to it one feature at a time, with differential testing. All three instruction leaders use NbE. pestka, which substitutes, needs about 3× gruszka's instructions, though the two also differ in language and caching. |
| D3 | Bignum: own implementation or libgmp through FFI? | Settle by measurement in M0, using the D0 criterion. libgmp is only an option if the arena build environment provides it. |
| D4 | Default thread count for the arena entry | Settle by measurement in M6, using the D0 criterion. Start at 4, like the other leaders. |
| D5 | Pre-pack the input into a binary form (as gruszka does with Susz) or load NDJSON directly? | Settle by measurement in M1, using the D0 criterion. Start with direct loading, since packing counts toward the measured run. |
