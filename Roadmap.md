# lojok roadmap

## Goal

Build a Lean 4 kernel in Mojo that:

1. gives the expected verdict on every accept/reject arena test, and the verdict of
   `leanchecker` on every `outcome: either` test (v4.38.0-rc1 for export format
   3.2, v4.36.0 for 3.1), and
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

### Update of 2026-12-21

At arena commit `54aba96` the exports of init, std, mathlib, cslib and nearly
all small tests come from Lean 4.38.0-rc1 in export format 3.2. The corpora
cedar, con-leche, navier-stokes-euler and reachability stay on format 3.1. On
the new mathlib export the leaders that accept no bad test are lean-jl (250 G), hyperlean (262 G),
diesis (324 G), slean (326 G), nano-lean (333 G) and rpylean (371 G).
lojok's 365 G was measured on the Lean 4.36 export, so it does not compare
with these.

## Definition of done

**Required:** every accept/reject test is correct, with no decline, timeout or
error, and no verdict changes with the thread count.

**Parity (required, per D1):** on every `either` test we give the verdict of
the `leanchecker` of the Lean release that defines the export's format:
v4.38.0-rc1 for format 3.2 and v4.36.0 for 3.1 (only v4.36.0 until 2026-12-22,
when the arena had moved to 3.2). Where the reference does not terminate,
lojok must not give a verdict
either. Until 2026-11-26 the target was `official-nightly`. On the 30
`either` tests, the number that disagree with nightly is:

| Checker | Disagreements |
|---|---:|
| nano-lean | 12 |
| sokonanoda | 12 |
| official v4.35.0 | 9 |
| gruszka | 7 |
| pestka | 7 |

Most disagreements are eta rules (unit-like structures, `eta-ctor`, structure
eta on recursor majors) that changed in the kernel after v4.36.0. v4.36.0
disagrees with the nightly on 9 of them, the same count as v4.35.0. See
decision D1.

**Speed tiers**, each a milestone of its own:

1. Within every timeout, single-threaded.
2. Fewer instructions than `official-nightly` on every corpus.
3. Fewer instructions than every other checker on mathlib (under 377.8 G on 2026-11-28, nano-lean v0.4.4). See decision D0. Wall time is not part of this tier: on 2026-11-27 the human ruled that wall time is not a target, and on 2026-11-30 confirmed dropping it here.

**Memory:** under 24 GB peak on mathlib (decision D6; 8 GB until 2026-11-30). The arena runner has 16 GB of RAM, so a run above that is killed there.

## Architecture (provisional)

The details depend on M0 measurements and on [docs/prior-art.md](docs/prior-art.md).

This follows the pattern shared by the three instruction leaders. See
[docs/prior-art.md](docs/prior-art.md) for sources.

- **Loader.**
  - `mmap` the input and parse it with a scanner specialised for lean4export line shapes. It compares 8-byte words and parses 8 digits at a time.
  - A strict general-JSON fallback handles keys in any order and sparse or out-of-order ids.
  - Workers parse 64 MB chunks in parallel, and a commit thread adds them to the store in file order. M1 measured no extra instructions for this.
  - Proof bodies are loaded eagerly: every theorem must be checked anyway, so lazy bodies would save no instructions (see [docs/m1-loader.md](docs/m1-loader.md)).
- **Term store.**
  - 16-byte nodes indexed by export id in one reserved address range, so reading a term is one load. Expressions are not hash-consed, because lean4export already shares them; names and levels are.
  - Each node caches its hash, loose-bvar range and flags. A used-bvar mask comes later if the checker needs it.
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

**Status:** done on 2026-11-21. Details are in [docs/m0-spikes.md](docs/m0-spikes.md).

- [x] A uv project pins the nightly `mojo==1.3.0.dev2026112105` and `max==26.8.0.dev2026112105`; `scripts/build.sh` produces `build/lojok`, which declines every input.
- [x] Clean-room build (`scripts/cleanroom.sh`): Ubuntu 22.04 inside the arena's `nix develop` shell, no sudo. Building there needed an RPATH fix for `libstdc++`.
- [x] Test harness: `scripts/fetch_tests.sh` (225 tarball tests), `scripts/gen_tests.sh` (corner cases and corpora through the arena's `lka.py`), `scripts/run_tests.py` (outcome checking, optional instruction counts).
- [x] Oracle: `scripts/diff_oracle.py` against `leanchecker` from `nightly-2026-11-14`. The oracle gets all 225 tarball tests right and matches the arena's nightly verdicts on all 31 corner cases.
- [x] Spikes:
  - `mmap` plus SIMD scanning: 0.18 G instructions to count the lines of `init`, against 2.3 G byte by byte.
  - Our own pthread pool with an explicit stack size. `parallelize` stacks are small and fixed.
  - libgmp works through FFI, locally and in the arena shell. D3 stays open until M3.
  - `perf` instruction counts.
  - Startup: 25.6 M instructions, cut to 9.3 M with `MODULAR_THREAD_BUSY_WAIT_US=0`.
- [x] All 265 arena tests are available locally. The 40 that are not in the tarball were generated with the arena's tooling: 30 corner cases (the 31st is in the tarball), 8 corpora and 2 large perf tests. The 8 corpora are byte-identical to the arena's exports (same SHA-256).
- Exit: an empty checker that builds in the clean room and declines every test.

### M1: Loader and term store

**Status:** done on 2026-11-22. Details and measurements are in [docs/m1-loader.md](docs/m1-loader.md).

- [x] NDJSON loader for every record type of lean4export 3.1.0. Window parsers read app, `forallE` and `lam` lines (about 90% of mathlib); other canonical lines have positional fast paths; a strict JSON fallback handles the rest. Malformed input gets the official verdict, checked by 94 fixtures in `tests/loader/`.
- [x] Parallel parsing pays: `-j 8` costs under 1% more instructions than `-j 1`. Any irregularity makes the parallel load fall back to a sequential reload, so verdicts never depend on `-j`.
- [x] Interning of names, levels and level lists. Expression hash-consing was measured and dropped: it found no sharing on `init`.
- [x] Cached node metadata: structural hash, loose-bvar range and flags.
- Lazy proof bodies: dropped, because they save no instructions.
- [x] Correctness: `--dump` matches the independent `scripts/ref_loader.py` on all eight corpora (739,167 mathlib declarations) and every small test, sequentially and in parallel. The dump covers every stored field, every hash and every node's flags and loose-bvar range. `scripts/compare_jobs.py` finds no difference between `-j 1` and `-j 3` at 1-byte, 300-byte and 64 MB chunks.
- [x] Mathlib instructions and memory: 39.3 G instructions with `-j 4` (41.8 G built for AVX2 only) and 2.7 GB peak RSS. That is about 10% of the tier-3 instruction budget.
- Mathlib wall time, provisional: 3.2 s with `-j 4`, measured on a machine busy with other jobs. The commit thread's 2.7 s of CPU bounds it from below. Remeasure on an idle machine.
- Exit: loads mathlib (5.9 GB) correctly. Load time and memory are recorded, and the loader is fast enough to fit inside speed tier 3.

### M2: Core type theory

**Status:** done on 2026-11-22. Details are in [docs/m2-kernel.md](docs/m2-kernel.md).

- [x] Levels: normalisation, equivalence and `≥`, ported from the official `level.cpp`.
- [x] `infer`, `whnf` (beta, delta, zeta, projection) and def-eq with lazy delta reduction, ported from the official `type_checker.cpp` in its order, including proof irrelevance, function eta, struct eta and extended unit-like eta. (These were nightly's rules; v4.36.0's replaced them on 2026-11-26.)
- [x] Declaration checks for axioms, definitions, theorems and opaques, with duplicate and universe-parameter checks. They follow the official replay: unsafe and partial constants are never checked and count as absent, and a self-reference fails.
- [x] Each declaration ends ok, failed or unknown. Anything not ported yet (recursor and quotient reduction, the Nat and String literal extensions, inductive declarations) makes it unknown, which can only lead to a decline.
- [x] `--verify-caches` recomputes every cache hit; no mismatch on any small test, on init or on std.
- [x] A failure counts only if it is an error the official kernel throws and did not read inductive metadata that replay never verifies (`numIndices`, `isRec`). Other errors exit 3.
- [x] No declaration fails on any of the eight corpora (714,712 checked on mathlib), and none references a later declaration.
- Exit: the tutorial tests up to inductive types pass. All 37 that need no inductive types get the official verdict, and `tests/must_decide.txt` keeps it that way.

### M3: Inductives and the rest of the theory

**Status:** done on 2026-11-22. Details are in [docs/m3-inductive.md](docs/m3-inductive.md).

- [x] Inductive families, mutual and nested inductives, positivity, universe constraints, recursor generation and checking, ported from the official `inductive.cpp`. Generated constructors and recursors are compared with the exported ones as replay does, and unmatched records fail like replay's postponed checks.
- [x] The computed `numIndices`, `isRec`, `isReflexive` and `numNested` replace the exported values, so the `meta_*` fixtures now accept.
- [x] Quotients: `add_quot`, the `Eq` check and LeanChecker's post-check.
- [x] Iota, K-like reduction, structure eta on the major premise, quotient reduction.
- [x] Nat and String literal extensions, with every official Nat operation and the official size limits. D3 settled: libgmp for multi-limb operations, which are under 0.5% of Nat operations (replaced with Mojo on 2026-12-22).
- [x] The loader keeps the `let` nondep flag, which replay compares.
- [x] Mutation fixtures in `tests/inductive/`; no disagreement with the official checker on the small tests, the fixtures and the 31 corner cases.
- [x] All eight corpora are accepted (721,842 declarations, blocks and the quotient checked on mathlib, 33 min, 5.2 GB).
- Exit: all of `tutorial/`, `bugs/` and `other/` pass. All 181 get the official verdict, and `tests/must_decide.txt` keeps it that way.

### M4: Parity

**Status:** done on 2026-11-22. Details are in [docs/m4-parity.md](docs/m4-parity.md).

- [x] All `corner-cases/` give the reference verdict. The 30 `outcome: either` tests must get the verdict recorded in `tests/reference_either.txt` (nightly-2026-11-14 until 2026-11-26, v4.36.0 since).
- [x] All `perf/` tests pass within their timeouts, single-threaded. `scripts/run_tests.py` applies the arena timeouts by default.
- [x] `init-prelude` and `init` accept.
- [x] Cache verification that finishes on the corpora: `--verify-sample N --verify-budget STEPS` and `--verify-shallow N`. Neither finds a mismatch on any test or corpus. Two cache mutants show what each mode detects: only full recomputation at sample rate 1 finds caches kept across declarations, and five corpora have only been sampled at 1 in 10 or 1 in 100.
- [x] An open-addressing memo table for substitution and the other term traversals (12% fewer instructions on init, 16% on `app-lam`).
- Exit: every test except the seven corpora left for M5 matches official-nightly on a local run, within its timeout. All 259 do, and `tests/must_decide.txt` keeps it that way.

### M5: Scale

**Status:** done on 2026-11-25. Details are in [docs/m5-scale.md](docs/m5-scale.md).

- [x] `std`, `cedar`, `cslib`, `con-leche`, `reachability`, `navier-stokes-euler` and `mathlib` accept single-threaded within their timeouts and under 8 GB. Mathlib now takes 17% of its timeout and 5.8 GiB.
- [x] Cache verification at sample rate 1 on every corpus. `--verify-fresh 1` (recomputation against empty caches) and `--verify-shallow 1` find no mismatch. Fresh mode verified every hit of six corpora without a budget. Reachability used `--verify-budget 10000` (4.1% abandoned), and so did the last thirty-second of mathlib's declarations (600,359 abandoned, 0.06% of mathlib's hits). Mathlib ran in eight shards with `LOJOK_SHARD`, since checking is single-threaded.
- [x] Fresh verification frees each recomputation's terms and their hash-cons slots, so it no longer runs out of term memory.
- [x] Allocation work in `whnf_core`, the memo tables and recursor rules: 26 to 45% fewer instructions than at M4 on every corpus.
- Exit: speed tier 1 and 2 on every corpus. Met: every corpus takes at most 17% of its timeout, and needs 23 to 54% fewer instructions than `official-nightly` (mathlib 7,093 G against 9,815 G).

### M6: Parallel checking

**Status:** done on 2026-11-26. Details are in [docs/m6-parallel.md](docs/m6-parallel.md).

This milestone builds engine-agnostic infrastructure. The NbE engine in M7 plugs into the same sessions.

- [x] Worker pool, file-order partitioning, work stealing, per-worker arenas and caches, and forward-only sharing of facts. Workers take declarations in file order from a shared counter. The main thread checks blocks and the quotient and publishes their outcomes behind a frontier. Each worker has its own scratch id range, checker and level tables.
- [x] A failure or resource error cancels every later item, so `-j N` terminates whenever `-j 1` does (`tests/parallel`).
- [x] `scripts/compare_jobs.py` compares the deterministic `--stats` lines as well as the verdict, at several thread counts.
- Exit: identical verdicts for `-j 1`, `-j 4` and `-j 8` on the whole suite; mathlib wall time and instruction overhead of threading recorded. Met: the verdicts and `--stats` counts are identical on all of `tests/` and the eight corpora. Mathlib takes 380 s at `-j 8` against 1,359 s at `-j 1`, on a loaded machine, for 0.78% more instructions.

### M7: Instruction count

- Build the NbE fast engine and move whnf, inference and conversion onto it one feature at a time. Each step is differentially tested against the reference engine over the whole suite and the corpora.
- Add the "what not to compute" rules and the cache-locality scheduling from [docs/prior-art.md](docs/prior-art.md), one at a time, each with before and after instruction counts and a verify mode.
- Profile-guided work on the loader and hashing.
- Exit: speed tier 3.

### M8: Arena submission

- [x] An entry that builds in the arena's environment: [arena/checker.yaml](arena/checker.yaml). The arena already lists `mojo` as a language.
- [ ] The arena PR that adds it as `checkers/lojok.yaml`. The user opens it by hand (decided 2026-12-22). It waits until lojok has a perfect arena score and would lead the performance ranking (decided 2026-12-22).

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
| D1 | Must `either` tests match a reference kernel, or is any verdict fine? | **Decided 2026-11-21: match nightly**, pinned to `nightly-2026-11-14`. **Changed 2026-11-26: match `leanchecker` v4.36.0**, the kernel of the release that produced the exports. It differs from the nightly on 9 corner cases; on 2 of them v4.36.0 does not terminate, so lojok must time out or decline there. **Changed 2026-12-22 with the port to Lean 4.38, for the human to confirm in that pull request: match the kernel that defines the export's format**, v4.38.0-rc1 for 3.2 and v4.36.0 for 3.1, because the arena's exports moved to 3.2. |
| D2 | Reduction engine: official substitution algorithm, NbE, or both? | Both. Build the reference engine first (M2–M4) for parity and as a test oracle. Then build the NbE engine (M7) and switch to it one feature at a time, with differential testing. All three instruction leaders use NbE. pestka, which substitutes, needs about 3× gruszka's instructions, though the two also differ in language and caching. |
| D3 | Bignum: own implementation or libgmp through FFI? | **Own implementation, decided by the user on 2026-12-22: lojok is pure Mojo unless that costs much speed.** M3 had chosen libgmp for multi-limb multiplication, division, modulo, gcd and powers, because under 0.5% of Nat operations on the corpora need them. Small operands and products from about 200 limbs are now cheaper than with libgmp, long divisions and gcds dearer; see [docs/m3-inductive.md](docs/m3-inductive.md). |
| D4 | Default thread count for the arena entry | **Decided in M6 by the D0 rule: `-j 1`.** Threads add 0.75% instructions on mathlib at `-j 4` and 0.78% at `-j 8`, far above the noise of repeated runs (under 0.02%). Mathlib takes 17% of its timeout single-threaded. |
| D6 | Peak memory target on mathlib | **Decided 2026-11-30, the human: raise it from 8 GB to 12 GB and use sessions of 2^25 values** (as recommended). The larger sessions save about 3.4 G on mathlib and bring peak RSS to about 10.2 GB at `-j 1` and 12.3 GB at `-j 8`. **Changed 2026-11-30, the human: leave the `-j 8` sessions as they are and raise the target to 24 GB** "to have some buffer" (against the recommendation: 14 GB, below the runner's 16 GB of RAM). |
| D7 | Which LLVM optimises the profile-guided build in the arena? | **Decided 2026-11-30, the human: nixpkgs' LLVM 23, now** (against the recommendation: re-measure the gain first). `scripts/arena-build.sh` downloads it at a pinned nixpkgs revision, and the profile is trained with it. **Also 2026-11-30, the human: no LLVM 21 profile as a second fallback** (against the recommendation to keep one): "No reason I can imagine that we can't download LLVM23." If the download fails, the arena gets the plain build. |
| D8 | Should `scripts/compare_jobs.py` compare the cache-hit count and the scratch peak between thread counts? | **Decided 2026-11-30, the human: no** (as recommended). At `-j N` the main thread checks inductive blocks without the fast engine, so both differ by design. Verdicts, dumps and the other `--stats` counts are still compared. |
| D5 | Pre-pack the input into a binary form (as gruszka does with Susz) or load NDJSON directly? | **Decided in M1: load directly.** A packed form would be produced from the same NDJSON inside the measured run, so it can only add work. Direct loading costs 39.4 G instructions on mathlib. |
