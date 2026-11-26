# M5: scale

This note records how lojok meets the M5 exit criterion, speed tiers 1
and 2 on every corpus. Tier 1 means accepting each corpus single-threaded
within its arena timeout. Tier 2 means fewer user-space instructions than
`official-nightly`. It builds on [m4-parity.md](m4-parity.md).

## Instructions

`perf stat -e instructions:u`, `-j 1`. The official numbers come from the
arena (`scripts/arena_baseline.py`). On reachability, `leanchecker` on this
machine measured 101.8 G, against the arena's 102.1 G.

| Corpus | official-nightly | lojok at M4 | lojok now | now / official |
|---|---|---|---|---|
| init | 325.6 G | 255.0 G | 162.7 G | 50% |
| std | 537.6 G | 401.4 G | 269.8 G | 50% |
| cedar | 727.7 G | 486.8 G | 334.0 G | 46% |
| reachability | 102.1 G | 143.8 G | 78.5 G | 77% |
| con-leche | 1,052.9 G | 884.7 G | 588.5 G | 56% |
| cslib | 2,799.3 G | 2,319.7 G | 1,714.5 G | 61% |
| navier-stokes-euler | 3,232.9 G | 3,407.9 G | 2,416.7 G | 75% |
| mathlib | 9,815.1 G | 9,601.0 G | 7,093.2 G | 72% |

"Now" is the final M5 build: commit `4227747` plus the hash-cons slot deletion and `LOJOK_SHARD` below, neither of which changes normal checking.

At M4, reachability and navier-stokes-euler were above the official
count, and mathlib was only 2% below it. Now every corpus is at least 23%
below.

## What changed

Reachability spends 40 of its 42 seconds in four `decide`-style proofs,
which run iota reduction over and over. Callgrind on one of them showed
where the instructions went:

- A third went to the allocator: 16 million small allocations, mostly
  argument lists that `whnf_core` built for every application it saw,
  the memo table of every substitution, and the copy of the argument
  list that every `instantiate` made.
- 19% went to instantiating the universe levels of the same few recursor
  rules, 204,000 times.

Three changes followed:

- `whnf_core` looks at the head first and collects the arguments only
  when it beta-reduces, into a list taken from a pool in the checker.
  Recursor reduction and `unfold_definition` do the same, or rebuild the
  application without a list.
- Memo tables come from a pool in the store. A table is emptied in
  constant time by bumping its generation, so a slot counts only when its
  stamp matches. `instantiate` passes its arguments by reference.
- `rhs_cache` keeps each recursor rule's right-hand side, instantiated at
  the levels of the recursor call, for the rest of the declaration. Like
  every cache, it is verified on its hits.

The pooled memo table costs a little where substitutions have no shared
subterms: `beta-ladder` and `app-lam` need 9 to 10% more instructions
than at M4. Every other slow perf test needs 30 to 60% fewer, and the
corpora need 25 to 45% fewer.

## Timeouts and memory

Every corpus is accepted with one thread, using at most 17% of its arena
timeout and at most 5.8 GiB. The runs used `scripts/run_tests.py --perf`
with the final build, one corpus at a time, on this machine's Ryzen AI 9
HX 370. Peak RSS is the process maximum from `wait4`.

| Corpus | Wall | Timeout | Share | Peak RSS |
|---|---|---|---|---|
| init | 21 s | 500 s | 4% | 0.42 GiB |
| std | 41 s | 590 s | 7% | 0.54 GiB |
| cedar | 50 s | 940 s | 5% | 0.67 GiB |
| reachability | 13 s | 910 s | 1% | 1.43 GiB |
| con-leche | 81 s | 720 s | 11% | 5.70 GiB |
| cslib | 210 s | 1,800 s | 12% | 2.06 GiB |
| navier-stokes-euler | 316 s | 2,400 s | 13% | 0.97 GiB |
| mathlib | 941 s | 5,680 s | 17% | 5.75 GiB |

At M4, mathlib took 41% of its timeout. The machine is shared, and wall
times move with its load. An earlier run under a load average of 10 to 18
took 1,547 s on mathlib (27%) and 909 s on navier-stokes-euler (38%).
CPU time rose with the wall time, so the extra time came from sharing
cores, not from waiting.

## Cache verification

`--verify-fresh N` recomputes every Nth hit with caching on, but against
empty caches that it drops afterwards. The recomputation shares work
within itself, so it stays polynomial where recomputing without caches
does not. It verified every one of init's 26.1 million hits in 158 s, with
nothing abandoned. The budgeted no-cache mode took 977 s and gave up on
6,308.

Each recomputation builds terms that nothing refers to once it has been
compared. At first they stayed until the end of the declaration, and
con-leche and mathlib ran out of term memory. Now the store is truncated
back to a mark taken before the recomputation, and `truncate` deletes the
hash-cons slots of the dropped nodes by backward shift. Without that
deletion, dead slots filled the table. On
`AlgebraicGeometry.Scheme.Modules.fromTildeΓ._proof_9`, the deletion cut
the run from 2,257 s to 1,266 s and the resident size from 19.4 GiB to 3.4 GiB. Both
runs verified the same 2,109,890 hits. Normal checking never truncates,
and init still needs 162.7 G instructions. Where recomputations are
small, the deletion costs time: `ite-taken-branch` at 1 in 10 took 706 s
against 635 s, and fresh init, std and cedar take 158 s, 277 s and 312 s,
against 97 s, 170 s and 193 s for the build before `4227747`. Those
older runs shared the machine with different jobs, so that comparison is
rough.

It finds both cache mutants from M4: caching the results of cheap
`whnf_core` calls (1 mismatch on init) and keeping caches from one
declaration to the next (2 mismatches). It cannot find a bug that makes
the same wrong entry inside every recomputation. The shallow mode and
recomputation without caches cover that case, so fresh mode adds to them.

Hits inside a fresh recomputation are not counted in `cache_hits`.

### Results

No mode found a mismatch on any test or corpus. Every corpus run was
accepted. All runs used commit `4227747` with the slot deletion. The
mathlib shards and the final timing runs also had `LOJOK_SHARD`, and
that binary is `build/lojok`. Checking runs on one thread: `-j` only
splits the loading, so the walls below are single-threaded checking on a
shared machine.

`cache_verified` counts every hit chosen for recomputation, including
the hits abandoned at the step budget. The fresh columns follow it.

| Corpus | Shallow: hits verified | Shallow: wall | Fresh: hits recomputed | Fresh: abandoned | Fresh: wall |
|---|---|---|---|---|---|
| init | 26.1 M | 36 s | 26.1 M | 0 | 158 s |
| std | 38.4 M | 93 s | 38.4 M | 0 | 277 s |
| cedar | 50.5 M | 89 s | 50.5 M | 0 | 312 s |
| reachability | 10.8 M | 36 s | 10.8 M | 446,724 | 4,158 s |
| con-leche | 139.8 M | 323 s | 139.8 M | 0 | 1,778 s |
| cslib | 248.2 M | 672 s | 248.2 M | 0 | 5,058 s |
| navier-stokes-euler | 366.0 M | 738 s | 366.2 M | 0 | 12,501 s |
| mathlib | 1,000.8 M | 5,904 s | 1,002.6 M | 600,359 | sharded, below |

Every fresh run used sample rate 1 and no step budget, except
reachability and one thirty-second of mathlib, which used
`--verify-budget 10000`. Its abandoned hits are
re-evaluations of the `decide +kernel` proofs from empty caches. A
budget of 100,000 took 21,673 s and still abandoned 425,723 hits, and a
run without a budget was stopped after 10 hours.

Mathlib ran as eight processes with `LOJOK_SHARD=K/8`. Each one checks
every inductive block and the quotient, but only the other declarations
whose index is K mod 8. Caches live for one declaration, so the shards
together recompute exactly the hits of one run. Each shard checks the
blocks again, so the block hits are counted once per shard. On init, four
shards gave 26,156,503 hits: the full run's 26,079,376 plus three extra
copies of the 25,709 block hits. On mathlib the blocks have 1,578,671
hits.

Shards 0 to 6 finished in 1.7 to 2.7 hours each. Shard 7 was still running
after 7.3 hours, so it was split into four runs with `LOJOK_SHARD=K/32`,
for K = 7, 15, 23 and 31. Three of them finished in 13 to 43 minutes.
Together, the finished runs verified 965,612,464 of mathlib's
1,002,570,437 hits, with no budget and no mismatch.

The last run, K = 7 of 32, holds the other 36,957,973 hits. It spends
hours on `CategoryTheory.instIsIsoIndCoimageImageComparison`, which has
10.1 million hits and checks in 16 s without verification. Many of its
hits stand for large computations that a fresh recomputation redoes in
full. With `--verify-budget 10000`, the run finished in 6,255 s with
38,536,644 hits: exactly the remaining hits plus one copy of the block
hits, so the shards partition the run. It abandoned 600,359 hits, 0.06%
of mathlib's. With `--verify-budget 100000`, the same run took 21,179 s,
found no mismatch, and abandoned 479,752 hits, so a ten times larger
budget recovers only a fifth of the abandoned hits. Without a budget, the run spent 1.7 hours on that declaration without finishing, and a 1-in-100 sample of it did not finish in 10 minutes.

On the small tests and fixtures:

- `--verify-caches` passed on the 347 tests outside `perf/`.
- `--verify-shallow 1` passed on all 391 except `app-lam`, which runs out
  of term memory as it did at M4.
- `--verify-fresh 1` passed on all 391 except three perf tests that
  passed a one-hour limit. They passed at a lower rate:
  `loop-unfolded-once-bad` at 1 in 10 (4 s), `app-lam` at 1 in 10
  (6,291 s), and `magma-string-pair-n9` at 1 in 10 with
  `--verify-budget 1000` (26 s, 59,178 abandoned).
- With the slot deletion in place, fresh mode still finds both cache
  mutants on init, with 1 and 3 mismatches.
