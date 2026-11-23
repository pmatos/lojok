# M4: parity

This note records how lojok meets the M4 exit criterion: every arena test
except the seven large corpora gets the official nightly verdict, within
its timeout, single-threaded. It also describes the cache-verification
modes that make the corpora checkable. It builds on
[m3-inductive.md](m3-inductive.md).

## The tests

The arena tarball already holds 42 of the 44 perf tests and
`init-prelude`; `scripts/gen_tests.sh` generates the other two perf tests,
the 31 corner cases and the corpora. That gives 259 tests besides the
seven corpora left for M5:

| Group | Tests |
|---|---|
| tutorial | 141 |
| perf | 44 |
| corner-cases | 32 (one also in the tarball) |
| bugs | 30 |
| other | 10 |
| init-prelude, init | 2 |

`tests/must_decide.txt` lists all of them, so `scripts/run_tests.py` fails
if any declines. The 30 `outcome: either` corner cases must get the
verdict recorded in `tests/nightly_either.txt` (16 accept, 14 reject),
which `scripts/diff_oracle.py` checks against `leanchecker`.

`scripts/run_tests.py` gives each test the `timeout:` of its arena spec
when the arena checkout exists, and lists the tests closest to their
timeout.

## Results

All 259 tests get the official verdict within their arena timeouts,
single-threaded, on a machine that was running other jobs at the same
time. The full suite also includes the corpora and our own fixtures:

| Run | Tests | Result |
|---|---|---|
| `scripts/run_tests.py tests/` (arena timeouts) | 433 | 422 correct, 11 fixtures declined as expected |
| the same, without the corpora, on the final build | 392 | 381 correct, the same 11 fixtures declined; nothing above 30% of its timeout |
| `scripts/diff_oracle.py` against `leanchecker` | 391 | 380 agree, the same 11 fixtures declined |
| `scripts/compare_jobs.py` (`-j 1` against `-j N`) | 389 | no difference |

These tests came closest to their timeout:

| Test | Wall | Timeout |
|---|---|---|
| mathlib | 2,308 s | 5,680 s |
| short-circuit-and | 34 s | 120 s |
| app-lam | 25 s | 100 s |
| con-leche | 164 s | 720 s |
| navier-stokes-euler | 512 s | 2,400 s |
| cslib | 378 s | 1,800 s |

Peak RSS was 5.9 GB, on mathlib. So the corpora already meet the
time and memory part of M5.

On the slowest perf tests lojok needs about as much CPU time as
`leanchecker`, except on `app-lam`:

| Test | lojok | leanchecker |
|---|---|---|
| app-lam | 51 s | 7 s |
| ite-taken-branch | 42 s | 43 s |
| short-circuit-and | 39 s | 35 s |
| ite-taken-branch-bad | 12 s | 11 s |
| unfold-before-literal-bad | 10 s | 11 s |

(user CPU time, both measured on the same loaded machine)

`app-lam` takes 18 s on an idle machine, well inside its 100 s timeout.
Closing the gap to the official kernel is left for M7.

## Cache verification

The soundness rules ask for a verify mode for every cache, with no
mismatch on `tests/` and on the corpora. `--verify-caches` recomputes every
hit without caches. That is exponential on some inputs: it never finished
on init, and it cannot finish on `app-lam`. M4 adds two cheaper modes.

- `--verify-sample N --verify-budget STEPS` recomputes every Nth hit
  without caches, as `--verify-caches` does, but abandons a recomputation
  after STEPS calls of `whnf`, `whnf_core`, `infer_type_core` and
  `is_def_eq_core`. Abandoned checks are counted (`cache_abandoned`), never
  reported as mismatches. Unwinding an abandoned check restores the two
  flags that the checker sets and resets around calls (`eager` and
  `check_lps`).
- `--verify-shallow N` recomputes every Nth hit one level deep: the
  recomputation bypasses that entry only, and the entries it reaches serve
  as usual without being verified themselves. Each entry is checked
  against one step of computation. This misses entries that are wrong
  together with every entry below them, for example caches kept across
  declarations, which only a full recomputation finds.

In both modes a recomputation that raises another error is a mismatch,
because the cached computation did not raise. `--stats` prints the hits
recomputed (`cache_verified`) next to the mismatches, so a run that
verified nothing cannot pass for a clean one.

Two mutants check that the modes find real bugs:

- Caching the results of cheap `whnf_core` calls. Every mode reports
  mismatches on init.
- Keeping the caches from one declaration to the next. Full
  verification and budgeted verification with sample rate 1 report 2
  mismatches on init. The shallow mode misses them, because every stale
  entry agrees with the stale entries below it. Budgeted verification
  with sample rate 10 misses them too, because only two hits are wrong.

So only a sample rate of 1 reliably finds bugs of the second kind. On
the corpora, only init, std and cedar have that coverage (see below).
Denser sampling of the other corpora is open work for M5.

### Results

On the small tests and fixtures, no mode found a mismatch:

- `--verify-caches`, on an earlier build, passed on all 347 tests
  outside `perf/`.
- `--verify-sample 1 --verify-budget 100000` gave 371 correct verdicts
  and the 11 expected declines. On the other nine, all perf tests, the
  verification pushed the run past the arena timeout.
- Those nine were rerun with a one-hour limit, with `--verify-shallow 1`
  and with `--verify-sample 1 --verify-budget 10000`. They passed in both
  modes, with two exceptions:
  - `app-lam` runs out of term memory in both modes, because each
    recomputation builds fresh terms that no cache knows. It passed with
    `--verify-sample 100 --verify-budget 1000`.
  - `magma-string-pair-n9` hit the one-hour limit in budgeted mode. It
    passed with `--verify-sample 10 --verify-budget 1000`.

On the corpora, both modes found no mismatch, and every corpus was
accepted. The shallow runs used `--verify-shallow 1` with one thread.
The budgeted runs used `--verify-budget 100000` and the sample rate in
the table, with `-j 4` except on reachability.

| Corpus | Shallow: hits verified | Shallow: wall | Budgeted: sample | Budgeted: hits verified | Budgeted: abandoned | Budgeted: wall |
|---|---|---|---|---|---|---|
| init | 24.5 M | 65 s | 1 | 24.5 M | 6,308 | 977 s |
| std | 36.3 M | 91 s | 1 | 36.3 M | 19,118 | 1,089 s |
| cedar | 48.1 M | 102 s | 1 | 48.1 M | 14,995 | 934 s |
| reachability | 9.1 M | 49 s | 10 | 0.9 M | 48,269 | 6,048 s |
| con-leche | 136.4 M | 504 s | 10 | 13.6 M | 11,369 | 1,570 s |
| cslib | 244.7 M | 843 s | 10 | 24.5 M | 9,541 | 4,207 s |
| navier-stokes-euler | 365.1 M | 1,359 s | 10 | 36.5 M | 133,482 | 9,379 s |
| mathlib | 992.0 M | 6,507 s | 100 | 9.9 M | 30,526 | 8,692 s |

All runs used the final build, except the shallow runs on con-leche,
navier-stokes-euler and mathlib. Those used the build before the memo
table, which changed no cache.

Two denser runs were stopped before they finished: mathlib at sample
rate 10 after 20,000 s, and reachability at sample rate 1 after 12,000 s.

Hits that a recomputation reaches are neither counted nor verified, so
the shallow mode verifies fewer hits than the run makes. The budgeted
runs shared the machine with other jobs, so their wall times are only a
rough guide.

## Substitution memo

`app-lam` builds 40 million terms by substitution, and lojok spent most of
its time in the standard `Dict` that each `instantiate` call uses as its
memo table. `lojok/memo.mojo` replaces it with an open-addressing table
that allocates nothing until its first insertion. The same table now
serves lifting, lowering, abstraction, level instantiation and `expr_eq`.

| Test | Before | After | Official |
|---|---|---|---|
| app-lam | 28.7 G | 24.1 G | 16.1 G |
| init | 289.4 G | 253.7 G | 326 G |

(user-space instructions)
