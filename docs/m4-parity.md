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
verdict recorded in `tests/reference_either.txt`, which
`scripts/diff_oracle.py` checks against `leanchecker`. Under the nightly
reference that was 16 accept and 14 reject. Under v4.36.0, the reference
since 2026-11-26, it is 9 accept, 19 reject and 2 timeouts.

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

## Reference switch to v4.36.0

On 2026-11-26 the reference for `either` tests moved from
`nightly-2026-11-14` to `leanchecker` v4.36.0 (`leanprover/lean4` commit
`611c117`). This is the kernel of the Lean release that produced the
exports. [prior-art.md](prior-art.md) lists the rules in which the two
kernels differ. lojok now follows v4.36.0 in five places in
`lojok/kernel.mojo`:

- Proof irrelevance comes after the cheap `whnf_core` and the quick check,
  and compares the reduced terms.
- Structure eta needs a full constructor application. It no longer pads a
  partial application with free variables.
- Unit-like eta needs a non-recursive structure whose constructor has no
  fields. The extended rule for Pi codomains and Prop or unit-like fields is
  gone.
- A recursor's major premise is always reduced to weak head normal form,
  also when its type is a Prop.
- Structure eta on a major premise is skipped when the major's type is a
  Prop. The nightly used a large-elimination test instead.

The reference verdict changes on 9 corner cases. Seven of those change
lojok's verdict: `eta-ctor`, `eta-struct-major-and` and the four
`eta-unit-like-*` tests now reject, and `subject-reduction-redex` now
accepts. On `eta-struct-major-no-whnf` and `eta-struct-major-and-no-whnf`
v4.36.0 does not terminate. Their Prop major has no weak head normal form,
and v4.36.0 reduces it anyway. lojok does the same and times out.
`tests/reference_either.txt` records them as `timeout`.
`scripts/run_tests.py` counts a timeout or a decline on them as correct,
and any verdict as WRONG. The arena counts a timeout on an `either` test
as a decline, which affects only its last tie-breaker.

### Results

- `scripts/run_tests.py` at `-j 1` and `-j 8`: 382 correct and 11 declined
  out of 393, the same 11 declines as before. With the corpora: 390 correct
  out of 401.
- `scripts/diff_oracle.py` against v4.36.0: all 393 files agree, apart from
  the 11 declines.
- `scripts/compare_jobs.py` at 4 and 8 threads: no mismatches on 394 files,
  in normal and keep-going mode, and on 349 files with `--verify-fresh 3`
  and `--verify-shallow 3`. These runs used a 60 s limit, and a timeout on
  both sides counts as a match. The 36 perf tests were therefore compared
  again with the default 600 s limit: none timed out and none differed.
- `--verify-caches` at `-j 4`: 338 correct and 11 declined out of 349.
- All eight corpora accept, with no mismatches under `--verify-shallow 1`
  and `--verify-fresh 1` at `-j 8`. Fresh verification of reachability
  abandoned 445,542 hits under `--verify-budget 10000`. Mathlib's fresh run
  used `-j 22` and the same budget. It verified 967,140,530 hits with no
  mismatches, abandoned 1,568,850 and took 8,298 s.

Every corpus needs fewer instructions at `-j 1` than at M6:

| Corpus | M6 | v4.36.0 | Change |
|---|---:|---:|---:|
| init | 162.2 G | 158.4 G | −2.3% |
| std | 269.0 G | 264.4 G | −1.7% |
| cedar | 332.7 G | 324.8 G | −2.4% |
| reachability | 78.5 G | 74.3 G | −5.4% |
| con-leche | 587.4 G | 554.5 G | −5.6% |
| cslib | 1,710.8 G | 1,639.1 G | −4.2% |
| navier-stokes-euler | 2,412.7 G | 2,397.0 G | −0.7% |
| mathlib | 7,081.8 G | 6,777.7 G | −4.3% |

(user-space instructions, `-j 1`)

Mathlib peaks at 5.8 GiB. Wall times are not given, because these runs
shared the machine with the test suite.

## Closing gaps in the tests on 2026-12-24

About 1,100 faults were planted in the source, one at a time: comparisons
in cache lookups dropped, and conditions that guard a shortcut or a
rejection ignored. 684 of them were run against the tests of the time, and
more than half survived. Most of these only skip a shortcut, or a check that
is made twice. The rest led to new tests and to a wider verify mode:

- **Every cache of the fast engine is recomputed.** The verify modes did not
  reach 15 of them, among them the pruned environments (`trimtab`,
  `lvtab`), the zeta reduction memo (`zetatab`) and the types of constructor
  fields. A hit there is now computed again and compared (`_fv_again` in
  `lojok/fast.mojo`). All of it is compiled only into the verifying copy of
  the engine. Derived rules are not part of this:
  `LOJOK_FAST_VERIFY_RULES=1` compares each use with plain unfolding, and
  `scripts/check_fixtures.sh` does so in a build that derives a rule at the
  first unfolding (`-D LOJOK_HOT=1`).
- **Universe parameters.** A recomputed type is not checked, so the modes did
  not see a term taken over from a declaration with a parameter that this one
  lacks. Since 2026-12-25 every `--verify-*` run also goes through each
  accepted term itself and looks for such parameters.
- **`LOJOK_X_HASH=N`** keeps N bits of every record hash in a `--verify-*`
  run, so that unequal records meet all the time and a comparison that is
  missing shows. With `LOJOK_X_SESSION=6` nearly every declaration also
  starts a session. `scripts/check_fixtures.sh` runs the cache tests this
  way, and CI runs that script.
  Argument lists are covered too: a known list is compared once more, item
  by item, with the one it is to stand for.
- **Types of copied terms (`infp`)** are found by a node and an exact key
  together. In the verifying copy the node alone chooses the slot, so that
  entries that differ only in the second key meet. The files `type_level_*`
  in `tests/keys` need the right one of two such entries, and
  `first_argument_*` and `last_argument_*` need argument lists that differ
  in one argument to stay apart.
- **`-D LOJOK_SMALL=13`** builds lojok with lossy caches 8,192 times
  smaller, whose entries meet far more often. With `--verify-shallow 1` a
  file of 60 MB then finds, in 2 seconds, eight faults in keys that nothing
  found before, for example a first copy (`q` in what is `wtab` now) that is not
  compared. The caches also keep less, so this comes on top of the runs
  with their normal size.
- **`tests/keys`** has a file for each part of the keys of these caches,
  **`tests/blocks`** inductive blocks and quotients, **`tests/recursors`**
  types of rare forms with their recursors, **`tests/compare`**
  pairs of terms that a comparison or type inference must tell apart,
  **`tests/levels`** universe levels that differ for few values of the
  parameters, **`tests/reader`** lines the reader must refuse, and
  **`tests/v436`** copies of `tests/blocks` and `tests/compare` in format
  3.1. `leanchecker` gives the expected verdict on all of them, except the
  `*_chain*` files of `tests/levels`, on which v4.38.0-rc1 does not finish:
  its work doubles with each of their 100 nested `imax`. It gives the
  expected verdicts on the same files with 12. Where a declaration uses a
recursor that the file does not write out, the fast engine leaves it to the
reference engine. The files named `_written` have the recursor, so that the
fast engine is tested as well.

`scripts/gen_reader_tests.py --all` damages the lines of a file in about
3,000 ways. Lojok accepted none that `leanchecker` refuses. It rejected one
that `leanchecker` accepts, a repeated key inside the header. That is fixed,
and lojok declines only if the format's version itself is repeated.

Of 800 random pairs of levels, `leanchecker` v4.38.0-rc1 agrees with lojok
on all. In format 3.1, v4.36.0 rejects 44 inductive types that lojok
accepts. The types are sound: v4.36.0 fails while it checks the
recursor, because it compares `imax (imax (v+1) 2) w` with
`imax (max (v+1) 2) w` and does not see that the two are equal. It only
does so in an inductive block, where it makes the level parameters anew.
lojok does not copy this.

## Numbers that Lean refuses to compute, 2026-12-24

Lean's kernel refuses a number of more than `LEAN_NAT_MAX_SIZE` bytes (128 MB
by default) and a power or shift by 2^32 or more. lojok has the same limits,
but its fast engine compares the arguments of two equal operations before it
computes them, so it accepted `2 ^ 33554432 = 2 ^ (33554431 + 1)`. Lean
computes the power first and rejects the file. Of 1,290 random files checked
with `LEAN_NAT_MAX_SIZE=64`, lojok accepted 118 that `leanchecker`
v4.38.0-rc1 refuses for this reason. All of them were true statements. The
reference engine agreed with `leanchecker` on all files but six, which neither
finished in 6 seconds.

When equal arguments show that two such numbers are equal, the fast engine now
also computes them where Lean does (`_size_check` in `lojok/fast.mojo`). A
number over the limit leaves the declaration to the reference engine, which
works in Lean's order. Unused arguments of type `Nat` are compared like the
others, because Lean compares them. `tests/limits` has the cases with the
verdicts of v4.36.0 and v4.38.0-rc1.

One difference is left. The fast engine evaluates `let`, applied `fun` and
projections of constructors on the way in, so it cannot tell
`2 ^ ((fun x => x) 33554432)` from `2 ^ 33554432` and accepts them as the same
term. Lean sees two different terms, computes them and refuses. The statement
is true in this case too.

Operations on numbers below 2^64 are computed on the way in too
(`_nat_call`), so `2 ^ (33554431 + 1)` on bare literals would become the same
term as `2 ^ 33554432`. Here lojok does follow Lean: when it makes a power,
shift, product, sum or successor on closed numbers, it estimates the size
(`_op_bytes`), and leaves the declaration to the reference engine if the
number may be over the limit. The estimate never is too low for terms built
from literals with Lean's operations. The `raw` cases of `tests/limits` show
it. 1,950 random statements, run with `LEAN_NAT_MAX_SIZE=1024`, get the
verdict of leanchecker v4.38.0-rc1.
