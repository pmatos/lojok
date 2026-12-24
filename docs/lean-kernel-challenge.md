# Lean Kernel Challenge benchmarks

The [Lean Kernel Challenge](https://competition.sair.foundation/competitions/lean-kernel-stage2/overview)
(Stage 2, December 2026 to March 2027) ranks Lean files by how many
instructions the official kernel needs to check them. lojok cannot enter,
because every submission is measured with the official Lean 4.37.0 kernel.
Its nine problems are still useful here: four of them make the kernel
compute, which mathlib rarely does. Without the reading of the file, lojok
needs between 5% and 47% of the official kernel's instructions on them.

## Generate and run

```sh
elan toolchain install leanprover/lean4:v4.37.0
scripts/gen_challenge.py                                      # or name problems
scripts/run_tests.py --jobs 1 tests/generated/challenge       # verdicts
scripts/bench_challenge.py                                    # cost against leanchecker
```

`gen_challenge.py` builds the organizers' example submissions from
`SAIRcompetition/lean-kernel-stage2` at commit `03d976f` and writes 37
exports to `tests/generated/challenge/` (about 0.7 GB). The inputs are the evaluator's public
ones, and the expected answers come from its reference implementation. The
official ranking uses hidden inputs from the same ranges.

| Problems | Exports of each |
|---|---|
| `bft`, `ggm`, `ot-complete`, `shamir-bgw`, `shannon` | `main`: the theorem and its closure |
| `bell`, `divisorsum`, `keccak256`, `tau` | `correct`: the proof of `impl n = spec n`; six cases of `impl n = v` by `Eq.refl`; `base`: the closure of `impl` |

A case minus `base` is the cost of the computation alone, which is what the
challenge ranks. Everything else includes reading the file.

Four problems need a cached Mathlib subset. `ggm`, `ot-complete` and
`shamir-bgw` download the full Mathlib cache and compile CSLib modules,
which brings `build/challenge/` to about 13 GB.

## Results on 2026-12-24

Callgrind counts at `-j 1`, profile-guided `x86-64-v3` builds, with the
problem's `base` subtracted, so without reading the file. "Before" is
commit `7faf9aa`.

| Case | official | lojok before | lojok | Change | lojok / official |
|---|---:|---:|---:|---:|---:|
| tau T1-0 | 569 M | 163 M | 127 M | −22% | 0.22 |
| tau T2-0 | 3,161 M | 942 M | 741 M | −21% | 0.23 |
| tau T3-0 | 17,221 M | 4,091 M | 3,253 M | −20% | 0.19 |
| bell B1-0 | 752 M | 311 M | 270 M | −13% | 0.36 |
| bell B2-0 | 2,264 M | 1,161 M | 1,051 M | −9% | 0.46 |
| bell B3-0 | 9,448 M | 4,773 M | 4,413 M | −8% | 0.47 |
| divisorsum D1-0 | 111 M | 26 M | 13 M | −48% | 0.12 |
| divisorsum D2-0 | 1,077 M | 393 M | 125 M | −68% | 0.12 |
| divisorsum D3-0 | 10,705 M | 3,925 M | 1,229 M | −69% | 0.11 |
| keccak256 H1-0 | 570 M | 59 M | 28 M | −53% | 0.05 |
| keccak256 H2-0 | 3,747 M | 446 M | 185 M | −59% | 0.05 |
| keccak256 H3-0 | 58,233 M | 6,972 M | 2,905 M | −58% | 0.05 |

`base` alone (tau / bell / divisorsum / keccak256) takes 176 M / 430 M / 161 M / 192 M
in lojok and 632 M / 7,043 M / 387 M / 815 M in the official kernel.

The profiles of the old version showed little arithmetic on Keccak-256 and
divisorsum. Most of the work was making values: every operation on small
numbers became an application in the tables that make values unique, then a
lookup in the caches, then a result. What changed:

- **Numbers below 2^64 lie in their value's record**, not in the pool of
  limbs, and are computed in one register. Operations on numbers below 2^128
  use two, without lists of limbs. The general code gets only results that
  don't fit.
- **Operations on known numbers are computed at once.** When an operation is
  about to be applied to numbers, or to values already known to reduce to
  numbers, the result takes the place of the application. That skips
  the application's arguments, record and entries in the caches. It is the
  value that `reduce_nat` would give later. It never takes more than a few
  steps: powers, shifts and products that don't fit 64 bits are left as they
  are. Numbers that Lean may refuse to compute go to the reference engine.
- **Recursors read literals directly**, as zero or as the successor of the
  number before, without building `Nat.succ n`.
- **The results of derived rules are compiled.** Before, each use of a rule
  walked its result and replaced the variables, with a memo in a hash table.
  Now the result is turned once into a short list of operations that build
  it, each shared part once, and a use runs the list. No memo is left. This
  saved 6 to 13% on Keccak-256 and divisorsum.
- **Fields of a structure whose definition has more than 16 `let`s** are not
  computed one by one, because each would evaluate all the `let`s again. This
  is the round function of Keccak-256.
- **Squares** of 8 limbs or more are computed as squares, with about half the
  products. That saved 16% of tau T2-0 in builds without a profile.

On tau and bell about 60% of the rest is the transforms that multiply large
numbers. On Keccak-256 and divisorsum it is evaluation spread over many
functions.

`scripts/gen_number_tests.py` writes proofs about numbers around 2^32, 2^64
and 2^128, 37 of them wrong by an overflow, a shift by the full width or a
mixed-up literal. leanchecker 4.38.0-rc1 agrees with lojok on all of them.
All 72 variants of the 24 cases whose expected answer is off by 1, −1 or
2^64 are rejected.

## Results on 2026-12-22

lojok at commit `6980e82`, plain build (no PGO), `-j 1`, against
`leanchecker` v4.37.0. lojok and `leanchecker` accept all 37 exports. After the Lean 4.38 port (commit `e7141fd`) lojok still accepts
all 37. When the expected answer of a case is off by one, both reject it
(tried on the first case of each computation problem). `--verify-shallow 1` and
`--verify-fresh 1` find no mismatch on any export and abandon no hit.

The machine was a 4-vCPU cloud container without hardware counters, so this
table shows user CPU seconds from a single run. Small times are noisy.

| Export | lojok | official | lojok / official |
|---|---:|---:|---:|
| shannon | 0.40 | 0.89 | 0.45 |
| bft | 0.99 | 2.45 | 0.40 |
| shamir-bgw | 4.22 | 16.33 | 0.26 |
| ggm | 17.01 | 34.73 | 0.49 |
| ot-complete | 12.16 | 40.18 | 0.30 |
| keccak256 correct | 0.37 | 1.04 | 0.36 |
| tau correct | 3.72 | 13.00 | 0.29 |
| divisorsum correct | 1.53 | 3.74 | 0.41 |
| bell correct | 3.27 | 7.71 | 0.42 |
| keccak256, six cases | 20.88 | 64.28 | 0.32 |
| tau, six cases | 11.09 | 11.71 | 0.95 |
| divisorsum, six cases | 16.40 | 16.00 | 1.02 |
| bell, six cases | 4.98 | 3.86 | 1.29 |

lojok needs a quarter to a half of the official kernel's time on every proof
and on Keccak-256. On the other three computations it has no advantage.
Exact instruction counts from callgrind (`x86-64-v3` build without PGO),
with `base` subtracted, say the same:

| Case | lojok | official | lojok / official |
|---|---:|---:|---:|
| keccak256 H1-0 | 0.16 G | 0.57 G | 0.28 |
| tau T2-0 | 3.28 G | 3.16 G | 1.04 |
| bell B2-0 | 2.54 G | 2.26 G | 1.12 |
| divisorsum D2-0 | 1.25 G | 1.08 G | 1.16 |

The profiles suggest two different causes:

- On tau, 73% of lojok's instructions were inside libgmp, and 32% on bell.
  Both kernels used GMP for this work, so a faster evaluator changed little.
- divisorsum uses no GMP. Freeing memory takes 13% of its instructions,
  `memset` 11%, and one library function that callgrind could not name 18%.
  lojok's own evaluator functions are each under 5%. Allocation in the
  small-number path is the first thing to look at.

lojok has had its own arithmetic instead of GMP since then (see "D3" in
[m3-inductive.md](m3-inductive.md)). Both computations multiply numbers of
many limbs, which it does with fewer instructions. Profile-guided
`x86-64-v3` builds before and after that change, this time with `base`
included:

| Case | With GMP | Mojo only |
|---|---:|---:|
| tau T2-0 | 3.44 G | 1.59 G |
| bell B2-0 | 3.11 G | 2.70 G |
| divisorsum D2-0 | 1.18 G | 1.18 G |
| keccak256 H1-0 | 0.32 G | 0.32 G |

## Lean 4.37.0 against 4.36.0

Lean 4.37.0 writes the same export format as 4.36.0 (3.1.0), and lojok
checks every file in that format by the 4.36.0 rules. The 4.37.0 kernel has
different rules, though. In `src/kernel/`, between the tags `v4.36.0` and
`v4.37.0`:

1. `is_def_eq_core` tries proof irrelevance before the cheap `whnf_core`,
   not after it.
2. Structure eta pads a partial constructor application with free variables.
3. A recursor's major premise is no longer reduced when its type is a
   proposition.
4. Structure eta on a major premise depends on whether the recursor
   eliminates into every sort, not on whether the type is a proposition.
5. Inductive types and constructors with loose bound variables are rejected
   up front.

These change five of the 30 corner cases tried (the arena's at commit
`dbb57ce5`, without `nested-nonuniform-param`). lojok agrees with 4.36.0 on
all 30.

| Corner case | 4.36.0 and lojok | 4.37.0 |
|---|---|---|
| `eta-ctor` | reject | accept |
| `eta-struct-major-and` | reject | accept |
| `eta-struct-major-and-no-whnf` | does not terminate | accept |
| `eta-struct-major-no-whnf` | does not terminate | accept |
| `subject-reduction-redex` | accept | reject |

The 223 fixtures in `tests/inductive`, `tests/loader` and `tests/parallel`
get the same verdict from lojok and both official versions. The export
format version cannot tell the two rule sets apart; `meta.lean.version` can.
