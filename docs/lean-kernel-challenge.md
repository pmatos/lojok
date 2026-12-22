# Lean Kernel Challenge benchmarks

The [Lean Kernel Challenge](https://competition.sair.foundation/competitions/lean-kernel-stage2/overview)
(Stage 2, December 2026 to March 2027) ranks Lean files by how many
instructions the official kernel needs to check them. lojok cannot enter,
because every submission is measured with the official Lean 4.37.0 kernel.
Its nine problems are still useful here: four of them make the kernel
compute, which mathlib rarely does.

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
