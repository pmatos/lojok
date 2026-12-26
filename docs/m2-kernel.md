# M2: the reference type checker

This note records how lojok checks axioms, definitions and theorems, and
which official behaviours it follows. The code is in `lojok/level.mojo`
(universe levels), `lojok/expr.mojo` (terms), `lojok/kernel.mojo` (the type
checker) and `lojok/check.mojo` (checking an environment).

## What the official checker does

`leanchecker --from-export` does not check declarations in file order. It
calls `Lean.Kernel.Environment.replay` (`src/Lean/Replay.lean`), which:

- never checks unsafe or partial constants, and never adds them to the
  environment, so a checked declaration that uses one fails with "unknown
  constant";
- checks every other constant after the constants it uses, recursively, so
  a dependency cycle fails with "unknown constant" where it closes (a
  theorem that uses itself, as in `014_selfProof`);
- does not check constructors and recursors directly: it compares them with
  the ones generated when their inductive type is added;
- removes `Quot.mk`, `Quot.lift` and `Quot.ind`, adds `Quot`, and compares
  all four with the export afterwards.

Each declaration is checked by `environment.cpp` (`add_axiom`,
`add_definition`, `add_theorem`, `add_opaque`) with a fresh type checker,
so every cache lives for one declaration only.

## How lojok matches it

lojok checks declarations against the whole loaded environment, in file
order or, for large files on one thread, in an order in which each still
comes after all it uses (see "The order of names" in
[m7-instructions.md](m7-instructions.md)). It has these rules
(`TypeChecker.find_const`):

- An unsafe or partial constant is absent. It is never checked, and a
  lookup of it fails, as in replay.
- The declaration being checked is absent while it is checked, so a
  self-reference fails.
- A constant declared later in the file is present, because replay would
  have checked it first. lojok has not checked it yet, so the reference
  makes the outcome unknown. lean4export writes declarations in dependency
  order: init, std and the other corpora have no such references. The same
  holds for the recursor `T.rec` of a type that comes later or is itself
  unknown, even if the file lacks it, because Lean generates it.
- Declarations that use each other in a circle are an error in replay. When a
  reference to a later declaration makes an item unknown, lojok looks for
  such a circle once and rejects the file if there is one.

Every declaration that replay checks ends in one of three states:

| State | Meaning |
|---|---|
| ok | the check passed and used only ported code |
| failed | the check failed and used only ported code, so the official kernel fails too |
| unknown | the check reached code that is not ported yet, or the declaration is a kind lojok does not check yet |

The verdict is reject if any declaration failed, decline if any is unknown,
and accept otherwise. A failure is trustworthy even when the declarations
it depends on are unknown, as long as it only read data that replay
verifies: if one of those declarations is invalid, the official kernel
rejects that one instead, and the verdict is reject either way.

Two rules keep that condition true:

- **Unverified metadata.** Replay rebuilds each inductive type from its
  level parameters, `numParams` and constructor types, and compares the
  constructors and recursors it generates with the export. It never
  compares an inductive's `numIndices` or `isRec`, yet projections and the
  structure test used by struct eta and unit-like eta read them. A failure
  in a check that read either field of a block lojok has not checked ends
  unknown. Since M3, a checked block's records hold the computed values,
  so the rule only matters when a block's own check was unknown.
- **Only kernel errors fail.** A declaration fails only on an error that
  the official kernel throws (messages prefixed `kernel:` in the code).
  Any other error is resource exhaustion or a bug in lojok, and exits 3.

`TypeChecker.unsupported` marks the current declaration unknown and stops
checking it at once. An unknown declaration cannot become accept or
reject, so finishing its check would only cost time. On `init`, finishing
them ran out of term memory on `ListSlice.toList_mkSlice_rci`, which keeps
unfolding without recursor reduction.

In M2, recursor and quotient reduction, the Nat and String literal
extensions and inductive declarations were not ported yet and reached
`unsupported`. M3 ported all of them; see
[m3-inductive.md](m3-inductive.md).

Ported in full: levels (`normalize`, `is_equivalent`, `is_geq`, the
simplifying `mk_max` and `mk_imax`), inference for every expression kind,
`whnf_core` and `whnf`, lazy delta reduction with the official hint order and
same-definition argument shortcut, the conversion order including proof
irrelevance, function eta, structure eta, unit-like eta, and projections.
M2 followed nightly-2026-11-14. Since 2026-11-26 lojok follows v4.36.0:
proof irrelevance after cheap `whnf_core`, structure eta only on full
constructor applications, and unit-like eta only for constructors without
fields.

## Terms

The checker builds terms in a scratch region of the store, above the
loaded nodes, and resets it after each declaration. Scratch nodes have the
same layout and metadata as loaded ones, plus an `fvar` kind, and they
are hash-consed among themselves (see below). The region is reserved
address space for 2^28 nodes. Running out exits 3.

Expressions are not hash-consed, so a node id is a pointer, not a value.
lojok uses id equality only where the official kernel uses pointer
equality (`is_eqp`), and `expr_eq` (structural, ignoring binder names and
binder info, with a hash early-out) where it uses `==`. Functions that
change nothing return their input id.

Caches are keyed by node id; the official kernel keys them by structural
equality. Every cached function is pure within a declaration, so this
only lowers the hit rate. `--verify-caches` recomputes every hit without
caches and compares the results; any mismatch exits 3.

## Verification

- `tests/must_decide.txt` lists the 37 tutorial tests that need no
  inductive types, plus `140_falseFromUnsafe` and `141_falseFromPartial`,
  which test the skip rule (both reject with "unknown constant").
  `scripts/run_tests.py` fails if any of them declines. All 39 get the
  official verdict.
- `scripts/compare_jobs.py` compares dumps and full-check verdicts between
  `-j 1` and `-j 3` at tiny chunk sizes: no difference on 352 files.
- No test or fixture gets a wrong verdict, with `-j 1` or `-j 4`, and
  `scripts/diff_oracle.py` finds no disagreement with the official checker
  on the 350 small tests and fixtures.
- `--verify-caches` covers the inference, whnf, whnf_core, unfold,
  success and failure caches. It finds no mismatch on any small test, on
  init (5.0 M hits) or on std (9.6 M hits). The perf test
  `app-lam` cannot finish in that mode, because recomputing every hit
  without caches is exponential there.

## Corpora

Measured on 2026-11-22 with `-j 4`, on a machine busy with other jobs
(load average 40 to 70), so the times are upper bounds. "Checked" counts
the declarations that replay checks. "Unknown" includes every inductive
type, constructor, recursor and quotient, which are not checked yet.

| Corpus | Checked | Unknown | Failed | Forward refs | Check time | Peak RSS |
|---|---|---|---|---|---|---|
| init | 57,938 | 18,791 | 0 | 0 | 13 s | 0.48 GB |
| std | 100,096 | 32,574 | 0 | 0 | 34 s | 0.58 GB |
| cedar | 144,098 | 50,084 | 0 | 0 | 42 s | 0.64 GB |
| con-leche | 36,274 | 20,358 | 0 | 0 | 21 s | 0.60 GB |
| reachability | 4,224 | 1,692 | 0 | 0 | 0.6 s | 0.19 GB |
| cslib | 397,608 | 85,675 | 0 | 0 | 442 s | 1.26 GB |
| navier-stokes-euler | 124,850 | 48,726 | 0 | 0 | 346 s | 0.91 GB |
| mathlib | 714,712 | 151,782 | 0 | 0 | 932 s | 2.93 GB |

No declaration fails on any corpus, which matches the official verdict
(all eight are accepted). No corpus has a reference to a later
declaration, so checking in file order costs nothing. `--verify-caches`
on init and std recomputed all 5.0 M and 9.6 M cache hits without a
mismatch. The other corpora have not been verified this way yet.

The reference engine is far from the speed targets: it rebuilds terms by
substitution, as the official kernel does. Speed comes from the fast
engine in later milestones.

### Hash-consing checker terms

The first corpus runs ran out of term memory on cslib, navier-stokes-euler
and mathlib. On cslib it happened in `AdjoinRoot.instGroupWithZero._proof_7`.
The caches missed because every instantiation built a fresh copy of the
same term, while the official kernel's structural keys would have hit.
Scratch nodes are now hash-consed among themselves, so building the same
term twice gives the same id. That declaration now checks in 90 ms. A
generation counter empties the table at each reset, so the reset stays
O(1).
