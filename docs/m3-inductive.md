# M3: inductive types, quotients and literals

This note records how lojok checks inductive declarations and the
quotient, and how it reduces recursors, quotients and literals. It builds
on [m2-kernel.md](m2-kernel.md). The code is in `lojok/inductive.mojo`
(the port of `inductive.cpp`), `lojok/quick.mojo` (a shorter way for most
blocks), `lojok/quot.mojo` (`quot.cpp`),
`lojok/nat.mojo` (Nat literal arithmetic), `lojok/names.mojo` and the
reduction code in `lojok/kernel.mojo`.

## What replay does with inductive types

Replay (`src/Lean/Replay.lean`) never sends a constructor or recursor to
the kernel. When it reaches an inductive type it:

1. builds one declaration from that type's `all` list, its `numParams`
   and level parameters, and the `ctors` list of each type in `all`, with
   each constructor's type looked up by name;
2. sends it to `environment::add_inductive`, which generates the inductive
   values, constructors and recursors;
3. at the very end, compares every exported constructor and recursor with
   the generated constant of the same name (`checkPostponedConstructors`,
   `checkPostponedRecursors`). The comparison is the derived `BEq` on
   `ConstructorVal` and `RecursorVal`: every field, with expressions
   compared by `Expr.eqv` (binder names and binder info ignored, `let`
   nondep flags compared).

The exported inductive values are never compared. The official
environment holds the generated ones, so `numIndices`, `isRec`,
`isReflexive` and `numNested` in the export do not matter.

LeanChecker removes `Quot.mk`, `Quot.lift` and `Quot.ind` before replay;
replaying `Quot` adds all four, after checking that `Eq` has the expected
shape. Afterwards it compares the exported four with the added ones.

## How lojok matches it

An inductive line becomes one block of records. lojok checks the block at
its first record:

- It builds each declaration from the type and constructor records
  on the line. An irregular list or constructor record can require
  the replay traversal described below.
- `add_inductive` follows the official code step by step, including
  `check_uniform_ind_occs`, nested elimination and restoring, and both
  extra checks after restoring. Constants generated so far live in
  `TypeChecker.tmp`, so every lookup sees exactly what the official
  environment holds at that phase. The caches are cleared at each phase
  and whenever the level parameters change, because the official code
  makes a new type checker per call.
- Each generated constructor and recursor is compared with the exported
  record of the same name. A difference is a rejection. A matching record
  is marked verified.
- The block's inductive records are overwritten with the computed
  metadata, and the block is marked checked. From then on reading that
  metadata is trusted; before, a failure that read it is unknown (the M2
  rule).
- At the end, every safe constructor, recursor and quotient record that
  was never matched is a rejection, as in replay's postponed checks,
  unless its block is unknown and might have generated it.

The line-based checker has several exceptions.

- **Generated but not exported.** The official environment has a
  generated recursor even when the export omits it. The sequential
  checker adds it to the environment after the file's records
  (`Env.n_file`, found through `Env.generated`), keeping the nodes the
  block made. An item may use it
  only when it names a safe record of that block directly: replay
  replays that record, and so adds the block, before the item. Otherwise
  replay's hash order decides, and the outcome is unknown. A parallel run
  that meets such a use checks again on one thread, so the verdict does
  not depend on the thread count. When the export has a record of that
  name that is marked unsafe, lojok still has nothing to use, and a later
  reference is unknown.
- **Records of other blocks.** A generated name that matches a
  constructor or recursor record of another block is taken only if some
  block generates it, which lojok knows only for earlier checked blocks.
  Otherwise the outcome is unknown.
- **The three quotient names.** LeanChecker removes the records named
  `Quot.mk`, `Quot.lift` and `Quot.ind` whatever their kind or safety, and
  its post-check requires each to equal the kernel's constant. lojok keys
  this on the name too: such a record is never checked by itself, the
  name is absent until `Quot` is checked, and an unmatched record is a
  rejection. The `tests/inductive/quot_name_*` fixtures cover it.
- **Temporary names.** Nested elimination creates auxiliary types named
  `_nested.I_n`, which leave the environment once the block is added. If
  one of their names clashes with an exported declaration, the official
  kernel fails only if replay added that declaration first, which depends
  on replay's hash order. The exceptional replay path checks the block
  against the declarations that were actually added first.

`let` nodes now keep their `nondep` flag (`F_NONDEP`), because replay
compares it. It is the only flag that describes a node itself rather than
its subterms, so it is not inherited by parents. It is part of the node's
hash and identity, and `expr_eq` compares it.

### Comparing instead of generating

Since 2026-12-24 most blocks of a 4.38 export never reach `add_inductive`.
`lojok/quick.mojo` compares the exported recursors with the constructors
directly and makes no terms. It handles blocks in the plain form that Lean
writes: each type is a Pi type that ends in a sort without unfolding, a
recursive field is `Pi xs, I params indices`, and nothing is nested. On
mathlib that is 7,458 of 7,542 blocks.

It only accepts. Whatever it does not accept, for any reason, goes to
`add_inductive` from the start, which alone rejects or declines. So one
statement has to hold: **`add_inductive` accepts what `quick_block`
accepts, and its constants are the exported ones.** The argument goes along
the steps of `add_inductive`:

1. *Types.* The fast engine checks each type, as it checks an axiom's. The
   parameters of the later types and of the constructors are the first
   type's, term for term (the official kernel accepts equal ones as well).
   The universes are compared with the same level functions.
2. *Constructors.* While they are checked, the block's types are axioms, as
   in the official kernel. `fast_pi_sorts` returns the universe of each
   field, and it must not be above the type's. A field that names a type of
   the block must be `Pi xs, I params indices` with the block's own level
   parameters, where neither the types of xs nor the indices name one. That
   is strict positivity without unfolding, which is stronger.
3. *Flags.* `hasEta`, `hasProjections`, `isK`, `hasLargeElim` and
   `isImpredicative` meet the conditions of `check_projs_eta`,
   `check_k_target` and `check_large_elim`. The numbers of indices, fields
   and rules, `isRec`, the level parameters and `all` are what
   `add_inductive` would compute.
4. *Recursors.* The generated type is a fixed arrangement of the terms from
   steps 1 and 2: parameters, motives, minor premises, indices, major
   premise. `rec_type_ok` walks the exported type and asks at each place
   for the term that `add_inductive` puts there. `rule_ok` does so for the
   rules. The exported recursor is then equal to the generated one in the
   sense of `Expr.eqv`.
5. *Checks of the recursors.* Their types are checked by the fast engine
   once the block is published, as before. A rule needs no check:
   `add_inductive` asks that its type is the motive applied to the
   constructor's indices and the constructor, and by step 4 the minor
   premise says just that.

The terms in a recursor stand under more binders than in the constructor.
`lifted(t, e, under, l)` decides whether e is t with its loose variables
renumbered: the innermost ones by one distance, the parameters by another,
which is at least as large. The renumbering keeps the order of the
variables. The loader already knows, for every node, a representative that
all its copies with other variables share (`Store.reps`), and which
variables the node reads (`Store.masks`). Two copies of one term are equal
up to a renumbering that keeps the order, and there is only one that takes
one set of variables to the other. So `lifted` compares the sets and is
done, without looking inside. Where the sets are not exact it walks both
terms, 200,000 nodes per block at most.

Annotations (`outParam` and the like) are left out of the generated
recursors' binders. `transparent` makes sure that they are defined as in
Lean, so that the type without them is the same type.

**Nested blocks** still go through `add_inductive`. After it has restored
the nested types, the official kernel checks the constructors, the
recursors and their rules again. For constants that the export declares,
lojok lets the fast engine do that after the block is published, as it did
for the types of other recursors.

When the export lacks a constructor or recursor of a nested block, its checks
do not wait: the rules may name the missing constant, which only the check of
the block itself knows. The first version did not do this. It crashed when
such a block was the last of the file and declined some right files.

How this is tested:

- With any `--verify-*` flag every block is checked in both ways, and a
  block that only the comparison accepts ends the run with exit code 3.
  There is none in init or mathlib. `LOJOK_X_QUICK=0` turns the
  comparison off, and `LOJOK_FAST_LOG=1` names the blocks it left to
  `add_inductive`.
- `tests/recursors` has types of forms that programs rarely use, and next to
  each the same type with one place of the recursor or the type wrong.
  `leanchecker` gives the expected verdict on all.
- 175,000 changed copies of blocks from m2, init, p100k and
  `tests/recursors` got the same verdict from the version before.
- Of 47 faults put into a copy of `quick.mojo` on purpose, one at a time,
  the changed blocks and the test files find 45. The other two are a
  hypothesis about the wrong type's motive, and an `outParam` that is not
  Lean's. Both give a recursor that is not well-typed, which step 5 finds.

## Forged `all` lists

Replay never looks at how the export groups records into lines. It builds
each block from the `all` list of the type it reaches first, looks every
name up in the flat constant map, and adds the block to what is already
there. Replay walks `NameSet`s, which sort by `Name.hash`, so with
inconsistent lists the verdict can depend on the names alone: renaming
one type flips leanchecker's verdict on `tests/inductive/all_swap_order_*`.

When the export's inductive records can make line grouping or declaration
order matter, `lojok/replay.mojo` plans the same traversal as Lean. It
ports `Name.hash`, `Name.quickCmp`, and
`ConstantInfo.getUsedConstantsAsSet`. A full check of such a file follows
that plan on one thread. The checker uses an environment containing only
the declarations already added, including any generated constructors and
recursors. It compares postponed records at the end.

An `all` entry naming an unsafe type uses that record's type and
constructors. A non-inductive record contributes its name and type with
an empty constructor list. A missing record yields Lean's default
constant, with an anonymous name and type `_inhabitedExprDummy`. A
listed constructor also supplies its name and type through the constant
map, regardless of record kind. The kernel checks the resulting block.
The `all_noninductive_*` and `nested_replay_*` pairs each show a rename
that changes the reference verdict.

## Reduction

- **Recursors**: `inductive_reduce_rec`, with K-like reduction
  (`to_cnstr_when_K`), structure eta on the major premise
  (`to_cnstr_when_structure`) and literal majors turned into constructor
  applications.
- **Quotients**: `quot_reduce_rec` for `Quot.lift` and `Quot.ind`, enabled
  once `Quot` is checked.
- **Nat literals**: `Nat.succ` and the fourteen binary operations, with the
  official size limits (the `LEAN_NAT_MAX_SIZE` environment variable,
  parsed as the official kernel does, else 128 MiB; the count argument
  of `Nat.pow` and `Nat.shiftLeft` must fit in 32 bits). Sizes are counted
  as the runtime does: 8 bytes per 64-bit limb, at least one.
- **String literals**: expansion to `String.ofList` of `Char.ofNat`
  literals, in projections, in conversion and as recursor majors.

### Trusted names

The official kernel gives `Nat`, `String` and `ByteArray` literals and the
native operations their usual meaning by name. An export that defines one of
those names differently can then prove `False`, and `leanchecker` accepts it.
lojok checks the names once per file (`lojok/prelude.mojo`), so here it
rejects files that the official kernel accepts:

- **Literals** abbreviate terms: a numeral is built from `Nat.zero` and
  `Nat.succ`, a string is `String.ofList` of a `List` of `Char.ofNat`, a byte
  array is `ByteArray.mk (Array.mk ...)` of `UInt8.ofNat`. A literal has a type
  only if the constants in it have the types this needs. Otherwise a
  declaration that uses one is rejected.
- **Native operations** (the fourteen on `Nat`, `ByteArray.size` and
  `ByteArray.getAsNat!`) are used only if the definition and everything it
  depends on match a Lean release. Each closure is hashed with SHA-256, and
  `lojok/prelude_table.mojo` lists the accepted digests. Theorems count by
  their statement only. Any other definition is unfolded like an ordinary
  one: sound, but slow on large numbers.

A Lean release that changes one of these definitions needs new digests from
`scripts/prelude_table.py`, or its files lose native arithmetic. `--stats`
prints a `prelude` line with what the file qualified for.

`tests/prelude` (written by `scripts/gen_prelude_tests.py`) holds a proof of
`False`, which the official kernel accepts, for each native operation and for
string literals. It also has other unusual preludes, valid ones included. Two other names are
trusted without harm: `optParam` and its relatives, dropped from the types of
constructor fields, because the type of the recursor is then checked in full
(`optparam_not_id`), and `dontcare`, which only fills unused variables.

### D3: bignum arithmetic

All arithmetic is Mojo. `lojok/nat.mojo` has the operations on values of one
or two limbs in registers, addition, subtraction, comparison, the bitwise
operations and shifts of larger ones.
`lojok/bignum.mojo` has their multiplication, division, modulo, gcd and
powers, and `lojok/transform.mojo` the products of the largest.

M3 used libgmp for `bignum.mojo`'s part, because it cannot move the
instruction count of a corpus. Measured with `--stats` (`nat_ops`,
`nat_big_ops`):

| Corpus | Nat operations | With a multi-limb operand |
|---|---|---|
| init | 163,291 | 699 |
| reachability | 75,397 | 0 |
| navier-stokes-euler | 250,797 | 12 |
| mathlib | 1,118,546 | 3,128 |

The user asked for pure Mojo on 2026-12-22 unless it cost much speed. Most of
it is faster. Instructions per operation, result allocation included
(callgrind, `x86-64-v3`, random operands of n limbs, 2n by n for division):

| Operation | Limbs | libgmp | Mojo | Mojo / libgmp |
|---|---:|---:|---:|---:|
| Multiply | 2 | 2,003 | 578 | 0.29 |
| Multiply | 4 | 2,154 | 702 | 0.33 |
| Multiply | 16 | 3,872 | 2,595 | 0.67 |
| Multiply | 64 | 20,372 | 27,174 | 1.33 |
| Multiply | 128 | 59,293 | 56,433 | 0.95 |
| Multiply | 256 | 169,972 | 117,629 | 0.69 |
| Multiply | 1,024 | 1,124,350 | 558,703 | 0.50 |
| Multiply | 4,096 | 7,544,656 | 2,459,682 | 0.33 |
| Divide | 2 | 2,365 | 1,404 | 0.59 |
| Divide | 4 | 2,771 | 1,708 | 0.62 |
| Divide | 16 | 4,787 | 3,889 | 0.81 |
| Divide | 64 | 22,395 | 31,140 | 1.39 |
| Divide | 128 | 68,813 | 119,407 | 1.74 |
| Divide | 256 | 243,018 | 363,273 | 1.49 |
| Divide | 1,024 | 2,119,790 | 2,540,717 | 1.20 |
| Gcd | 2 | 3,928 | 7,142 | 1.82 |
| Gcd | 4 | 9,108 | 12,551 | 1.38 |
| Gcd | 16 | 36,590 | 46,749 | 1.28 |
| Gcd | 64 | 190,057 | 240,913 | 1.27 |
| Gcd | 256 | 1,421,488 | 1,830,295 | 1.29 |
| Gcd | 1,024 | 13,598,169 | 21,945,690 | 1.61 |

- Below about 16 limbs, preparing GMP's `mpz_t` structs cost more than the
  arithmetic.
- From 88 limbs, products use number-theoretic transforms in vectors of
  `Float64`. The three primes are below 2^49.5, so rounding errors are exact
  numbers too, and every step is exact. The bounds are in the comments of
  `transform.mojo`.
- Division and gcd of many limbs stay behind GMP. Gcd takes quadratic time
  here, and less in GMP, so the gap grows with the size.

A wrong digit could make lojok accept a wrong proof. `scripts/test_nat.py`
checks 297,398 results against Python's integers, with operands chosen to
reach the rare carries and quotient corrections; pre-commit and CI run it.
Where the operation also exists in one or two registers, that result is
checked too.
During development, 20 million random cases also agreed with GMP.

## Verification

- `tests/must_decide.txt` lists all of `tutorial/`, `bugs/` and `other/`
  (181 tests) plus the six `tests/loader/meta_*` fixtures. All get the
  official verdict. The metadata fixtures now accept, as replay does.
- `tests/inductive/` holds mutations of two tutorial tests with verdicts
  from the pinned nightly: every compared constructor and recursor field
  (rejected), `isReflexive` and `numNested` (accepted), a dropped recursor
  (accepted officially, declined by lojok), a dropped constructor record
  (rejected) and a wrong `Quot.lift` type (rejected).
- `tests/inductive/uniform_*` changes a type's own parameter in one
  recursive occurrence, either in a constructor of the nested type or in one
  of the container it is nested in. The containers store the parameter, have
  it only in the type, recurse under a Pi, have an index, or are mutual. 60
  such files, made from exports of ten valid types, got the same verdict and
  the same message from lojok and from leanchecker 4.38.0-rc1; 17 of them
  are kept, with three of the valid types.
- `scripts/diff_oracle.py` finds no disagreement on the 313 small tests
  and fixtures, nor on the 31 corner cases.
- For each bad test whose first official error differs from lojok's, the
  difference comes from order: replay checks dependencies first and
  compares recursors last. With `LOJOK_KEEP_GOING=1`, lojok reports every
  failure; the official failing declaration is among them, or the export
  carries a recursor that the kernel cannot generate (for example
  `False.rec` with `k` set, which real exports never have).
- `--verify-caches` finds no mismatch on any target test or fixture. On
  init it did not finish within 50 minutes: with recursors reducing,
  recomputing every hit without caches is far more expensive than in M2.
  Verifying the corpora needs a cheaper mode (for example sampling hits),
  left for M4.
- `scripts/compare_jobs.py` finds no difference between `-j 1` and `-j 3`
  on 389 files.

## Corpora

`LOJOK_BLOCKS_ONLY=1` checks only the inductive blocks and the quotient.
With it, all 7,129 inductive blocks of mathlib and the quotient generate
exactly the exported constructors and recursors (7.6 s), and no record is
left unmatched; the same holds for the 1,614 blocks of
navier-stokes-euler.

Measured on 2026-11-22 with `-j 4` on a machine shared with other jobs.

| Corpus | Verdict | Checked | Check time | Peak RSS |
|---|---|---|---|---|
| init | accepted | 58,544 | 20 s | 0.47 GB |
| std | accepted | 101,143 | 70 s | 0.58 GB |
| cedar | accepted | 146,055 | 85 s | 0.61 GB |
| con-leche | accepted | 36,744 | 190 s | 5.65 GB |
| reachability | accepted | 4,410 | 24 s | 1.39 GB |
| cslib | accepted | 401,982 | 299 s | 1.81 GB |
| navier-stokes-euler | accepted | 126,465 | 689 s | 0.85 GB |
| mathlib | accepted | 721,842 | 1,956 s | 5.22 GB |

All eight corpora are accepted, as officially. On mathlib the largest
declaration (`CategoryTheory.instIsIsoIndCoimageImageComparison`) builds
35 million scratch nodes.

"Checked" counts declarations, inductive blocks and the quotient.

Memory grew on con-leche and reachability, where proofs by evaluation now
run to the end. On reachability one declaration
(`Bench.Arena.dag_reachable._proof_1`) builds 17 million scratch nodes.
Lowering this is M5 work.

## Stack depth

Six perf tests (`proj-applied-struct*`, `unfold-before-literal*`) that
declined in M2 crashed with SIGSEGV once recursors reduced: the checker
recursed past its 256 MiB stack. With a 4 GiB stack all six get the
expected verdict in at most 25 s. Only the checker thread gets that stack
(`CHECKER_STACK_BYTES`); only touched pages cost memory. A thread that
cannot be started is now a resource error (exit 3), and lojok never
reports a result unless the checker ran: before, the default result was
an accept.
