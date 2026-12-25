# Prior art: how the fastest arena kernels work

This file summarises source reading of the leading arena checkers, done on
2026-11-21. Anchors are `file:line` in each project's repository at that date.
None of these claims has been reproduced by running the code. Numbers are from
the arena snapshot in [Roadmap.md](../Roadmap.md).

## The common pattern

The three leaders by instruction count, nano-lean, gruszka and sokonanoda, do
not use the official kernel's substitution algorithm for conversion. They:

1. evaluate terms into **hash-consed values with closures** (normalisation by evaluation, NbE),
2. **trim each closure's environment** to the slots its body reads, so closures that differ only in dead slots become the same value,
3. key every memo on value or environment identity, which makes the caches valid under binders,
4. give **each worker its own session** of caches that persists across declarations and only moves forward in file order, and
5. **skip work they can prove unnecessary**: unread arguments, proof arguments, the branches of a `casesOn` that are not taken.

pestka is substitution-based and uses about 3.2 times gruszka's instructions.
That is an upper bound on what NbE is worth on mathlib, not a measurement of
it. The two also differ in language (Aver compiled to Rust), level handling
and caching.

## nano-lean (Rust): 395 G instructions on mathlib

**Loader.** A serial parser with a read-ahead thread (`src/import/mod.rs:181`). Parallel scanning is off by default because the helper threads cost instructions (`src/bin/nl-fast.rs:228`). The scanner expects lean4export's key order and compares 8-byte words. It parses 8 digits at a time with bit tricks (`src/import/scan.rs:57`, `:499`) and falls back to serde for anything unusual. Imported terms are not hash-consed; nano-lean relies on the exporter's sharing. Bodies are built eagerly.

**Values.** `Sort | Pi | Lam | Neu | Nat | Str`, where closures carry `(env, universe substitution, body)` (`value_checker/value.rs:44`). Values and environments are hash-consed per worker. Environments longer than 64 collapse into flat frames (`eval.rs:31`, `:73`). Each value has a memo slot for `whnf_core`, `whnf`, `unfold` and `ty`, cleared by an epoch counter (`value.rs:24`).

**Caches.** Eval and infer memos keyed by `(expr, substitution)` for closed terms and `(expr, substitution, env pointer)` for open ones (`eval.rs:103`). Each definition's body is evaluated once per `(name, levels)` into a closure (`whnf.rs:157`). The hot tables are direct-mapped and lossy, 2^12 to 2^16 slots, and are emptied by bumping an epoch (`tables.rs:468`).

**Conversion** (`conv.rs:61`): pointer equality, then the equality and inequality caches, then bounded structural equality. Next come argument probes on equal heads with a step budget, then proof irrelevance (skipped when the type is plainly not a proof), then lazy delta that remembers recent unfoldings so the two sides can meet. Arguments that the body never reads, or whose type is a Prop, are not compared (`conv.rs:389`).

**Cheap inference.** The type of a lambda is a Pi with a lazily filled closure. Non-dependent codomains skip evaluating the argument (`infer.rs:70`, `:295`).

**Parallelism.** One read-only store, with one session per worker and no locks (`src/fast.rs:178`). A single atomic counter hands out contiguous runs of `remaining / (4 · workers)` declarations. Each declaration sees only constants with a smaller index (`value_checker/mod.rs:331`). For large inputs, a dependency-aware reorder keeps related declarations together so caches stay warm (`src/reorder.rs`). The exit code is the OR of failure classes.

**Memory.** A bump arena per worker, reset after a declaration once it passes 64 MiB (`fast.rs:303`). No teardown at exit.

**Risks.** "Derived rules" compile a definition unfolded 32 times into a decision tree, and are cross-checked only behind a feature flag. A local is shared across sibling scopes. Memo hits skip the step counter, so a declaration near the 200 M-step limit can pass warm and fail cold. Nat and String primitives are trusted by name.

## gruszka (Rust): 460 G instructions, 26 s wall on mathlib

**Input.** The arena wrapper first packs the NDJSON into Susz (below), then checks the Susz file. Terms are never built: a term is a Susz id. Shared terms live in 16-byte nodes plus an 8-byte "used bound variables" mask, in one reserved 96 GiB address range indexed by u32 id (`src/env.rs:52`, `:132`). Proof blocks are decoded on demand into per-worker slabs in the same range, so reading any term is one load.

**Values.** `Clo`, `Thunk`, `Neu`, `Sort` and `Lit`, 16 bytes each, plus a 32-byte record for memos: whnf, whnf_core, type, unfolding and a has-free-variable bit (`src/tc.rs:498`, `:645`). Values, environments and spines are all hash-consed. An environment slot that the body never reads becomes a `HOLE` (`tc.rs:2387`, `:2493`). This is what lets the hash-consing hit.

**What it never computes** (much of it learned from pestka and nano-lean):
- an argument whose binder is never read (`push_arg`, `tc.rs:2404`);
- the untaken branches of a `casesOn` or matcher, recognised by value shape rather than by name (`tc.rs:4403`, `:4558`, `:4612`);
- proof arguments, once the arguments before them agree; Prop positions come from the constant's type (`tc.rs:8178`, `:8246`).

**Ordering rules inside lazy delta** (`tc.rs:7169`, `:7477`, `:7885`):
- refute cheap argument differences first, last argument first, under a 256-tick budget;
- try a common head first under a budget;
- compare proofs before reducing them;
- make a Nat operation with non-literal operands wait while the other side can still unfold.

The author argues that these rules change only the order of steps, not which steps are allowed.

**Parallelism** (`src/main.rs`).
- Declarations are grouped by their first two namespace components. Each of four workers takes a contiguous part and hands out 32-declaration chunks from it.
- An idle worker takes the back half of the largest remaining part. A declaration that runs past 20 ms hands the rest of its chunk back.
- Sessions only move forward in file order, and they reset at 8 MiB.
- Shared facts carry the index of the declaration that produced them, and a fact is used only by later declarations (`tc.rs:1947`).
- The verdict is the first failure in file order (`first_fail.fetch_min`, then a final ordered scan).

**Memory.** About 2.0, 2.4 and 2.8 GB at 1, 4 and 8 workers. The shared base is about 38 M nodes. Proof blocks die with their session. `madvise` gives slab pages back.

**Deliberate differences from the official kernel.** It can decline when it hits its own limits. It folds Nat operations in whnf even with free variables. It drops `mdata` and refuses duplicate or anonymous declared names in the packer. It disagrees with official-nightly on 7 `either` tests.

## pestka (Aver, compiled to Rust): 1461 G instructions on mathlib

pestka follows the official substitution algorithm and shows how far that can
be pushed. Its best idea is **counted free variables** (`check/state.av:586`).
A free variable is named by a hash of its type and value plus how many
variables of that kind are already open. Re-opening an equivalent binder in a
later declaration then yields the same variable, so earlier cached results
hit. The author measured an 18–25% gain. gruszka keys the same idea by the id
of the type value (`pick_var`, `tc.rs:2751`).

pestka also inlines matchers into their callers' cached bodies once
(`check/tc.av:4299`). Like nano-lean, it compiles a definition unfolded 32
times into a decision tree.

## Susz: the packed format gruszka and pestka read

Susz is a binary form of lean4export output (`susz/docs/spec.md`).
- Ids are implicit and dense, and references are back-distances in LEB128.
- Proof-private expressions go into per-theorem blocks. On mathlib, 67 M of 105 M expressions are proof-private, found by a walk back from the last expression (`susz/src/pack/write.rs:167`).
- The packer uses word-at-a-time digit parsing and positional matching of lean4export's line shapes, with a strict JSON fallback (`susz/src/pack/lines.rs`).
- It parses chunks speculatively in parallel and then checks in serial that the ids were dense (`pack/par.rs:96`).
- Packing costs about 35 G instructions on mathlib.

**For lojok:** do the same parsing and the proof-ownership analysis in process, without writing a file. Keep the strictness, so that malformed input is still rejected or declined the same way.

## sokonanoda (Rust): 528 G instructions on mathlib

sokonanoda is a distant fork of nanoda, inspired by smalltt.

**Terms.** Expressions are globally hash-consed into 32-byte nodes with a loose-bvar count and a 64-bit used-bvar mask. Binder names are dropped (`term/expr.rs:21`).

**Values.** Glued values sit in a per-thread arena, with memo slots for step, whnf and type (`checker/value.rs:185`, `:240`). An `Unfold` value keeps a constant application folded until something needs it to unfold. Environments are interned cons lists pruned to the term's mask, so eval and infer caches are keyed by `(pruned env, expr id)` (`eval.rs:40`).

**Conversion** (`checker/conv.rs`):
- pointer equality first;
- positive and negative pair caches;
- a spine probe capped at 2048 steps for equal constants, where running out of budget means "undecided", not false;
- then proof irrelevance, then unfolding by hint.

Per-constant `Sig` masks skip arguments in Prop positions (`relevance.rs`).

**Cross-declaration reuse.**
- `checked_closed` lets a closed subterm that was already checked be re-inferred without checking it again (`infer.rs:173`).
- A whnf store, keyed by a 128-bit digest, keeps results across declarations. A key enters only after it has been seen twice, and every hit is verified (`eval/whnf_cache.rs:28`).

**Parallelism.** Inductives and quotients are checked serially in one pre-pass. Then threads claim 64-declaration chunks from an atomic counter, with sessions that reset at 9 MB (`tc.rs:13`, `:83`).

**Differences from nightly** (12 `either` tests):
- Its level comparison works by case splitting, so it accepts the `imax-*` tests.
- It congruence-checks recursor heads before iota, so it accepts `alg-conv-trans-quot-left`.
- It normalises nested occurrences, so it rejects `nested-redex-aux`.
- It has older eta rules.
- It also folds `pow` without a size guard and `Nat.succ` of a literal eagerly.

## mathgraph (Rust): 912 G instructions on mathlib

mathgraph is a fork of an older sokonanoda, tuned by an automated controller
that enables optimisations only after Callgrind checks pass (`src/flash.rs`).
It runs on two threads and parses on the main thread. It wrongly accepts 7
`bugs/` tests that sokonanoda has since fixed. The lesson for lojok: every
closure and cache key must include the level substitution, the context and the
pruned environment.

## The official kernel at v4.36.0

This is the behaviour lojok must match on exports of format 3.1. The next section lists what changes for format 3.2. Sources are in `src/kernel/` at tag `v4.36.0` of `leanprover/lean4` (commit `611c117`). It is the kernel of the Lean release that produced the arena exports. Until 2026-11-26 the reference was `nightly-2026-11-14`; the table below lists how the two differ.

**Conversion order** (`type_checker.cpp:1128-1203`):
1. Quick check: pointer or structural equality, or a recorded success.
2. `Bool.true` shortcut.
3. Cheap `whnf_core` and the quick check again.
4. **Proof irrelevance on the reduced terms.**
5. Lazy delta.
6. Same constant, same fvar, or same projection.
7. Full `whnf_core`, recursing if anything changed.
8. Congruence on applications, then function eta, struct eta, String literal expansion and unit-like eta.

**Lazy delta** (`:962-1019`, `:1051`):
- `is_def_eq_offset` first, then `reduce_nat` but only when both sides are free of free variables, then one unfolding step.
- The greater definition height unfolds first. Theorems count as opaque.
- The arguments-first shortcut applies only when both sides are the same *regular* definition and the pair has not failed before. It compares arguments last to first.

**Caches**, all per checker, which means per declaration:
- inference;
- whnf;
- `whnf_core` (stored only in full mode);
- unfold;
- success and failure pair sets.

There is **no union-find**, by design.

**Expression metadata** is one 64-bit word per node (`expr.h:123`): the hash, an approximate depth, flags for free variables and level parameters, and the loose-bvar range. Structural equality ignores binder names and binder info. It returns early on pointer equality and on a hash mismatch.

**Substitution.**
- `instantiate` and `instantiate_rev` skip subterms whose loose-bvar range is below the offset, and cache results by (pointer, offset).
- `instantiate_lparams` skips subterms without level parameters.
- `abstract` skips subterms without free variables.

**Nat** (`:668-699`):
- The operations: `succ`, `add`, `sub`, `mul`, `pow`, `gcd`, `mod`, `div`, `beq`, `ble`, `land`, `lor`, `xor`, `shiftLeft` and `shiftRight`. There is **no `log2`**.
- Size guards apply to `pow` (`LEAN_NAT_MAX_SIZE`) and to `shiftLeft`.
- Operands are reduced with full whnf.

**Recursors** (`inductive.h:61-119`):
- K-like reduction first.
- The major premise is always whnf'd.
- Literals are turned into constructors.
- Structure eta on the major is skipped when the major's type is a Prop.

**Eta** (`type_checker.cpp:852-869`, `:1115-1125`):
- Struct eta needs a full constructor application, of the parameters and every field.
- Unit-like eta needs a non-recursive structure whose constructor has no fields.

**How v4.36.0 differs from nightly-2026-11-14 and master:**

| Behaviour | v4.36.0 (and v4.35.0) | master | nightly-2026-11-14 |
|---|---|---|---|
| Proof irrelevance position | **after cheap `whnf_core`** | before | before |
| Struct eta on a partial constructor application | **no** | pads with fvars | pads with fvars |
| whnf of a Prop recursor major | **always** | skipped | skipped |
| Gate for struct eta on a major | **Prop test** | large elimination | large elimination |
| Recursive predicates such as `Acc` eliminate into `Sort u` | **allowed** | Prop only | allowed |
| Unit-like eta | **zero fields** | zero fields | extended: Pi codomains, Prop or unit-like fields |

These explain the 9 `either` tests where v4.36.0 and the nightly disagree. On two of them, `eta-struct-major-no-whnf` and `eta-struct-major-and-no-whnf`, v4.36.0 does not terminate: it whnfs a Prop major that has no weak head normal form. `tests/reference_either.txt` records them as `timeout`.

The other differences between v4.36.0 and the nightly do not change verdicts. They are `size_t` refactors and a bound of 2^32−1 on projection indices in `to_proj_idx`. No structure has that many fields, so both kernels reject such a projection.

Most arena exports, mathlib included, come from Lean 4.36.0. Its exported recursors therefore keep large elimination for recursive predicates. lojok must not adopt master's Prop-only rule, or `Acc.rec` and `WellFounded.rec` will not match.

### Rules for matching the reference's verdicts

1. Follow the reference's conversion order exactly. In particular, reduce recursor and quotient heads with cheap `whnf_core` before any congruence on them.
2. Use the arguments-first shortcut only for the same regular definition. If a budgeted probe runs out, fall through to unfolding; never answer false.
3. Cache only exact pairs. Never close equalities transitively.
4. Copy v4.36.0's eta rules: struct eta only on full constructor applications, and unit-like eta only for constructors without fields.
5. Compare levels with the official normalisation (`is_equivalent`, `is_geq`), not by case splitting.
6. Fold Nat operations only on closed terms, with the official operation set and guards, and try `is_def_eq_offset` first.
7. Find nested-inductive occurrences syntactically, without normalising.
8. Keep large elimination for recursive inductive predicates.
9. Include the level substitution, the context and the pruned environment in every closure and cache key.

## The official kernel at v4.38.0-rc1

Lean 4.38 writes export format 3.2. At arena commit `54aba96` (2026-12-21) init, std, mathlib, cslib and nearly all small tests use it. lojok checks such a file by the v4.38.0-rc1 rules (`Store.v438`). The older corpora stay on format 3.1 and the v4.36.0 rules.

| Subject | v4.38.0-rc1, compared with v4.36.0 |
|---|---|
| Inductive flags | The export states `isImpredicative`, `hasProjections`, `hasEta`, `hasLargeElim` and `isK`. The kernel checks each against the type instead of deriving it when it needs it. |
| Projections and struct eta | Allowed by `hasProjections` and `hasEta`, not by a Prop test on the term. |
| Recursors without large elimination | Have no reduction rules. |
| Struct eta | A partial constructor application is padded with fresh variables. |
| Unit-like eta | Also for Pi types that end in one, and for structures whose fields are all propositions or unit-like. |
| Partial recursor applications | Eta-expanded and reduced when the major premise is a structure or K-like. |
| Proof irrelevance | Before cheap `whnf_core`. |
| Prop recursor majors | Not reduced to whnf first. |
| Universe levels | A complete comparison runs when normalisation leaves the question open. |
| String literals | `String` and `ByteArray` literals have projections; a literal is no longer expanded into `String.mk` during conversion. `ByteArray.size` and `ByteArray.getAsNat!` compute on literals. |
| Quotient | `Quot.lift` lives in `Sort (max 1 u)`, and any quotient record adds all four constants. |
| Export reader | Ids in order, integers only, valid UTF-8, no unknown keys. The header's value and `mdata` data are skipped, so repeated keys inside them are accepted. |

lojok's fast engine leaves out partial struct eta and the recursor eta rule. It may only accept, so there it falls back to the reference engine.

Where lojok declines although v4.38.0-rc1 decides: a reference to a later declaration, a generated constant the export lacks, JSON nested more than 64 levels, metadata inside an inductive type, and a nested occurrence that matches an earlier one but may differ in binder names, which the loader drops.

The `bad-prelude/` tests forge definitions such as `Nat.add`. `leanchecker` trusts the prelude, and the arena's entry for it declines them. lojok checks the prelude and rejects all 26; see [Trusted names](m3-inductive.md#trusted-names).

## Ideas ranked for lojok

1. **Check against the file prefix, with no dependency waits.** Load everything, enforce "declared earlier" at each lookup, stamp shared facts with their declaration index, and use forward-only sessions per worker. Workers never wait for each other.
2. **NbE over hash-consed values and environments, with trimmed closures and inline memo slots.** This is the core instruction saver in all three leaders.
3. **A columnar term store in one u32-indexed address range, filled by a word-at-a-time parser in process.** Proof-private terms stay lazy and local to a worker.
4. **The "what not to compute" set:** unread arguments, untaken `casesOn` branches, Prop and unused argument positions, budgeted refutation, and a cache of failed pairs.
5. **Scheduling for cache locality:** namespace or dependency grouping, contiguous chunks, stealing half of the largest part, and free variables named by type so caches hit across binders.

These ideas can conflict with official verdicts in two ways. First, ordering
heuristics can turn an official timeout into an accept. That is allowed, since
it only makes us faster. Second, any rule that changes which reductions happen
can change verdicts: eta variants, Nat folding with free variables, projections
out of Props. lojok copies only the first kind, and checks each one against
the corner-case tests.
