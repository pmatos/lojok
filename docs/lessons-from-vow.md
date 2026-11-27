# Lessons from the Vow kernel

lojok is the second Lean kernel in this family. The first, `vow-lean-kernel`
(`$HOME/dev/vow-lean-kernel`), passes the full tutorial suite but needed
7 hours and 27 GB on `init`, where the official kernel needs 50 seconds and
0.5 GB. Most of that gap came from the Vow toolchain and from early design
choices, so lojok keeps the lessons and drops the architecture.

Source material: the Vow repo (`plan/`, `arena/DRY-RUN.md`, git history) and
its project memory under `~/.claude/projects/-home-pmatos-dev-vow-lean-kernel/memory/`.

## Design choices not to repeat

| Vow choice | Problem it caused | lojok rule |
|---|---|---|
| De Bruijn context with types "baked" at a creation depth | Off-by-one lifts, a false reject (`Acc.recC._unary`), and caches that had to be disabled under binders | Use locally nameless terms with unique free variables, as the official kernel does. Caches keyed on closed terms stay valid under binders. |
| Caches disabled whenever a binder was open | 99% of def-eq work on `Char.ofOrdinal_ordinal` re-checked pairs that had already been seen | Key every cache on terms whose free variables are unique ids, so a hit is always valid. |
| Unmemoised DAG walkers (`instantiate`, `lift`, `abstract`, `has_loose_bvar`) | Exponential re-expansion of shared subterms (grind-ring-5 went from 27 s to a timeout) | Cache the loose-bvar range and flags on every node. Skip closed subterms in O(1). Memoise every walker per call on (node, offset). |
| `infer_let` instantiating the whole body per `let` | Quadratic cost on let chains | Instantiate a chain of lets in one pass. |
| In-band sentinel `2^32 - 2` meaning "not a literal" | Wrong results for real Nat values near 2^32 | Never encode "absent" inside a value range. Use `Optional` or a flag. |
| Only `Nat.ble`/`Nat.beq` accelerated | `decide (a < b)` got stuck for large `a` | Implement nightly's whole Nat extension: `succ add sub mul div mod gcd beq ble land lor xor shiftLeft shiftRight pow`, with its size guards. There is no `log2`. Use arbitrary precision everywhere. |
| Fuel caps as a safety net | Fuel became a termination bound that silently changed verdicts; caches that skipped fuel changed results | Do not ship fuel-based declines. If a guard is needed, it must only ever turn into a decline, and it must be counted the same way with caches on or off. |
| Binder names part of hash-consing identity | Two alpha-equivalent types hash to different nodes, so pointer equality misses | Hash and compare structure without binder names and binder info. |
| Positive def-eq cache consulted in the middle of its own derivation | A false accept (issue #80) | A stored "equal" fact must come only from a derivation that did not read the cache for the same pair. Cache only exact pairs, as nightly does with its success and failure sets. Never close equalities transitively (no union-find), because the `alg-conv-trans-*` corner cases depend on it. |

## Observations from Vow debugging

These were learned while debugging the Vow kernel against Lean 4.29 exports.
They are not checked against the nightly source. Where they conflict with
nightly's `src/kernel/`, the source wins.

- **Recursor rule RHS.** A rule's RHS is `fun params motives minors fields => body`. It has no binders for induction hypotheses, because those come from recursive recursor calls.
- **Rules may name constructors of other inductives** (derived recursors). Do not reject them out of hand. Do validate the ones that belong to the current block.
- **Prod and PProd.** lean4export writes many `Prod` field accesses as `Proj(PProd, i, x)`. Def-eq has to relate projections with recursor applications across these structure types. Do not turn stuck recursors into projections inside whnf, because that makes reduction depend on the side.
- **Levels.** Never change the canonical form that `max` or `imax` produce while building terms. Add equivalences to level comparison only. Normalise levels the way the official kernel does (`is_equivalent` and `is_geq`).
- **No native SInt, UInt or BitVec reduction.** The official kernel accelerates only Nat and String literals. Fixed-width integers reduce through `BitVec → Fin → Nat` with ordinary delta, projection and iota.
- **Structure eta for stuck recursors.** Vow eta-expanded the major premise when `S.rec` was stuck on a single-constructor structure. The official kernel (v4.36.0) always whnfs the major and does this only when the major's type is not a Prop, so follow `inductive.h` instead.
- **Proof irrelevance needs the type of the type.** Check that the inferred type is a `Prop` before comparing two proofs as equal.

## Process lessons

- **Get ground truth from the reference kernel first.** Before touching any soundness-critical code, run `leanchecker --from-export` on the input. Several Vow investigations chased "expensive proofs" that the official kernel checks in milliseconds.
- **Measure, optimise, measure.** Optimisation work starts from a measurement on the real input, not from a plan's earlier numbers. Report the delta after each change.
- **Do not time fast-forwarded runs.** Skipping to declaration N leaves caches cold, so it is fine for checking a verdict and wrong for timing.
- **Run every reject fixture in any soundness check.** A false accept only shows up on input that must be rejected.
- **Cache verify mode.** Any new cache needs a mode that recomputes each hit without the cache and counts mismatches. Mismatches must be zero over `tests/` and the big corpora.
- **OOM must never look like a reject.** Map resource exhaustion to an error exit (3), never to 1.
- **Stack size.** The whnf and def-eq recursion needed a 64 MiB stack. `ulimit -s` only covers the main thread, so worker threads must set their own stack size.
- **Long background runs.** Use `pgrep -af <binary>` to find running checkers. A `ps | grep path` pattern missed relative argv0 and led to five duplicate runs.
- **External repos.** Any issue, PR or comment on a repository the user does not own needs explicit permission first. That includes the arena repo.
