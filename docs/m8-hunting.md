# M8: finding wrong verdicts first

On 2026-12-24 the arena added nine tests, and the lojok it had then failed three
of them: two wrong accepts with one cause, and one wrong reject. Both causes are
fixed, but the arena's version of lojok had them for a day, and the wrong reject
was found by the arena's test and not by us. This document describes how lojok
now looks for such files itself, every night, and what that found.

## Why each one got through

| Wrong verdict | What existed | Why it saw nothing |
|---|---|---|
| Accepts `f 1 = f 2` for an `opaque f` that ignores its argument (PR 20) | fixed tests, three verify modes | No test had an `opaque` where a `def` had been. The verify modes recompute a cached answer with the same rules, so a wrong rule passes. |
| Rejects a file whose format version is written with an escape (PR 27) | 3,000 damaged files | Files were only ever damaged, in search of wrong accepts. None was written differently with the same meaning, so nothing looked for wrong rejects. |
| Crash on a generated recursor under a wrong name (58a115e, never submitted) | 25,000 changed inductive blocks | The changes left names alone. |

The pattern is the same each time: the tests held what somebody had thought of,
and only one thing was varied. So the hunt varies everything that a file can
say, takes the verdict from Lean and not from the author of a test, and counts a
wrong reject, a decline, a crash and a slow file as much as a wrong accept.

## The nets

`scripts/hunt.py` makes new files out of the files in `tests/` (and the arena's,
with `LOJOK_ARENA`). Lean's kernel judges each one in a process that stays open,
in the version that the file's format asks for. lojok must agree. Four processors
make and compare about 8,000 files a minute.

| Net | Change | Looks for |
|---|---|---|
| `same` | the same content with other escapes, key order, ids, names or declaration order, or two files joined | wrong rejects |
| `record` | one field, flag, name or kind of a declaration | wrong accepts and crashes |
| `term` | a term replaced by an equal one, or by one that is nearly right | both |
| `convert` | a new claim that two terms are equal, one made from the other | both |
| `text` | a line changed as text | the reader |

Files with rare features (nested, mutual or indexed types, projections, `opaque`,
quotients, format 3.1, ...) are taken as often as common ones. Without that the
crash of 58a115e did not show in 80 seconds; with it, it took 31.

Two more programs cover what small strange files do not:

- `scripts/hunt_proofs.py` changes one thing in theorems and definitions of
  Lean's `Init` and `Std`, some 28,000 a minute, and compares with Lean's kernel.
- `scripts/hunt_arena.py` runs the arena's small tests as they are today, and
  those that its open pull requests add. So a new arena test is known the night
  before it counts. A pull request's Lean files are never compiled, because
  that would run a stranger's code; they are listed for a person to read.

`--variant` checks a share of the files again in another way: the real build,
the build with tiny caches, four threads, the order of names, that order with
four processes, short hashes with
`--verify-shallow`, `--verify-fresh`.

In one file of 12, a constructor is marked unsafe as well. For format 3.1 this
means nothing, as Lean makes the constructors itself, but lojok then checks the
declarations in Lean's own order ([replay.mojo](../lojok/replay.mojo)), which no
ordinary file needs. The first runs on GitHub found four faults there.

## Every night

`.github/workflows/hunt.yml` runs all three for 45 minutes each night with a new
seed, and for 6 minutes on a pull request that changes the checker. A difference
fails the run. The summary names it, and the artifacts `differences-files` and
`differences-proofs` have the files, cut down; the summary shows those under
4 kB. A fault in the hunt itself fails the run too, but does not end it: the
summary has its traceback under "THE HUNT ITSELF FAILED".

The small files and the real proofs run on two machines, each with a memory limit
2.5 GB below what the machine has. On 2026-12-27 the program that changes proofs
walked one of them as a tree, though its terms are shared, and took all memory. It
no longer does, but the machine died, and the report on the small files was lost
with it: GitHub keeps no log of such a machine.

When a run fails:

1. Take the smallest file from the artifact, or make it again on the same commit
   with the `--replay NET:SEED:NUMBER` that the summary prints.
2. Ask both sides: `scripts/diff_oracle.py FILE` and `build/lojok FILE`.
3. Fix lojok. If it cannot follow Lean there, it must decline.
4. Put the file into `tests/hunt` with a `.yaml` that has Lean's verdict, and into
   `tests/must_decide.txt` if lojok decides it.
5. A difference that is meant to stay goes into `EXPLAINED` in `scripts/hunt.py`
   and into the next section. A wrong accept may only go there if Lean itself
   can be shown to accept the same proof, as for "own names".

## Differences that are meant to stay

| Name in the report | lojok | Reason |
|---|---|---|
| order | declines a declaration that uses a later one | Lean's checker adds the declarations in the order they need; lojok reads the file once. |
| missing | declines a use of a generated constant, or of one of the four quotient constants, that the export lacks | Lean generates it; lojok only uses what the file states. |
| wide counts | rejects a file with a count of 2^32 or more | v4.36.0 keeps such a count modulo 2^32. lojok does not copy that, see [m1-loader.md](m1-loader.md). |
| metadata | declines `mdata` inside an inductive type | Lean compares such types with the metadata, and rejects some. lojok drops metadata when it reads the file. |
| binder names | declines a nested type that occurs twice under binders with other names | The loader drops binder names, and Lean compares them there. |
| quotient names | format 3.1: declines a `quot` record whose name is not `Quot` or whose kind is another | v4.36.0 adds all four constants for any such record, whatever it says. No exporter writes one. |
| quotient names | format 3.2: declines quotient constants next to an unsafe declaration with the name of one | v4.38.0-rc1 drops the unsafe record and takes the kernel's own constant. |
| unclear header | declines a first line that repeats a key and that lojok cannot read as a header | It does not know which of the two formats is meant. |
| early literal | declines a string literal that Lean's order reaches before `String.ofList` and the like | Lean goes by the names. lojok first wants to see their types checked. Only files that need Lean's own order have this. |
| newer format | declines a format version after 3.2 | lojok does not know its rules. The hunt asks v4.36.0 about such a file, as it asks for any version but 3.2. |
| loose variables | format 3.1: declines a constructor whose type has a variable that nothing binds, if its record is unsafe | v4.36.0 binds the variable anew without a word, and does not compare the result with an unsafe record. If the record is safe, both reject. |
| own names | goes by the definition in a file that gives `Nat.add` and the like another meaning, and rejects literals there | Lean goes by the name alone. See "Trusted names" in [m3-inductive.md](m3-inductive.md). The hunt gives this reason only if Lean's kernel agrees with lojok about the same file with these names changed. So an accepted proof here is one that Lean accepts too when it has to go by the definitions. With another definition lojok also computes step by step, so large numbers end in a timeout or in "the terms reduce too deeply". |
| slow | gives the right verdict after more than 10 seconds | Some comparisons of huge powers run to the fast engine's limit before the reference engine decides. |
| slow in Lean too | gets no verdict in time, like Lean | |
| deep in Lean too | declines a proof that nests too many recursions | Lean's kernel stops with "deep recursion detected". |

## Does it work?

The hunt ran on old versions, with only the test files of that day:

| Version | Known fault | Found after |
|---|---|---|
| cfdaf2e | wrong reject of the escaped version | 1 s |
| cfdaf2e | wrong accept of `opaque` | 1 s |
| 58a115e | crash on a wrong recursor name | 31 s |

The nets were improved until they found the last two, so these times say that
such faults are found now, not that any other fault would be.

A second measure does not depend on known faults. A script put 1,067 single
mistakes into the checker's source, one at a time (a condition reversed, a check
left out, a number off by one). Many have no effect on any verdict. The 2,651
fixed tests show 310. 3,700 generated files, half a minute of hunting, show
about 240, and two such sets together 256. Of these 256, 32 are shown by no fixed test, and 86 of the 310 only by
the fixed tests. So the hunt adds to the tests and does not replace them.

What it cannot find: a mistake that Lean's own kernel shares, and one that needs
a large file, such as a table that grows past a limit. For the second there are
the runs on mathlib with the verify modes ([m4-parity.md](m4-parity.md)).

## What it found on 2026-12-25

On main 87f448c, which passed all 502 tests of the arena:

| Difference | Kind | Now |
|---|---|---|
| Format 3.1: a `natVal` with an escape or an underscore | wrong reject | read as v4.36.0 does |
| A use of `T.rec` that the file lacks, with `T` later in the file or itself undecided | wrong reject | declines |
| A nested type inside a type whose name ends in a number | internal error | checked |
| `mdata` inside an inductive type, where Lean compares it | wrong accept, harmless: without its metadata the type is sound | declines |
| Definitions that use each other in a circle | did not end | rejects |
| Format 3.1: a block whose types disagree on their parameters | needless decline | decided |

The first runs on GitHub, on 2026-12-26, found these:

| Difference | Kind | Now |
|---|---|---|
| Format 3.1: an unsafe or partial declaration named `Quot`, which LeanChecker v4.36.0 looks for among the declarations it added | wrong accept, harmless: nothing can use it | rejects |
| Arithmetic in a file whose inductive types need the replay plan, for example one with an unsafe constructor in a safe type | no verdict, out of memory: `2 ^ 20` was computed step by step | natively, as in other files |
| The same files with powers over Lean's limit | wrong accept, harmless: the statements are true | rejects |
| The same files, with a projection out of a type that nothing names before | wrong reject | Lean's order counts the type's name |
| The same files, with a string literal before `String.ofList` | wrong reject | declines |
| The same files, with a variable in a constructor's type that nothing binds | wrong reject | declines |
| An ill-typed definition such as `(fun x => x x) (fun x => x x)` before a type it uses, and a theorem that unfolds it | crash: the recursion had no end | declines once half of the stack is used |
| A format version such as `" 3.2.0"`, with a space | read as 3.2 by lojok, as 3.1 by the hunt | 3.1, like any line without a proper version |
| A repeated key in a header without a format version | needless decline | 3.1 |

The run of 2026-12-27, repeated on another machine with the same seed, compared
238,677 small files and 614,400 changed proofs. It had no unexplained wrong accept, and one fault:

| Difference | Kind | Now |
|---|---|---|
| A file that needs the replay plan, with a constructor whose record says that it belongs to another constant | wrong reject | Lean's order ignores that field, and so does the plan |

On 2026-12-28 two hunts with other seeds found one more each:

| Difference | Kind | Now |
|---|---|---|
| A proof that nests 16,777,216 recursions, which Lean refuses for their depth | crash: the fast engine counted its steps, but they filled its stack of 4 GB first | the fast engine looks at the stack every 2^18 steps and stops at half of it, and the reference engine declines |
| The format version `"3.2 .0"`, with a space after the 2 | wrong accept, harmless: v4.38.0-rc1 accepts the same declarations | 3.1, like any line without a proper version |

The cases are in `tests/hunt`.
