# M6: parallel checking

This note records how lojok checks with several threads and meets the M6
exit criterion: the same verdicts with `-j 1`, `-j 4` and `-j 8` on the
whole suite, with the mathlib wall time and the instruction overhead of
threading recorded. It builds on [m5-scale.md](m5-scale.md).

Since 2026-12-28 a large file is checked by several processes instead, see
"Processes in the order of names" below, and one thread reads the file unless
`LOJOK_READ=threads` is set, see "One reader". What this section says about
checking holds for files with fewer than 65,536 items, for the verify modes,
and for a file in which something does not pass.

## Design

`-j N` already split the loading. It now also gives the checker N worker
threads. `-j 1` keeps the sequential loop, unchanged, as the reference.
`--trace` and `--only` always run sequentially.

Caches belong to one declaration, so no fact passes from one declaration
to the next except the outcomes of inductive blocks and of the quotient.
Those are the only facts that must flow forward in file order. The checker
therefore splits the work in two:

- **The main thread** checks the inductive blocks and the quotient, in
  file order, on its own copy of the environment and of the name table.
  A block check appends generated rules, adds names for nested types and
  rewrites the computed metadata of its inductive records, and none of
  that may change under a worker. After each block it publishes the
  outcome to the shared environment: `block_ok`, the index that set it,
  the computed metadata and any generated constant the export lacks. It
  then advances the **frontier**, the index of the next block it has not
  finished.
- **The workers** take the other declarations in file order from a shared
  counter. A declaration starts only below the frontier, so it sees every
  block before it and none after it. Each worker has its own store and
  checker. A worker's store shares the loaded terms and the name table,
  copies the level tables and literal pools, and makes its scratch nodes
  in an id range of its own.

Three facts are read with the index of the item that reads them, so an
item never sees a block after it, as in file order. The facts are
`block_ok_at` for trusted inductive metadata, `missing_at` for generated
constants the export lacks, and the index of the record that checked the
quotient.

The outcomes go into one slot per item. A sweep then combines them in file
order, exactly as the sequential loop does. It counts, reports the first
failure and raises the first resource error, so the verdict and every
`--stats` count do not depend on the thread count. The postponed checks
of replay then run on the main thread.

### Stopping after a failure

The sequential checker never starts an item after the first failure. A
worker could, and an item after an ill-typed declaration can loop
forever: `tests/parallel` holds two such inputs. In one, a theorem
forces the unfolding of an ill-typed `(fun x => x x) (fun x => x x)`.
In the other, an inductive type's constructor does. Both are rejected at
`-j 1`, and neither finished at `-j 8` in the first version.

Every failure or resource error now lowers a shared stop index, with an atomic minimum. No item
after it starts, and every checker polls the index every 4,096 reduction
steps and abandons an item after it. The poll shares the flag that the
verification step budget already tests, so a run without `-j` tests one
flag, as before. Every item before the first failure still runs to the
end, so the parallel checker terminates whenever the sequential one does.

### Other changes

- The checker no longer adds a name while it checks a declaration: `dontcare`
  is interned once. While workers run, the shared name table is frozen,
  and adding a name raises an internal error. That check found the
  `dontcare` case.
- A worker returns the pages of its scratch nodes above 4 M nodes after a
  declaration that used more.
- The node ids of all scratch ranges must stay below 2^32. A worker's range
  is 300 M nodes at `-j 8` on mathlib and shrinks above `-j 14`, to
  168 M at `-j 24`. A declaration that needs more fails with a resource
  error, never with a wrong verdict. The largest seen so far needs 197 M,
  on con-leche under `--verify-shallow 1`.
- The roadmap's "work stealing" is a shared counter over the declarations
  in file order. Every worker takes the next run of them (see below), so no
  partition is fixed in advance.

### Runs of neighbours (2026-12-23)

Since M7 the caches live for a session of declarations, not for one, so it
matters which worker checks what. Workers took one declaration at a time,
which gave each of them every eighth declaration and a cold cache for work
that a neighbour had just done. A worker now takes a **run** of up to 4,096
neighbouring declarations (`LOJOK_X_RUN`). A run is never longer than the
remaining declarations divided by four times the worker count, so the last
ones are short. Each worker still goes forward in file order, so a cached
fact serves only later declarations, as before.

Mathlib (Lean 4.38.0-rc1) on a cloud machine with 4 CPUs, build without a
profile. A step is one evaluation, inference or reduction that no cache
answered:

| Run | Steps | Over `-j 1` | Values made |
|---|---:|---:|---:|
| `-j 1` | 206.3 M | | 71.8 M |
| `-j 8`, 1 (before) | 289.9 M | +41% | 109.2 M |
| `-j 8`, 64 | 258.3 M | +25% | 95.3 M |
| `-j 8`, 256 | 247.9 M | +20% | 90.7 M |
| `-j 8`, 1,024 | 239.2 M | +16% | 86.6 M |
| `-j 8`, 4,096 | 234.1 M | +14% | 84.5 M |
| `-j 8`, 16,384 | 232.1 M | +13% | 83.3 M |
| `-j 1` with a worker's session and cache sizes | 228.3 M | +11% | 81.9 M |
| `-j 1` with only a worker's session size | 226.4 M | +10% | 81.4 M |

The last two rows are what runs can reach at best: the rest is that eight
workers share the memory budget, so each has shorter sessions. The size of
the caches hardly matters. The run with a worker's sizes took no more CPU
time than `-j 1` with the large ones (170 and 177 s, one run each on a noisy
machine). So sharing one set of caches between the workers, a much larger
change that also needs a new soundness argument, was not tried.

**Pages.** A table's page was read before it was written, which cost two
faults, and the second one interrupts every CPU that runs a worker. A new
session also gave its tables back and took fresh ones. On inputs of at least
4 M expressions a worker now gets the pages of its large tables at once and
clears them in place. System time on mathlib at `-j 8` fell from 37 to 22 s.
`-j 1` does neither, because page faults cost no user instructions.

**Timings.** Mathlib on a desktop with 6 fast and 2 slow cores, with the
committed profile:

| Build | Wall | User instructions | Peak memory |
|---|---:|---:|---:|
| `-j 8`, before | 18.9 s | 268.3 G | 13.7 GB |
| `-j 8`, runs of 1,024 and pages | 16.6 to 17.7 s | 236.3 G | 13.7 GB |
| the same, runs of 4,096 | 16.3 to 17.0 s | 232.8 G | 13.7 GB |
| the same, sessions half as long | 17.0 to 18.2 s | 240.8 G | 11.2 GB |
| the same, sessions twice as long | 18.0 to 18.8 s | 232.5 G | 18.4 GB |
| `-j 1`, before | 58.3 s | 164.9 G | 11.5 GB |
| `-j 1`, after | 58.1 s | 164.6 G | 11.5 GB |

Longer sessions save instructions and still lose time, so memory traffic
counts for more than repeated steps there. The runs of 4,096 became the
default.

**The other instructions.** `-j 8` takes 16% more steps than `-j 1` but 44%
more instructions. Callgrind on init (13.9 G against 9.9 G, without the
clearing of memory, where it counts every byte) shows why: the parallel
loader costs 1.5 G more than the sequential one, hashing every loaded
expression before the workers start costs 0.5 G, and every step called the
function that polls for a failure elsewhere, 0.4 G and as much as 0.2 G more
in its callers. A step now makes that call only when a poll is due, every
4,096 steps and once at the start of each declaration.

**With the faster engine of the seventh round** (docs/m7-instructions.md),
same desktop, mathlib, medians of three runs:

| Build | Wall | User instructions |
|---|---:|---:|
| `-j 8`, without runs, pages and polling | 18.6 s | 245.6 G |
| `-j 8`, with them | 15.6 s | 210.7 G |
| `-j 1`, either | 48.8 and 48.3 s | 109.2 and 109.1 G |

The gap to `-j 1` grew to 93%, because the engine got faster only there. The
workers' checker had become an instance of its own, `FastChecker[V, False]`,
which the profile's training on one thread never reached, so LLVM compiled
it as cold code. `scripts/pgo.sh train` now also checks its files with
`-j 4`. Those runs count a quarter for that instance and a twentieth for the
code that both share, so that `-j 1` does not pay for it. On m2, the start of
mathlib, `-j 4` takes 8.77 G instead of 9.59 G (without clearing memory), and
`-j 1` 0.1% less than before. Most of what is left over `-j 1` there, 2 G of
3.6 G, is the parallel loader, which still read lines the old way (the next section
changes that).

### Less work on one thread (2026-12-23)

With a build without a profile, a mathlib run at `-j 4` spent 18 of its 64 s
where only one thread worked: 11.5 s in `find_copies` (see
[m7-instructions.md](m7-instructions.md)), 4.6 s in loading, which waited for
its slowest single-thread stage, and 1.5 s in hashing every term. The workers themselves were well balanced: they waited
10 ms for inductive blocks, ended within 1 ms of each other, and no long
declaration came near the end. So the work went into the one-thread parts:

- **Loading is a pipeline.** The main thread still takes the chunks in file
  order, but only for names, levels, operands that refer to them, and
  declarations. A second thread, one chunk behind, finishes the other nodes.
  Chunks are 16 MiB instead of 64, so each stage starts early.
- **Copies are found by a thread of its own**, behind the
  second one, and it goes on while the workers check (until 2026-12-28; now
  the second thread finds them). An item waits until the
  search has passed every term that it can see. The wait saves time but the
  verdict does not need it: the loader first writes each node's own number
  as its representative, which is always right, since it only says that no
  copy is known. The search fetches ahead what later nodes need, and its
  table has 20 bytes for each of 0.75 places per node instead of 24 bytes for
  each of 1 to 2 places. That matters because it overlaps with the workers'
  tables: with the larger table, mathlib ran out of 15 GB.
- **Terms are hashed on demand** also with threads. Two workers may hash the
  same term at once, but they write the same value, with atomic stores.
- **Chunks are read by layouts too.** `_chunk_lines` gives runs of app, lambda
  and Pi lines to `_term_lines`, which `-j 1` uses
  ([m1-loader.md](m1-loader.md)). It starts after the chunk's first
  expression, whose id is checked when the chunk is taken, and it leaves the
  nodes for the second thread to finish. Loading mathlib with 4 threads takes
  8.8 s of CPU instead of 11.2.
- **Two workers start late.** The search and the main thread's blocks each
  need a CPU at first. So the last worker starts after the search, and the
  one before it after the blocks. (Without the search, the last one now waits
  for the blocks.)

`-j 1` still finds copies while it reads the file.

The words that the search shares with other threads are outside its struct.
At first they were fields. A method with `mut self` may keep fields in
registers and write them back, and `join` did: it put back an old count of
finished nodes after the search had written a newer one, and the workers
waited forever.

`--stats` prints `threads_ms`: the setup, the blocks and the whole check,
then, summed over the workers, the time they waited, the time between the
end of each and of the last one, and their CPU time.

Mathlib (Lean 4.38.0-rc1) on a cloud machine with 4 CPUs and 15 GB, builds
with a profile, `before` being PR 13. All runs accept it:

| Run | Wall | User | System | Peak RSS |
|---|---:|---:|---:|---:|
| `-j 4`, before | 41.7 and 41.1 s | 121 and 122 s | 13 and 14 s | 12.0 GB |
| `-j 4`, now | 32.2 and 29.9 s | 121 and 107 s | 5 and 7 s | 11.9 GB |
| `-j 8`, before | 47.7 s | 138 s | 22 s | 13.6 GB |
| `-j 8`, now | 36.5 s | 129 s | 12 s | 13.7 GB |

On a desktop CPU with 6 fast and 2 slow cores (three runs each at `-j 8`, one
at `-j 1`):

| Build | Wall, median | User instructions | Peak memory |
|---|---:|---:|---:|
| `-j 8`, PR 13 | 19.5 s | 268.0 G | 13.7 GB |
| `-j 8`, with runs of neighbours (PR 14) | 17.0 s | 236.3 G | 13.5 GB |
| `-j 8`, with this section too | 12.6 s | 227.2 G | 13.7 GB |
| `-j 1`, PR 13 | 57.6 s | 164.9 G | 11.5 GB |
| `-j 1`, with this section too | 57.2 s | 164.9 G | 11.5 GB |

Both tables are from before the faster engine of the seventh round. With it,
on the cloud machine, `before` being PR 14 with the same engine:

| Run | Wall | Checking | User | Peak RSS |
|---|---:|---:|---:|---:|
| `-j 4`, before | 30.0 and 37.0 s | 26.6 and 28.0 s | 89 and 94 s | 12.2 GB |
| `-j 4`, now | 28.9 and 28.3 s | 20.8 and 20.3 s | 91 and 89 s | 12.1 GB |
| `-j 6`, before | 37.3 s | 29.7 s | 100 s | 11.9 GB |
| `-j 6`, now | 31.4 s | 24.2 s | 105 s | 11.9 GB |

The rest of the wall time is loading, which here depends on how much of the
file is still in memory: 3.4 s in the first run and 7 to 9 s in the others.
At `-j 8` both need about 14 GB, and some runs are killed on this machine.
The `-j 1` counts by callgrind equal those of PR 14 within 0.02% on init and
m2.

On the desktop CPU, with the faster engine (medians of three runs at `-j 8`,
one run at `-j 1`):

| Build | Wall | User instructions | Loading | Peak memory |
|---|---:|---:|---:|---:|
| `-j 8`, PR 14 | 15.2 s | 192.8 G | 2.2 s | 13.8 GB |
| `-j 8`, with this section too | 11.2 s | 147.4 G | 1.2 s | 14.1 GB |
| `-j 1`, PR 14 | 48.4 s | 109.0 G | 7.0 s | 11.7 GB |
| `-j 1`, with this section too | 48.6 s | 109.0 G | 7.1 s | 11.7 GB |

The 45 G less are not in the checking. On mathlib, the threads of both builds
check the same 812,809 declarations in the same number of steps (within 0.1% at
`-j 4` and `-j 6`). By callgrind, loading takes 43 G less. By the
counts on m2, hashing only the terms that need it saves about 8 G more, and
the search for copies takes about 6 G more than the single-threaded one.

The runs of neighbours above are part of the difference in the first table. Without them,
the changes of this section took one run from 46.2 to 43.0 s.

`scripts/compare_jobs.py` found no difference from `-j 1` in the 1,167 tests
outside `perf/`, and all 1,219 tests are right at `-j 1`, `-j 4` and `-j 8`.
On init and std, the thread's copies equal those of `find_copies` for every
node, and `--verify-shallow 1` and `--verify-fresh 1` at `-j 4` found no
mismatch on init, std and mathlib. For the reader, 213,540 damaged versions of
one small export (29 bytes put in or exchanged at every place of each kind of
line, and random damage) and 510 of a 120 MB one were loaded with one thread
and with several: the parallel loader took none that `-j 1` refuses, and the
terms of the others were equal.

### Processes in the order of names (2026-12-28)

On 2026-12-27 the arena changed lojok's entry to `-j 8`. It adds up the
instructions of all threads, and mathlib went from 51.6 to 98.5 G. Most of the
difference was work done twice: the threads checked in file order, had smaller
caches and shorter sessions, and found copies in a pass of their own. The two
large savings of `-j 1`, the order of names
([m7-instructions.md](m7-instructions.md)) and a checker at a constant address,
need a checker that is alone in its process. So now each one is.

With `-j N`, a file with at least 65,536 items (or any with
`LOJOK_ORDER=names`) is checked like this (`_check_forked` in `check.mojo`):

1. The file is read by several threads, as before.
2. The process checks the inductive blocks and the quotient, in the order of
   names.
3. It starts N processes with `fork`. They share all memory that nobody writes,
   so the terms exist once. Each one has its own checker, with caches a half, a
   quarter or an eighth as large as those of `-j 1` (see "Caches by the number
   of processes" below).
4. Each takes runs of up to 16,384 neighbours in the order of names from a
   shared counter, always forward, and stops at the first item that does not
   pass.
5. The file is accepted if all N processes report that everything passed.
   Anything else ends them all, and lojok starts again in file order, with the
   threads described above. This includes a failure, an item the engines cannot
   decide, a crash and a process that the system stops for its memory. So only
   file order ever rejects or declines, and its message is the one shown.

**Why it is sound.** A process knows three things about an item before the one
that it checks: that it is there, that a block's metadata can be trusted, and
what its caches hold. An item counts as there only from its place in the order
on: `Env.done` and `block_ok` are empty after the fork, each process fills them
as it passes the places, and `find_const` refuses what is not there, as at
`-j 1`. So an item may rest on earlier places only, whichever process checked
those, and two items can never rest on each other. The caches start empty in
each process and serve only later places. Records that nothing checks (unsafe
ones, and the parts of the quotient) leave the order at the start, so they are
never there. If a block lacks a constant that its inductive type generates, the
constant has no place in the order, and lojok uses file order.

**Blocks without an end.** The blocks are checked before the definitions that
they use, and one of those may be wrong in a way that lets a block's types
reduce forever. File order never comes that far. So a block gets 4.2 M steps
and 5 s here, after which lojok uses file order (`tests/order/block_without_end*`).
The longest block in mathlib, `Lean.Meta.Grind.Arith.Cutsat.EqCnstr`, takes
0.8 M. Steps alone are no limit, because those on a term that grows get longer:
with 8 M of them the second test took more than a minute.

**Loading.** The thread behind the main one now does all that the sequential
loader does for a node while it reads: flags, copies and keys for the order of
names (`settle.mojo`), with the same code. In the table of copies a node's first
three places follow from its later operand, so that neighbouring nodes have
neighbouring places (`CopyTable[NEAR]`): the thread takes 6.3 s for mathlib
instead of 13.7. Name and constant lines are read by `_term_lines` too.

Mathlib, instructions by DynamoRIO, which counts about 0.6% less than the arena:

| Version | `-j 8` | `-j 1` |
|---|---:|---:|
| Before (published by the arena) | 98.5 G | 51.6 G |
| Processes, copies and keys in passes of their own | 78.7 G | |
| Copies and keys with the flags, in one pass | 67.6 G | |
| Name and constant lines by `_term_lines` | 64.1 G | |
| Runs of 16,384 instead of 4,096 | 63.7 G | |
| Final, profiles retrained | 63.4 G | 51.3 G (as before) |

Of the 63.4 G, reading and the blocks take 15.9 G and the processes 47.5 G. So
about 5 G of the difference to `-j 1` come from loading, where each node is
looked at twice, and about 7 G from checking, where each process has to find out
what another one knows already, and has smaller caches.

On a cloud machine with 4 CPUs, mathlib takes 20 s at `-j 4`, as before, with
58 to 60 s of CPU time instead of 69. Loading takes about 1 s longer and
checking less. At `-j 8` all processes together need 11.8 GB. `max_rss` of
`time` or `--stats` shows only the largest process, 7.3 GB.

Rules for changes: after `fork` a process has only the thread that called it,
so nothing may wait for another one. It must leave with `io.leave`, never by
returning. `scripts/pgo.sh train` compiles with `LOJOK_TRAINING=1`, which makes
the processes write their profiles.

Checked: `compare_orders.py --args "-j 4"` over 3,336 files, no difference;
694 hostile files against the version before, no difference; the checks of
`check_fixtures.sh` with processes, tiny caches and short hashes. 8,171 damaged
versions of `Init.Prelude` gave the same dump or the same message with the old
sequential reader and with the new parallel one. The arena's 514 tests at `-j 8`
all have the verdict that the arena wants, and 18,438 files of `scripts/hunt.py`,
a share of them with four processes, showed no new kind of difference to Lean.
cslib takes 24.6 G at `-j 8` instead of 37.8, with 8.1 GB for all processes. The
build for x86-64-v3 takes 58.48 G on mathlib at `-j 1` instead of 58.43.

### One reader (2026-12-28)

With `-j N` the file is now read by one thread, as with `-j 1`. The arena adds
up the instructions of all threads, and the parallel reader runs more of them:
its chunks are read by several threads, but a node's flags, its first copy and
its key for the order of names follow from those of its operands, so one thread
settles all nodes in a second pass (`settle.mojo`). On mathlib, by a block
profile of both readers:

| | One reader | Parallel reader |
|---|---:|---:|
| `_term_lines`, which with one reader also settles each node | 8.48 G | 4.54 G |
| `Settler._nodes` and `_other`, the second pass | | 7.26 G |
| `load_parallel`, `_fast`, `pload._finish`, `_chunk_lines`, `_parse_chunk` | 0.11 G | 2.1 G |
| Reading and blocks in all | 11.2 G | 15.9 G |

The second pass loads each node again and finds its kind again, and its table
of copies is the one with `NEAR`, which is faster and takes about 1.3 G more
instructions than the hashed one (measured by giving it to the one reader:
11.77 G against 10.44 G, 15 s against 24 s).

Mathlib, instructions by DynamoRIO, and the time of reading on a cloud machine
with 4 CPUs, the file in memory:

| Run | Instructions | Reading | Checking |
|---|---:|---:|---:|
| `-j 8`, one reader | 58.9 G | 25 s | 17 to 19 s |
| `-j 8`, `LOJOK_READ=threads` (as before) | 63.5 G | 8.4 s | 17 to 19 s |
| `-j 1` | 51.3 G (as before) | 25 s | 52 s |

So `-j 8` takes 4.6 G less and reads three times as long. On a desktop with 8
CPUs the two readers took 10.7 and 3.7 s on main, of a run of 9.6 s. Nearly all
of the one reader's time is waiting for memory: each node looks at one place of
a table of 2.7 GB, and that place follows from the node's own operands, so the
processor cannot fetch it early. Testing a place for emptiness in the memory
that the look has fetched, instead of in the array of nodes, changed nothing
(23.0 to 24.3 s against 23.1 to 23.8 s).

`LOJOK_READ=threads` or `--chunk BYTES` selects the parallel reader, which
`scripts/compare_jobs.py`, the nightly hunt and the profile's training keep
using. What is left of the difference to `-j 1`, 7.6 G, is in the checking:
each process has caches and sessions an eighth as large (4.8 G when one thread
gets both) and none can use what another one has found (2.1 G).

Checked: the 3,360 fixtures of `tests/` give the same verdicts at `-j 1`, at
`-j 4` with one reader and at `-j 4` with the parallel reader;
`compare_jobs.py --threads 4` now also compares the one reader's dump and
counts with those of `-j 1`.

### Caches by the number of processes (2026-12-28)

The processes' checker had caches an eighth as large as those of `-j 1`,
whatever their number, so two or four processes together used a quarter or a
half of the memory that one process gets for them. Now two processes have
caches half as large, three or four a quarter, and more an eighth, as before
(`forked_less` in `fast.mojo`). The sessions already had lengths like that.

The size is a parameter of the type (`FastChecker[False, True, LESS]`), so there
are three compiled checkers for the processes. They are the same code, and the
profile is trained for one of them only: `scripts/pgo.sh train` runs the
smallest (`LOJOK_X_LESS=3` at `-j 4`), and `scripts/share_profile.py` writes
its counts under the names of the other two. The profiles in `pgo/` were made
from the ones before in this way, without new training: training again on
`init`, with or without this change, gave 51.69 G on mathlib at `-j 1` instead
of 51.29 G. The process that checks the blocks keeps the smallest size.

That process also left 0.15 GB behind: the arrays of its checker that lie
outside the checker's fixed place, nearly all of it the records of the names.
Every process inherited them and none used them. `drop_arrays` gives them back
before the processes start.

Mathlib, instructions by DynamoRIO and the peak of all processes' memory
(`AnonPages`, `Shmem` and `PageTables` of the machine above the start):

| | Before | | After | |
|---|---:|---:|---:|---:|
| `-j 1` | 51.29 G | | 51.25 G | |
| `-j 2` | 56.10 G | 9.6 GB | 54.48 G | 10.6 GB |
| `-j 4` | 57.40 G | 10.3 GB | 56.67 G | 10.9 GB |
| `-j 8` | 58.86 G | 11.8 GB | 58.85 G | 11.6 GB |

Both columns are with the one reader of the section above (main 225e12a). At
`-j 8` three runs each gave 58.84 to 58.89 G before and 58.82 to 58.90 G after,
and with `LOJOK_READ=threads` 63.40 and 63.43 G.

**What the processes do not copy.** After `fork` the processes share the 3.4 GiB
of nodes, and it was thought that each one copies a part of them, because a
node's hash is written into the node when it is first asked for. They copy
none. Sampled every 1.5 s through a run at `-j 8`, the nodes' mapping has no
private page in any process, and each process ends with the 97,622 hashes
that the blocks' check left before the fork: the fast engine never asks for a
hash, and on mathlib it decides everything. A file that needs the reference
engine in a process copies the pages of the nodes it hashes, 4 KiB each. At its
peak a process owns 0.91 GB: 0.57 GB in the checker's place (its caches, and the
values, closures, argument lists and environments of the session), 0.16 GB of
records of names, 0.15 GB of tables that find equal records, 0.03 GB of other
memory.

### One set of values (2026-12-28)

Eight processes repeat each other's work: on one thread, the eight processes'
sessions and cache sizes alone cost 4.8 G of mathlib's 40.7 G of checking, and
the split itself another 2.1 G. A first step against that is in the code and
**off by default**: with `LOJOK_SHARE=1` and more than four processes, the
processes have one set of values. It is off because it does not pay yet; the
numbers and the reason are at the end.

**What is shared.** The values, argument lists, closures, suspended terms and
environments, and the tables that find equal ones, lie in memory that is mapped
before the processes start (`MAP_SHARED`, at `SH_AT`), so every process has
them at the same addresses and one id means one record everywhere. Since values
hold their ids, the locals, the substitutions of levels, the number literals
and the store's levels and lists of levels are shared as well
(`Store.share_levels`). The caches stay private, and so does all else of a
checker. The checker for it is `FastChecker[False, True, FORKED, True]`; the
other checkers are compiled without any of this.

**Making a record.** A process takes ids in pieces of 1,024 from a shared
counter (`_take`), writes a record whole at an id of its own, and then puts the
id into the table's slot with one compare-and-swap (`take_word`). If another
process was first with an equal record, it takes that id and uses its own
place for the next record. A slot never changes once it has an id, so looking
one up takes no lock. The first links of a record (the first closure of an
environment, the first argument list of a head) are set the same way with
`take_half`. Locals, level substitutions, number literals and levels are rare,
and they are added under one lock (`H_LOCK`, a futex) after looking again;
finding them takes no lock.

**Facts keep flowing forward.** A value's record is structure: any process
would build the same one, and it says nothing about the environment. What a
checker finds out about a value does: its weak head normal form, its type, what
its head unfolds to, the result of a suspended term. Each such fact is one
64-bit word that holds the result and above it the number of the run that
found it, inverted, so that untouched memory is "nothing known". A process
reads the word once (one atomic load) and uses it only if `word < limit`, where
its limit lets through the runs up to its own (`set_run`). A run is a stretch
of the order of names that one process checks from its start to its end, and
a later run has only later items. So a fact serves the item that made it or
items after it, which is the rule for cached facts, and it costs one
comparison that the test for "nothing known" needs anyway. Of two facts for
one word the one of the earlier run stays, since more processes may use it
(`_note`). When two processes write at the same moment the later one's may
stay instead; the earlier process then finds nothing that it may use, which
costs it work and nothing else. The flags that say which locals a value lacks
and whether it is open are structure and need no run.

**Sessions.** A session ends for all processes together, since they share the
ids: the process that finds the memory nearly full asks for it (`H_WANT`), each
process stops at its next safe point (`_gate`, between two items), and when all
that are alive have stopped, one of them empties the shared memory and the
tables (`_renew`) and all go on with empty caches. A process that ends says so
(`retire`). The shared session is 2^25 values (`LOJOK_X_SESSION`): it has to
hold what eight private ones of 2^22 held together.

**When something goes wrong.** If the memory cannot be had at the start, the
processes run unshared. If a process ends badly or is killed, the parent stops
the others and lojok checks again in file order, as for any item that does not
pass in the processes; nobody waits for a process that is gone. Terms from
outside the file never reach a shared record: only the file's declarations are
checked by the processes' fast engine, and `_root` refuses a node made after
loading.

**Large pages.** Shared memory gets no transparent large pages by itself
(`shmem_enabled` is `never` on most machines). `madvise(MADV_COLLAPSE)`, Linux
6.1, makes them where one page of a 2 MiB stretch is present, so the processes
ask for it one stretch ahead of the records they write and for the tables at
the start of a session (`collapse`). Without it a run took 52 s instead of 39 s
on four CPUs. On an older kernel the call fails and nothing else changes.

**The build profile.** A new parameter of the checker renames all of its
functions, and a function whose shape changed loses its record in the profile
(LLVM keeps a hash of its control flow with it). Training again moves `-j 1`
by about 0.4 G, up or down. So the profile is now changed, not replaced:
`KEEP=OLD scripts/pgo.sh train FILE` trains as before and then keeps every
record of `OLD` whose function still has the same shape, and takes only the
others from the training, scaled to the old counts
(`scripts/keep_profile.py`). The shared checker has records of its own from a
run of the training with `LOJOK_SHARE=1`. Code that should stay as it was has
to stay so in the compiler's eyes: the shared variant of a function is a
`comptime if Self.SH:` branch that returns, in front of the unchanged text.

**Numbers.** Mathlib, instructions by DynamoRIO:

| | main 5e28808 | this version | with `LOJOK_SHARE=1` |
|---|---:|---:|---:|
| `-j 1` | 51.28 G | 51.23 G | |
| `-j 2` | 54.59 G | 54.50 G | |
| `-j 4` | 56.59 G | 56.60 G | |
| `-j 8` | 58.85 G | 58.81 G | 59.25 G |

`-j 4` and `-j 8` are means of two runs, the last column of seven (59.23 to
59.27 G). Built without the profile, sharing saved 1.04 G at `-j 8` (74.23
against 75.27 G). With the profile it costs 0.44 G. Counted by function, the
processes with shared values make 50 million values instead of 90 million
and do 13 to 17% fewer reductions to weak head normal form and unfoldings,
but only 0.5 to 3% fewer applications and inferences, which are most of the
work: those are saved by the caches of evaluation and inference, and each
process still fills its own. Against that, a shared step costs about 5% more
(a lock-free insert in place of a plain one, a few shared lookups, and
`zeta` without its shortcut that a value made earlier cannot contain a local
made later). The memory at the peak is the same, 11.6 GB.

**Shared caches were measured and not built (2026-12-29).** The caches of
evaluation (`evtab`), of inference (`inftab`) and of terms by the values of
their variables (`wtab`) were put into shared memory at the size of one
process, with no rule for the facts and no care for two processes at one
entry. That is not sound; it shows the most that sharing them can give.
Mathlib at `-j 8`, each build with a profile trained for it, two counts
each:

| | instructions |
|---|---:|
| main 5e28808 | 58.85 G |
| values shared (`LOJOK_SHARE=1`) | 59.25 G |
| and `evtab`, `inftab` | 58.77 G |
| and `wtab` | 57.90 G |
| and all three | 56.85 G |
| `wtab` with a version in each entry | 60.24 G |
| a second `wtab` for the bodies of applied functions only | 59.84 G |

So all three together give 2.0 G, and most of it needs `wtab`, whose entry
is 64 bytes. A shared run of mathlib has two sessions, so an entry is
overwritten many times and cannot be written once and left alone. An entry
that a process may overwrite while another reads it has to be read whole or
not at all. x86 promises that only for an aligned move of 16 bytes, so
`evtab` needs a vector load and two extractions where it now compares in
memory (3 instructions more for a hit, 2 for a miss), `inftab` needs a key
of 96 bits first, and `wtab` needs a version that is read before and after
the entry and a locked instruction for each write (at least 1 more for a
lookup, 3 for a hit, 6 for a write). The three caches have some 450 million
lookups and 200 million writes (counted without sharing), so by this
estimate exactness costs about 1.6 G of the 2.0 G. The one protocol that was
built and counted, the version for `wtab` written with assembly that the
compiler has to treat as a call, cost 2.3 G. Asking a shared table only
where a function is applied costs a lookup there each time and finds too
little.

Besides the protocol, serving a fact to an item that comes before the one
that found it needs two things that were read but not built. Literals and
the quotient become usable at a fixed record (`_literals_end`), and the type
of a literal is cached, so the items before that record would have to be
checked before the processes share anything. And the order of names would
carry the soundness that `find_const` carries now.

**What is left.** The shared checker has no verify variant (`--verify-*` run
on threads, never shared), so its check is the comparison of verdicts with
and without sharing over all of `tests/` (`scripts/check_fixtures.sh` has it
for five processes) and on the large files. `LOJOK_SHARE` stays off: by
itself it costs 0.4 G, and the caches that would repay it cannot be shared
exactly for less than they give.

When the values or a table run full before all processes have reached the
end of their items, the fast engine gives up on the item it is in and the
reference engine checks it. It should wait for the next session and try
again. On mathlib this does not happen.

**A warning about counting.** One counted run of mathlib with sharing had a
process in which a valid item did not pass, and the restart in file order then
rejected the file. The likely cause is the tool: DynamoRIO's counting code
loses a register now and then when all CPUs are busy, and another job ran
beside that count. Under it lojok's threads compute wrongly often: file order
at `-j 8` on mathlib gave 275 fast fallbacks and a rejection in one run, and
a crash with main's build in the next. Without the tool, eighteen runs with
sharing and the runs in file order, on four CPUs or on one, had no fallback
at all, and neither had the six counted runs with sharing that followed on a
quiet machine. So count on a quiet machine, and look at the verdict and at the
fallbacks
(`LOJOK_FAST_LOG=1`) of any count that checks on threads.

## Verification

`scripts/compare_jobs.py` now compares the deterministic `--stats` lines
as well as the verdict: checked, unknown and skipped counts, cache hits,
literal operations and the largest declaration. It takes several thread
counts, and `--keep-going` compares every failure.

All of these passed with the final build, which is `build/lojok`:

- `compare_jobs.py --threads 4 --threads 8` over the 394 files of `tests/`,
  with chunk sizes of 1 byte, 300 bytes and 64 MiB: 0 mismatches in the
  dumps and in the checks. With `--keep-going`: 0 mismatches. Under
  `LOJOK_KEEP_GOING`, every item runs, so the looping items in
  `tests/parallel` crash at `-j 1` too. For those runs the script compares
  only the exit codes.
- `run_tests.py` at `-j 1` and at `-j 8`: 382 correct and the 11 expected
  declines, out of 393. `diff_oracle.py` agrees with `leanchecker` on 380
  of 391, and the other 11 decline.
- `--verify-caches` at `-j 4` on the 349 tests outside `perf/`: 338
  correct and 11 declines.
- `compare_jobs.py --args "--verify-fresh 3 --verify-budget 10000"` and
  `--args "--verify-shallow 3"` on the same 349 tests: 0 mismatches. A
  sampled verification picks its hits by their position in the item, so
  it is the same at every thread count. Before that, a checker counted hits
  across all the items it got, so `-j 8` verified other hits than `-j 1`.
- Fresh mode at `-j 8` still finds both cache mutants from M4 on init.
- On all eight corpora, the `--stats` lines at `-j 4` and `-j 8` equal
  those at `-j 1`, in every run below.

## Instructions and time

`perf stat -e instructions:u` and the peak RSS from `wait4`, with the final
build, one run at a time. Other jobs kept the load average at 12 to 38, so
the wall times are only a rough guide.

| Corpus | Wall -j 1 / 4 / 8 | Instructions -j 1 / 4 / 8 | Peak RSS -j 1 / 4 / 8 |
|---|---|---|---|
| init | 21 / 7.0 / 4.3 s | 162.20 / 162.86 / 162.97 G | 0.42 / 0.51 / 0.58 GiB |
| std | 37 / 13 / 7.4 s | 268.96 / 270.08 / 270.11 G | 0.53 / 0.71 / 0.78 GiB |
| cedar | 51 / 21 / 12 s | 332.70 / 334.06 / 334.20 G | 0.67 / 0.82 / 0.90 GiB |
| reachability | 21 / 9.4 / 8.6 s | 78.49 / 81.05 / 81.08 G | 1.41 / 2.42 / 2.70 GiB |
| con-leche | 148 / 94 / 90 s | 587.39 / 590.26 / 590.42 G | 5.71 / 5.93 / 6.03 GiB |
| cslib | 420 / 84 / 64 s | 1,710.79 / 1,716.63 / 1,717.19 G | 2.03 / 2.42 / 2.64 GiB |
| navier-stokes-euler | 443 / 129 / 91 s | 2,412.73 / 2,420.12 / 2,420.97 G | 0.97 / 1.16 / 1.32 GiB |
| mathlib | 1,359 / 450 / 380 s | 7,081.8 / 7,135.2 / 7,136.8 G | 5.79 / 6.58 / 7.56 GiB |

The `-j 1` counts of checked declarations, cache hits, literal operations
and the largest declaration equal those of the M5 timing runs on all eight
corpora. The `-j 1` path now goes through the same per-item function as
the workers, so this comparison with an older build is what shows that the
sequential checker did not change.

Threads cost 0.3 to 3.3% more instructions; mathlib needs 0.75% more at
`-j 4` and 0.78% more at `-j 8`. Parallel loading accounts for 0.27 G of mathlib's 55 G.
Most of the rest is the cancellation poll, a countdown on every reduction
step. As an out-of-line call it cost 0.79% on init, and inlined it costs
0.47%. The tick that serves only the step budget became cheaper for `-j 1`
too, which now needs 0.17% fewer instructions on mathlib than at M5.

Two corpora gain little from threads. Reachability spends its time in a
few `decide` proofs, and con-leche spends 80 s in one declaration of 96 M
scratch nodes.

At `-j 8`, a first version used 8.8 GiB on mathlib. Each worker kept the
hash-cons table it had grown for its largest declaration, and the main
thread's copy of the names held a table sized for the whole file. Now a
worker replaces a table larger than 8 M slots after such a declaration,
and the names copy gets a table of fitting size. Peak
RSS at `-j 8` varies between runs: 6.87 and 7.56 GiB on mathlib.

That version also called glibc's `malloc_trim`. It had no effect and is gone:
Mojo allocates with its runtime's own TCMalloc, which had returned 1.7 GB to
the system as soon as a test freed it. `malloc_trim` then found 20 KB.

## Cache verification with threads

With `-j 8`, the final build found no mismatch on any corpus, and accepted
each one. Fresh runs used sample rate 1, with `--verify-budget 10000` on
reachability and mathlib. M5 used a budget on reachability and on one
thirty-second of mathlib only, so mathlib abandoned more hits here: 0.15%.
The mathlib fresh run used the build before the inline cancellation poll,
the smaller worker tables, the atomic stop index and the deterministic
sampling. Those changes do not touch the recomputation itself.

| Corpus | Shallow: verified | Shallow: wall | Fresh: verified | Fresh: abandoned | Fresh: wall | M5 fresh wall (one thread) |
|---|---|---|---|---|---|---|
| init | 26.1 M | 22 s | 26.1 M | 0 | 85 s | 158 s |
| std | 38.4 M | 36 s | 38.4 M | 0 | 143 s | 277 s |
| cedar | 50.5 M | 43 s | 50.5 M | 0 | 143 s | 312 s |
| reachability | 10.8 M | 30 s | 10.8 M | 446,724 | 1,063 s | 4,158 s |
| con-leche | 139.8 M | 517 s | 139.8 M | 0 | 921 s | 1,778 s |
| cslib | 248.2 M | 212 s | 248.2 M | 0 | 932 s | 5,058 s |
| navier-stokes-euler | 366.0 M | 164 s | 366.2 M | 0 | 1,994 s | 12,501 s |
| mathlib | 1,000.8 M | 543 s | 1,002.6 M | 1,551,157 | 15,906 s | about 17 CPU hours, in 8 shards |

The hit counts and the abandoned count on reachability equal those of the
single-threaded M5 runs. The machine was shared, so the walls are rough.
Mathlib's shallow run took 5,904 s with one thread in M5.

## D4: the default thread count

The arena runs lojok with `-j 8` since 2026-12-27; this is the reasoning from
before. D4 is settled by the D0 rule: fewer mathlib instructions win unless the
difference is within noise. Repeated `-j 1` runs on mathlib differ by
less than 0.02%, and threads add 0.75 to 0.78%. So the arena entry runs with
`-j 1`, the default. Threads remain for users, for whom mathlib takes
under ten minutes at `-j 8`, and for the verification runs.

### Limitation

A worker may start an item after the first failure before the failure is
known. If that item exhausts its scratch range or memory, the error counts
only if it comes before the first failure in file order. If it overflows
the stack, the process crashes. Either way the result is exit 3 or a crash
where `-j 1` rejects, never an accept.
