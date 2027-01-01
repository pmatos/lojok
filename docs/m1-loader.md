# M1: loader and term store

This note records how lojok reads a `lean4export` file, why it is built
that way, and what it costs. The code is in `lojok/loader.mojo` (parsing),
`lojok/pload.mojo` (parallel loading), `lojok/store.mojo` (terms) and
`lojok/env.mojo` (declarations).

## Behaviour on malformed input

lojok must give the official verdict on malformed files too. Each rule
below was found by running `leanchecker --from-export` from
`nightly-2026-11-14`, or for the number, string and size rules v4.36.0
(2026-12-02), on a hand-written file, and checked against the parser's
source (`LeanExport/Parse.lean`, `Lean/Data/Json/Parser.lean` and the
runtime's `lean_mk_string_lossy_recover`). Those files are now fixtures
in `tests/loader/`, with the oracle's outcome in a `.yaml` beside each.

| Input | Official | lojok |
|---|---|---|
| First line | ignored, whatever it holds (even blank or garbage) | same |
| Blank line or invalid JSON after the first line | reject | reject |
| Top-level keys | must be exactly those of one record type | same |
| Extra keys in nested objects | accepted | same |
| Escaped object keys | decoded before lookup | same |
| Escapes in the format version of the first line | decoded | same (until 2026-12-24 lojok read the version undecoded, and so took such a file for format 3.1) |
| Duplicate keys in any object | reject after decoding | same |
| Reference to an undefined name, level or expression | reject ("X not found") | reject |
| Id bound twice | reject | reject |
| Name 0 and level 0 | predefined; binding them again rejects | same |
| `bvar` index of 2^20 - 1 or more | reject (panic), even when unused | reject |
| Two declarations with one name | reject; names compare by structure, after escapes are decoded | reject |
| `natVal` | must be a non-empty digit string; leading zeros are fine. In format 3.1, escapes are decoded and v4.36.0 allows `_` between digits | same |
| `mdata` | `data` must be an object; its contents are dropped | same; the store notes that the file has metadata, and a file with metadata inside an inductive type is declined (`lojok/metadata.mojo`), because Lean compares it there |
| Ids of any size | accepted | same: from the first id above the dense tables' range on, the loader reads every line on the slow path, which gives such ids, by their digits, slots above that range |
| A number field | Lean keeps a mantissa and a decimal exponent without normalizing, and a field matches only exponent 0 and a mantissa of at least 0: `0e0`, `1.5e1`, `1.0e1` and `-0` are natural numbers, `0.0`, `10e-1`, `0e-1` and `-1` reject | same |
| A positive exponent above 100,000 anywhere in a line | reject (invalid JSON) | same |
| Counts and indices of any size (`numParams`, `numFields`, `idx`, …) | compared as natural numbers; v4.36.0 keeps `numParams` of a type modulo 2^32 ([lean4#12746](https://github.com/leanprover/lean4/issues/12746)) | every value of 2^32 - 1 or more is kept as 2^32 - 1, which no computed count reaches. A `numParams` that v4.36.0 truncates therefore rejects, as in v4.38.0-rc1 |
| `Name.num` components of any size | accepted | same: from 2^63 up they are stored by their digits |
| Definition height (`regular`) of any size | kept modulo 2^32 (`toUInt32`) | same |
| Invalid UTF-8 | `getLine` replaces each invalid sequence (the bad byte and the continuation bytes after it) with U+FFFD | same |
| A `\u` escape that leaves a lone surrogate | U+FFFD; a high surrogate pairs only with a following `\uDC00` to `\uDFFF` | same |
| Unsafe axioms | accepted | accepted (checking decides later) |
| A second `meta` line | reject ("Unknown export object") | reject |

Errors whose message starts with `decline:` exit 2. Resource failures
(`resource:`) exit 3. Every other load error is a rejection, with the
line number.

## Term store

Names, levels and level lists are hash-consed, so their ids compare by
structure. The duplicate-declaration check and level-parameter handling
rely on that.

Expressions are not hash-consed. lean4export already shares structure.
With a global hash-cons table, `init` had 6,137,092 expression nodes, and
without the table it has exactly the same number, even though the table
also ignored binder names. On mathlib there are 107,037,712 nodes for
about 107 M expression lines. The table cost memory and serialised
loading for no sharing at all, so it was removed. Each exported
expression is now one node whose id is its export id.

A node is 16 bytes: an info word (kind, flags and loose bound-variable
range) and three operands. A separate column holds a 32-bit structural
hash, which does not depend on id assignment. It is computed when it is
first asked for, and only the reference engine asks. Node memory is reserved
address space (`file size / 16` nodes), so pages cost memory only once
they are written.

## Parsing

Most lines are handled by fast paths that only accept the exact
canonical form lean4export writes. Anything else goes to a strict JSON
parser, which accepts any key order and implements the rules above.
With LLVM 23 CSPGO, decoded object keys and duplicate checks changed the
mathlib load measurement (`--only Nat.add`) from 43.341 G to 43.359 G
instructions, an increase of 0.04%.

- App, `forallE` and `lam` lines, about 90% of mathlib, are read from one
  64- or 128-byte window. One SIMD compare gives a mask of digit bytes,
  digit runs are found with bit scans, and separators are checked with
  8-byte compares. Digit runs become integers with SWAR arithmetic.
- In format 3.2, ids equal node numbers, and `_node_lines` reads runs of
  lines. Each term id is compared with the text of the expected one instead of
  being read. It stops at the first line it does not know, which the other
  paths then read.
- On CPUs with AVX2 and BMI2, `_term_lines` is the loop for app, `lam`,
  `forallE`, `const`, `letE`, `proj` and name lines, and `_node_lines` reads
  theorems and definitions between two runs of it. A mask of the bytes above
  '9' says where the numbers of a line end, and its bits, packed together, pick
  a `Layout` from a table (`lines.mojo`): the least value of each byte and how
  much larger it may be, the order that the digits need for the conversion, and
  where the line goes on. One subtraction with a comparison checks all bytes at
  once, and all errors of a line are ORed into one test. An app line also checks
  that another one follows, so that a run has one branch per line. The idea of
  such a table is from Diesis (Apache-2.0).
- A line of another kind may pick any place in the tables, so all of them are
  safe to read. Its bytes are still checked against the layout it picked.
- App lines are read two at a time from an even id on, with one test and one
  conversion for both. No id in the middle of a pair ends in 0, so the text
  of the expected id needs no carry there.
- With AVX-512 one shuffle takes the digits of both lines from their 64 bytes
  (`app_pick`), and `_make_app` makes the 32 bytes of an application's record
  from those of its operands in six instructions. It is assembly, because LLVM
  splits it up or loads what an instruction could read itself. `_unknown` and
  `_after` keep LLVM from working out a second copy of what the loop counts,
  for which it has no registers.
- With AVX-512 VBMI and BMI2 (`lines.RUN512`) and one reading thread, app, `lam`
  and `forallE` lines are read by `run512` (`run512.mojo`) and `_term_lines`
  is not used. It takes the 64 bytes at the start of a line whole. One
  comparison marks the bytes above '9', a few of these bits name the shape of
  the line in a table (`shape_tables`), and the shape's shuffle brings every
  byte to a place of its own, the last 8 digits of each number to 8 bytes.
  One subtraction and one comparison then check all of the text, three
  multiplications make all numbers, and one comparison bounds them. The bound
  for a line's own id is the id that it must have, so a second comparison,
  for equality, says whether the ids are right, and its bits pick from a jump
  table the code that makes the nodes. Two app lines are read together, each
  from its own 64 bytes, and a binder line as two halves with a shape each.
  A line that is not exactly as lean4export writes it, that is wrong, or whose
  node is of a rare kind ends the loop in front of it, and `_lines512` gives it
  to the functions that read one line. Reading lines like this is leaner's way
  (github.com/CarterT27/leaner-public, Apache-2.0); the code and the tables
  are written anew for lojok's nodes. It is assembly in a string that
  functions put together at compile time, because the compiler cannot be told
  to jump by the bits of a vector comparison and keeps the many constants in
  registers.
- The shapes of a half of a binder line are told apart by 4 to 11 bit places
  that a search found. `scripts/shape_bits.py` checks them and finds new ones
  if the form of a line changes.
- `run512` also reads const lines. The text of the level list, up to 31 bytes
  with its bracket, is looked up in a table of the lists that were met before
  (`LevelText`), which has the node that such a constant gets but for its name.
  Only a name that is declared already is taken, as the node's key needs the
  declaration's.
- The third byte of a line says its kind, so the next line is a jump through a
  table of 256 places. So is what a line needs by the bits of the comparison
  of its numbers. Each end of a pair of app lines has its own copy of the code
  that reads the next two.
- A node's key (`order.mojo`) is in the last word of its record while reading,
  in the place of the hash, which nobody needs until later. `_make_app` and
  `run512` make it along with the lbr, as the greater of the operands' keys.
- Name lines are read by `_names512` and theorems and definitions by
  `_decl512` in the same way, with shapes of their own (`name_shapes`,
  `_decl_shapes`) through `Pieces`, which checks up to 64 bytes at a time and
  gives the numbers of all pieces of a line together. A name's hash is a
  CRC-32C of its bytes, with the processor's instruction. The first digit of a
  number is checked apart from the number, also where a name's number has more
  than 8 digits and is in two groups: that was missed at first, and a 9-digit
  number with a leading zero was accepted.
- `_inductive_line` reads the line of an inductive type by comparing the text
  between its numbers with what lean4export writes (`Cursor`). All errors are
  ORed together and asked for once for each entry of a list. It needs 1,024
  bytes behind the line. Anything unusual takes back what was added to the
  lists and leaves the line to the strict parser, which also finds the message
  for a wrong line. `_string` does the same for string literals in ASCII.
- `run512` leaves out the search for a first copy where it cannot find one. A
  node that has the node right before it as an operand, where that node is
  its own first copy, has no earlier copy: the earlier one would have an
  operand whose first copy comes after it. It gets no place in the table of
  copies either. Whether the node before is such a new one is not a variable
  but the place in the code: the loop is there twice. A later node with the
  same parts then finds no place. Before it takes one, it looks behind
  (`CopyTable._behind`, and the same in the assembly): the only node without
  a place that can have its parts is the one after the later of the first
  copies of its operands. On init, 3.1 M of 6.6 M searches go away so, and
  1.5 M copies are found by looking behind.
- The conversion takes 8 digits. A ninth is always 1 and comes in as a number
  that is added (`Layout.add`), which only the variant `LONG` of the loop does.
  So the tables for files with shorter ids must not accept 9 digits: the loop
  would lose the first one and read another term.
- `_name_line` reads names of printable ASCII without escapes, whose parent has
  up to 8 digits (15 in the number of a numbered name). `_const_line` keeps the
  level lists it met by their exact text, closing bracket included.
- While reading, the loader also finds the copies among the nodes
  (`copies.mojo`). A place in that table holds both parts of a node, which are
  compared in full, and the first node that has them. `Store.reps` keeps the
  first copy of each node, 4 bytes for each.
- What is no application always has the flag `SHARED_INFO` in its info word,
  and so has an application that heads two others. One test tells whether the
  uses of a head still have to be counted.
- Every byte of a line must be checked by one of these steps. Two were
  missed at first: the opening brace of a `lam` line, and a zero byte
  before the closing bracket of a level list, which looked like the padding
  of the stored text. To test a change here, put many bytes at each
  position of each kind of line, in the middle of a file of over 100 lines
  (the loops leave the last 1,456 bytes to the other paths), and compare
  with a version that reads one line at a time. Do it with ids of every
  length, 9 digits included: a loader that starts at a high id needs no large
  file for that. The lost first digit was found so.
- The fast paths find the line end themselves: a record must be followed
  by a newline or the end of the file. Only lines that reach the strict
  parser are scanned for their newline first.
- The sequential loader releases file pages it has parsed every 64 MB,
  so the mapped file does not count against peak memory.

## Parallel loading

Since 2026-12-28 this reader runs only with `LOJOK_READ=threads` or
`--chunk BYTES`; `-j N` alone reads on one thread, which takes fewer
instructions ([m6-parallel.md](m6-parallel.md), "One reader").

With `-j N` and N > 1, the file is cut into 16 MiB chunks at line
boundaries. N worker threads parse chunks in file order. A worker writes
each expression node at its export id, and keeps names, levels and
declarations with their export ids. The main thread commits chunks in
file order as soon as each one is parsed:

1. It checks that the chunk continues the id sequences of earlier chunks,
   and that the chunk's references to earlier chunks are to ids already
   bound.
2. It interns the chunk's names and levels.
3. It patches the operands that refer to names, levels and literal pools. In a
   damaged file a chunk may contain an id of another chunk and write over its
   node, so each of these is checked against the size of its pool.
4. It adds the chunk's declarations, which runs the duplicate check.
5. A second thread, one chunk behind, computes each node's info in id order,
   finds copies and computes the keys for the order of names
   (`lojok/settle.mojo`), as the sequential loader does while it reads.

Parallel loading requires ids that are dense and increasing, which is
what lean4export writes. Anything else, and any error in any chunk or in
the commit, makes the parallel load fail. lojok then reloads the file
sequentially into a fresh store. So the verdict, and the line number of a
load error, never depend on `-j` or on scheduling.

About 35% of operand references point into an earlier chunk, and 85% of
those reach back more than 10 chunks. Finishing nodes inside the workers
therefore does not work: 98% of nodes depend on an earlier chunk. That is
why one thread finishes them all.

The commit thread produces a growing prefix of the environment in file
order. Later milestones can start checking declarations from that prefix
while loading continues.

## Verification

- `scripts/ref_loader.py` is an independent loader in Python. It shares
  no code with lojok. It prints every stored field of every declaration,
  with the same structural hashes. It also prints a second digest per
  term that mixes in the flags and loose bound-variable range of every
  node below it, so the info words are checked too. The output of
  `lojok --dump` is identical to it on every small test and fixture that
  loads, and on all eight corpora, with both the sequential and the
  parallel loader. Format 3.2 has no reflexive flag, and for its inductive
  types lojok prints five more flags (`impred` to `large`) that the Python
  loader leaves out, so cut them before comparing:

  | Corpus | Declarations |
  |---|---|
  | init | 59,979 |
  | std | 103,885 |
  | cedar | 151,772 |
  | con-leche | 38,246 |
  | reachability | 4,846 |
  | cslib | 413,186 |
  | navier-stokes-euler | 129,845 |
  | mathlib | 739,167 |

- `scripts/compare_jobs.py` compares the exit code and dump of `-j 1`
  with `-j 3` at chunk sizes of 1 byte, 300 bytes and 64 MB, on every
  small test and fixture: 352 files, no differences.
- The `tests/loader/win_*` fixtures put malformed app, `forallE` and
  `lam` lines where the window parsers see them, with enough valid lines
  after them: leading zeros, negative numbers, fractions, exponents, long
  ids, CRLF, bad binder info, trailing bytes, other key orders and
  whitespace. lojok's verdict agrees with the oracle on each of them.
- A build for AVX2 only (`--target-cpu x86-64-v3`, no 512-bit
  instructions) gives byte-identical dumps on every small test.
- `scripts/diff_oracle.py` finds no disagreement with the official
  checker on `tests/loader` and the arena tests.
- The `tests/loader/run_*` fixtures have one fault each in a line that the
  loops above read. With the check for it taken out, the loader accepts the
  file or crashes.

## Measurements

Measured on 2026-11-22 on an AMD Ryzen AI 9 HX 370 (24 threads,
AVX-512) with `MODULAR_THREAD_BUSY_WAIT_US=0`. Instruction counts are
`instructions:u` over all threads and are reproducible. The machine was
running other jobs at a load average between 40 and 130, so wall times
are upper bounds. Remeasure them on an idle machine before quoting them against the
arena.

| Corpus | Lines | `-j` | Instructions | Wall | Peak RSS |
|---|---|---|---|---|---|
| init | 6.5 M | 1 | 2.25 G | 1.9 s | 0.29 GB |
| init | 6.5 M | 8 | 2.29 G | 1.4 s | 0.40 GB |
| std | 10.6 M | 1 | 3.83 G | 2.1 s | 0.41 GB |
| std | 10.6 M | 8 | 3.89 G | 1.9 s | 0.62 GB |
| mathlib | 112.1 M | 1 | 39.2 G | 32.7 s (14.4 s CPU) | 3.3 GB |
| mathlib | 112.1 M | 4 | 39.3 G | 3.2 s | 2.7 GB |
| mathlib | 112.1 M | 8 | 39.4 G | 3.6 s | 2.8 GB |

The arena runners may not have AVX-512. Built for AVX2 only, mathlib
takes 41.8 G instructions with `-j 4`.

Mathlib has 4,273,915 names, 48,247 levels, 107,037,712 expression nodes,
739,167 declarations and 7,129 inductive blocks. The store takes 2.4 GB.

How mathlib's cost came down during M1 (instructions, `-j 4`):

| Step | Instructions |
|---|---|
| First complete loader, with hash-consed expressions | 69.6 G |
| No expression hash-consing; parallel commit | 70.6 G |
| App lines read from one window | 45.8 G |
| `forallE` and `lam` lines too | 42.1 G |
| Inline finish path for app and binder nodes | 39.3 G |

With more than one worker, the commit thread is the bottleneck. With
`-j 4` it used 2.7 s of CPU: 1.0 s interning names and levels, 1.6 s
finishing nodes, and the rest patching operands and adding declarations.
It waited 0.1 s for workers. Its CPU time bounds the load's wall time
from below, whatever the machine load, so `-j 8` does not help. Parsing is about 210 instructions per line and
committing about 75 per node. Name interning is cheap in instructions but
slow in wall time, because each name probes a large table at random. Both
are the next targets if the load becomes significant next to checking.

Against the tier 3 targets (under 395 G instructions and 26 s on mathlib),
loading takes about 10% of the instruction budget (11% without AVX-512)
and, provisionally, about 12% of the wall time.

### What reading costs on 2026-12-24

Reading takes 17 G to 18 G instructions of mathlib's 107 G, about a sixth, so
that no reader could save more than that. 80% of the lines are app lines. One
took about 100 instructions: 36 for the text, 30 for the node and the
variables it reads, and 30 to find out whether it is a copy. Pairs of app
lines, closed nodes entered as their own first copy without a search, and
the loops above brought that to about 88.

| Instructions, profile-guided, profile retrained for each | Before | After |
|---|---:|---:|
| mathlib, loading (`--only Nat.add`) | 18.82 G | 18.06 G |
| mathlib | 107.03 G | 106.27 G |
| the first 100,000 declarations of mathlib | 11.11 G | 11.01 G |

These are counts by DynamoRIO, which are 3% to 5% below callgrind's.

On 2026-12-25 the loop got shorter code for each line and took over names,
constants, `letE`, `proj`, theorems and definitions, on top of the cheaper
checking of the day before. Each profile was retrained:

| Instructions | Before | After |
|---|---:|---:|
| mathlib | 79.5 G | 74.29 G |
| the slice m2 of 6.2 M lines | 3,851 M | 3,594 M |

What helped: constants of the loop loaded from its tables where they are used,
so that they take no registers; rare calls that preserve the vector registers
(`scripts/call_conventions.py`); the first place in the table of copies tried
outside its loop; and no return to `run` for a name or a declaration. Each such
return cost about 230 instructions.

Tried without a gain: a counter and an argument count packed differently into
the node's info word, so that a node is made with fewer operations. An
estimate for text loops with AVX-512 is 7 instructions less per line, 0.5%
of mathlib, for a second version of the loops and a choice at run time.

### A whole line at once, 2026-12-31

leaner, the fastest checker in the arena that day, reads mathlib in 6.09 G
instructions, lojok's main in 10.57 G. `run512` takes over its way of reading
a line (see Parsing). Counts by DynamoRIO, with the committed profile, which
was not trained again: the loop is assembly, and the functions around it are
compiled without a profile until the next training.

| Instructions | main 5e28808 | with `run512` |
|---|---:|---:|
| init, `-j 1` | 3.070 G | 2.981 G |
| init, `-j 8` | 3.651 G | 3.534 G |
| mathlib, `-j 1` | 51.277 G | 49.887 G |
| of that, the thread that reads | 10.44 G | 9.04 G |
| mathlib, `-j 8`, two runs each | 58.82 G, 58.89 G | 57.44 G, 57.47 G |

That is about 13 instructions less for each of mathlib's 111.5 M app, `lam`
and `forallE` lines, of about 75, where leaner needs 42 for a line. Reading
the text was only 17 or 18 of the 75, and a first version that only read it
in the new way counted 3.096 G on init. The rest comes from the search for a
first copy, which is left out for nearly half of the nodes that had one
(3.1 M of 6.6 M on init), and from fewer steps between the loop and the lines
that it leaves to others. What a line still costs is what lojok keeps
for a node: a record of 32 bytes with the mask of its loose variables, the
count of the uses of a head, the key of the item it belongs to, and its first
copy. Outside the loop, mathlib's 4.8 M name lines take 0.67 G.

The tables that the loader leaves behind are those of main: on init, std and
mathlib (113 M nodes, 820,355 items) a checksum of all records, first copies
and item keys is the same. The test of Parsing above, every byte and every
number of each kind of line damaged in files that start at ids of 3 to 9
digits, compared with main's reader on over 650,000 files, found one wrong accept
before the loop was done: a binder name of 9 digits lost its first digit in
files with shorter ids, for which the tables now have no shape
(`tests/loader/run_lam_name_9_digits`, `run_pi_name_9_digits`).

### The other lines, 2027-01-01

Next to its applications and binders, mathlib has 4.8 M name lines, 1.5 M
constants and 0.8 M declarations. Counts by DynamoRIO, with the committed
profile for both:

| Instructions | main f8b7d8f | this |
|---|---:|---:|
| init, `-j 1` | 2.981 G | 2.887 G |
| mathlib, `-j 1` | 49.889 G | 48.049 G |
| of that, the thread that reads | 9.063 G | 7.231 G |
| mathlib, `-j 8` | 57.447 G | 55.669 G |

The steps, each counted on mathlib's reading alone (9.22 G with what
`--only` costs): keys in the records 8.83 G, constants in `run512` 8.52 G,
theorems and definitions 8.15 G, names 7.97 G, inductive types, strings and
the jump tables 7.41 G.

Not taken: making 16 nodes at a time with gathers. Many nodes have the node
right before them as an operand, and the search for a first copy needs a
scalar `pext` for each operand. Training the profile again gave 48.056 G.

## Decisions

- **D5: load NDJSON directly.** A packed binary form would have to be
  produced from the same NDJSON inside the measured run, so it can only
  add work. Direct loading is the only option that does not.
- **No expression hash-consing**, for the reasons above.
- **No lazy proof bodies.** Every theorem value must be type-checked, so
  deferring parsing saves no instructions. It would only lower peak
  memory, which is already well under the 8 GB target.
- **Parallel parsing stays.** It adds no instructions (the totals for
  `-j 1` and `-j 8` are within 1%) and cuts mathlib's load from 14.4 s of
  CPU to 3.2 s of wall time with `-j 4`.
