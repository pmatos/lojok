# M7: instruction count

M7's exit criterion is speed tier 3 for instructions: lojok checks mathlib
at `-j 1` with fewer user-space instructions than every other arena
checker. The best is nano-lean v0.4.4, at 377.8 G in the arena. The user decided on 2026-11-27 that wall time
is reported at `-j 8` but is not a target.

## Where the instructions go

`perf stat -e instructions:u`, one thread. nano-lean v0.4.2 and gruszka
`edd7d47` were built here with their own PGO scripts. "Load" is
nano-lean's `--import-only`, gruszka's `susz pack --threads 1`, and
lojok's `--only Nat.add`, which loads the file and checks the quotient
and one declaration.

The table below was measured before the fast engine. The reference engine
alone needed these totals:

| Corpus | lojok load | lojok total | nano-lean load | nano-lean total | gruszka pack | gruszka check |
|---|---:|---:|---:|---:|---:|---:|
| init | 2.45 G | 158.4 G | 2.40 G | 23.9 G | 2.01 G | 21.5 G |
| cslib | 17.5 G | 1,639 G | 17.7 G | not measured | not measured | not measured |
| mathlib | not measured | 6,778 G | not measured | not measured | not measured | not measured |

The loader is already at nano-lean's cost. The gap is checking.

### Inductive block profile on 2026-12-03

A mathlib run with `LOJOK_BLOCKS_ONLY=1` accepted all 7,129 blocks and
the quotient. Callgrind collected 12.76 G instructions inside
`_check_block` on an `x86-64-v3` build without PGO. Collection excludes
loading, so these numbers measure the current block checker in isolation.

| Function | Mathlib instructions | Attribution |
|---|---:|---|
| `add_inductive` | 11.12 G | Including callees |
| `check_recursors` | 1.62 G | Including callees |
| `check_constructors` | 1.33 G | Including callees |
| `mk_rec_infos` | 1.00 G | Including callees |
| `_abstract` | 1.48 G | Largest self-cost entry |
| `_inst` | 1.41 G | Largest self-cost entry for instantiation |

Constructor checking, recursor generation and recursor checking each
open constructor types. Measure how much of those traversals can be
shared before moving more of the checks to the fast evaluator. A reuse
experiment has to preserve each check's local binder and universe scope.

To reproduce the profile:

```sh
profile_dir=$(mktemp -d)
MOJO_FLAGS='--target-cpu x86-64-v3 --debug-level line-tables' \
  scripts/build.sh "$profile_dir/lojok"
MODULAR_THREAD_BUSY_WAIT_US=0 LOJOK_BLOCKS_ONLY=1 \
  valgrind --tool=callgrind --collect-atstart=no \
    --toggle-collect='lojok::check::_check_block*' \
    --callgrind-out-file="$profile_dir/blocks.callgrind" \
    "$profile_dir/lojok" --stats tests/generated/mathlib.ndjson
callgrind_annotate --inclusive=yes --tree=caller "$profile_dir/blocks.callgrind"
```

An arena-style LLVM 23 CSPGO build with the JSON-key and irregular-replay
fixes accepted mathlib in 365.37 G hardware-counted instructions at
`-j 1`. The branch before those fixes used 365.35 G.

### Values on the stack and environments as blocks on 2026-12-25

Two changes to where the values of variables are kept, on top of the
sections below. By DynamoRIO with retrained profiles, the slices in the order of names:

| File | before (87f448c) | with AVX-512 | | before | for x86-64-v3 | |
|---|---:|---:|---:|---:|---:|---:|
| Mathlib | 53.98 G | 51.31 G | −4.9% | 60.33 G | 58.36 G | −3.3% |
| p100k, its first 100,000 declarations | 5.746 G | 5.537 G | −3.6% | 6.362 G | 6.235 G | −2.0% |
| m2, a slice of mathlib | 2.656 G | 2.554 G | −3.8% | 2.958 G | 2.915 G | −1.5% |

Peak memory on mathlib goes from 11.1 GB to 10.4 GB with AVX-512, and from
10.4 GB to 10.7 GB without. About 0.15 GB of that is the table of names, which
also had room for the terms made while checking. The savings below are those on
mathlib with AVX-512.

**A function's type is evaluated with its values on the argument stack.** To
infer the type of `f a b`, the checker evaluates parts of f's type: each
domain, and the codomain at the end. Every argument used to be added to an
environment for that, although most such environments served one evaluation and
were never seen again. Now the values of the closure's environment are copied
to the stack once (`_frame`), the arguments go in front of them (`_add_on`),
and `_ev_on` evaluates the term with its variables there. `_app_on` and
`_rest_on` are `_eval_app` and `_eval_binder` for that. The caches find a term
by the values it reads, so it does not matter to them where those lie. The
same is done where an argument is put into a function's body (`apply_at`,
`inst`, `pi_result`) and for the types of a structure's fields. (−1.9%)

- A closure or a term of more than 12 variables (four without AVX-512) still needs an environment, and
  gets one made of just what it reads (`_env_from`) or of all the values
  (`_wide_on`).
- An environment of more than 16 values is not copied. `_walk_env` adds the
  arguments to it as before.

**An environment is a block of 16 values and the environment of the older
ones** (`ERec`). There were links to the environments one to four steps out,
so that every environment kept all those that it was made from. The new record
has 80 bytes instead of 96, and one that is cut down to what a term reads takes
one or two stores where it took a chain of them. (−1.6%, and 0.7 GB less)

- **Environments of closures are found by their values** (`gtab`). They have
  the mark `ENV_KNOWN`, there is only one with the same values, and `rest` is
  always one of them. All others come from adding a value to an environment
  and are found from there, as before. Closures may have marked ones only,
  which the verify modes check.
- An earlier version of this was 0.5% worse (see "Sixteen words at a time").
  Then every environment was looked up like that, and with the types on the
  stack there are half as many.
- Values past the 16th are in blocks of their own, so cutting down an
  environment of n values takes n / 16 records.
- **Without AVX-512** the environments have 16 values as well, where there were
  four. The values that a term reads are collected with `pdep`, `pext` and
  `vpgatherdd` (`_gather`).

**Sessions are longer**, as they need fewer and smaller records: they end at
6 << 24 words of argument lists (`LOJOK_X_ITEMS`) instead of 5 << 24. The tables
of values and spines start twice as large, and the one of spines fills up to
11/16, so that it no longer grows once in the middle of a session. (−1.3%, and
0.7 GB more)

**28 mistakes were planted in the new code, one at a time.** Seven accepted a
wrong proof or could have, and passed every file there was: an environment for
a copy with the values in the first term's slots or in its own (two places), an
older variable or the newest one left out when the argument of a redex takes
the place of its variable, a block of older values taken for closed, the
arguments of a definition in the wrong order when only one field of its
structure is evaluated, and an argument too few in the type of an application's
value. The same mistake in a compiled rule passed as well, since the old
`rule_wrong` had its wrong use before the rule was made. `wide_*`, `field_*`,
`value_type_*` and `rule_wide_*` in `tests/keys` catch them now. The mistakes in
the comparisons for `gtab` and `etab` need two equal hashes. The run with short
hashes catches them, the latter with `push_second_wrong`, and the ones in `_trim_wide` with `LOJOK_X_WIDE=0`, which
`scripts/check_fixtures.sh` uses for `tests/keys` too now. One can't change a
verdict: a trimmed environment that keeps more values than it has to.

Tried without a gain:

- The type and the value of an argument in one pass over it: 0.7% and 0.8% more
  in two versions. The value costs little once the type is known, because the
  caches have its parts.
- Terms of more than 12 variables evaluated on the stack without a cache for
  them: 6% more without AVX-512, where that starts at five variables.
- The domain of a function type evaluated on the stack before its closure is
  made: no difference.
- No look at `wtab` for an application that has no copy: 4 to 6% of those looks
  find something, but what they find saves more than the others cost (0.4%
  worse, without the marks that this would need).
- Sessions of 8 << 24 words: 0.2% more instructions than 6 << 24, and 1 GB more.
- `wtab` or `evtab` twice as large doesn't fit below 2^31, where the addresses
  of the caches have to be.

### Vectors, first records and fewer steps together on 2026-12-25

The sections on records found through their parent, tests that never fire,
sixteen words at a time, fewer values in registers, and copies of small
functions went in together. By DynamoRIO, with the profiles in `pgo/`:

| File | before (29e81d8) | with AVX-512 | | for x86-64-v3 | |
|---|---:|---:|---:|---:|---:|
| Mathlib | 65.52 G | 55.21 G | −15.7% | 61.29 G | −6.5% |
| p100k, its first 100,000 declarations | 6.91 G | 5.89 G | −14.7% | 6.49 G | −6.1% |
| m2, a slice of mathlib | 3.19 G | 2.72 G | −14.8% | 3.02 G | −5.4% |

Peak memory on mathlib goes from 9.8 GB to 11.1 GB with AVX-512 and to 10.4 GB
without.

Two things are in none of the sections. The top of the argument stack is kept
as an address (`sp`), so that `_eval_app` and `_infer_app` need one register
for their arguments instead of two: 0.3% on m2. And the names in
`scripts/call_conventions.py` were chosen again: 0.6% with AVX-512, and 0.3%
worse without it, for which there is no list of its own.

**Tried without a gain:** short programs for terms that are evaluated often, a
list of steps in place of the term. They saved 2.0% of mathlib before the last
of these changes and 0.3% after it, with 0.5% to 0.9% more on the slices. An
evaluation takes 138 instructions now, about as many as following a program.
What stayed are their tests: `tests/reuse` evaluates one term at 256 values and
then uses it at other values and universe levels.

### Records found through their parent on 2026-12-25

Environments have another layout since "Values on the stack" above; the way to
the first one added to another is the same.

Every environment, argument list and closure is unique: its hash is looked up
in a table before it is made. Most are never looked up again. On p100k that
holds for 77% of 7.5 M environments, 58% of 3.8 M argument lists and 95% of
1.6 M closures. Finding out that they are new costs under 3% of the
instructions.

Leaving them out of the tables, so that equal ones get different ids, costs
more than it saves, because what the caches know under one id is then lost
under the other. The environments of function types made that way cost 1.5%
more on p100k, those of applied lambdas 0.1% more, and closures made p100k 3.3
times and m2 6 times as expensive, although only one in twenty is found again.

So records stay unique, but the first one made from a parent is found through
the parent, as values already were through their argument list or closure:

- `ERec.first` is the first environment that adds a value to this one,
  `VRec.env` the only one with nothing but this value, and `ERec.clo` the first
  closure with this environment.
- A look at the parent settles 70% of the environment lookups on p100k without
  a hash, and about 70% of the new ones never enter `etab`. Starting `etab` and
  `ctab` at half their size cost 0.1% on mathlib, so they start as before.
- **What is found through its parent is not in the table, and a parent that has
  a first record leads to the table for every other one.** Both together keep
  records unique. Environments that extend the empty one never use its `first`,
  which is a filler that no value leads to.

Counts by DynamoRIO, each with a profile trained on m2:

| File | before | now | |
|---|---:|---:|---:|
| Mathlib | 65.51 G | 64.32 G | −1.8% |
| p100k | 6.90 G | 6.79 G | −1.6% |
| m2 | 3.19 G | 3.16 G | −0.9% |

The records are larger, 48 bytes instead of 44 for a value and 36 for an
environment, so mathlib's peak memory goes from 10.0 to 10.5 GB. The same for
argument lists, through their last item, saved nothing more on p100k.

Mistakes were planted in the new lookups, one at a time. Two passed all
fixtures: taking another closure of the same environment, and taking the closure
of a function's type for that of a function type. `tests/keys/closure_*` (18
files) catches both. A third one did in a later round: taking the first
function type made with a closure without a look at its domain, which accepts a
proof of `A → p` as one of `B → p`. `domain_first_*` catches it.

### Comparisons, levels and bookkeeping on 2026-12-24

The same reading of machine code as in the next section, for the parts that compare and
unfold, and for what surrounds a declaration. Counts by DynamoRIO with a
retrained profile, in the order of names. "Before" already has the order of
names and the faster inductive types.

| File | before | now | |
|---|---:|---:|---:|
| Mathlib | 79.11 G | 74.45 G | −5.9% |
| p100k, the first part of mathlib | 8.34 G | 7.82 G | −6.2% |
| m2, a slice of mathlib | 3.85 G | 3.61 G | −6.4% |

- **The record of a name knows more.** `NRec` keeps what a comparison or an
  unfolding looks up next: which arguments count (`mask`), that an
  application is never a proof (`no_proof`), that a definition is a
  projection function (`pj`) or has no field to take. One lookup of the head
  (`_head`) then serves the whole step.
- **Argument lists are compared four at a time** (`_args_eq`), with the mask
  shifted along. Items past 63 always count.
- **Plain declarations are accepted without copies.** For an axiom, a
  definition, a theorem or an opaque constant that the fast engine accepts,
  `_accept_plain` replaces `_check_item`. Everything else, and every refusal,
  takes the usual way, which reports the reason.
- **Every entry point names the constant address.** Two that came in with the
  inductive types reached the checker by a stored address, so that LLVM kept
  `self` in a register everywhere. That alone cost 1.7%.
- **Short lists of levels** are found by their items (`listtab`), a Pi into a
  proposition skips the maximum over its binders, and a parameter inside a
  level needs no call.
- The names for `scripts/call_conventions.py` were chosen again (0.3%).

Twelve mistakes were planted in the new shortcuts, one at a time. Two that
accepted wrong proofs passed the fixtures of that time: losing the last one of
five copied arguments, and taking the first level of a list for every
parameter. `tests/compare` has `append_*`, `minor_*` and `level_*` against
them now, and catches four more. The other six can't change a verdict: masks
for another number of arguments only compare more than needed, whether an
application may be a proof doesn't depend on how many arguments it has, one
only trims less, and in `_accept_plain` a refusal is always decided again.

### Tests that never fire on 2026-12-25

Reading the hottest blocks misses what is spread thinly over all of them. So a
scan of the compiled checker added up every compare-and-branch that goes the
same way each time on mathlib. They are over 8% of all instructions, most of
them needed. These were not. By DynamoRIO, with a retrained profile:

| File | before (29e81d8) | now | |
|---|---:|---:|---:|
| Mathlib | 65.52 G | 64.85 G | −1.0% |
| m2, a slice of mathlib | 3.19 G | 3.15 G | −1.1% |

- `evp` and `infp` take closed applications too, which have the environment 0.
  Hardly any gets that far, and two tests for them are gone from every
  evaluation.
- `_eval_app` doesn't count a step. A step is counted where a lambda gets an
  argument (`apply_at`) instead, a tenth as often. Between two steps the
  evaluation only walks through a term.
- Lists of five to eight arguments have their own copy of `_intern_groups`,
  without loops.
- `_mk_on` and `_push_after` don't look at the first slot again, and new
  spines and closures are stored in fewer pieces.

Tried without a gain: keeping what `_eval_app` needs at the end in its part of
the argument stack, so that LLVM doesn't load it again after each nested call
(1% more). The base addresses of `etab`, `vtab` and `sp_slots` as constants
would save about 0.4%, but tables that grow to gigabytes don't fit below 2^31
next to the caches.

Eight mistakes were planted in the keys and lookups of the night. Two passed
all fixtures: a universe parameter that the declaration lacks, inside a `max`,
`imax` or successor, and the last argument of a function whose type has to be
unfolded first. `undeclared_*` and `unfolded_argument*` in `tests/keys` catch
them.

### Addresses that need no load on 2026-12-25

After the joined version, by DynamoRIO with retrained profiles, the slices in
the order of names:

| File | before | with AVX-512 | | before | for x86-64-v3 | |
|---|---:|---:|---:|---:|---:|---:|
| Mathlib | 55.21 G | 53.98 G | −2.2% | 61.29 G | 60.33 G | −1.6% |
| p100k, its first 100,000 declarations | 5.890 G | 5.746 G | −2.5% | 6.488 G | 6.362 G | −1.9% |
| m2, a slice of mathlib | 2.718 G | 2.656 G | −2.3% | 3.016 G | 2.958 G | −1.9% |

Peak memory on mathlib stays at 11.1 GB. The savings below are those on m2
with AVX-512.

- **The growing tables of the only checker lie at fixed places** (`Slots`):
  the tables that find values, closures, environments and spines. All indices
  of such a table have one more bit, which the mask puts there, so its memory
  starts at 8 << that bit. A lookup needs neither a load nor an instruction for
  the address. This needs hashes below 2^32, which crc32 gives. Growing copies
  the table out, gives its pages back and fills it again in place. (−0.5%)
- **The items of a spine follow its record** (`SpRec`), instead of lying in an
  array of their own. So nothing loads where they start, and one end moves
  instead of two. The ids of spines are no longer a multiple of anything, and
  the limits of a session count words, not items: there is room for 2^29.
  (−0.45%)
- **A mark for variables below 16** (`NEAR_INFO`), in a free bit of the kind's
  byte. One test finds a variable whose value is one load away, where the kind
  and the index were tested before. All others take the way of the other terms.
  Without AVX-512 only four values are that near, and the mark lost 1.8%, so
  that build keeps the two tests. A kind read as a byte has the mark too:
  compare it with `_is_bvar`. (−0.25%)
- **The body of a binder reads its variable if bit 0 of its mask is set.** Bit
  63, which stands for all variables from 63 up, stays set and moves down one
  bit for each binder, so no second test is needed for it.
- **The end of the argument stack fits an instruction**, with 61 << 20 words
  instead of 64 << 20.
- **`LOW1` and `LOW2` keep the low half of the key in the crc**: crc32 ignores
  the high half of its start, so nothing has to clear it. (−0.3%)
- The reader makes an application's record in six instructions; see
  `docs/m1-loader.md`. (−1.2%)
- The names in `scripts/call_conventions.py` were chosen again, for AVX-512.
  (−0.2%)

Not worth it: the table of constants' names at a fixed place, whose address
needs 64 bits, so that an instruction takes the place of the load; the mark for
near variables in the flags, which left 19 bits for the greatest variable,
where Lean takes 20.

14 mistakes were planted in the new code. The tests catch 8, with or without
the verify modes. The others can't change a verdict: tables that grow wrongly
only lose entries, an application whose arguments are counted wrongly is
evaluated one argument at a time, and an application that seems closed because
the top bit of its count of loose variables got lost is still refused, when the
type of the variable itself is asked for.

DynamoRIO itself breaks about one run in 20 on a busy machine, with a fault or
an endless loop in the allocator's thread caches (`TcmallocSlab`). The version
before does the same, and 240 runs without DynamoRIO were right.

### Sixteen words at a time on 2026-12-25

The caches that find a term by what its variables stand for were built around
groups of four words, the width of an SSE register. With AVX-512 they work on
16 at once, which it loads, compares and hashes in one instruction each. By
DynamoRIO, with a retrained profile, on top of 29e81d8 alone:

| File | before | with AVX-512 | |
|---|---:|---:|---:|
| Mathlib | 65.52 G | 61.11 G | −6.7% |
| p100k, its first 100,000 declarations | 6.91 G | 6.49 G | −6.0% |
| m2, a slice of mathlib | 3.19 G | 2.99 G | −6.2% |

Compiling the old code for AVX-512 saves 0.7 to 0.9%. The rest is the layout:

- **An environment holds its last 16 values** (`ERec`) instead of four. So the
  values that a term reads are one load and one `vpcompressd` with the term's
  mask, for 94% of the applications evaluated on m2. Two environments are
  compared by one masked comparison (`agree`).
- **One cache for values and types** (`wtab`, `WCache`) in place of `evp` and
  `infp`. An entry is one cache line: up to 12 values of variables, the first
  copy of the term, the result, and the substitution or the key of the mode.
  A lookup hashes, loads and compares all of it at once, without a loop or a
  test for each part. `evp` did this for up to four variables. Terms of more,
  and all types, were found by the term alone, so that uses with different
  values pushed each other out.
- **Rounds of AES make the hash**: three, which fold 64 bytes to 16, take six
  instructions. A good hash matters here: with one round less, everything
  together took 5 to 8% more, because so many entries got the same place.
  Since 2027-01-01 it is two rounds over the whole entry, then one byte of each
  word, and the carry-less product of the two halves of those: five
  instructions, and two fewer to get the words out. mathlib takes 0.3% less.
- **A mask of up to 12 bits is always exact.** The mask of a variable from 63
  up has 13 bits now (`MASK_FAR`) instead of five.
- **`evtab` is half as large and `wtab` twice**, which saves 0.4% on mathlib.

**A processor without AVX-512 keeps groups of four** (`NEAR`). It has the one
cache too, with entries of 32 bytes for up to four variables. The layout for
16 took 0.5 to 1% more there than what was before, because everything takes two
steps then. `scripts/pgo.sh` builds for the processor it runs on, and each
build has its profile in `pgo/`. The checker has no test for the processor
while it runs.

The next paragraphs describe environments as they were before "Values on the
stack" above. An environment has 96 bytes with AVX-512, and 48 without, instead of 36. So
that a session doesn't grow with it, it ends at 24 << 20 environments. Counts
for all of mathlib, with the changes in the sections around this one:

| Environments of a session | peak memory | |
|---|---:|---:|
| 32 << 20 | 11.9 GB | 58.88 G |
| **24 << 20** | 11.1 GB | 59.02 G |
| 16 << 20 | 9.8 GB | 59.53 G |

There is room for 47 << 20 in all, so that a declaration can make 22 million
even at the end of a session. One that needs more ends in a fault, and the
reference engine decides.

35 mistakes were planted in the new code, one at a time: each word of an entry
left out of the comparison, the marks, the places of values from further out,
the mask of far variables, and the loops that compare two environments. Five
passed the files that `tests/keys` had by then: a substitution
that is not compared for terms of more than 12 variables, a set of parameters
of which only the low bits are, values from two groups of 16 in the same
place, the same with groups of four, and a mask of 5 bits for the far
variables. `level_*_13`, `level_check_many`, `reads_*_spread_*`,
`reads_*_groups_*` and `reads_*_far` catch them now. One
can't change anything, the mark of terms of more than 12 variables: a term
and its copies read the same number of them.

Tried without a gain:

- Environments cut down to what a term reads, found by their 16 values
  (`trim`, `remap`): 0.5% worse on m2. About 70% are new, so the lookup
  comes on top.
- Argument lists of up to 16 hashed and compared at once: 0.5% worse. Nearly
  all have up to four, for which two steps of crc32 are cheaper than AES.
- The environment 16 steps out in each record, instead of four steps of four:
  1% worse.
- On 2027-01-01, with the profile retrained for each: the type of a local in its
  value record, and an argument list and its value made together, both 0.0%; a
  `wtab` miss in a function of its own, so that a hit needs no stack frame,
  0.1 to 0.2% worse. Without retraining: one test less in the compare of an
  entry, 0.9% worse.
- Reading the file by 64 bytes. An estimate only: `_term_lines` parses an
  application in about 18 instructions, and one load for each line would
  save two or three of them. The other 45 for a line make its node and look
  for a copy, which depends on the lines before it.

### Fewer values in registers on 2026-12-25

The hottest functions, read once more in machine code after sixteen words at a
time. By DynamoRIO, with retrained profiles; "before" is that version with
everything else of the night:

| File | before, AVX-512 | now | | before, v3 | now | |
|---|---:|---:|---:|---:|---:|---:|
| Mathlib | 58.88 G | 55.46 G | −5.8% | 63.74 G | 61.31 G | −3.8% |
| p100k, its first 100,000 declarations | 6.28 G | 5.95 G | −5.3% | 6.73 G | 6.51 G | −3.3% |
| m2, a slice of mathlib | 2.90 G | 2.74 G | −5.4% | 3.13 G | 3.02 G | −3.3% |

- **`scripts/spare_registers.py`** (about 1.7%) changes the optimised IR twice.
  A value that one cheap instruction makes, such as the environment's id from
  a context, is made where it is used if those places run less often. LLVM
  makes it once at the start and keeps a register for it, and barriers in the
  source don't stop that. And an id that is an index in another block stays 64
  bits wide, so that `llc` doesn't clear its upper half again there.
- **Tables take the low bits of a hash** (`Tab`, `Tab1`, `Ids`, spines): a mask
  instead of a shift by a count from memory. `LOJOK_X_HASH` keeps the low bits
  accordingly.
- **The entry of `wtab`** has its parts in an order that lets the first copy go
  from memory straight to its place, and the environment's record is reached
  from a context with one shift (`_ctx_place`). One test of the mask shows for
  most terms that there are few variables, all near (`_find_by_values`).
- **`_eval_app`** reads an argument that is a near variable straight from the
  record and compares kinds in memory (`_is_kind`). The argument list is the
  last thing on the stack, so zeros go behind it instead of a mask over it.
- **A new value is one vector store and two words** (`_new_val`). What is the
  same for all of them is a constant.
- **Keys:** pairs of ids have a hash of two instructions (`_pair_hash`), and
  `inftab`'s key has the environment in the upper half, as the context does
  (`_type_key`). The key for the arguments of a checked application is its own.
- `_reads0` looks at the lowest bit first, which settles nearly every case, and
  only where a type is not known already.

Tried without a gain: a cheaper hash for `wtab`, the result in the first word
of its entry, a spine's length left out of the comparison, and widening every
phi (1.2% worse).

`scripts/pgo.sh` compares the IR before and after each script that rewrites it
(`scripts/check_rewrite.py`, 5 seconds each, next to `llc`) and stops if a
value could differ. LLVM's verifier runs after them too, but it only finds
values of the wrong type or not made yet. The comparison takes no name from the
scripts: every load, store, call and branch must have the same operands as
before, each spelled out as its operations on earlier steps. Of 19 mistakes
planted in the scripts, 16 change the code: it finds 15, and `llc` refuses the
other, a copy that is used where it was not made. After 6,500 random changes of
a name, a number or a line in the rewritten code, what it lets pass has the
same value, is not used, or has two lines in another order.

14 mistakes were planted in the checker's new code, one at a time. The verdicts
of the fixtures show six: zeros one word too late behind the arguments, half of
the name and levels left out, the environment left out of `inftab`'s key, a new
value that counts as closed, and a value read one place behind the near ones.
The runs with every hit recomputed show three more: a wrong substitution or
first copy in `wtab`, and a parent that is not compared in `etab`. Two make the
fast engine refuse, so the reference engine decides and no verdict changes: a
new value with a type, and a wrong place for an environment. On m2 the
`fast_fallbacks` of `--stats` go from 0 to over 12,000 then. The other three
change nothing. `_infer_app` only uses `kc` where types are checked (two of
them), and bit 0 of a mask is set already when the variable is read from more
than 62 binders further in, because bit 63 stays and moves down (`_down`).

### Copies of small functions and wide ids on 2026-12-25

Three changes to how the hot functions call each other. By DynamoRIO, with a
retrained profile:

| File | before | now | |
|---|---:|---:|---:|
| Mathlib | 64.85 G | 63.90 G | −1.5% |
| p100k, its first 100,000 declarations | 6.81 G | 6.70 G | −1.5% |
| m2, a slice of mathlib | 3.15 G | 3.10 G | −1.6% |

- **Copies in the hottest callers.** `push` and `mk` call a function when the
  first slot doesn't have the record. With `HOT` they have the common case of
  that function in place, which `_eval_app`, `_eval_binder` and `_infer_app`
  use. Everywhere else a copy gains nothing. `_arg_type`, and in the reader
  `fill`, `last_app`, `last_apps` and `_name_line`, are always in place now.
  Worth 0.8% on m2. A copy of `_eval_app` or `_infer_app` in itself costs more.
- **`scripts/widen_ids.py`** passes 32-bit ids between functions as 64-bit
  numbers below 2^32. A function had to clear the upper half of each id that
  it got before it could use it as an index. 0.4%. The same for results costs
  0.7%.
- The names in `scripts/call_conventions.py` were chosen again: `_eval_miss`
  and `_infer_pi` are new. 0.2%.

To find out which call is worth a copy, mark it `alwaysinline` in the
optimised IR and run `always-inline` and the usual clean-up passes there. That
takes half a minute for each call, without a new profile, and it predicted the
result to about 0.1%.

### All changes of the night to 2026-12-25 together

Several rounds that were counted on their own went in together: the reader
(`docs/m1-loader.md`), comparisons, the order of names, universe parameters as
a set, very large numbers and the keys below. With one retrained profile, by
DynamoRIO:

| File | main (58a115e) | now | |
|---|---:|---:|---:|
| Mathlib | 79.02 G | 65.52 G | −17.1% |
| Init | 4.53 G | 3.85 G | −14.9% |
| m2, a slice of mathlib | 3.75 G | 3.19 G | −15.0% |

Peak memory on mathlib is 10.0 GB, and a run on one CPU takes 84 seconds here.

`scripts/call_conventions.py` has to be chosen again after every larger
change: the best list for one of the parts alone took 0.6% more on the whole.

### Keys that ask less of a term on 2026-12-25

A lookup in `evtab` or `inftab` first asked whether the term names a universe
parameter, and left the substitution and the set of parameters out of the key
if not. Now only closed terms are asked (`_eval_node`, `_arg`, `_head_type`,
`infer`). A term with variables always has both in its key: hardly any is met
again under another substitution, and the question cost more than the lookups
it saved. Together with a few smaller cuts that is 1.3% less on m2.

Later that night the key of `evtab` was turned around: the environment and the
substitution come first (`_ctx`), because all parts of an application share
them, and the node second. The test for up to four variables, the walk through
an environment and the first argument of an application lost tests that never
decided anything, and new environments and values are made without a stack
frame (`_push_on`, `_mk_on`). That is another 2.3% on m2.

- Keeping only the set of parameters out of the key of an open term without
  any, as before, takes 0.4% more on mathlib.
- An application's head is the first node with `SHARED_INFO`. Every node that
  is no application has that flag (`Store._info`).
- Tried without a gain: small applications that skip `evtab`, the types of
  locals in the value's record, a shorter hash for `evp`, the growing of the
  environments as a tail call, 48 settings of llc, and the thresholds of
  LLVM's inliner and phi folding.

Nine mistakes were planted in these keys, one at a time. Four of them passed
`tests/keys` and `tests/levels`: an open term that loses its substitution, and
the types of open terms or of arguments that are found again in a declaration
without the parameter. `level_value_*` and `level_check_*` in `tests/keys` catch them now.
The ninth, an argument's type without the substitution in its key, can't
change anything, because terms are only checked under the empty one.

### Fewer instructions for each step on 2026-12-24

The engine takes the same steps as before on every file. This round only made
each step cheaper, by reading the machine code of the functions that count
most on mathlib and removing what they didn't need. Counts are DynamoRIO's
(`inscount`), which are 3 to 5% below callgrind's, with a retrained profile:

| File | main (e0d4500) | now | |
|---|---:|---:|---:|
| Mathlib | 105.90 G | 81.05 G | −23.5% |
| Init | 6.00 G | 4.61 G | −23.1% |
| p100k, the first part of mathlib | 11.01 G | 8.55 G | −22.4% |
| m2, a slice of mathlib | 5.10 G | 3.96 G | −22.2% |
| Lean's own library, not in the arena | 14.63 G | 11.77 G | −19.5% |

Peak memory on mathlib goes from 9.1 to 9.6 GB.

- **Ids say where a record is.** A value, closure, spine or environment is
  named by its distance in words from a constant address, and a node by its
  distance in units of 8 bytes. A dense number had to be multiplied by the
  size of the record first. The caches index their slots by bytes for the
  same reason.
- **A node is one record of 32 bytes** with its mask, hash and first copy,
  which were three more arrays. Its kind is a byte of its own, so one
  instruction loads and tests it, and one bit each tells heads and binders.
  An application's use count moved to its flags, and its `c` is its number of
  arguments.
- **One checker has a constant address** (`FastChecker.named`). With one
  thread `self` is a constant, takes no register, and all fields and small
  tables are at constant addresses. `claim` reserves the place at startup. If
  something is there already, lojok starts itself again, as for the nodes.
- **Faults leap.** Every call could raise, so each was followed by a test, and
  none was a tail call. With one thread and without cache verification the
  methods now raise `Never`, and a fault jumps from where it happens to the
  method that catches it (`_leap`, `_land`), with LLVM's
  `eh.sjlj.setjmp`. Only the five methods named `_try_` catch faults, and each
  restores what it changed. The other builds raise as before. What they run
  may write only to the checker until it is done, not to an argument from
  outside: LLVM may keep such an argument's fields in registers during a
  call that cannot see it, and a leap loses them. A list that had grown was
  then freed twice (`tests/recursors/many_fields_type`).
- **Calling conventions.** Functions that call each other deeply saved and
  restored six registers each time. `scripts/call_conventions.py` gives 22 of
  them LLVM's `preserve_none`. They were chosen one at a time by count.
- **`scripts/sink_addresses.py`** also moves the shift of an index next to its
  use now, so that one load takes base, index, scale and constant.
- **The cache of binder locals** (`cltab`) is eight times larger with one
  thread, 128 MB. That saves 1.2% on mathlib. No other cache gains from more
  room there.

Tried without a gain: a profile trained on mathlib itself, other late LLVM
passes (jump threading, GVN, early CSE, correlated propagation, dead store
elimination), LLVM's settings for splitting live ranges and for scheduling,
and `preserve_most`.

A few hazards for later changes. The ids of environments go past 2^31, so no
tag fits in their top bit: tables that need one add a small number to the id,
which no other environment has. The caches with `TERMS` take an all-zero slot
for empty, so one of their keys must be a number that is never 0, such as a
node's. A hash of 32 bits by one crc32
step (`LOW2`) spreads badly when the first key is below 2^32.

### Proofs under many binders on 2026-12-24

LNSym's `AESHWEncryptProgram.aes_hw_encrypt_program_run_60` used up the fast
engine's 2^26 steps and went to the reference engine: 34 G instructions with
what it depends on. It checks 60 steps of a program one after the other, under
up to 210 binders. It had two problems.

- `zeta` puts a redex's argument for its variable `x` into the type of the
  redex's body. It walked through everything in the type that contains any
  local, a million values each time, to find `x` in a few of them. Values and
  environments that were made before `x` can't contain it, so they are left
  out now. Once a walk for one local took more than 4,096 steps, values also
  remember that they lack it (`VRec.lacks`, for up to 16 locals a session).
- The mask of a term's loose variables is exact below 63 only, so a term that
  reads a variable further out was never trimmed to what it reads. Each new
  binder around it then made it another term, which was inferred and evaluated
  again, eight times as often at each stage of this proof. `_far_reads` finds the
  exact variables of such a term, and `trim` and `same_values` use them.

Environments are trimmed 31 slots at a time, and each block is remembered.
Terms that differ by a binder share the blocks further out. With one lookup
for the whole environment instead, lean4lean needed 8% more instructions than
before the change; its proofs trim 460,000 environments of about 180 slots.

Trimming to far variables costs more than it saves in ordinary declarations.
So it starts only after 65,536 steps in a declaration (`WIDE_STEPS`;
`LOJOK_X_WIDE` changes it). Doing it always costs 3% on Lean's library. The
verify modes always do it.

Instructions in G, callgrind, one thread, build with the profile retrained on
m2:

| file | main (007723b) | this change | diesis 1.6.0 |
|---|---|---|---|
| m2 (mathlib slice) | 5.299 | 5.310 | |
| Lean's library | 15.10 | 15.02 | 19.36 |
| lean4lean | 22.21 | 22.34 | 25.60 |
| LNSym | 56.35 | 17.94 | 24.82 |
| 120 Compfiles problems | 16.58 | 16.74 | 19.79 |

Without a profile m2 goes from 6.141 to 6.076 G. So the 0.2% there most likely
come from what the compiler inlines. Two other ways to write the changed
part of `same_values` gave 5.314 and 5.352 G.

`tests/deep` has 178 exports for both changes, made by `Gen.lean` there.
Of 22 faults put into the new code one at a time, 19 give a wrong accept there
with `LOJOK_X_WIDE=0`. The other three change no result: two only trim less,
and `zeta_env` may lose `z_met` when it finds nothing.
The verify modes look for the local again in values said to lack it, and
compute the far variables again without masks.

### Inductive types on 2026-12-24

Checking inductive blocks took 3.8 G of mathlib's instructions in a build
without a profile, 5.9% of a slice of its first 100,000 declarations. Now
most blocks are checked by comparing the exported recursors with the
constructors (`lojok/quick.mojo`), instead of generating recursors and
comparing those. The argument why it is sound is in
[m3-inductive.md](m3-inductive.md#comparing-instead-of-generating).

Reading the file and checking only the blocks (`LOJOK_BLOCKS_ONLY=1`),
callgrind, `x86-64-v3` without a profile:

| | Before | Comparing | And nested blocks |
|---|---:|---:|---:|
| m2 | 1,567 M | 1,247 M | 1,245 M |
| slice of mathlib | 3,243 M | 2,683 M | 2,639 M |
| mathlib | 23,085 M | 20,611 M | 20,135 M |

The last column also lets the fast engine check the constructors, recursors
and rules of nested blocks, and restores the recursors of a block under the
same locals, so that what they share is restored once.

Whole runs of the profile-guided build, counted by DynamoRIO:

| | Before | Same profile | Profile trained again |
|---|---:|---:|---:|
| m2 | 5.183 G | 4.948 G | 4.884 G |
| slice of mathlib | 11.235 G | 10.698 G | 10.576 G |
| mathlib | 108.18 G | not measured | 105.00 G |

The version before takes 107.01 G on mathlib if its profile is trained
again, so 1.9% come from this change.

On top of the [cheaper steps](#fewer-instructions-for-each-step-on-2026-12-24), both with their own trained profile:

| | Before | Comparing | |
|---|---:|---:|---:|
| m2 | 3.965 G | 3.752 G | -5.4% |
| slice of mathlib | 8.550 G | 8.181 G | -4.3% |
| `Init` | 4.609 G | 4.526 G | -1.8% |
| mathlib | 81.060 G | 79.024 G | -2.5% |

Every entry point must reach the engine by `FastChecker.named`. Two that made
a pointer from `tc.fast` hid its constant address from LLVM, and each hot
function took 2 to 10% more instructions.

What is left of the blocks' cost on mathlib is the check of the constructors'
types (176 M) and of the recursors' types (157 M). About 40 blocks of
`CategoryTheory`, such as `Presieve`, have a type that must be unfolded to
see its indices. They still generate their recursors, which costs little.

### Opaque constants on 2026-12-24

Two applications of one definition are equal when the arguments that its body
reads are, because unfolding both sides gives the same term. The fast engine
used that for opaque constants too, although they never unfold, and so it
accepted `f 1 = f 2` by `rfl` for `opaque f (a : Nat) : Nat`. The official
kernel rejects it. All versions with the fast engine had this fault. No arena
test and none of ours showed it, and neither did the verify modes, because
the wrong rule was applied the same way when a hit was computed again.
`tests/opaque` now has 38 exports for it, made by `Gen.lean` there.

It was found by changing proofs of projects that nothing here was tuned on
(Lean's own `Lean` library, lean4lean, LNSym and Compfiles) at random and
comparing each verdict with the official kernel's.

### Number paths on 2026-12-24

The changes for arithmetic-heavy proofs in
[lean-kernel-challenge.md](lean-kernel-challenge.md) also run on mathlib,
which computes little. Counted with callgrind at `-j 1`, against commit
`7faf9aa`, each with a profile trained on m2:

| Corpus | Before | After | Change |
|---|---:|---:|---:|
| init | 6.43 G | 6.36 G | −1.1% |
| m2 | 5.34 G | 5.33 G | 0.0% |
| mathlib | 107.8 G | 107.5 G | −0.3% |

A gain this small can be register allocation, so all this shows is that
mathlib isn't slower.

A profile trained on m2 and three arithmetic cases saves another 1 to 6% on
those, but costs 0.3% on m2 and 0.2% on init (measured before the changes of
"Less memory" below). The arena ranks by mathlib, so the profile stays trained
on m2 alone.

Tried and rejected: replacing a variable's value by its number, once known,
when a rule fires. It turned more operations into numbers at once, but terms
that differ only in how far they are computed were no longer shared, and
Keccak-256 H2-0 rose from 584 M to 861 M.

### The order of names on 2026-12-24

| Mathlib, DynamoRIO's count | Instructions |
|---|---:|
| Before | 107.11 G |
| Checked in the order of names | 104.69 G |
| and small terms without an environment | 104.15 G |

Each row has its own profile, trained on m2. These counts are from
before the compiled rules (below) and the change for proofs under many
binders (above). With those it is 102.93 G, and 105.88 G without this section's changes.

**Order.** Declarations of one namespace share more work than neighbours in
the file, which stand where something first needed them. So a file (until
2026-12-28 only at `-j 1`, see [m6-parallel.md](m6-parallel.md)) with 65,536 items or more is checked along the tree of names, as
[Diesis](https://github.com/michaelreaton/Diesis) (Apache-2.0) does; only the
idea is from there. Every item still comes after all it uses. The code is in
`lojok/order.mojo`:

- Each item gets a key: a sweep over the names, then the namespace around that
  of the declaration. Its sweep is the last one of all it uses, or the next one
  if its namespace comes before that of something it uses there. So its key is
  never less than theirs, and a stable sort by the keys is an order in which
  everything comes after what it uses.
- The loader keeps for each node the greatest key of the constants in it, which
  takes three instructions for each application or binder and 4 bytes until the
  file is read. An item's key comes from its type and value alone.
- The first 4,096 items stay in file order, and so does everything up to the
  last declaration that literals and the quotient need, as terms use those
  without naming them.
- A constant that is not declared yet where it is met has to be one of the
  block that comes next. Any other such file is checked in file order.

The keys only choose an order. That nothing uses an unchecked declaration
rests on `TypeChecker.find_const`, which every engine asks before it uses a
declaration for the first time: it finds none that is not checked yet. Each
fact in a cache then follows from declarations that were checked before it was
made. If anything does not pass, the program starts again in file order
(`LOJOK_ORDER=file`), so verdicts and messages stay those of file order, and a
file that is rejected or declined can take up to twice as long.

Without a profile, on mathlib, the order saves 3.0% of all instructions when
it is worked out beforehand, and 2.35% with the cost of working it out. Ready
items along the tree of names, taken with the full dependencies, would save
3.2%. Grouping by top-level namespace, by the declaration's own namespace or by
place in the tree was no better. Depth first by dependencies saves nothing
(see "Reordering in lojok" below). Small files gain nothing: m2 takes 0.4%
more.

**Small terms without an environment.** Inside a term of up to four variables
the values of all terms within it are found from those four, in a vector
register: a term's variables are among its parent's, so `pext` and one byte
shuffle give the child's values. Such terms need no environment and no entry
in the table of environments. The verify build does the same and compares each
value with the one from an environment.

`scripts/compare_orders.py` compares verdict and message in both orders. It
finds no difference in tests/, and no accepted file there is checked twice.

### Longer sessions on 2026-12-23

A count of every table's lookups, misses and probes on mathlib at `-j 1`
showed three things.

- The hash tables that make values unique were nearly empty: 1 of 14 slots
  held a closure, 1 of 44 a value, 1 of 129 a suspended evaluation. All their
  pages were in use all the same.
- Sessions ended because of their 2^25 spine items, with 10 million values
  out of a possible 32 million. That gave 7 sessions, and each one starts
  with empty caches.
- Direct-mapped caches lose little to collisions. All of them twice as large
  saves 0.8% of the steps for 1.7 GB. `evp`, `lltab`, `lvtab` and `projtab`
  eight times as large, with `eqtab` and `trimtab` four times, saves 0.45%.

So the tables start smaller, `etab` fills up to three quarters, three rarely
missed caches (`deltab`, `insttab`, `ctytab`) are a half or a quarter as
large, and the memory goes into sessions of 3 * 2^25 spine items or 2^25
environments. Mathlib then takes 3 sessions. The
level list cache is four times as large and `evp` twice.

| Mathlib | Before | After |
|---|---:|---:|
| Steps, `-j 1` | 251.5 M | 244.4 M |
| Instructions, `-j 1`, callgrind | 109.1 G | 107.5 G |
| Peak anonymous memory, `-j 1` | 11.3 GB | 11.7 GB |
| Peak anonymous memory, `-j 4` | 11.8 GB | 9.5 GB |
| Peak anonymous memory, `-j 6` | 11.6 GB | 9.7 GB |

The steps are those of a build before the last two cache sizes. init, std and
m2 fit in one session, so they gain nothing (init +0.25%, m2 the same).
Workers keep their session length, 2^25 spine items shared between them, and
only get the smaller tables. The longer sessions stay within the old limits
on ids. `envs` has room for 2^28 records, twice what it had, because `etab`
may now hold up to 2^27 * 3/4 of them.

More would save little and need more than the 15 GB of the arena's machine:
sessions half as long cost 2.8% of the steps, and two sessions run out of
memory.

The idea to spend memory on shorter probe chains is from lean-meat's public
description in the arena. Its other ideas on that list give nothing here:

- Shorter probe chains by themselves: all tables together took 15 million
  extra probes on mathlib, about 0.1% of the instructions.
- Digests of number literals and vector instructions for bitwise operations:
  hashing literals doesn't show in the profile, and mathlib has next to no
  large bitwise operations. Multiplying large numbers is 0.6%.
- Exact keys for comparisons, and keys for short substitutions without a copy:
  lojok has both. A substitution's levels are compared in place.

### Universe parameters as a set on 2026-12-24

A checked type or a value of a term with universe parameters holds for every
declaration that declares them, because a level names its parameter. These
entries carry the number of the declaration's parameter list, so a theorem over
`u v` did not find those of one over `v u`, and with more than four names it
did not even find those of the same list elsewhere. They now carry the number
of the set of names: the list is sorted, and `_longer_list` gives each longer
list a number from the shorter one and the name. Mathlib went from 79.30 to
77.91 G by DynamoRIO (1.8% less), the slice m2 only 1.0%.

- A substitution of levels for parameters goes by position. `sub` therefore
  keeps the number of the list in the declared order (`lparams_id`). With the
  number of the set there, `params_order_4_0_wrong` in `tests/keys` is accepted.
- `params_order_*`, `params_const_*` and `params_sorts_*` cover other orders,
  and sets with a name more, a name fewer and another name. Six planted
  mistakes are each caught by one of these or by the older `params_*` files.
- Best cases that were counted: ignoring the parameters altogether, which is
  unsound, gives 77.62 G with the plain profile. Sharing across different sets
  as long as the names are common ones gives 77.36 G, but it needs a cheap way
  to know which parameters a term mentions, and there are no bits left for that.
- Tried again on the faster engine and dropped: types found by the values of
  the variables (m2 0.8% more), sessions 1.6 times as long (mathlib 1.1% more),
  failed comparisons kept for a session (m2 0.1% more), closures of one body
  compared by the values it reads (p100k 0.06% less).

### Very large numbers on 2026-12-25

A profile of all of mathlib showed a cost that none of the slices has: about
1% went to a few thousand numbers with over a thousand limbs each. Every limb
was copied on its own into the checker's store (9 instructions), and a carry or
borrow through a long run of ones or zeros took 10 per limb. Copies, equality
and such runs now go through 8 or 16 limbs at a time. Mathlib went from 76.35 to
75.91 G by DynamoRIO; the slices stay as they were.

### Compiled rules on 2026-12-24

Proofs by computation (`omega`, `grind`, `decide`) take about 6% of the
instructions on p100k, the first 100,000 declarations of mathlib. In the
heaviest `omega` proof 91% of the comparison steps occur only once, so a
better memo has little to save there. The work is many small reductions, and
30% of it was using derived rules: `subst` walked the result of a rule each
time, looking up each variable in a list and each part in a memo.

A rule's result is now compiled when the rule is derived (`compile_leaf`):
into a list of operations that make its open parts in order, each shared part
once. Their operands are values, or the numbers of registers with the rule's
variables and earlier results. `fire` puts the arguments and the fields of
matched constructors into registers on the stack and runs the list. The memo
and the lists of variables are gone. Also, a recursor whose major premise is
already a constructor no longer looks up whether its type has structure eta.

| Instructions, `-j 1`, PGO | Before | After | Change |
|---|---:|---:|---:|
| init | 6.405 G | 6.140 G | −4.1% |
| m2 | 5.343 G | 5.299 G | −0.8% |
| mathlib (DynamoRIO, the others callgrind) | 107.1 G | 105.4 G | −1.6% |

keccak256 and divisorsum in `docs/lean-kernel-challenge.md` take 6 to 13%
less. Tried without gain: rules after 8 or 16 unfoldings instead of 32, and
at most 2 or 5 nested case splits instead of 3.

`LOJOK_FAST_VERIFY_RULES=1` compared every use with plain unfolding on m2,
init, p100k, std and mathlib, also in a build with `-D LOJOK_HOT=1`, which
derives a rule at the first unfolding: about 142,000 rules and 2.3 million
uses on mathlib, no mismatch. `--verify-shallow 1` and `--verify-fresh 1`
find none on the same five files either. Of three faults planted in the
compiler, only one showed: an environment taken for a value with the same number. Taking a
closure for such a value, or not comparing the levels of a matched
constructor, changed no result on m2, init or the test files.

### Less memory on 2026-12-23

Mathlib at `-j 1` took 11.4 GiB at its peak. About 4.5 GiB of that belonged to
the loaded terms, names and large numbers, 4.9 GiB to the tables of a session
and 2.0 GiB to the caches. What was saved, none of it by doing less:

| Change | Saved |
|---|---:|
| Hash tables with 8-byte slots (`Ids`): the 32-bit hash and the number of the record. The key is only in the record, where a lookup compares it. Before, a slot had 24 or 16 bytes with a copy of the key | 0.9 GiB |
| Hashes of terms only for the terms that are asked for one. The fast engine never asks | 0.4 GiB |
| The first copy of each term in 4 bytes instead of 8, packed in place once loading is done | 0.4 GiB |
| Cache entries of 16 bytes instead of 24: the second key is a number of 32 bits everywhere but in `inftab` | 0.45 GiB |
| Sessions of 5 * 2^24 spine items instead of 3 * 2^25. Mathlib has 226 M, so it still takes 3 sessions, and the longest is shorter | 0.3 GiB |
| The limbs of large numbers in reserved memory that a new session gives back, and numeric name components without a list of their own | 0.2 GiB |

An entry of `Ids` has the full 32-bit hash, so nearly every lookup that finds
another key stops at the slot, and a table grows without reading records. The
last part of a key is not compared where the crc32 instruction makes the hash:
that instruction can be inverted, so equal hashes and equal other parts imply
it. The verify build compares it all the same and counts a difference as a
mismatch. Record 0 of each kind is now a filler that no key equals.

The records behind the keys are laid out so that one or two 64-bit comparisons
cover a key. A lookup that finds nothing in its first slot goes on in a
function that doesn't raise: a call that raises cost every hit a second test.

| Mathlib | Before | After |
|---|---:|---:|
| Peak anonymous memory, `-j 1` | 11.4 GiB | 8.7 GiB |
| Peak anonymous memory, `-j 4` | 9.4 GiB | 7.7 GiB |
| Peak anonymous memory, `-j 6` | 9.8 GiB | 8.1 GiB |
| Instructions, `-j 1`, callgrind | 107.5 G | 107.8 G (+0.3%) |

init has 0.3% more instructions and m2 0.6%. Lookups now read the record as
well as the slot. What else was tried on mathlib at `-j 1`:

| Setting | Peak memory | Instructions |
|---|---:|---:|
| As committed | 8.7 GiB | 107.8 G |
| All caches of the one-thread checker twice as large (`XS = 3`) | 10.1 GiB | 107.5 G |
| Two sessions instead of three (`LOJOK_X_ITEMS=7`) | 9.8 GiB | 108.2 G |

Two sessions save 1.5% of the values, but `etab` then fills up to 58%, which
makes its probe chains longer, and two tables grow once more.

Estimated and not built: masks of 32 bits with a side table (0.35 GiB for about
0.5%), 24-byte environments (0.2 GiB for about 0.35%), and 16-byte entries in
`inftab`, which would need part of its second key in the first one (0.13 GiB).

The tests under `tests/` and the arena's small ones give the right verdicts,
and `--verify-caches` finds no mismatch on them. On init, m2 and mathlib
neither does `--verify-shallow 1` (346 M hits on mathlib) nor
`--verify-fresh 1 --verify-budget 10000` (358 M hits, 144 abandoned). A build
whose hashes had only 14 bits gave the same verdicts, so the comparisons
with the records do their work.

### Status on 2026-12-23, sixth round

Measured like the fifth round, with the profile trained on m2, the slice of
mathlib in the table. Compared with a profile trained on init, that is 0.5%
less on m2 and 0.3% more on init.

| Corpus (Lean 4.38.0-rc1) | Before | After | Change |
|---|---:|---:|---:|
| init | 10.06 G | 6.41 G | −36.3% |
| std | 17.25 G | 11.23 G | −34.9% |
| m2 | 7.95 G | 5.32 G | −33.1% |
| p100k | 17.12 G | 11.32 G | −33.9% |
| mathlib | 166.1 G | 109.7 G | −34.0% |

p100k is a mathlib export of about 100,000 declarations that ends with
its dependencies. Most of the gain is in how the same steps are laid out
for the compiler. The rest is in the steps that are now left out.

**Steps left out**

- **Comparisons with one side in normal form.** When one side of a lazy
  delta step cannot unfold, the other side goes to its own normal form at
  once, instead of one step at a time with a comparison after each. The
  normal form is a reduct whichever steps lead there. Next to a natural
  number single steps stay, because `offset` can take off what both sides
  have. About 7% of init.
- **Proof fields behind `autoParam`.** `prop_dom` now instantiates the
  universe level of the field's type, so `autoParam.{0} P _` is recognised
  as a proposition and `cmp_mask` skips the proof. The level has to be zero
  for every value of the constant's universe parameters. 2.3% of m2.
- **Proof fields in structure eta.** `eta_struct` uses `cmp_mask` too. The
  types of both sides were just compared, so the parameters are equal, and a
  field is skipped only if its proposition reads parameters and fields that
  are compared or skipped themselves. 0.7% of m2.
- **Applications of one inductive type** go straight to their arguments:
  they don't reduce, they aren't proofs and no eta rule applies to them.
- **Projection chains.** `proj_end` remembers where a chain of projections
  ends, by structure and field, and `fun x1 .. xm => h x1 .. xm` counts as
  `h` when `h` reads none of the variables and m arguments are there. Fields
  read without computing the whole structure are remembered too. Both are
  new caches, and the verify modes compute their entries again from the
  whole structure. The idea of comparing where chains end is from
  [Diesis](https://github.com/michaelreaton/Diesis) (Apache-2.0).
- **Terms of up to four variables** are found in `evp` by the values of
  their variables. Until now that held for applications of one or two. An
  entry has the first copy, the substitution and the values, and is compared
  in full. Terms of more variables keep an entry with an environment. The
  number of variables follows from the first copy, so the two kinds of entry
  can't be confused. 2% of m2 over the version for two variables.
- **Small numbers** are computed in registers, without lists of limbs.

**The same steps, cheaper**

- **Scopes are checked once.** An environment has a slot for every loose
  variable of the expression it is used with. That was checked at every
  evaluation, lookup and comparison. `_root` now requires a closed
  expression where one enters the engine, and every step keeps the
  property: a binder's body gets one more slot, and trimming keeps the slots
  that are read. The verify modes still check it everywhere and count a
  violation as a cache mismatch. 2% of m2.
- **Environments** are trimmed, remapped and compared four slots at a time.
  When a copy reads the same slots further in, the environment that many
  steps out is trimmed instead of a new one built.
- **A definition's lambdas** are checked along its type. When a lambda's
  domain is the same node as the Pi's in the same environment, it is not
  inferred again, because it was in Check mode with the type.
- **Heads.** The type of an application's head is looked up in place, and
  Pis that follow one another are inferred in one loop.
- **Applications** are evaluated and inferred in functions of their own, one
  for each mode, and cache slots are kept between looking up and storing.
- **Spines** are hashed, compared and copied four items at a time.
  Unfolding, recursors and rules apply a function to arguments where they
  lie in the spine, without a copy. Spines never move.
- **Lazy delta** looks each head up once. A name's record holds how early
  its definition unfolds and whether it is an operation on natural numbers.
- **Substitutions** of up to three universe levels are found by the
  parameters' names, without looking up the number of the list first.
- **Steps and table sizes** are counted down to zero.
- **Reading.** App, lambda and Pi lines are read with one comparison for
  each line's end and one conversion for both numbers. Copies are found
  while reading, for each node when it is made, and one loop reads all three
  kinds of line. Names and constants have loops of their own. See
  [m1-loader.md](m1-loader.md).
- **Universe lists** without a changed level are not built again, and the
  check of a list against the declaration's parameters is remembered.
- **Traversals of terms** (`instantiate`, `abstract` and the like) raise a
  one-word error, because an `Error` is copied at every return. The slots
  of their memo tables are one record.
- **Lists** in the inductive code start with room for eight items. Growing
  from one was half of all allocations.
- **Large numbers** are added and subtracted with carries and hashed four
  limbs at a time.
- **The strict JSON parser**, which reads the inductive blocks, keeps one
  list of tokens and compares keys only when their fingerprints collide.
- **Compiled code** (4% of m2). The tables lie at constant distances from
  the checker, so an access needs no pointer from memory. The nodes start at
  a constant address for the same reason. If something is mapped there
  already, which the allocator's random addresses cause now and then, lojok
  starts itself again for a new layout, up to 20 times. `pgo.sh` switches off
  workarounds for processor quirks that add instructions, runs two late LLVM
  passes and tuned `llc` settings, and always builds for x86-64-v3 where the
  processor can run it, because a profile fits only the code it was trained
  on. `scripts/sink_addresses.py` puts each "checker + constant" next to its
  use, so that it becomes part of the load. The settings were
  chosen by counts on the start of m2: about 45 others gave less than 0.1%
  or nothing. Counts of two builds with retrained profiles can differ by 1%
  through register choices alone, so compare plain builds too.

Measured and not kept:

- Comparing types before evaluating them, again: it avoids 9% of the
  evaluations and costs 190 instructions for each match.
- Reusing an argument's value when its type is known to be that of an
  application seen before: 19% of the applications qualify, but evaluation
  drops arguments that are not read, so equal values don't imply equal
  types.
- `evp` by values for five to eight variables in a table of its own (m2
  +1.0%), and `infp` by values for three (m2 +0.35%).
- Evaluating a domain with the argument's type as a hint: 1.6% less on m2
  without a profile, 0.2% with one.
- One table for types and values, and no `evtab` lookup for nested terms.
- Comparing the ends of two projection chains before the structures: m2
  +2.0%, or no change when only known ends are used.
- The direct path of inductive types for constructor applications: no
  change.
- Finding applications by all their captured values, as Diesis does: at
  most 2.4% before the cost of the keys.

**The verify modes reach further.** `--verify-fresh` used to do the same as
`--verify-shallow` in the fast engine: one level, with nested entries taken
from the tables. It now recomputes without any earlier entry of `evtab`,
`inftab`, `evp` and `infp` at any depth, within 10,000 steps. Hits of `evp`
and `infp` are also checked when they happen, and hits of `utab` and `endtab`
are checked at all. Memos that belong to a value, `eqtab`, `projtab` and
`endtab` are still used inside a recomputation, and have checks of their own.

36 planted bugs, one at a time, showed what the checks missed. Ten that make
lojok accept a wrong proof got past every test and check of the time. Each now
fails at least one file of `tests/keys` (79 files, `scripts/gen_key_tests.py`),
and leanchecker 4.38.0-rc1 agrees with lojok on all of them. Four more, which
leave out a comparison in `evp`, now show in the verify modes. Seven are
caught by nothing. For each there is a reason why it can't lead to a wrong
accept, but no proof.

### Status on 2026-12-23, fifth round

Measured like the fourth round, with the profile retrained on init.

| Corpus (Lean 4.38.0-rc1) | Before | After | Change |
|---|---:|---:|---:|
| init | 10.90 G | 10.06 G | −7.7% |
| std | 19.39 G | 17.25 G | −11.0% |
| m2 | 8.51 G | 7.95 G | −6.6% |
| mathlib | 182.0 G | 166.1 G | −8.7% |

With the totals of a build without a profile:

| Change | m2 | init |
|---|---:|---:|
| Before | 9.89 G | |
| Four values per environment record | 9.56 G | |
| File order | 9.39 G | 12.14 G |
| Exact masks up to variable 62 | 9.22 G | 11.79 G |
| CRC32 for the tables with two-word keys | 9.08 G | 11.67 G |

- **Exact masks up to variable 62.** The mask of a node's loose variables
  has 64 bits instead of 32. A node that read past variable 30 had no exact
  mask, so it was never matched with its copies and its mask was looked up
  in a table each time. On mathlib that was 8.6% of the nodes, 4.5% of the
  evaluations and 11% of the inferences. A node that reads more than 30
  variables still stands for itself, because a rank has 31 bits.
- **Environments.** A record holds the last four values and the link four
  steps out, so a variable is found without following the list one step at
  a time, and two environments are compared four values at a time. Records
  are 32 bytes instead of 16, and at most 2^29 of them fit in a session, so
  the reserved address range stays the same.
- **File order.** Checking in dependency order now saves only 0.5% of the
  steps on mathlib, because copies of terms are shared wherever they are.
  Working out the order cost more than that, about 3 G, and 450 MB. It is
  removed, with the dependency summaries in the loader.
- **CRC32** replaces two multiplications in the tables' hashes where the
  build target has it.

`tests/copies` has 43 more exports: variables around number 62, and terms
that read 29 to 32 variables, with leanchecker's verdicts.

Measured and not kept, on m2 or std:

- Reusing judgments up to renamed locals: at most 3.6% of the steps.
- One value for all that were proven equal: at most 2%.
- Arguments evaluated only when a comparison opens them: below 2%. Most
  are needed to tell whether two values are the same.
- Proving an equation between two instance paths once for all arguments and
  matching later pairs with it. Comparisons of values with different heads
  are 27% of the steps on mathlib, but finding and matching the general
  equations cost more than they saved in both versions tried.
- Unfolding abbreviations and instance projections when a value is made:
  20 to 37% fewer comparisons, but 1.2% worse on m2 and at best 1.5% better
  on init.
- Remembering a cache slot between looking up and storing: 1% worse.
- Caches four times as large: 0.8% fewer steps on std for 5.7 GB. Sessions
  of 2^24 instead of 2^25 values: 0.2% more steps.

Verification: all 1,137 fixtures and arena tests, `perf/` included, give
the expected verdict. `--verify-caches` is clean on the 655 fixtures, and
`compare_jobs.py` finds no mismatch on `tests/copies`, `tests/parallel` and
`tests/v438`. 2,400 randomly corrupted exports get the same exit code as
before the fourth round. `--verify-shallow 1` and `--verify-fresh 1` found
no mismatch on init, m2, std and mathlib (362 M hits), and mathlib is
accepted with no fallbacks, at 11.4 GB peak RSS in those runs. Dumps of
init and mathlib are unchanged. A build for plain `x86-64`, without `pext`
and CRC32, passes the fixtures and the checks on init. Five planted bugs
(no limit on the variables of a node, copies matched by inexact masks,
three slots of four compared in two places, a cache key without the node)
are each caught by `tests/copies` or by the verify modes.

### Status on 2026-12-23, fourth round

Measured like the third round, with the profile retrained on init.

| Corpus (Lean 4.38.0-rc1) | Before | After | Change |
|---|---:|---:|---:|
| init | 12.49 G | 10.90 G | −12.7% |
| std | 22.37 G | 19.39 G | −13.3% |
| m2 | 9.88 G | 8.51 G | −13.9% |
| mathlib | 217.3 G | 182.0 G | −16.3% |

**Copies.** An export writes a term with other variable numbers under other
binders, so many nodes are the same term up to numbering. `copies.mojo`
finds, once after loading, the first node that each node is a copy of: the
two are equal up to an order-preserving renaming of their loose variables.
The fast engine then works on that first node. A lambda or Pi is evaluated
and inferred there, in an environment that has the same values in the slots
the first node reads. Until now the copies made different closures,
although they mean the same, and everything done with those was repeated.
The caches `evp` and `infp` also serve all copies of a term, and an
application that reads one or two variables is found by their values.

[Diesis](https://github.com/michaelreaton/Diesis) (Apache-2.0) names its
loaded terms like this, and its notes give about 12% on mathlib for it.
Only the idea is from there.

`pext` and CRC32 are used where the build target has them, with portable
code otherwise.

With the total on m2 of a build without a profile:

| Change | m2 |
|---|---:|
| Before | 11.57 G |
| Lambdas and Pis on the first copy | 11.02 G |
| `evp` and `infp` for all copies, closed terms left out | 10.27 G |
| One or two variables looked up by value | 10.16 G |
| Finding the copies: `pext`, table with tags | 10.08 G |
| Finding the copies: table with both parts of a node, CRC32 | 9.94 G |
| Two entries per term in `infp` | 9.89 G |

Why it is sound:

- Two nodes are matched by comparing them, never by a hash alone. A node is
  described by its kind, the first copies of its operands and which of its
  own variables, counted in order, each operand reads. By induction over
  the operands, equal descriptions mean equal terms up to the renaming.
- The description needs exact masks. A node that reads past variable 30 has
  none and stands for itself, and so does a `let`.
- Universe levels, constants and literals are closed, so they are equal
  only as the same node.
- `--verify-caches`, `--verify-shallow` and `--verify-fresh` check every
  mask and every first copy again from the definition, with other code, and
  count a wrong one as a cache mismatch.

`tests/copies` holds 46 exports with terms that differ only in which
variable they read where, with leanchecker's verdicts. Four mutations of
`find_copies` (ignoring which variables the first or the second operand
reads, the projection index, or the difference between a lambda and a Pi)
are each caught by these tests, three by a wrong verdict and all by
`--verify-caches`.

Two smaller changes: `infp` keeps the last two results of a term, and the
limbs of a large literal are hashed, compared and copied in tight loops.
Hashing and copying them one by one was about 1% of mathlib.

Tried and rejected: finding `infp` entries by the variables' values too (1%
worse on m2), and two entries per term in `evp` (0.8% worse). Sharing
inference results between declarations with other universe parameters could
save at most 1.7% on m2, measured with an unsound build, before the cost of
checking the parameters. Diesis reports 0.7% for it. Not done.

Verification: all 1,041 fixtures and small arena tests give the expected
verdict, also with `LOJOK_ENGINE=both`, and so do the 52 `perf/` tests.
`--verify-caches` is clean on the 612 fixtures, and `compare_jobs.py` finds
no mismatch on `tests/copies`, `tests/parallel` and `tests/v438`. 900
randomly corrupted exports get the same exit code as before the third
round, and 3,000 more did with the versions before the last steps.
`--verify-shallow 1` and `--verify-fresh 1` found no mismatch on init, m2,
std and mathlib (379 M hits). Mathlib is accepted with no fallbacks, at
10.9 GB peak RSS in those runs, 0.6 GB more than before. The optimised
build, made in the arena's shell, passed the same fixtures, the `perf/`
tests and the checks on init. It takes 140 s for mathlib at `-j 1` on a
cloud machine, where the third round took 165 s.

### Status on 2026-12-23, third round

Measured like the second round, with the profile retrained at the end, now
on init alone.

| Corpus (Lean 4.38.0-rc1) | Before | After | Change |
|---|---:|---:|---:|
| init | 13.17 G | 12.49 G | −5.2% |
| std | 23.29 G | 22.37 G | −4.0% |
| m2 | 11.01 G | 9.88 G | −10.3% |
| mathlib | 232.6 G | 217.3 G | −6.6% |

The changes, in order, with the total on m2 of a build without a profile:

| Change | m2 |
|---|---:|
| Before | 12.81 G |
| Application and binder lines read with vector instructions | 12.60 G |
| Fewer types computed while comparing | 12.39 G |
| Inductive blocks | 11.69 G |
| A lambda and its type walked together | 11.56 G |
| Nine-digit ids, larger evaluation and inference caches | 11.57 G |

- **Fewer types while comparing.** Proof irrelevance needs to know whether
  a term is a proof. For applications of constants and projections the
  declared type often says so for all arguments, and that answer is kept
  per constant and argument count. The type of an application is computed
  without the Pi values between its arguments.
- **Inductive blocks.** The constructor fields are opened once and shared
  by the constructor checks, the derived recursor and its rules. Pairs
  found equal while comparing the exported recursor stay known for the
  rest of the block. Walks stop at terms that do not mention the block's
  types.
- **A lambda and its type.** A definition's type is no longer turned into
  one Pi value per binder. Its nodes are followed next to the lambda's,
  and only the domains and the final codomain are evaluated.
- **Nine-digit ids.** Mathlib has more than 10^8 expressions, so its last
  12% of the lines have ids of nine digits, which took the slow path.
- **Larger caches.** At `-j 1` the evaluation and inference caches hold
  twice as many entries, about 600 MB more. On mathlib this avoids 1 to 2%
  of the misses.
- **Training on init alone.** With the same code, a profile from init gives
  9.88 G on m2, one from m2 itself 9.88 G, one from init and std 9.98 G and
  one from std 10.03 G. The difference is mostly in `_infer_miss`. On
  mathlib, init and std gave 219.0 G and init alone 217.3 G; std itself is
  0.6% worse for it.

#### Comparing types before evaluating them: rejected

bee-lean's description on the arena page says that it states a type as a
node of the file with an environment, compares two such nodes once and
keeps the comparison as a short program. [Diesis](https://github.com/michaelreaton/Diesis)
(Apache-2.0) describes a related check of an argument's type against the
unevaluated domain. Three versions of that idea, written from those
descriptions, all accept m2 without a fallback, and all cost more:

| Version | m2 |
|---|---:|
| Without it | 11.69 G |
| Result types unevaluated, compiled comparisons where both sides are nodes | 11.99 G |
| Constant, local and result types unevaluated, compiled comparisons | 12.49 G |
| The same, and arguments referred to as nodes too | 16.81 G |

In lojok a type comparison is mostly one comparison of two ids, because
equal values are the same value: of about 6 M argument checks on m2, all
but 0.8 M end there. A compiled comparison costs 150 to 290 instructions
each time and about 1,200 to compile, and about a third of the nested ones
run only once. The third version did cut everything outside the checks
from 8.6 to 5.3 G, but the checks then cost 6.1 G, and the arguments were
evaluated anyway for the comparisons it left open. The idea fits an
engine without shared values. None of it is in the code.

Also tried and rejected, with the change on m2:

- Finding applications that read one or two variables by those variables'
  values: 0.7 to 3.6% worse.
- Comparing the arguments of two applications last to first, as Diesis
  does: 4.6% worse.
- Checking a result type against the expected one before evaluating it:
  0.9 to 5.5% worse.
- Leaving function types unevaluated while arguments are applied: 0.5%
  worse.
- Not checking an application or Pi again when its value was already
  checked through another expression: 1.4% better. It is sound only for
  terms whose evaluation drops nothing (no `let`, projection or applied
  lambda) and that use no other universe parameters, and a mistake there
  accepts a wrong proof. The gain is too small for that risk.
- Sessions of 2^26 values: mathlib runs out of 15 GB.
- Compiler settings: higher inlining thresholds for hot calls, no inlining
  of cold ones, jump threading, GVN hoisting and sinking, interprocedural
  register allocation, no cost for callee-saved registers, no cmov
  conversion. All within 0.2% of the default or worse.

Verification of the code, in a plain build: all 984 fixtures and small
arena tests give the expected verdict, also with `LOJOK_ENGINE=both`, and
so do the 48 `perf/` tests. `--verify-caches` is clean on the 566 fixtures,
and `compare_jobs.py` finds no mismatch on them. 3,000 randomly corrupted
exports get the same exit code from the old and new checkers, and
775 corrupted files load the same with and without the vector line reader.
A dump of all of mathlib is unchanged. `--verify-shallow 1` and
`--verify-fresh 1` found no mismatch on init (31 M hits), m2 (24 M), std
(51 M) and mathlib (541 M). Mathlib is accepted with no fallbacks, at
10.3 GB peak RSS in those runs. The optimised build passed the same tests,
the checks on init and m2, and 1,500 more corrupted exports.

### Page faults on 2026-12-22

The arena counts user-space instructions, so page faults do not affect the
ranking, but they take time. With 4 KB pages, mathlib took 29.9 M of them.
`reserve` now asks for 2 MB pages with `madvise`. The memory works the same
when the system has none.

| Run | Wall before | Wall after | Faults before | Faults after | Peak RSS |
|---|---|---|---|---|---|
| init, `-j 1` | 14.7 s | 8.4 s | 1.95 M | 0.14 M | +4.2% |
| std, `-j 4` | 23.5 s | 7.6 s | 3.54 M | 0.61 M | +1.6% |
| mathlib, `-j 1` | 241 s | 188 s | 29.9 M | 2.3 M | +0.8% |

These are single runs on a 4-core virtual machine, so the walls are rough;
an earlier pair of init runs gave 12.7 s and 7.8 s. User-space instructions
on the mathlib slice rose by 0.13% (11.013 to 11.027 G) before the profile
was retrained.

### Status on 2026-12-22, second round

A second round on the 4.38 exports, measured as in the first: callgrind
at `-j 1` on `x86-64-v3` builds with the committed profile, retrained at
the end on init and std. "m2" is a mathlib slice: the dependencies of
three theorems, 330 MB.

| Corpus (Lean 4.38.0-rc1) | Before | After | Change |
|---|---:|---:|---:|
| init | 17.56 G | 13.17 G | −25.0% |
| std | 31.2 G | 23.29 G | −25.4% |
| m2 | 15.09 G | 11.01 G | −27.0% |
| mathlib | 322.3 G | 232.6 G | −27.8% |

The changes, in order, with the total on m2 of a build without a profile:

| Change | m2 |
|---|---:|
| Before | 17.88 G |
| Binder locals named by type and nesting; one field of an instance | 16.61 G |
| Runs of expression lines | 15.51 G |
| Projection functions | 15.23 G |
| One load less per node; lets before an instance; experiment switches | 14.77 G |
| First application of a spine, first binder of a closure | 14.41 G |
| Tables without generations | 14.10 G |
| One-word faults | 13.73 G |
| Openness on demand | 13.48 G |
| Argument lists two at a time | 13.36 G |
| Argument counts in the nodes | 13.16 G |
| Loaded check at the entry only | 12.87 G |
| Argument comparison, `enter` | 12.81 G |

- **Binder locals.** A binder's local is identified by its type and by how
  many enclosing binders have the same type. Before, the depth named it,
  so equal terms under different numbers of binders shared nothing. The
  locals of nested scopes still always differ. Past 256 binders the depth
  names the local again.
- **One field of an instance.** A projection whose structure unfolds to
  `fun xs => C a1 .. an`, also with lets before `C`, evaluates only the
  field it takes.
- **Projection functions.** An application of `fun xs => xi.idx` goes
  straight to the field, or to the stuck projection, without evaluating
  the body. The verify modes compare with plain unfolding.
- **Runs of expression lines.** See [m1-loader.md](m1-loader.md).
- **Tables without generations.** A slot holds its value plus one, so a
  zeroed slot is empty and needs no generation. Starting a session gives
  the pages back to the system. Exact tables are probed once for a lookup
  and the insertion that follows it.
- **One-word faults.** Mojo returns an `Error` through memory, and every
  method that can raise copied its words at each return. The engine's
  methods now raise `Fault`, which fits a register. `FastChecker.why`
  keeps the reason.
- **Openness on demand.** Few values are ever asked whether they contain a
  local, so the answer is found by a walk when needed and then kept.
- **Argument counts in the nodes.** The `c` word of a loaded application
  holds its number of arguments besides its uses as a function, so
  evaluation no longer walks to the head to count them.
- **Loaded check at the entry.** The engine only reads the loader's nodes.
  An expression is checked for that once, where it enters evaluation or
  inference, because everything below a loaded node is loaded. The verify
  modes still check every step.

Tried and rejected, with the change on m2:

- Looking open applications up only in a two-way `evp`: 0.5 G worse. It
  avoids no evaluation that the two caches together did not.
- Comparing an argument's type with its domain piece by piece, without
  building the domain: 0.15 to 1.3 G worse. The domain is mostly in the
  cache already, or needed later.
- Storing the first environment made from another in its record, and
  instantiating Pi types without `insttab`: both slightly worse. (The first
  one pays since 2026-12-25, see "Records found through their parent".)
- Training the profile on init and m2: 0.4% worse on m2 than on init and
  std.

Verification of the final code: all 559 fixtures, the arena's 418 small
tests and its 48 `perf/` tests in format 3.2 give the expected verdict,
the first two groups also with `LOJOK_ENGINE=both`. `--verify-caches` is
clean on the fixtures, and `compare_jobs.py` finds no mismatch on them. 3,000 randomly corrupted exports get the
same exit code from the old and new checkers. `--verify-shallow 1` and
`--verify-fresh 1` found no mismatch on init (29 M hits), std (47 M) and
mathlib (495 M). Mathlib is accepted with no fallbacks, at 9.96 GB peak RSS.

Most of what is left is real work: a repeated evaluation is rare (about
5% of the misses), but 55% of the evaluated applications give a value
that another expression already gave.

### Status on 2026-12-22

A profiling round on init, std and a slice of mathlib. The counts are
callgrind's on `--target-cpu x86-64-v3` builds, optimised with the
committed profile through nixpkgs' LLVM 23 as in the arena build, at
`-j 1`. The cloud machine has no hardware counters, so they are not
comparable with the `perf stat` figures below: compare the two columns.

| Corpus (Lean 4.36.0) | Before (6980e82) | After | Change |
|---|---:|---:|---:|
| init | 18.37 G | 15.17 G | −17.4% |
| std | 31.79 G | 26.22 G | −17.5% |
| `Ext.mk₀_comp_mk₀` and its dependencies | 4.33 G | 3.58 G | −17.2% |

The changes, in order. Each figure is the total after the change, with a
profile trained on the measured inputs, so it differs a little from the
table above. "i3" is the first 2.6 M lines of init and "m1" the mathlib
slice.

| Change | i3 | m1 |
|---|---:|---:|
| Before | 7.777 G | 4.300 G |
| Pi telescopes, lambda arguments, shared partial applications | 6.983 G | 3.923 G |
| Per-name table (on its own) | 6.858 G | 3.875 G |
| Packed records (on its own) | 6.883 G | 3.858 G |
| Both, and inductive blocks without dictionaries | 6.734 G | 3.719 G |
| Arguments evaluated into place (without the block change) | 6.583 G | 3.703 G |

- **Pi telescopes.** 93% of the Pi values built on init were new:
  mostly the types between the arguments of one application. The
  first time a Pi meets an argument, `infer_app` now follows the
  codomain's own binders with the remaining arguments and evaluates only
  the final type. The second time it builds and caches the type.
- **Lambda arguments.** A lambda passed where a Pi is expected is checked
  under its binder against the codomain, so its own type is never built.
- **Shared partial applications.** The loader counts, up to two, how
  often an application is itself applied. `infer_app` infers a shared
  prefix on its own, so later uses find it in the cache.
- **Per-name table.** A constant's declaration, and whether it can
  unfold or reduce, come from an array indexed by name. Constructors,
  inductive types and axioms leave `whnf_core` at once.
- **Packed records.** Spines, closures, thunks and environments are
  records at fixed reserved addresses, with a pointer four steps out in
  each environment. Appending checks no capacity and moves nothing.
- **Inductive blocks.** The block checks keep their memos in `Memo`
  instead of `Dict`, and skip terms that mention no type of the block.
- **Arguments in place.** Evaluation reserves room for a spine and
  writes each argument straight into its slot.

After this round the profile is flat again. On i3, loading is 14%,
`_eval_miss` 31% and `_infer_miss` 17%, with no line above 3%.

Tried and rejected: looking open applications up only in `evp`
(m1 1.5% worse), and a separate function for far environment lookups.

Verification before the merge with the Lean 4.38 port, on exports from
Lean 4.36: all 496 tests in format 3.1 give the expected verdict, with
`LOJOK_ENGINE=both` agreeing and `--verify-caches` clean on the 450
outside `perf/`, except that the two `corner-cases/*-no-whnf` files ran
past its 60 s limit. About 3,600 randomly corrupted exports get the same
exit code from the old and new checkers. Mathlib is accepted with no
fallbacks, at 9.7 GB peak RSS. The numbers and the verification for 4.38
are in [Lean 4.38 exports](#lean-438-exports-2026-12-22).

### Status on 2026-12-02

A profiling round (callgrind on mathlib, `--target-cpu x86-64-v3` build
without PGO, 448.4 G) found no dominant function: the largest,
`_eval_miss`, had 19% of its own cost, and a cached evaluation cost
about 52 instructions. The real allocator cost only 1.9 G; the larger
"alloc" and "list" figures in the profile are stdlib code inlined into
lojok's functions. Three changes came out of it, each checked and
measured on its own:

| Change | Mathlib, arena-style CSPGO | Without PGO |
|---|---:|---:|
| Before | 368.90 G | 445.10 G |
| Spine items copied in bulk | 367.78 G | 443.92 G |
| Expression hashes computed on demand | 365.04 G | 441.47 G |
| Bound-variable arguments looked up inline | 365.04 G | 434.24 G |

Each PGO figure is the same in two runs (to 0.01 G). lojok needs 9.1 G
(2.4%) fewer instructions than nano-lean v0.4.4 here, and 12.8 G (3.4%)
fewer than nano-lean's arena figure.

- The loader hashed every expression node, but only the reference
  engine and `--dump` read the hashes. App, binder, let and projection
  nodes now get theirs on first use (`Store.hash`), and `hash_all`
  fills in every pending hash before threads share the store and before
  `--dump`. Loading mathlib (`--only Nat.add`) went from 48.5 G to
  45.7 G without PGO, and the arena-style build now loads it in
  43.3 G (46.7 G before), below nano-lean's 44.0 G. A first version kept a work list and cost 3.9 G more in
  checking than it saved in loading; the recursive version replaced it.
- Bound variables are 48% of the 840 M evaluation calls on mathlib.
  Looking them up inline for application arguments and inferred
  arguments saves 7.2 G without PGO and nothing with it: CSPGO already
  inlines that path. It is kept for the plain build, which the arena
  build falls back to. Inlining at every evaluation call site cost
  1.0 G more than the two sites alone.
- Only 3.7% of evaluation misses produced a value that the same
  expression had already produced under another environment, so
  keying the evaluation cache differently has little left to gain.
- Tried and rejected: growing the spine item list by explicit doubling
  (0.6 G worse than `resize`).

Verification of the final code (plain build): all 417 tests give 404
correct verdicts and 13 declines; shallow and fresh verification on
mathlib, init, std, cslib, cedar, con-leche, navier-stokes-euler and
reachability found no mismatch (85 fresh recomputations abandoned on
navier-stokes-euler, as before); `--verify-caches` and
`LOJOK_ENGINE=both` found nothing on the other tests;
`compare_jobs.py` found no mismatch on 410 files after each change.

The Riemann Hypothesis proof (Alpöge, 2026-11-20; the 61.6 GB export
from math.mit.edu/~drew/grh, SHA-256 checked) is accepted: 1,468,415
declarations in 66 minutes at `-j 8` on a busy machine, 69 GB peak
RSS, 10.5 T instructions. Sixteen declarations fell back to the
reference engine; the four logged before the run was stopped hit the
fast engine's step budget. lojok does not compare the statements with
the challenge file or check the axioms; Lean's comparator did that.

### Status on 2026-11-30

Three rulings changed the build (Roadmap D6–D8): sessions of 2^25 values
with a 24 GB memory target (first 12 GB), a profile-guided build with
nixpkgs' LLVM 23 instead of the arena shell's LLVM 21, and no cache-hit
or scratch-peak comparison in `scripts/compare_jobs.py`. Mathlib at `-j 1`, fast engine,
dependency order:

| Build | Mathlib | Peak RSS |
|---|---:|---:|
| CSPGO, LLVM 23, built as the arena builds it | 368.9 G | about 10.2 GB |
| CSPGO, LLVM 21, sessions of 2^24 values (2026-11-28) | 372.3 G | 7.7 GB |
| nano-lean v0.4.4, `-j 4` as in the arena | 374.1 G | 5.3 GB |

Two runs of the arena-style binary gave 368,895,793,098 and
368,895,143,654 instructions. lojok now needs 5.2 G (1.4%) fewer than
nano-lean here.

Verification of this code:

- `scripts/run_tests.py` with the plain build: 404 tests, 393 correct,
  11 declined. Mathlib peak RSS 9,748 MiB.
- Mathlib at `-j 1`, plain build: `--verify-shallow 1` verified
  394,271,205 hits and `--verify-fresh 1 --verify-budget 10000`
  394,271,202, with no mismatch, none abandoned and no fast-engine
  fallback. Both runs accepted.
- `scripts/compare_jobs.py` on all 397 test files: no mismatch. The two
  eta-struct corner cases time out at `-j 1`, as before.
- Mathlib at `-j 8`, plain build: accepted, peak RSS 11,999,176 KiB
  (12.3 GB). With sessions of 2^(24 − ⌈log2 N⌉) values it was 9.93 GB.
  The arena runs `-j 1` (Roadmap D4). The human chose to keep these
  sessions and to raise the memory target to 24 GB.

### Status on 2026-11-28

The arena now runs nano-lean v0.4.4, which needs 377.8 G on mathlib there
(four threads) and 374.1 G here (373.8 G at `-j 1`). The 391.5 G
measured earlier was v0.4.2. Mathlib at `-j 1`, fast engine, dependency
order, all measured here:

| Build | Mathlib | Peak RSS |
|---|---:|---:|
| No PGO (`scripts/build.sh`) | 448.4 G | 7.7 GB |
| CSPGO, LLVM 21, built as the arena builds it | 372.3 G | 7.7 GB |
| nano-lean v0.4.4, `-j 4` as in the arena | 374.1 G | 5.3 GB |

lojok needs 1.8 G (0.5%) fewer instructions than nano-lean here. nano-lean
costs about 1% more in the arena than here, so the margin there is thin
and depends on the runner's CPU, because both are built for the build
machine's CPU. The arena-style binary was built by `scripts/arena-build.sh`
inside the arena's `nix develop` shell in Ubuntu 22.04, with a profile from
`scripts/pgo-train.sh`, and run here through the host's loader.

| Phase | nano-lean v0.4.4 | lojok |
|---|---:|---:|
| Load (`--import-only`, `--only Nat.add`), lojok without PGO | 44.0 G | 48.5 G |
| Total | 373.8 G | 372.3 G |

Verification of the final code:

- `scripts/run_tests.py`: 404 tests, 393 correct, 11 declined, both for
  the plain build and for the arena-style CSPGO binary (which also
  accepts mathlib).
- A planted bug, one wrong normal form stored in the level memo, is
  accepted by a plain run of init and caught by `--verify-shallow 1`,
  which exits 3.
- Mathlib at `-j 1`: `--verify-fresh 1 --verify-budget 10000` and
  `--verify-shallow 1` each verified about 395 M hits, with no mismatch
  and none abandoned. `LOJOK_FAST_VERIFY_RULES=1`: no fallback.
- init, std, cslib, cedar, con-leche, navier-stokes-euler and
  reachability at `-j 1`, both modes: no mismatch (85 fresh
  recomputations abandoned on navier-stokes-euler).
- Every other test: `--verify-caches` found no mismatch, and
  `LOJOK_ENGINE=both` found no fast accept that the reference rejects.
  Three perf tests need `--verify-budget 10000` to finish under
  `--verify-caches`.
- `scripts/compare_jobs.py` on all 397 test files: every exit code,
  verdict and dump matches between `-j 1` and `-j 3` or `-j 8`, and the
  dependency order matches file order. Only the cache-hit count and the
  scratch peak differ, in 1,380 runs, and they already differed at the
  start of this round. At `-j N` the main thread checks inductive blocks
  with a checker that has no fast engine, so constructor and recursor
  types go straight to the reference engine; at `-j 1` the fast engine
  checks them first. On 2026-11-30 the human ruled that the script stops
  comparing those two lines (Roadmap D8). The two
  eta-struct corner cases time out at `-j 1`, as they do for leanchecker.

How much the count depends on the CPU the build targets (mathlib, host
LLVM 23 for lojok, the same training for each target, run on this
machine, an AMD Zen 5 with AVX-512):

| Target | lojok | nano-lean v0.4.4 (`-j 4`) |
|---|---:|---:|
| native (Zen 5) | 372.3 G | 374.1 G |
| `znver4` | 372.1 G | 439.9 G |
| `x86-64-v3` (no AVX-512) | 376.2 G | 446.2 G |

lojok's count hardly depends on the target, nano-lean's does. The arena
reports 377.8 G for nano-lean, close to its native count here, so the
runner (a Namespace `ubuntu-22.04-amd64-8x16` machine) behaves like this
one. On such a runner lojok should lead by about 0.5%; that is not
confirmed in the arena.

The arena-style build over the day: 384.3 G (f90), 376.1 G, 373.9 G,
372.4 G, 372.3 G (final). PGO roughly doubles a saving made without it.

Mathlib without PGO, by change, since the dependency order became the
default at `-j 1`:

| Change | Mathlib |
|---|---:|
| Start of this round, dependency order at `-j 1` | 500.8 G |
| Table index from the high bits of a product hash, spine hash, cheaper step counting, support masks computed while loading, constructor types in blocks checked by the fast engine | 478.3 G |
| Cache slots in zeroed anonymous memory | 478.3 G |
| Level normal forms memoised per level id | 464.6 G |
| Level-list instantiation reuses one buffer | 461.8 G |
| Level lists compared and checked in place | 459.0 G |
| Universe-parameter keys without a heap list | 456.6 G |
| Sessions end at 7/8 of the value limit; spine items up to 2^25 | 453.2 G |
| Closure table pre-sized | 453.1 G |
| Universe substitutions stored as offsets into existing pools | 452.5 G |
| Parameter list and constant table reused for each declaration | 451.6 G |
| Loader buffers reused; `prop_dom` without a copy | 450.0 G |
| Environment-cell table with 16-byte slots | 449.9 G |
| Sessions end at 31/32 of the value limit; thunk table pre-sized | 448.6 G |
| Projected eval cache twice as large | 448.4 G |

Sessions used to end only after the value count passed 2^24, which is
exactly where the value table reaches half load and doubles. Raising the
spine limit made sessions end on the value count, so the value table
doubled to 2^26 slots (0.8 GB more) and peak RSS reached 9.5 GB. Ending
the session just below the doubling point keeps every table at its
initial size.

A callgrind profile of mathlib (`--target-cpu x86-64-v3` build) showed
the allocator at about 23 G before the level changes: 57 M
allocations at about 400 instructions each, most of them short lists in
level code. After the allocation changes in the table it is about 3 G. The level memo is sound because levels are hash-consed,
immutable and never freed, so a level id always names the same level.
Under every `--verify-*` mode each memo hit is recomputed without the
memo and a difference counts as a cache mismatch.

The earlier status, before reordering and before these changes:

| Corpus | lojok load | lojok total | nano-lean load | nano-lean total |
|---|---:|---:|---:|---:|
| init | 2.63 G | 21.8 G (PGO) | 2.40 G | 23.9 G |
| mathlib | 44.6 G | 478.5 G (PGO) | 43.8 G | 391.5 G (v0.4.2) |

Every mathlib declaration is accepted by the fast engine, with no
fallback to the reference engine.

Mathlib totals by build before reordering, all at `-j 1` with
`perf stat -e instructions:u`:

| Change | Mathlib |
|---|---:|
| First fast engine with sessions | 1,534 G |
| Probes, `met_past`, projected caches | 866 G |
| Jump pointers, Prop-argument skipping, zeta for redexes | 720 G |
| Exact support masks for wide expressions | 695 G |
| Split of cache hits from misses | 651 G |
| Structures of two projections compared with `def_eq` | 643 G |
| Level substitutions keyed by parameter names | 594 G |
| Sessions of 2^23 values | 580 G |
| Derived rules off by default | 587 G |
| Sessions of 2^24 values, caches twice as large for one worker | 568 G |
| Profile-guided build, trained on init and std | 478.5 G |

At `-j 8`, mathlib took 46 s of wall time and 696.9 G instructions summed
over threads, with a peak RSS of 10.3 GB (without PGO). On 2026-11-28,
with the final code, it takes 38.7 s, 597.0 G and 9.9 GB (without PGO).
Each worker gets a share of the session budget, 2^21 values for 8
workers, and caches of the default size.

### Profile-guided build

Mojo has no PGO flag, so `scripts/pgo.sh` takes Mojo's unoptimised LLVM IR
(`mojo build --emit llvm`) and optimises it with LLVM's `opt` and `llc`,
using the profile in `pgo/lojok.profdata`. Without a profile, that path
gives the same count as `mojo build` (25.96 G against 25.93 G on init), so
the gain is the profile's.

| Build | init | mathlib |
|---|---:|---:|
| `mojo build` | 25.93 G | 568.1 G |
| PGO, trained on init (LLVM 23) | 21.78 G | 480.6 G |
| PGO, trained on init and std (LLVM 23) | 21.68 G | 478.5 G |
| PGO, trained on init (LLVM 21, the arena's shell) | 22.12 G | not measured |

Training now has two stages (`scripts/pgo.sh train`): an ordinary
profile, then a context-sensitive one taken after inlining (CSPGO).
`scripts/pgo.sh build` adds the context-sensitive pass when the profile
holds such data. On the same source, CSPGO took mathlib from 403.6 G to
402.1 G with LLVM 23. Training on mathlib itself instead of init and std
saved another 0.8 G; the committed profile is trained on init and std.

The arena's `nix develop` shell has LLVM 21's `opt`, `llc` and
`llvm-profdata` but not clang's profile runtime. So the profile is trained
offline (`scripts/pgo-train.sh`, in Docker, with the arena's LLVM and
nixpkgs' clang 21) and committed; the arena build only optimises with it
(`scripts/arena-build.sh` calls `scripts/pgo.sh build` and keeps the plain
build if that fails). LLVM 21 cannot read two things in the IR of Mojo's
newer LLVM: the `nocreateundeforpoison` attribute and the one-operand
lifetime intrinsics. `scripts/pgo.sh` drops the attribute, which is an
optimisation hint, and gives the intrinsics LLVM 21's "unknown size"
operand. The profile only fits IR from the same source and Mojo nightly;
`scripts/pgo.sh build` reports how many functions changed since it was
trained.

Mojo's library picks vector widths by processor, and a profile only fits code
with the same ones. So `scripts/pgo.sh` has two targets, each with its
profile: `avx512` (`pgo/avx512.profdata.gz`) for processors with the AVX-512
features of AMD's Zen 4 or Intel's Ice Lake, and `v3` (`pgo/lojok.profdata`)
for any with AVX2. It takes the first one that the machine can run, unless
`TARGET` names one. The binary for `avx512` does not run on lesser
processors, so `scripts/package.sh` packs the other. The script also
passes the optimised IR through `scripts/widen_ids.py`,
`scripts/sink_addresses.py`, `scripts/spare_registers.py` and
`scripts/call_conventions.py` before `llc`. Set
`MOJO_FLAGS="--debug-level line-tables"` to profile the result, but not to
count it: line tables change the code of about 50 functions.

nano-lean and gruszka are also built with PGO in the arena. A plain
`cargo build --release` of nano-lean needs 30.4 G on init where its PGO
build needs 25.4 G (without reordering).

### What nano-lean has that lojok lacks

nano-lean was measured here with its features turned off one at a time:

| nano-lean variant | Mathlib |
|---|---:|
| Default (derived rules, reordering) | 391.5 G |
| No reordering | 430.1 G |
| No derived rules | 474.4 G |
| Neither | 521.3 G |
| No reordering, no PGO (`cargo build --release`) | 514.1 G |

- **Reordering** moves each declaration next to the declarations it uses,
  so session caches stay warm. It is worth 39 G to nano-lean. In lojok,
  nano-lean's own order (fed in by name) took mathlib from 568.1 G to
  530.8 G, and lojok's own dependency order (below) to 532.9 G. It breaks
  the rule that facts flow only forward in file order. The user ruled on
  2026-11-27 that speed matters more, so it is now the default at `-j 1`.
- **Derived rules** are worth 91 G to nano-lean without reordering but
  only 7 G to lojok (561.1 G against 568.1 G). Both fire about as often:
  2.84 M fires in nano-lean, 3.77 M in lojok. A fire saves nano-lean
  about 32 K instructions and lojok about 2 K, because lojok's per-value
  whnf memo and larger caches already avoid most of the unfolding that a
  rule skips. nano-lean's sessions are 64 MiB and lojok's 2^24 values.
  On init, lojok without rules (25.9 G) already matches nano-lean with
  rules (25.4 G, no reordering). `LOJOK_FAST_VERIFY_RULES=1` checked all
  3,463,270 fires on mathlib against plain unfolding with no mismatch.
- **Inductive blocks** cost nano-lean about 3 G in all and lojok about
  25 G. lojok checks blocks with the reference engine; most of it is
  substitution in `infer` for `check_constructors` and `check_recursors`
  (the v4.36.0 kernel's defensive recursor check). Keeping caches across
  the constructors of one recursor saved only 0.2 G.
- **The rest** is cost per declaration. Counted per declaration (both
  builds without PGO, both in file order), lojok's checking takes 497.4 G
  and nano-lean's 465.6 G, blocks included. lojok is worse on
  declarations that cost nano-lean 1 M to 10 M instructions (+13.5 G over
  86 K declarations), and better or worse by a few per cent elsewhere.
  Summed, lojok is 68.5 G worse where it is worse and 33.9 G better where
  it is better. Table growth inside one declaration accounts for 1.5 G of
  outliers such as `Std.WP.WP.noConfusionType` (330 M in a full run,
  0.55 M cold).

### Reordering in lojok (removed on 2026-12-23)

This section describes what lojok did before the fifth round. Since
2026-12-24 it uses another order (see "The order of names" above).

At `-j 1` lojok checked the items (declarations, blocks, the quotient)
in a dependency order (`LOJOK_REORDER=0` restored file order) and then absorbed their outcomes in file order, so
the verdict and message are those of the first failure in file order.
Without `LOJOK_KEEP_GOING`, no item after a failure is checked.

The order is nano-lean's: everything up to the last constant that the
kernel knows by name keeps its place, and every other item comes right
after the last item it uses (a depth-first topological order). Its
dependencies come from the sequential loader. Every new node gets a
summary of the declarations under it, as in nano-lean's importer: none,
one declaration, or "many", which stands for the declaration whose lines
made the node. A declaration depends on the declarations that its own
nodes name and on what the summaries of the older nodes it uses stand for.
The order is approximate but deterministic, and it does not depend on the
thread count. If an item would depend on a later one, lojok keeps file
order. The parallel loader records no dependencies, so lojok then
computes them in one pass over the loaded nodes.

| Mathlib, no PGO | Instructions | Peak RSS |
|---|---:|---:|
| File order | 568.1 G | 7.83 GB |
| Order computed after loading but not used | 575.8 G | 7.83 GB |
| Dependency order, computed after loading | 532.9 G | 7.96 GB |

Callgrind on one sixty-fourth of mathlib (`LOJOK_SHARD=0/64`, every
inductive block, 166.5 G) puts about 70% of the checking in substitution:

| Self cost | Share of the run |
|---|---:|
| `instantiate` (`_inst`) | 22% |
| `add_node` (hash-consing the new terms) | 11% |
| `Memo.put` (substitution memo) | 6% |
| `instantiate_lparams` | 6% |
| allocator and TLS | 5% |
| `expr_eq`, `abstract` | 3% |

Its callers are inference (`instantiate1` on binder bodies, 14%), beta
reduction in `whnf_core` (13%), `instantiate_rev_n` (6%), and definition
unfolding through `instantiate_lparams` (14% inclusive, 16.7 K
instructions a call).

## Approach

Tuning substitution does not close a gap of 7 to 17 times: pestka, the
best substitution kernel, needs 1,461 G. lojok gets a second engine that
works on values, as nano-lean and gruszka do (normalisation by
evaluation), and keeps the reference engine.

**The failure rule.** The fast engine may only accept. When it fails a
declaration, declines, hits a limit or meets something it does not
support, the reference engine checks that declaration from scratch and
its result counts. Every reject therefore still comes from the reference
engine, and parity is at risk only where the fast engine accepts and
v4.36.0 does not. That happens only where v4.36.0's algorithm is
incomplete, which is what the `either` corner cases test, or where
v4.36.0 does not terminate. The fast engine must still be sound on its
own: a fast accept of an ill-typed declaration is a false accept.

**Parity rules for the fast engine.**
- Follow v4.36.0's conversion order: quick check, `Bool.true`, cheap
  `whnf_core` and quick check, proof irrelevance, lazy delta with the
  official hint order, same head, full `whnf_core`, then congruence,
  function eta, struct eta, String expansion and unit-like eta.
- Use v4.36.0's eta rules exactly. Never close equalities transitively.
- Always reduce a recursor's major premise; no struct eta on a Prop major.
- Fold Nat operations only on closed values, with the official set and guards.
- Shortcuts may only change how fast a "true" is found, never turn a
  v4.36.0 "false" into "true". Skipping an argument that the body never
  reads is such a shortcut only if v4.36.0 would reach "true" by
  unfolding; each one gets a corner-case argument before it lands.

**Harness first.** `--engine ref|fast|both`. In `both` mode every
declaration is checked by both engines and a fast accept where the
reference rejects counts as a mismatch, which exits 3. The harness must
catch a planted bug before the engine is trusted. Every fast-engine cache
gets a verify mode, as every reference cache has.

## Stages

Each stage records instructions on init, cslib and mathlib, before and after.

| Stage | Content | Mathlib target |
|---|---|---:|
| 0 | Engine switch, failure rule, `both` mode, planted-bug test | 6,778 G |
| 1 | Values, closures, environments, eval, whnf, conversion and inference for definitions and theorems; blocks stay on the reference engine | 1,500 G |
| 2 | Trimmed environments, eval and infer memos keyed by environment, conversion locals shared across sibling scopes, pair caches | 700 G |
| 3 | Sessions that keep values across declarations, forward-only; argument relevance; profile-guided work | 395 G |

## Techniques and why they are sound

The fast engine only accepts, so each shortcut must never make an unequal
pair equal or an ill-typed term well-typed. A shortcut may find "true"
sooner, or miss a "true" and leave it to unfolding or to the fallback.

- **Probes.** Two applications of the same definition compare their
  arguments within a step budget. Equal arguments make the applications
  equal by congruence. Running out of budget means "unknown": both sides
  unfold. Exhaustion is remembered in `failtab`, so the pair is not
  probed again.
- **`met_past`.** Lazy delta keeps up to four forms that one side unfolded
  through. When the other side reaches one of those heads with equal
  arguments, both sides are equal, because the earlier form reduces to the
  current side.
- **Projected caches** (`wtab`). A result computed under one
  environment is reused under another that agrees on every slot the
  expression reads, or, for a copy of the expression, holds the same
  values in the slots the copy reads. Evaluation and inference read no
  other slot.
- **Argument skipping** (`cmp_mask`). An argument the body never reads
  cannot change the unfolding. A proof argument whose proposition depends
  only on compared or skipped arguments has a type that is equal on both
  sides, so the two proofs are equal by proof irrelevance.
- **Lambdas against an expected type.** `fun x : A => b` has type
  `(x : B) → C` when `A` and `B` are equal and `b` has type `C` under
  the binder. The check compares exactly those, and still infers `A`'s
  sort. A success is remembered for that lambda, environment and type,
  and the verify modes repeat the check.
- **Telescopes in inference.** The type of `f a b` is the codomain of
  `f`'s type with both arguments bound. Binding them together or one at
  a time evaluates the same body under the same environment. In checking
  mode every argument is still compared with its domain.
- **Redexes in inference.** `(fun x => b) a` is checked once under a local
  and the value of `a` is substituted into the type of `b`. That is the
  type the reference computes by instantiating the body.
- **Wide support masks.** Expressions with bound variables of index 31 or
  more get exact 64-bit masks, so trimming and the projected caches stay
  exact.
- **Two projections.** When both sides are the same projection, the
  structures are compared with `def_eq`. Equal structures have equal
  projections.
- **Level substitutions.** An expression without universe parameters is
  evaluated and inferred under the empty substitution. Substitutions are
  keyed by parameter names, exactly for up to four names, and a
  substitution that maps each parameter to itself is empty. Each of these
  leaves the instantiation unchanged.
  A first version also dropped the substitution of a foreign expression
  inside a declaration without parameters. It produced wrong types, and
  82 mathlib declarations fell back with a type mismatch. That bug is
  fixed, and a fallback count above zero on mathlib is now treated as a
  bug.
- **Sessions.** Values and caches live for a session of up to 31/32 of
  2^25 values, 3 * 2^25 spine items and 2^25 environments. With
  N worker threads each worker gets 2^(25 − ⌈log2 N⌉) values, at least
  2^20, and as many spine items. A cache entry may serve any later-checked
  declaration: it is a definitional fact about constants that the declaration
  can already see.
- **Derived rules** (on by default, `LOJOK_X_RULES=0` turns them off). A definition
  unfolded 32 times in a session gets a decision tree of constructor
  guards with reducts at the leaves. Reduction commutes with
  substitution, so a leaf instantiated at arguments that pass the guards
  is a reduct of the call. K-like and structure eta reductions on open
  majors are disabled while deriving, because the slots have no real
  types. Since 2026-12-24 the leaves are compiled: see "Compiled rules"
  below. `LOJOK_FAST_VERIFY_RULES=1` compares every fire with plain
  unfolding: 247,380 fires on init with an earlier build, no mismatch.
  On 2026-11-28 it ran on mathlib with the final code: a disagreeing
  fire raises and falls back to the reference engine, and there were no
  fallbacks. The rules save 7.2 G on mathlib (463.8 G without them, no
  PGO).

Tried and rejected:

- Cheap projections in `whnf_core` (init rose to 287 G).
- Larger or unlimited budgets for cheap probes.
- Exact memo tables, a whnf memo for every value on the reduction path,
  and per-declaration probe failures: no gain.
- Sessions of 2^24 values: 23 G less on mathlib, but peak RSS was 7.5 GB.
- Caches twice as large (`LOJOK_X_CSCALE=1`) with 2^23-value sessions:
  582.8 G and 6.2 GB, 4.5 G less than the default. Not yet adopted,
  because it doubles each worker's caches at `-j N`.
- On 2026-11-28, without gain or worse: reserving the session lists up
  front, a four-times larger trim cache, rule thresholds of 8, 16 and 64,
  doubling any cache other than `evp`, pooling the lazy-delta lists,
  loader line counters in locals (+1.2 G), and freeing the loader's maps
  before checking (25 MB less peak RSS).

## Decisions

- Wall time is not a target (user, 2026-11-27).
- The fast engine is the default, provisionally. `LOJOK_ENGINE=ref`
  selects the reference engine and `LOJOK_ENGINE=both` runs both. In
  `both` mode the reference engine confirmed every fast accept on all
  401 tests, mathlib included, and `compare_jobs` found no mismatch
  between thread counts. On 2026-11-28 `both` mode was rerun on every
  test except the large corpora.
- nano-lean's derived rules are on by default. They are worth 1.6% on
  mathlib.
- lojok reordered declarations at `-j 1` (user, 2026-11-27: speed
  matters more than file order) until 2026-12-23, when it had stopped
  paying.
- The fast engine's caches have verify modes: `--verify-caches`,
  `--verify-sample`, `--verify-shallow` and `--verify-fresh` recompute
  fast-engine hits (eval, infer and the per-value memos) as well as the
  reference engine's and the level memo's. The flags select one mode
  each; the last one given wins, so shallow and fresh are separate runs.
- Sessions end at 31/32 of their value limit or at the spine limit
  (`LOJOK_X_VSLACK`, default 32; `LOJOK_X_ITEMS`, default 5 with one thread,
  in units of 2^24), which keeps every table at its initial size. On 2026-11-30 the human raised the
  memory target to 12 GB, later 24 GB, and adopted sessions of 2^25
  values (Roadmap D6). Measured on mathlib at `-j 1` before that ruling:

  | Setting | Mathlib, no PGO | Change | Peak RSS |
  |---|---:|---:|---:|
  | Sessions of 2^24 values, spine limit 2^25 | 448.4 G | | 7.67 GB |
  | Sessions of 2^25 values, spine limit 2^25 (now the default) | 445.1 G | −3.2 G | 10.10 GB |
- Fixed (an M6 bug): `--dump -j 3 --chunk 300` on
  `tests/parallel/hang-decl-after-failure.ndjson` crashed with SIGSEGV
  in about 1 run in 100 on a busy machine. The fault showed up in the
  Mojo runtime's allocator, called from the second `Store.__init__` in
  `main`, but the bug was lojok's. When a chunk fails to commit,
  `load_parallel` stops waiting for the remaining chunks. Mojo destroys
  `parsers` after its last use, which was then before `pool.join()`,
  so workers still parsing later chunks wrote into freed parsers and
  corrupted the allocator's free list. `load_parallel` now keeps
  `parsers` alive until after the join. A build that aborts the commit
  at chunk 0 crashed 177 times in 1,500 runs before the fix and 0 times
  in 3,000 after it. The final build also ran 3,000 times without a
  crash. The fix does not touch the `-j 1` path: the retrained profile
  gives the same 372.29 G on mathlib.
- On 2026-11-30 the human ruled that the arena build uses nixpkgs'
  LLVM 23 (Roadmap D7, against the recommendation to re-measure the gain
  first), and that it needs no LLVM 21 profile as a second fallback.
  `scripts/arena-build.sh` downloads LLVM 23 at a pinned nixpkgs
  revision from cache.nixos.org, the cache that also supplies the arena
  shell, and `scripts/pgo-train.sh` trains with the same LLVM. If the
  download fails, the arena gets the plain build (about 448 G). Earlier
  measurements: LLVM 23 saved 0.6 G against LLVM 21 on an earlier source.
  Training the profile on mathlib as well as init and std saved 0.8 G on
  an earlier source, but on the 2026-11-28 code it gave 4.3 G more than
  init and std alone. Since 2026-12-23 it is trained on init alone (see
  that day's status).

## Lean 4.38 exports (2026-12-22)

The arena's exports moved to Lean 4.38.0-rc1, and the profile was retrained on
its init and std. These counts come from `valgrind --tool=callgrind` on a
build for `x86-64-v3`, because the machine had no hardware counter. They are
not hardware counts, and the other checkers' numbers are the arena's own, from
its snapshot of 2026-12-21, so the comparison is only indicative.

| Test | lojok (callgrind) | hyperlean | lean-jl | aitp | slean | nano-lean |
|---|---:|---:|---:|---:|---:|---:|
| init | 13.2 G | 11.7 G | 15.2 G | 19.5 G | 21.1 G | 22.0 G |
| std | 23.3 G | 21.8 G | 26.6 G | 33.3 G | 36.1 G | 38.9 G |
| mathlib | 232.6 G | 262.0 G | 250.0 G | 281.8 G | 325.8 G | 332.5 G |

The lojok column is the code after the second profiling round of the same
day. The figures below are about the first round, which ended at 17.5, 31.2
and 322.3 G.
Before it, two builds of the port gave 20.8 and 21.0 G on init, and 36.4
and 36.8 G on std. One gave 378.1 G on mathlib. So the round saved about
16% on init and 15% on std and mathlib. std is the arena's file
(699,427,631 bytes), exported from `tests/std_module.lean`. A plain
`leanexport Std` gives a smaller one (655,560,418 bytes), which took
33.6 G before the round and 28.4 G after it.

The init and mathlib counts are from before the prelude checks were merged.
With them and a retrained profile, init takes 17.56 G instead of 17.54 G.

Verification of the merged code: all 559 fixtures, and the arena's
bad-prelude, bugs, other, renovation, tutorial and `perf/` tests, give the
expected verdict.
`LOJOK_ENGINE=both` agrees outside `perf/`, `--verify-caches` finds no
mismatch, and `compare_jobs.py` finds none on the fixtures. 3,000 randomly
corrupted exports get the same exit code as from the port. On init
(29 M hits), std (43 M) and mathlib (505 M), `--verify-shallow 1` and
`--verify-fresh 1` found no mismatch.
The fresh run on mathlib had a budget of 10,000 steps and abandoned none.
