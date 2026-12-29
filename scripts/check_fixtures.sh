#!/usr/bin/env bash
# The verdicts of all tracked fixtures, then the same in the order of names, in
# which only large files are checked otherwise, in one process and in two, three
# and five, which each have a checker with caches of another size, and in five
# that have one set of values (LOJOK_SHARE=1), then
# those of the files that are about caches with every cache hit recomputed. The
# next runs make faults show that need two entries to meet: one cuts record
# hashes to a few bits and starts a new session at every declaration, the other
# uses a build with tiny caches. The last one derives a rule for every
# definition and compares its uses.
set -euo pipefail
cd "$(dirname "$0")/.."
jobs=${JOBS:-2}
caches="tests/blocks tests/compare tests/deep tests/inductive tests/keys tests/levels tests/numbers tests/opaque tests/recursors tests/reuse"
# shellcheck disable=SC2086
python3 scripts/run_tests.py --jobs "$jobs" $caches \
  tests/copies tests/hunt tests/limits tests/loader tests/order tests/parallel tests/prelude tests/reader tests/v436 tests/v438
# the trimming that otherwise starts only in long declarations
LOJOK_X_WIDE=0 python3 scripts/run_tests.py --jobs "$jobs" tests/deep tests/keys
for j in 1 2 3 5; do
  # shellcheck disable=SC2086
  python3 scripts/compare_orders.py --jobs "$jobs" --args "-j $j" $caches tests/copies tests/hunt tests/order tests/parallel tests/prelude
done
# five processes with one set of values (docs/m6-parallel.md, "One set of values")
# shellcheck disable=SC2086
LOJOK_SHARE=1 python3 scripts/compare_orders.py --jobs "$jobs" --args "-j 5" $caches tests/copies tests/hunt tests/order tests/parallel tests/prelude
# shellcheck disable=SC2086
LOJOK_X_HASH=6 LOJOK_X_SESSION=6 python3 scripts/run_tests.py --jobs "$jobs" --args "--verify-shallow 1" $caches
MOJO_FLAGS="-D LOJOK_SMALL=13" scripts/build.sh build/lojok-small
# shellcheck disable=SC2086
LOJOK_ORDER=names python3 scripts/run_tests.py --checker build/lojok-small --jobs "$jobs" --args "--verify-shallow 1" $caches
MOJO_FLAGS="-D LOJOK_HOT=1" scripts/build.sh build/lojok-hot
# shellcheck disable=SC2086
LOJOK_FAST_VERIFY_RULES=1 python3 scripts/run_tests.py --checker build/lojok-hot --jobs "$jobs" $caches
