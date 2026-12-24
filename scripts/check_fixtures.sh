#!/usr/bin/env bash
# The verdicts of all tracked fixtures, then those of the files that are about
# caches once more with every cache hit recomputed. That run cuts record hashes
# to a few bits, so that unequal records meet all the time, and starts a new
# session at every declaration.
set -euo pipefail
cd "$(dirname "$0")/.."
jobs=${JOBS:-2}
python3 scripts/run_tests.py --jobs "$jobs" \
  tests/blocks tests/compare tests/copies tests/inductive tests/keys tests/levels tests/loader \
  tests/parallel tests/prelude tests/reader tests/v436 tests/v438
LOJOK_X_HASH=6 LOJOK_X_SESSION=6 python3 scripts/run_tests.py --jobs "$jobs" --args "--verify-shallow 1" \
  tests/blocks tests/compare tests/inductive tests/keys
