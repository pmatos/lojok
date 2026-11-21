#!/usr/bin/env bash
# Generate arena tests that the tarball lacks (corner cases, large corpora)
# with the arena's own tooling, and link them into tests/generated/ with a
# sibling .yaml holding the expected outcome.
#   scripts/gen_tests.sh PATTERN...   e.g. 'corner-cases/*' init std mathlib
# The arena checkout defaults to ~/dev/lean-kernel-arena (LOJOK_ARENA).
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
arena="${LOJOK_ARENA:-$HOME/dev/lean-kernel-arena}"
[ -d "$arena" ] || git clone -q https://github.com/leanprover/lean-kernel-arena "$arena"
(cd "$arena" && uv run --quiet lka.py build-test --cache "$@")
dest="$root/tests/generated"
mkdir -p "$dest"
for pat in "$@"; do
  for nd in "$arena"/_build/tests/$pat.ndjson; do
    [ -e "$nd" ] || continue
    name="${nd#"$arena"/_build/tests/}"
    name="${name%.ndjson}"
    yaml="$arena/tests/$name.yaml"
    outcome="$(grep -m1 -oP '^outcome:\s*\K\w+' "$yaml")"
    mkdir -p "$dest/$(dirname "$name")"
    ln -sfn "$nd" "$dest/$name.ndjson"
    printf 'outcome: %s\n' "$outcome" > "$dest/$name.yaml"
  done
done
echo "$(find "$dest" -name '*.ndjson' | wc -l) generated tests in $dest"
