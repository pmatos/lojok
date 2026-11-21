#!/usr/bin/env bash
# Download the arena's small-test tarball into tests/arena/{good,bad}/.
# Large corpora and most corner cases are not in it; see Roadmap.md M0.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$root/tests/arena"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
curl -sSfL -o "$tmp/tests.tgz" https://arena.lean-lang.org/lean-arena-tests.tar.gz
rm -rf "$dest"
mkdir -p "$dest"
tar -xzf "$tmp/tests.tgz" -C "$dest" --no-same-owner --no-same-permissions
echo "$(find "$dest" -name '*.ndjson' | wc -l) tests in $dest"
