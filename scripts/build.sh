#!/usr/bin/env bash
# Build the lojok binary with the pinned toolchain from the uv project.
#   scripts/build.sh [OUT]   (default: build/lojok)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
out="${1:-$root/build/lojok}"
cd "$root"
uv sync --frozen --quiet
mkdir -p "$(dirname "$out")"
.venv/bin/mojo build -O3 -I "$root" main.mojo -o "$out"
