#!/usr/bin/env bash
# Build the lojok binary with the pinned toolchain from the uv project.
#   scripts/build.sh [OUT]   (default: build/lojok)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
out="${1:-$root/build/lojok}"
cd "$root"
uv sync --frozen --quiet
mkdir -p "$(dirname "$out")"

link=()
# Inside a nix shell (as on the arena), `cc` links against nix's glibc and
# loader, which do not search /usr/lib. The Mojo runtime libraries need
# libstdc++, so record the compiler's own copy as a transitive RPATH.
if stdcxx="$(cc -print-file-name=libstdc++.so.6 2>/dev/null)" && [[ "$stdcxx" == /nix/store/* ]]; then
  link+=(-Xlinker --disable-new-dtags -Xlinker -rpath -Xlinker "$(dirname "$stdcxx")")
fi
.venv/bin/mojo build -O3 -I "$root" "${link[@]}" main.mojo -o "$out"
