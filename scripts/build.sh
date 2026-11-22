#!/usr/bin/env bash
# Build a Mojo program with the pinned toolchain from the uv project.
#   scripts/build.sh [OUT] [SRC]   (default: build/lojok from main.mojo)
# Extra `mojo build` flags can be passed in MOJO_FLAGS.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
out="${1:-$root/build/lojok}"
src="${2:-main.mojo}"
cd "$root"
uv sync --frozen --quiet
mkdir -p "$(dirname "$out")"

link=(-Xlinker -lgmp)
# Inside a nix shell (as on the arena), `cc` links against nix's glibc and
# loader, which do not search /usr/lib. The Mojo runtime libraries need
# libstdc++, so record the compiler's own copy as a transitive RPATH.
if stdcxx="$(cc -print-file-name=libstdc++.so.6 2>/dev/null)" && [[ "$stdcxx" == /nix/store/* ]]; then
  link+=(-Xlinker --disable-new-dtags -Xlinker -rpath -Xlinker "$(dirname "$stdcxx")")
fi
# shellcheck disable=SC2086
.venv/bin/mojo build -O3 -I "$root" "${link[@]}" ${MOJO_FLAGS:-} "$src" -o "$out"
