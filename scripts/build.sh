#!/usr/bin/env bash
# Build a Mojo program with the pinned toolchain from the uv project.
#   scripts/build.sh [OUT] [SRC]   (default: build/lojok from main.mojo)
# Extra `mojo build` flags can be passed in MOJO_FLAGS. The compiler's
# warnings are hidden unless MOJO_WARNINGS=1.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
out="${1:-$root/build/lojok}"
src="${2:-main.mojo}"
cd "$root"
for tool in uv cc; do
  if ! command -v "$tool" > /dev/null; then
    echo "build: $tool not found; see \"What you need\" in README.md" >&2
    exit 1
  fi
done
echo "build: fetching the Mojo toolchain (once, about 550 MB on disk), then compiling for about a minute" >&2
uv sync --frozen --quiet
mkdir -p "$(dirname "$out")"

link=()
# Inside a nix shell (as on the arena), `cc` links against nix's glibc and
# loader, which do not search /usr/lib. The Mojo runtime libraries need
# libstdc++, so record the compiler's own copy as a transitive RPATH.
if stdcxx="$(cc -print-file-name=libstdc++.so.6 2>/dev/null)" && [[ "$stdcxx" == /nix/store/* ]]; then
  link+=(-Xlinker --disable-new-dtags -Xlinker -rpath -Xlinker "$(dirname "$stdcxx")")
fi
quiet=(--disable-warnings)
[[ "${MOJO_WARNINGS:-0}" == 1 ]] && quiet=()
# The wheels lack the crash reporter's program, which only causes a message.
export MODULAR_CRASH_REPORTING_ENABLED="${MODULAR_CRASH_REPORTING_ENABLED:-false}"
# shellcheck disable=SC2086
.venv/bin/mojo build -O3 -I "$root" ${link[@]+"${link[@]}"} ${quiet[@]+"${quiet[@]}"} ${MOJO_FLAGS:-} "$src" -o "$out"
echo "build: wrote $out" >&2
