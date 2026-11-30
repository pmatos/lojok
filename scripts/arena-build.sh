#!/usr/bin/env bash
# The arena's build step: fetch a pinned uv, then build lojok with the
# pinned Mojo nightly. The arena runs this inside its `nix develop` shell,
# which provides python3, a C toolchain and gmp but not uv.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
UV_VERSION=0.13.9
UV_SHA256=a7fbaff2b9a271d85c1bdb540941090fd1ce011797b4abeb48e4dcd39c2471d5
mkdir -p .tools
curl -sSfL -o .tools/uv.tar.gz \
  "https://github.com/astral-sh/uv/releases/download/$UV_VERSION/uv-x86_64-unknown-linux-gnu.tar.gz"
echo "$UV_SHA256  .tools/uv.tar.gz" | sha256sum -c --quiet
tar -xzf .tools/uv.tar.gz -C .tools --strip-components=1
rm .tools/uv.tar.gz
PATH="$root/.tools:$PATH" scripts/build.sh
test -x build/lojok
# The profile-guided build takes opt and llc from nixpkgs' LLVM 23, which
# needs fewer instructions on mathlib than the shell's LLVM 21. The profile
# is trained with the same LLVM (scripts/pgo-train.sh). Should it fail, the
# plain build stays.
NIXPKGS_REV=9aa1957a97793db1ac0df0b9f6a9d1da286a24f9
if [[ -f pgo/lojok.profdata ]]; then
  if llvm="$(nix build --no-link --print-out-paths "github:NixOS/nixpkgs/$NIXPKGS_REV#llvmPackages_23.llvm.out")" &&
    PATH="$llvm/bin:$root/.tools:$PATH" scripts/pgo.sh build build/lojok.pgo; then
    mv build/lojok.pgo build/lojok
  else
    echo "arena-build: the profile-guided build failed; keeping the plain build" >&2
  fi
fi
