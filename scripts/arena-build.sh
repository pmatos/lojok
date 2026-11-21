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
