#!/usr/bin/env bash
# Build HEAD the way the arena would: a fresh Ubuntu 22.04 container, the
# arena's own `nix develop` shell, and a clean checkout of the commit.
#   scripts/cleanroom.sh [ARENA_REV]
# Uncommitted changes are not included. Needs docker.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
arena_rev="${1:-master}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
git -C "$root" archive --format=tar HEAD | tar -x -C "$work"
cp "$root/tests/arena/good/tutorial/001_basicDef.ndjson" "$work/smoke.ndjson"
cp "$root/tests/arena/good/tutorial/081_listRecReduction.ndjson" "$work/smoke2.ndjson"
docker run --rm -v "$work:/src:ro" -v lojok-cleanroom-nix:/nix ubuntu:22.04 bash -euc '
  export DEBIAN_FRONTEND=noninteractive
  apt-get update -qq && apt-get install -y -qq curl git xz-utils ca-certificates >/dev/null
  if [ ! -x /nix/var/nix/profiles/default/bin/nix ]; then
    curl -sSfL https://install.determinate.systems/nix | sh -s -- install linux --init none --no-confirm >/dev/null
  fi
  . /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh
  cp -r /src /work && cd /work
  nix develop "github:leanprover/lean-kernel-arena/'"$arena_rev"'" -c bash -euc "
    bash scripts/arena-build.sh
    readelf -l build/lojok | grep -o \"interpreter: [^]]*\" || true
    readelf -d build/lojok | grep -E \"RPATH|RUNPATH\" || true
    set +e; build/lojok -j 4 smoke.ndjson; rc=\$?; set -e
    echo cleanroom-exit=\$rc
    test \$rc -eq 0  # 001_basicDef must be accepted
    set +e; build/lojok -j 4 smoke2.ndjson; rc=\$?; set -e
    echo cleanroom-exit2=\$rc
    test \$rc -eq 0  # inductive types, recursors and libgmp must work
  "
'
echo "clean-room build OK"
