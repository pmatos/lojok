#!/usr/bin/env bash
# Retrain the profiles in pgo/ with the LLVM that reads them when the
# arena builds lojok: nixpkgs' LLVM 23 at the revision in arena-build.sh.
# Runs the working tree, uncommitted changes included, in Ubuntu 22.04 with
# the arena's nix shell.
#   scripts/pgo-train.sh [ARENA_REV] [FILE...]
# The default training input is tests/generated/init.ndjson. With KEEP=1 the
# functions that the profiles in pgo/ have counts for keep them (pgo.sh).
# Needs docker, and for pgo/avx512.profdata.gz a processor with its features (see
# pgo.sh); without them that one stays as it is. Retrain after changing the
# source or the Mojo nightly.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
arena_rev="${1:-54aba96}"
nixpkgs_rev="$(sed -n 's/^NIXPKGS_REV=//p' "$root/scripts/arena-build.sh")"
shift || true
inputs=("$@")
[[ ${#inputs[@]} -gt 0 ]] || inputs=("$root/tests/generated/init.ndjson")
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/src" "$work/in" "$work/out"
rsync -a --exclude .venv --exclude build --exclude .tools --exclude 'tests/generated' --exclude 'tests/arena' "$root/" "$work/src/"
args=()
for i in "${!inputs[@]}"; do
  cp "$(readlink -f "${inputs[$i]}")" "$work/in/$i.ndjson"
  args+=("/w/in/$i.ndjson")
done
cat > "$work/inner.sh" <<EOF
set -euo pipefail
cp -r /w/src /work && cd /work
bash scripts/arena-build.sh > /w/out/build.log 2>&1
export PATH=\$LLVM/bin:/work/.tools:\$PATH CLANG="\$CL/bin/clang"
KEEP=${KEEP:+pgo/lojok.profdata} TARGET=v3 scripts/pgo.sh train ${args[*]}
cp pgo/lojok.profdata /w/out/
if [[ "\$(scripts/pgo.sh target)" == avx512 ]]; then
  KEEP=${KEEP:+pgo/avx512.profdata.gz} TARGET=avx512 scripts/pgo.sh train ${args[*]}
  cp pgo/avx512.profdata.gz /w/out/
fi
EOF
docker run --rm -v "$work:/w" -v lojok-cleanroom-nix:/nix ubuntu:22.04 bash -euc '
  export DEBIAN_FRONTEND=noninteractive
  apt-get update -qq && apt-get install -y -qq curl git xz-utils ca-certificates rsync >/dev/null
  if [ ! -x /nix/var/nix/profiles/default/bin/nix ]; then
    curl -sSfL https://install.determinate.systems/nix | sh -s -- install linux --init none --no-confirm >/dev/null
  fi
  . /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh
  export CL="$(nix build --no-link --print-out-paths "github:NixOS/nixpkgs/'"$nixpkgs_rev"'#llvmPackages_23.clang")"
  export LLVM="$(nix build --no-link --print-out-paths "github:NixOS/nixpkgs/'"$nixpkgs_rev"'#llvmPackages_23.llvm.out")"
  nix develop "github:leanprover/lean-kernel-arena/'"$arena_rev"'" -c bash /w/inner.sh
'
mkdir -p "$root/pgo"
for f in "$work"/out/*.profdata*; do
  cp "$f" "$root/pgo/"
  echo "wrote pgo/$(basename "$f")"
done
[[ -f "$work/out/avx512.profdata.gz" ]] || echo "pgo/avx512.profdata.gz is now stale: this processor lacks what it needs" >&2
