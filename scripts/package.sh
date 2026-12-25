#!/usr/bin/env bash
# Pack a prebuilt lojok that runs without the Mojo toolchain:
#   scripts/package.sh [VERSION]   (default: the commit's short hash)
# Writes dist/lojok-VERSION-linux-x86_64.tar.gz and its .sha256. The build is
# pgo.sh's for any x86-64-v3 processor, guided by pgo/lojok.profdata,
# so it needs the opt, llc and llvm-profdata of LLVM 23 on the PATH.
#
# Besides lojok, the archive holds the four libraries of Modular's runtime
# that it loads. Section 1.2 of the MAX License allows this in an application,
# with a copy of the license, which the archive has.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
fail() { echo "package: $*" >&2; exit 1; }

[[ "$(uname -sm)" == "Linux x86_64" ]] || fail "only for Linux x86-64"
grep -qw avx2 /proc/cpuinfo && grep -qw bmi2 /proc/cpuinfo || fail "needs an x86-64-v3 processor to build on"
llc --version 2> /dev/null | grep -q 'LLVM version 23\.' || fail "needs LLVM 23 on the PATH"

commit="$(git rev-parse --short HEAD)"
[[ -z "$(git status --porcelain --untracked-files=no)" ]] || commit+="-dirty"
name="lojok-${1:-$commit}-linux-x86_64"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
top="$work/$name"
mkdir -p "$top/bin" "$top/lib" "$top/licenses/modular"

TARGET=v3 scripts/pgo.sh build "$top/bin/lojok" 2> "$work/build.log" || { cat "$work/build.log" >&2; fail "the build failed"; }
grep '^pgo:' "$work/build.log" >&2 || true
cp scripts/check_proof.py "$top/bin/"

# The runtime libraries, and what they load in turn.
site="$(echo .venv/lib/python3*/site-packages)"
queue=("$top/bin/lojok")
while [[ ${#queue[@]} -gt 0 ]]; do
  needed="$(readelf -d "${queue[0]}" | sed -n 's/.*(NEEDED).*\[\(.*\)\]/\1/p')"
  queue=("${queue[@]:1}")
  for lib in $needed; do
    if [[ -f "$site/modular/lib/$lib" && ! -f "$top/lib/$lib" ]]; then
      cp "$site/modular/lib/$lib" "$top/lib/"
      queue+=("$top/lib/$lib")
    fi
  done
done
uv tool run --quiet patchelf==0.17.2.4 --set-rpath '$ORIGIN/../lib' "$top/bin/lojok"

cp LICENSE THIRD_PARTY_NOTICES.md LICENSES/Apache-2.0.txt "$top/licenses/"
cp "$site"/max-*.dist-info/{LICENSE,Third-Party-Notices} "$top/licenses/modular/"
cat > "$top/README.txt" << EOF
lojok, a Lean 4 kernel written in Mojo. Built from commit $commit of
https://github.com/pmatos/lojok

    bin/check_proof.py MyProject.Proof MyNamespace.theoremName   check a proof
    bin/lojok export.ndjson                                      check an export

It needs Linux on an x86-64 processor with AVX2, and glibc 2.35 or newer.
Keep bin and lib next to each other. The guide is README.md in the repository.

lojok is under the MIT license, licenses/LICENSE. The libraries in lib are
part of Modular's MAX and stay under licenses/modular/LICENSE. lojok is not a
product of Modular, nor endorsed by it.
EOF

mkdir -p dist
tar -C "$work" --owner=0 --group=0 -czf "dist/$name.tar.gz" "$name"
(cd dist && sha256sum "$name.tar.gz" > "$name.tar.gz.sha256")
echo "package: wrote dist/$name.tar.gz" >&2
