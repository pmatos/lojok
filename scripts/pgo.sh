#!/usr/bin/env bash
# Profile-guided build of lojok through LLVM IR. Mojo has no PGO flag, so
# Mojo emits unoptimised IR and LLVM's opt and llc optimise it with a profile.
#   scripts/pgo.sh build [OUT]      optimise with pgo/lojok.profdata
#   scripts/pgo.sh train FILE...    rebuild pgo/lojok.profdata from runs on FILEs
# Training has two stages: an ordinary profile, then a context-sensitive one
# taken after inlining; the profile holds both.
# Both modes need opt and llc; train also needs clang with its profile
# runtime (CLANG, default clang) and llvm-profdata, all of one LLVM version.
# The profile only matches IR from the same source and Mojo nightly: run
# train after changing either.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
mode="${1:?usage: scripts/pgo.sh build [OUT] | train FILE...}"
shift
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
uv sync --frozen --quiet
lib="$(.venv/bin/python -c 'import modular, os; print(os.path.join(list(modular.__path__)[0], "lib"))')"

# Mojo's IR can carry attributes newer than the LLVM that reads it; they are
# optimisation hints, so dropping them is safe.
.venv/bin/mojo build -O3 -I "$root" --emit llvm main.mojo -o "$work/raw.ll"
# Newer LLVM also dropped the size operand of the lifetime intrinsics; -1
# is "unknown size" to an older one.
sed -E -e 's/ nocreateundeforpoison//g' \
  -e 's/^(declare void @llvm\.lifetime\.(start|end)\.p0)\(ptr/\1(i64 immarg, ptr/' \
  -e 's/(call void @llvm\.lifetime\.(start|end)\.p0)\(ptr/\1(i64 -1, ptr/g' \
  "$work/raw.ll" > "$work/lojok.ll"

link=(-L"$lib" -lKGENCompilerRTShared -lAsyncRTMojoBindings -lm -lgmp -Wl,-rpath,"$lib")
if stdcxx="$(cc -print-file-name=libstdc++.so.6 2>/dev/null)" && [[ "$stdcxx" == /nix/store/* ]]; then
  link+=(-Wl,--disable-new-dtags -Wl,-rpath,"$(dirname "$stdcxx")")
fi

compile() {  # compile IR-FILE OBJ OPT-FLAGS...
  local ll="$1" obj="$2"
  shift 2
  # shellcheck disable=SC2086
  if ! opt -passes='default<O3>' ${OPT_FLAGS:-} "$@" "$ll" -o "$work/opt.bc" 2> "$work/opt.err"; then
    cat "$work/opt.err" >&2
    return 1
  fi
  local stale
  stale="$(grep -c 'control flow change' "$work/opt.err" || true)"
  if [[ "$stale" -gt 0 ]]; then
    echo "pgo: $stale functions changed since the profile was trained; run scripts/pgo-train.sh" >&2
  fi
  llc -O3 -filetype=obj -relocation-model=pic "$work/opt.bc" -o "$obj"
}

case "$mode" in
  build)
    out="${1:-$root/build/lojok}"
    mkdir -p "$(dirname "$out")"
    prof="$root/pgo/lojok.profdata"
    use=(-pgo-kind=pgo-instr-use-pipeline -profile-file="$prof")
    if llvm-profdata show --showcs "$prof" 2>/dev/null | grep -q '^Total functions: [1-9]'; then
      use+=(-cspgo-kind=cspgo-instr-use-pipeline)
    fi
    compile "$work/lojok.ll" "$work/lojok.o" "${use[@]}"
    cc "$work/lojok.o" "${link[@]}" -o "$out"
    ;;
  train)
    [[ $# -gt 0 ]] || { echo "train needs at least one FILE" >&2; exit 2; }
    runs() {  # runs BINARY PREFIX
      for f in "${files[@]}"; do
        LLVM_PROFILE_FILE="$work/$2-%p.profraw" MODULAR_THREAD_BUSY_WAIT_US=0 "$1" "$f" > /dev/null
        # code that no run reaches is compiled for size, so load the file with
        # threads too; the checking is the same code as above
        LLVM_PROFILE_FILE="$work/par-$2-%p.profraw" MODULAR_THREAD_BUSY_WAIT_US=0 LOJOK_BLOCKS_ONLY=1 \
          "$1" -j 4 "$f" > /dev/null
      done
    }
    # the profiles of the runs, where those with threads count little, so that
    # they don't change how the code of one thread is compiled
    profiles() {  # profiles PREFIX
      printf -- '-weighted-input=20,%s\n' "$work/$1"-*.profraw
      printf '%s\n' "$work/par-$1"-*.profraw
    }
    files=("$@")
    compile "$work/lojok.ll" "$work/gen.o" -pgo-kind=pgo-instr-gen-pipeline
    "${CLANG:-clang}" -fprofile-generate "$work/gen.o" "${link[@]}" -o "$work/lojok-gen"
    runs "$work/lojok-gen" run
    # shellcheck disable=SC2046
    llvm-profdata merge -o "$work/stage1.profdata" $(profiles run)
    compile "$work/lojok.ll" "$work/cs.o" -pgo-kind=pgo-instr-use-pipeline -profile-file="$work/stage1.profdata" \
      -cspgo-kind=cspgo-instr-gen-pipeline -cs-profilegen-file="$work/cs-%p.profraw"
    "${CLANG:-clang}" -fprofile-generate "$work/cs.o" "${link[@]}" -o "$work/lojok-cs"
    runs "$work/lojok-cs" cs
    mkdir -p pgo
    # shellcheck disable=SC2046
    llvm-profdata merge -o pgo/lojok.profdata "$work/stage1.profdata" $(profiles cs)
    ;;
  *)
    echo "unknown mode: $mode" >&2
    exit 2
    ;;
esac
