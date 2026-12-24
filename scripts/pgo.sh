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
# Mojo's library picks vector widths by processor, and a profile only fits code
# with the same ones. So every machine that can run it builds for x86-64-v3,
# which the profile is trained for and callgrind can count.
cpu=()
if [[ "$(uname -m)" == x86_64 ]] && grep -qw avx2 /proc/cpuinfo && grep -qw bmi2 /proc/cpuinfo; then
  cpu=(--target-cpu x86-64-v3)
fi
# shellcheck disable=SC2086
.venv/bin/mojo build -O3 -I "$root" "${cpu[@]}" ${MOJO_FLAGS:-} --emit llvm main.mojo -o "$work/raw.ll"
# The features that are switched off only make LLVM add instructions that some
# processors run faster with.
tuning=-false-deps-lzcnt,-false-deps-tzcnt,-false-deps-popcnt,-vzeroupper,-slow-3ops-lea
# Newer LLVM also dropped the size operand of the lifetime intrinsics; -1
# is "unknown size" to an older one.
sed -E -e 's/ nocreateundeforpoison//g' \
  -e 's/^(declare void @llvm\.lifetime\.(start|end)\.p0)\(ptr/\1(i64 immarg, ptr/' \
  -e 's/(call void @llvm\.lifetime\.(start|end)\.p0)\(ptr/\1(i64 -1, ptr/g' \
  -e "s/(\"target-features\"=\"[^\"]*)\"/\1,$tuning\"/" \
  "$work/raw.ll" > "$work/lojok.ll"

link=(-L"$lib" -lKGENCompilerRTShared -lAsyncRTMojoBindings -lm -Wl,-rpath,"$lib")
if stdcxx="$(cc -print-file-name=libstdc++.so.6 2>/dev/null)" && [[ "$stdcxx" == /nix/store/* ]]; then
  link+=(-Wl,--disable-new-dtags -Wl,-rpath,"$(dirname "$stdcxx")")
fi

# Chosen by callgrind counts, see docs/m7-instructions.md.
late='function(sink,instcombine<no-verify-fixpoint>,simplifycfg)'
llc_flags=(-O3 -filetype=obj -relocation-model=pic -non-global-value-max-name-size=1000000
  -tail-dup-size=32 -tail-dup-placement-threshold=32 -tail-dup-placement-aggressive-threshold=40
  -disable-cgp-select2branch -disable-machine-licm -disable-constant-hoisting
  -split-threshold-for-reg-with-hint=100 -enable-ext-tsp-block-placement -pre-RA-sched=list-burr)

compile() {  # compile IR-FILE OBJ OPT-FLAGS...
  local ll="$1" obj="$2"
  shift 2
  # shellcheck disable=SC2086
  if ! opt -S -passes="default<O3>,$late" ${OPT_FLAGS:-} "$@" "$ll" \
    -o "$work/opt.ll" 2> "$work/opt.err"; then
    cat "$work/opt.err" >&2
    return 1
  fi
  local stale
  stale="$(grep -c 'control flow change' "$work/opt.err" || true)"
  if [[ "$stale" -gt 0 ]]; then
    echo "pgo: $stale functions changed since the profile was trained; run scripts/pgo-train.sh" >&2
  fi
  .venv/bin/python scripts/sink_addresses.py "$work/opt.ll" "$work/sunk.ll"
  .venv/bin/python scripts/call_conventions.py "$work/sunk.ll" "$work/late.ll"
  llc "${llc_flags[@]}" "$work/late.ll" -o "$obj"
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
        # code that no run reaches is compiled for size: threads have their own
        # loader and their own instance of the checker, FastChecker[V, False]
        LLVM_PROFILE_FILE="$work/par-$2-%p.profraw" MODULAR_THREAD_BUSY_WAIT_US=0 "$1" -j 4 "$f" > /dev/null
      done
    }
    # Merges the profiles of the runs. Those with threads count a quarter as
    # much as the others for the threads' checker, and little for the rest, so
    # that they don't make the code of one thread slower.
    profiles() {  # profiles PREFIX OUT INPUT...
      local prefix="$1" out="$2" own='ONE=false'
      shift 2
      llvm-profdata merge -function="$own" -o "$work/own.profdata" "$work/par-$prefix"-*.profraw
      llvm-profdata merge -no-function="$own" -o "$work/shared.profdata" "$work/par-$prefix"-*.profraw
      local one=()
      for f in "$work/$prefix"-*.profraw; do one+=("-weighted-input=20,$f"); done
      llvm-profdata merge -o "$out" "$@" "${one[@]}" "-weighted-input=5,$work/own.profdata" "$work/shared.profdata"
    }
    # threads that count in the same place at the same time lose no counts
    gen=(-instrprof-atomic-counter-update-all)
    files=("$@")
    compile "$work/lojok.ll" "$work/gen.o" -pgo-kind=pgo-instr-gen-pipeline "${gen[@]}"
    "${CLANG:-clang}" -fprofile-generate "$work/gen.o" "${link[@]}" -o "$work/lojok-gen"
    runs "$work/lojok-gen" run
    profiles run "$work/stage1.profdata"
    compile "$work/lojok.ll" "$work/cs.o" -pgo-kind=pgo-instr-use-pipeline -profile-file="$work/stage1.profdata" \
      -cspgo-kind=cspgo-instr-gen-pipeline -cs-profilegen-file="$work/cs-%p.profraw" "${gen[@]}"
    "${CLANG:-clang}" -fprofile-generate "$work/cs.o" "${link[@]}" -o "$work/lojok-cs"
    runs "$work/lojok-cs" cs
    mkdir -p pgo
    profiles cs pgo/lojok.profdata "$work/stage1.profdata"
    ;;
  *)
    echo "unknown mode: $mode" >&2
    exit 2
    ;;
esac
