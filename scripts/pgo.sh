#!/usr/bin/env bash
# Profile-guided build of lojok through LLVM IR. Mojo has no PGO flag, so
# Mojo emits unoptimised IR and LLVM's opt and llc optimise it with a profile.
#   scripts/pgo.sh build [OUT]      optimise with the profile for TARGET
#   scripts/pgo.sh train FILE...    rebuild that profile from runs on FILEs;
#                                   with KEEP=PROFILE, only for the functions
#                                   that PROFILE has no counts for
#   scripts/pgo.sh target           say which TARGET this processor gets
# TARGET is avx512 or v3; without it, avx512 on a processor that has all of
# the features below. The profiles are pgo/avx512.profdata.gz and, for v3,
# pgo/lojok.profdata.
# Training has two stages: an ordinary profile, then a context-sensitive one
# taken after inlining; the profile holds both.
# Both modes need opt and llc; train also needs clang with its profile
# runtime (CLANG, default clang) and llvm-profdata, all of one LLVM version.
# The profile only matches IR from the same source and Mojo nightly: run
# train after changing either. PGO_WORK=DIR keeps the intermediate files there.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
mode="${1:?usage: scripts/pgo.sh build [OUT] | train FILE... | target}"
shift
# Mojo's library picks vector widths by processor, and a profile only fits code
# with the same ones. So there are two builds, each with its profile: one for
# x86-64-v3, which runs on any processor with AVX2, and one for the AVX-512 of
# AMD's Zen 4 and Intel's Ice Lake, whose wider vectors the checker's caches use
# (see docs/m7-instructions.md). The latter may use any of these features.
avx512=(avx512f avx512bw avx512cd avx512dq avx512vl avx512vbmi avx512_vbmi2 avx512ifma avx512_vnni avx512_bitalg
  avx512_vpopcntdq aes vaes pclmulqdq vpclmulqdq gfni)
has() { for f in "$@"; do grep -m1 '^flags' /proc/cpuinfo | grep -qw "$f" || return 1; done; }
target="${TARGET:-}"
if [[ -z "$target" && "$(uname -m)" == x86_64 ]]; then
  if has avx2 bmi2 "${avx512[@]}"; then target=avx512; elif has avx2 bmi2; then target=v3; fi
fi
profile=pgo/lojok.profdata
case "$target" in
  avx512)
    cpu=(--target-cpu x86-64-v4 --target-features
      +avx512vbmi,+avx512vbmi2,+avx512ifma,+avx512vnni,+avx512bitalg,+avx512vpopcntdq,+aes,+vaes,+pclmul,+vpclmulqdq,+gfni)
    profile=pgo/avx512.profdata.gz
    ;;
  v3) cpu=(--target-cpu x86-64-v3) ;;
  "") cpu=() ;;
  *) echo "unknown TARGET: $target" >&2; exit 2 ;;
esac
[[ "$mode" != target ]] || { echo "$target"; exit; }

work="$(mktemp -d)"
if [[ -n "${PGO_WORK:-}" ]]; then
  rmdir "$work"
  work="$PGO_WORK"
  mkdir -p "$work"
else
  trap 'rm -rf "$work"' EXIT
fi
uv sync --frozen --quiet
lib="$(.venv/bin/python -c 'import modular, os; print(os.path.join(list(modular.__path__)[0], "lib"))')"
[[ "$mode" != train ]] || MOJO_FLAGS="${MOJO_FLAGS:-} -D LOJOK_TRAINING=1"
# shellcheck disable=SC2086
.venv/bin/mojo build -O3 -I "$root" "${cpu[@]}" ${MOJO_FLAGS:-} --emit llvm main.mojo -o "$work/raw.ll"
# The features that are switched off only make LLVM add instructions that some
# processors run faster with.
tuning=-false-deps-lzcnt,-false-deps-tzcnt,-false-deps-popcnt,-vzeroupper,-slow-3ops-lea
# Mojo's IR can carry attributes newer than the LLVM that reads it; they are
# optimisation hints, so dropping them is safe.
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
  if ! opt -S -passes="default<O3>" ${OPT_FLAGS:-} "$@" "$ll" \
    -o "$work/first.ll" 2> "$work/opt.err"; then
    cat "$work/opt.err" >&2
    return 1
  fi
  local stale
  stale="$(grep -c 'control flow change' "$work/opt.err" || true)"
  if [[ "$stale" -gt 0 ]]; then
    echo "pgo: $stale functions changed since the profile was trained; run scripts/pgo-train.sh" >&2
  fi
  # Mojo has no intrinsics for crc32, so _crc and _pair_hash in lojok/fast.mojo
  # are assembly. As the intrinsics, they can take a value straight from memory.
  # Before O3, this made the code worse.
  sed -i -E -e 's/call i64 asm "crc32q \$1, \$0", "=r,r,0"\(i64 ([^,()]*), i64 ([^,()]*)\)/call i64 @llvm.x86.sse42.crc32.64.64(i64 \2, i64 \1)/' \
    -e 's/call i32 asm "crc32l \$1, \$0", "=r,r,0"\(i32 ([^,()]*), i32 ([^,()]*)\)/call i32 @llvm.x86.sse42.crc32.32.32(i32 \2, i32 \1)/' "$work/first.ll"
  local bits
  for bits in 32 64; do
    if grep -q "call i$bits @llvm.x86.sse42.crc32.$bits.$bits" "$work/first.ll"; then
      echo "declare i$bits @llvm.x86.sse42.crc32.$bits.$bits(i$bits, i$bits)" >> "$work/first.ll"
    fi
  done
  .venv/bin/python scripts/widen_ids.py "$work/first.ll" "$work/wide.ll"
  opt -S -non-global-value-max-name-size=1000000 -passes="$late" "$work/wide.ll" -o "$work/opt.ll"
  .venv/bin/python scripts/sink_addresses.py "$work/opt.ll" "$work/sunk.ll"
  opt -non-global-value-max-name-size=1000000 -passes='print<block-freq>' -disable-output "$work/sunk.ll" 2> "$work/often.txt"
  .venv/bin/python scripts/spare_registers.py "$work/sunk.ll" "$work/often.txt" "$work/spare.ll"
  .venv/bin/python scripts/call_conventions.py "$work/spare.ll" "$work/late.ll"
  # LLVM would not notice a wrong value in what these scripts wrote
  local pair checks=()
  for pair in "first wide" "opt sunk" "sunk spare"; do
    .venv/bin/python scripts/check_rewrite.py "$work/${pair% *}.ll" "$work/${pair#* }.ll" &
    checks+=($!)
  done
  llc "${llc_flags[@]}" "$work/late.ll" -o "$obj"
  for pair in "${checks[@]}"; do wait "$pair"; done
}

case "$mode" in
  build)
    out="${1:-$root/build/lojok}"
    mkdir -p "$(dirname "$out")"
    prof="$root/$profile"
    if [[ "$prof" == *.gz ]]; then
      gzip -dc "$prof" > "$work/use.profdata"
      prof="$work/use.profdata"
    fi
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
        # Code that no run reaches is compiled for size. Several processes
        # have their own instance of the checker, and in file order threads
        # have theirs; that run also reads with several threads, which only
        # LOJOK_READ=threads does. With %m all processes of a run write one file.
        # The processes' checker comes in three sizes; the one of more than
        # four processes is trained, and share_profile.py gives its counts to
        # the others. That one shares its values among the processes unless
        # it can't, and both ways are code of their own.
        for run in names:1 names:0 file:1; do
          order="${run%:*}"
          LLVM_PROFILE_FILE="$work/par-$2-%m.profraw" MODULAR_THREAD_BUSY_WAIT_US=0 LOJOK_ORDER="$order" \
            LOJOK_READ="$([[ $order == file ]] && echo threads || echo one)" LOJOK_X_LESS=3 \
            LOJOK_SHARE="${run#*:}" "$1" -j 4 "$f" > /dev/null
        done
      done
    }
    # Merges the profiles of the runs. Those with -j 4 count a quarter as much
    # as the others for the checkers that only they use, and little for the
    # rest, so that they don't make the code of one thread slower.
    profiles() {  # profiles PREFIX OUT INPUT...
      local prefix="$1" out="$2" own='ONE=false|LESS=[1-9]'
      shift 2
      llvm-profdata merge -function="$own" -o "$work/own.profdata" "$work/par-$prefix"-*.profraw
      llvm-profdata merge -no-function="$own" -o "$work/shared.profdata" "$work/par-$prefix"-*.profraw
      local one=()
      for f in "$work/$prefix"-*.profraw; do one+=("-weighted-input=20,$f"); done
      llvm-profdata merge -o "$out" "$@" "${one[@]}" "-weighted-input=5,$work/own.profdata" "$work/shared.profdata"
    }
    # With KEEP, only the functions that changed since the profile KEEP was
    # trained get new counts (keep_profile.py).
    keep() {  # keep PROFILE
      [[ -n "${KEEP:-}" ]] || return 0
      local old="$KEEP"
      if [[ "$old" == *.gz ]]; then
        gzip -dc "$old" > "$work/keep.profdata"
        old="$work/keep.profdata"
      fi
      .venv/bin/python scripts/keep_profile.py "$old" "$1" "$work/kept.profdata"
      mv "$work/kept.profdata" "$1"
    }
    # threads that count in the same place at the same time lose no counts
    gen=(-instrprof-atomic-counter-update-all)
    files=("$@")
    compile "$work/lojok.ll" "$work/gen.o" -pgo-kind=pgo-instr-gen-pipeline "${gen[@]}"
    "${CLANG:-clang}" -fprofile-generate "$work/gen.o" "${link[@]}" -o "$work/lojok-gen"
    runs "$work/lojok-gen" run
    profiles run "$work/stage1.profdata"
    keep "$work/stage1.profdata"
    compile "$work/lojok.ll" "$work/cs.o" -pgo-kind=pgo-instr-use-pipeline -profile-file="$work/stage1.profdata" \
      -cspgo-kind=cspgo-instr-gen-pipeline -cs-profilegen-file="$work/cs-%p.profraw" "${gen[@]}"
    "${CLANG:-clang}" -fprofile-generate "$work/cs.o" "${link[@]}" -o "$work/lojok-cs"
    runs "$work/lojok-cs" cs
    mkdir -p pgo
    profiles cs "$work/stage2.profdata"
    keep "$work/stage2.profdata"
    llvm-profdata merge -o "$work/trained.profdata" "$work/stage1.profdata" "$work/stage2.profdata"
    .venv/bin/python scripts/share_profile.py "$work/trained.profdata" "$work/new.profdata"
    if [[ "$profile" == *.gz ]]; then
      gzip -9nc "$work/new.profdata" > "$profile"
    else
      cp "$work/new.profdata" "$profile"
    fi
    ;;
  *)
    echo "unknown mode: $mode" >&2
    exit 2
    ;;
esac
