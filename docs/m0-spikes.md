# M0 spike results

Measured on 2026-11-21 on the development machine (Ryzen AI 9 HX 370, 24
threads) with the pinned nightly (`mojo 1.3.0.dev2026112105`). Instruction
counts are user space, from `perf stat -e instructions:u`. The spike programs
are in `spikes/`.

## Clean-room build

`scripts/cleanroom.sh` builds HEAD in Ubuntu 22.04 inside the arena's own
`nix develop` shell (arena commit `fdc02ded`).

- **Result:** lojok builds and runs there, and GMP links there too.
- **Pitfall found:** inside the nix shell, `mojo build` links through nix's `cc`, so the binary uses nix's glibc 2.42 loader. That loader does not search `/usr/lib`, so the Mojo runtime could not find `libstdc++`. `scripts/build.sh` now records the nix compiler's `libstdc++` directory as a transitive RPATH when the compiler comes from `/nix/store`.
- **Pitfall found:** nix's `ldd` reports "not found" for libraries that the real loader would find, so the clean-room check runs the binary instead.

## Startup cost

| Program | Instructions |
|---|---:|
| C program that prints | 0.2 M |
| Mojo program that prints | 25.6 M |
| Same, with `MODULAR_THREAD_BUSY_WAIT_US=0` | 9.3 M |

- **Why it's high:** every Mojo program with a `main()` starts the runtime's worker pool, one thread per CPU. Without the setting, those threads spin on `clock_gettime`, which is about 65% of the cost.
- **What's left:** the remaining 9.3 M is mostly the dynamic loader and runtime library initialisation. It hardly changes with the CPU count.
- **Decision:** the arena `run` command sets `MODULAR_THREAD_BUSY_WAIT_US=0`. The remaining cost is about 6% of the leaders' total on `init-prelude` (160 M), and below noise on the large corpora.
- **Later idea:** static linking might remove most of the loader cost.

## Input scanning

`mmap` and `madvise` work through `external_call`. Counting newlines in a
324 MB `init` export:

| Method | Instructions | Time |
|---|---:|---:|
| Byte loop | 2.30 G | 260 ms |
| 64-byte SIMD compare and reduce | 0.18 G | 48 ms |

The byte loop alone would cost a tenth of the leaders' whole `init` budget
(24 G). The loader must scan with SIMD.

## Threads

| Pool | Stack size | Deep recursion (200k frames) |
|---|---|---|
| `max.algorithm.parallelize` | fixed and small; `ulimit -s` has no effect | crashes between 30k and 40k frames |
| Our own pthreads, `pthread_attr_setstacksize` | any; tested 8 MiB and 256 MiB | crashes at 8 MiB, works at 256 MiB |

- Idle `parallelize` workers cost about 5.5 M instructions per second, even after their work is done.
- Mojo functions declared `abi("C")` can be passed straight to `pthread_create`.
- **Decision:** lojok runs its own pthread pool with an explicit stack size. Idle workers block instead of spinning.

## Bignum (D3)

- libgmp works through `external_call` (`__gmpz_*`) with `-Xlinker -lgmp`, both locally and in the arena's nix shell, which provides `gmp`.
- (Since 2026-12-22 lojok has its own arithmetic and does not link GMP.)
- D3 stays open until M3 can compare GMP with our own limbs on real Nat-heavy declarations.
- Either way, small values need a fast path that avoids allocation.

## Toolchain notes

- The nightly's stdlib differs from older sources, for example `String.as_c_string_span()`. For reference, read the source at `github.com/modular/modular`, `Mojo/stdlib/std/`, at a commit from the nightly's date.
- `Allocation` values are linear: every path, including `raise`, must free them or call `unsafe_leak()`.
