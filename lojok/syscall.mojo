"""Linux system calls, made directly. Mojo's library has no public interface
for memory mappings, their advice, per-thread clocks or resource usage."""

from std.sys import CompilationTarget, inlined_assembly
from std.sys.info import is_64bit


struct Sys:
    """System call numbers."""

    comptime X86 = CompilationTarget.is_x86()
    comptime READ = 0 if Self.X86 else 63
    comptime CLOSE = 3 if Self.X86 else 57
    comptime LSEEK = 8 if Self.X86 else 62
    comptime MMAP = 9 if Self.X86 else 222
    comptime MUNMAP = 11 if Self.X86 else 215
    comptime MADVISE = 28 if Self.X86 else 233
    comptime CLONE = 56 if Self.X86 else 220
    comptime EXECVE = 59 if Self.X86 else 221
    comptime WAIT4 = 61 if Self.X86 else 260
    comptime KILL = 62 if Self.X86 else 129
    comptime EXIT_GROUP = 231 if Self.X86 else 94
    comptime PRCTL = 157 if Self.X86 else 167
    comptime GETRUSAGE = 98 if Self.X86 else 165
    comptime FUTEX = 202 if Self.X86 else 98
    comptime CLOCK_GETTIME = 228 if Self.X86 else 113
    comptime OPENAT = 257 if Self.X86 else 56
    comptime PERF_EVENT_OPEN = 298 if Self.X86 else 241


def syscall(n: Int, a: Int = 0, b: Int = 0, c: Int = 0, d: Int = 0, e: Int = 0, f: Int = 0) -> Int:
    """The kernel's result: an error is a value in [-4095, -1]. Addresses
    are passed as integers, so what they point to must outlive the call."""
    comptime if CompilationTarget.is_x86():
        return inlined_assembly[
            "syscall",
            Int,
            constraints="={rax},{rax},{rdi},{rsi},{rdx},{r10},{r8},{r9},~{rcx},~{r11},~{memory}",
        ](n, a, b, c, d, e, f)
    else:
        comptime assert CompilationTarget.is_linux() and CompilationTarget.is_arm() and is_64bit(), "unknown system calls"
        return inlined_assembly[
            "svc #0",
            Int,
            constraints="={x0},{x8},{x0},{x1},{x2},{x3},{x4},{x5},~{memory}",
        ](n, a, b, c, d, e, f)
