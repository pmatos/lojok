from std.os import getenv
from std.ffi import external_call
from std.sys import argv, exit, get_defined_int
from std.time import perf_counter_ns

from lojok.syscall import Sys, syscall

comptime BytePtr = Pointer[UInt8, ImmUntrackedOrigin]

comptime _AT_FDCWD = -100
comptime _O_RDONLY = 0
comptime _SEEK_END = 2
comptime _PROT_READ = 1
comptime _MAP_PRIVATE = 2
comptime _MADV_SEQUENTIAL = 2


# Where to map a file if nothing is there: past the largest array of nodes
# (store.NODES_AT). Under valgrind a large file would take the nodes' place.
comptime _FILE_AT = 1 << 37


struct MappedFile(Movable):
    """A read-only memory mapping of a whole file."""

    var addr: Int
    var size: Int

    def __init__(out self, path: String) raises:
        var p = path.copy()
        var fd = syscall(Sys.OPENAT, _AT_FDCWD, Int(p.as_c_string_span().ptr()), _O_RDONLY)
        _ = p^
        if fd < 0:
            raise Error("cannot open " + path)
        var size = syscall(Sys.LSEEK, fd, 0, _SEEK_END)
        if size < 0:
            _ = syscall(Sys.CLOSE, fd)
            raise Error("cannot size " + path)
        var addr = 0
        if size > 0:
            addr = syscall(Sys.MMAP, _FILE_AT, size, _PROT_READ, _MAP_PRIVATE, fd)
            if addr < 0:
                _ = syscall(Sys.CLOSE, fd)
                raise Error("cannot map " + path)
            _ = syscall(Sys.MADVISE, addr, size, _MADV_SEQUENTIAL)
        _ = syscall(Sys.CLOSE, fd)
        self.addr = addr
        self.size = size

    def data(self) -> BytePtr:
        if self.size == 0:
            return BytePtr.unsafe_dangling()
        return BytePtr(unsafe_from_address=self.addr)

    def __deinit__(deinit self):
        if self.size > 0:
            release(self.addr, self.size)


def max_rss_bytes() -> Int:
    """Peak resident set size of this process, from getrusage(RUSAGE_SELF)."""
    var buf = Array[Int, 18](fill=0)
    _ = syscall(Sys.GETRUSAGE, 0, Int(buf.unsafe_ptr()))
    return buf[4] * 1024


def monotonic_ns() -> Int:
    return perf_counter_ns()


def thread_cpu_ns() -> Int:
    """CPU time used by the calling thread."""
    var ts = Array[Int, 2](fill=0)
    _ = syscall(Sys.CLOCK_GETTIME, 3, Int(ts.unsafe_ptr()))
    return ts[0] * 1_000_000_000 + ts[1]


comptime _PROT_RW = 3
comptime _MAP_ANON_NORESERVE = 0x02 | 0x20 | 0x4000
comptime _MAP_FIXED_NOREPLACE = 0x100000
comptime _MADV_DONTNEED = 4
comptime _MADV_HUGEPAGE = 14
comptime _MADV_POPULATE_WRITE = 23


def reserve(bytes: Int, huge: Bool = True) raises -> Int:
    """Reserve `bytes` of zeroed address space. Pages cost memory only once
    they are touched. Asks for 2 MB pages, which take one page fault instead
    of 512; without them the memory works the same. huge=False is for memory
    of which only scattered bits are used."""
    var addr = syscall(Sys.MMAP, 0, bytes, _PROT_RW, _MAP_ANON_NORESERVE, -1)
    if addr < 0:
        raise Error("resource: cannot reserve memory")
    if huge and bytes >= (1 << 21):
        _ = syscall(Sys.MADVISE, addr, bytes, _MADV_HUGEPAGE)
    return addr


def reserve_at(at: Int, bytes: Int) raises:
    """reserve, at a given address where nothing is mapped yet."""
    var addr = syscall(Sys.MMAP, at, bytes, _PROT_RW, _MAP_ANON_NORESERVE | _MAP_FIXED_NOREPLACE, -1)
    if addr != at:
        raise Error("resource: cannot reserve memory")
    if bytes >= (1 << 21):
        _ = syscall(Sys.MADVISE, addr, bytes, _MADV_HUGEPAGE)


comptime _RESTARTS = "LOJOK_RESTARTS"
comptime _MAX_RESTARTS = 20


def restart(setting: String = String()):
    """Run this program again with the same arguments, for a new memory
    layout: the allocator maps memory at random addresses before main runs,
    and may have taken the place `reserve_at` needs. Returns if that did
    not help 20 times, or if the program can't be started. With `setting`, a
    `NAME=value` for the environment, it does not count as such a try."""
    var env = List[UInt8]()
    var tries = 0
    try:
        tries = Int(getenv(_RESTARTS, "0"))
        env = open("/proc/self/environ", "r").read_bytes()
    except:
        return
    if tries >= _MAX_RESTARTS and setting.byte_length() == 0:
        return
    var words = List[String]()
    for a in argv():
        words.append(String(a))
    var args = List[Int]()
    for i in range(len(words)):
        args.append(Int(words[i].as_c_string_span().ptr()))
    args.append(0)
    # the environment, whose strings end in a zero byte, with the new count
    # first: getenv takes the first of two entries for a name
    var count = setting if setting.byte_length() > 0 else String(_RESTARTS, "=", tries + 1)
    var vars = List[Int]()
    vars.append(Int(count.as_c_string_span().ptr()))
    var start = 0
    for i in range(len(env)):
        if env[i] == 0:
            vars.append(Int(env.unsafe_ptr()) + start)
            start = i + 1
    vars.append(0)
    var exe = String("/proc/self/exe")
    _ = syscall(Sys.EXECVE, Int(exe.as_c_string_span().ptr()), Int(args.unsafe_ptr()), Int(vars.unsafe_ptr()))
    _ = exe^
    _ = vars^
    _ = args^
    _ = count^
    _ = words^
    _ = env^


comptime _MAP_SHARED_ANON = 0x01 | 0x20


def share(bytes: Int, lazy: Bool = False) raises -> Int:
    """Zeroed memory that this process shares with those it starts by fork.
    With `lazy` it may be far more than is ever used."""
    var addr = syscall(Sys.MMAP, 0, bytes, _PROT_RW, _MAP_SHARED_ANON | (0x4000 if lazy else 0), -1)
    if addr < 0:
        raise Error("resource: cannot reserve memory")
    return addr


comptime _MAP_FIXED = 0x10
comptime _MADV_REMOVE = 9


def share_at(at: Int, bytes: Int, replace: Bool) raises:
    """share at a given address, of which pages cost memory only once they are
    touched. With `replace` it takes the place of what is mapped there."""
    var flags = _MAP_SHARED_ANON | 0x4000 | (_MAP_FIXED if replace else _MAP_FIXED_NOREPLACE)
    if syscall(Sys.MMAP, at, bytes, _PROT_RW, flags, -1) != at:
        raise Error("resource: cannot reserve memory")


def unshare_at(at: Int, bytes: Int) raises:
    """Undo share_at with `replace`: memory of this process alone, as
    reserve_at gives it, takes the place of what is mapped there."""
    if syscall(Sys.MMAP, at, bytes, _PROT_RW, _MAP_ANON_NORESERVE | _MAP_FIXED, -1) != at:
        raise Error("resource: cannot reserve memory")
    if bytes >= (1 << 21):
        _ = syscall(Sys.MADVISE, at, bytes, _MADV_HUGEPAGE)


def clear_shared(addr: Int, bytes: Int):
    """Empty pages of share_at: every process reads zeros there again."""
    if syscall(Sys.MADVISE, addr, bytes, _MADV_REMOVE) != 0:
        print("resource: cannot clear memory")
        exit(3)


comptime _MADV_COLLAPSE = 25


def collapse(addr: Int, bytes: Int):
    """Ask for whole 2 MB of share_at memory, each with a page in use, as
    one page each, for every process that has them: a page fault then brings
    2 MB and not 4 KB. The kernel gives such memory no large pages by itself
    (shmem_enabled), and before Linux 6.1 it does not know this call; then
    the memory works the same."""
    _ = syscall(Sys.MADVISE, addr, bytes, _MADV_COLLAPSE)


def sleep_while(addr: Int, value: UInt32):
    """Sleep while the 32-bit word at addr, in memory of share, holds value,
    until wake is called for it. It may return before that."""
    _ = syscall(Sys.FUTEX, addr, 0, Int(value), 0)


def wake(addr: Int, n: Int):
    """Wake up to n of the processes that sleep_while made sleep for addr."""
    _ = syscall(Sys.FUTEX, addr, 1, n)


comptime _SIGCHLD = 17
comptime _SIGKILL = 9
comptime _EINTR = -4
comptime _PR_SET_PDEATHSIG = 1
comptime TRAINING = get_defined_int["LOJOK_TRAINING", 0]() != 0
"""For scripts/pgo.sh train: the processes that fork starts write a profile."""


def fork() -> Int:
    """0 in a new process, which has only the calling thread, and its number,
    or an error, in this one. The new one ends when this thread does."""
    var pid = syscall(Sys.CLONE, _SIGCHLD)
    if pid == 0:
        _ = syscall(Sys.PRCTL, _PR_SET_PDEATHSIG, _SIGKILL)
        comptime if TRAINING:
            external_call["__llvm_profile_reset_counters", NoneType]()
    return pid


def leave(code: Int):
    """End a process that fork started, without what is due at the end of the
    program."""
    comptime if TRAINING:
        _ = external_call["__llvm_profile_write_file", Int32]()
    _ = syscall(Sys.EXIT_GROUP, code)


def wait_any() -> Tuple[Int, Bool]:
    """Wait until a process that fork started ends. Its number, or an error,
    and whether it left with code 0."""
    var status = Array[Int, 1](fill=0)
    while True:
        var pid = syscall(Sys.WAIT4, -1, Int(status.unsafe_ptr()))
        if pid != _EINTR:
            return (pid, pid > 0 and status[0] & 0xFFFF_FFFF == 0)


def kill(pid: Int):
    """End a process that fork started and wait_any has not seen."""
    _ = syscall(Sys.KILL, pid, _SIGKILL)


def release(addr: Int, bytes: Int):
    _ = syscall(Sys.MUNMAP, addr, bytes)


def release_pages(addr: Int, bytes: Int):
    """Empty pages of `reserve`: they read as zeros again."""
    if syscall(Sys.MADVISE, addr, bytes, _MADV_DONTNEED) != 0:
        print("resource: cannot clear memory")
        exit(3)


def drop_pages(addr: Int, bytes: Int):
    """Tell the kernel we no longer need these file pages (they are reread
    from the file if touched again)."""
    var page = 4096
    var start = (addr + page - 1) // page * page
    var stop = (addr + bytes) // page * page
    if stop > start:
        _ = syscall(Sys.MADVISE, start, stop - start, _MADV_DONTNEED)


def populate(addr: Int, bytes: Int):
    """Get writable pages for all of a reserved range at once. A kernel that
    cannot do it (before Linux 5.14) gets them on first use, as usual."""
    _ = syscall(Sys.MADVISE, addr, bytes, _MADV_POPULATE_WRITE)
