from std.os import getenv
from std.sys import argv, exit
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
