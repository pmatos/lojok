from std.time import perf_counter_ns

from lojok.syscall import Sys, syscall

comptime BytePtr = Pointer[UInt8, ImmUntrackedOrigin]

comptime _AT_FDCWD = -100
comptime _O_RDONLY = 0
comptime _SEEK_END = 2
comptime _PROT_READ = 1
comptime _MAP_PRIVATE = 2
comptime _MADV_SEQUENTIAL = 2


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
            addr = syscall(Sys.MMAP, 0, size, _PROT_READ, _MAP_PRIVATE, fd)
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
comptime _MADV_DONTNEED = 4
comptime _MADV_HUGEPAGE = 14


def reserve(bytes: Int) raises -> Int:
    """Reserve `bytes` of zeroed address space. Pages cost memory only once
    they are touched. Asks for 2 MB pages, which take one page fault instead
    of 512; without them the memory works the same."""
    var addr = syscall(Sys.MMAP, 0, bytes, _PROT_RW, _MAP_ANON_NORESERVE, -1)
    if addr < 0:
        raise Error("resource: cannot reserve memory")
    if bytes >= (1 << 21):
        _ = syscall(Sys.MADVISE, addr, bytes, _MADV_HUGEPAGE)
    return addr


def release(addr: Int, bytes: Int):
    _ = syscall(Sys.MUNMAP, addr, bytes)


def drop_pages(addr: Int, bytes: Int):
    """Tell the kernel we no longer need these file pages (they are reread
    from the file if touched again)."""
    var page = 4096
    var start = (addr + page - 1) // page * page
    var stop = (addr + bytes) // page * page
    if stop > start:
        _ = syscall(Sys.MADVISE, start, stop - start, _MADV_DONTNEED)
