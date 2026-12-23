from std.ffi import external_call, c_int
from std.os import getenv, setenv
from std.sys import argv, exit

comptime BytePtr = Pointer[UInt8, ImmUntrackedOrigin]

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
        var cpath = p.as_c_string_span()
        var fd = external_call["open", c_int](cpath.ptr(), c_int(_O_RDONLY))
        if fd < 0:
            raise Error("cannot open " + path)
        var size = external_call["lseek", Int](fd, Int(0), c_int(_SEEK_END))
        if size < 0:
            _ = external_call["close", c_int](fd)
            raise Error("cannot size " + path)
        var addr = 0
        if size > 0:
            addr = external_call["mmap", Int](
                _FILE_AT, size, c_int(_PROT_READ), c_int(_MAP_PRIVATE), fd, Int(0)
            )
            if addr == -1:
                _ = external_call["close", c_int](fd)
                raise Error("cannot map " + path)
            _ = external_call["madvise", c_int](addr, size, c_int(_MADV_SEQUENTIAL))
        _ = external_call["close", c_int](fd)
        self.addr = addr
        self.size = size

    def data(self) -> BytePtr:
        if self.size == 0:
            return BytePtr.unsafe_dangling()
        return BytePtr(unsafe_from_address=self.addr)

    def __deinit__(deinit self):
        if self.size > 0:
            _ = external_call["munmap", c_int](self.addr, self.size)


def max_rss_bytes() -> Int:
    """Peak resident set size of this process, from getrusage(RUSAGE_SELF)."""
    var buf = Array[Int, 18](fill=0)
    _ = external_call["getrusage", c_int](c_int(0), buf.unsafe_ptr())
    return buf[4] * 1024


def monotonic_ns() -> Int:
    var ts = Array[Int, 2](fill=0)
    _ = external_call["clock_gettime", c_int](c_int(1), ts.unsafe_ptr())
    return ts[0] * 1_000_000_000 + ts[1]


def thread_cpu_ns() -> Int:
    """CPU time used by the calling thread."""
    var ts = Array[Int, 2](fill=0)
    _ = external_call["clock_gettime", c_int](c_int(3), ts.unsafe_ptr())
    return ts[0] * 1_000_000_000 + ts[1]


comptime _PROT_RW = 3
comptime _MAP_ANON_NORESERVE = 0x02 | 0x20 | 0x4000
comptime _MAP_FIXED_NOREPLACE = 0x100000
comptime _MADV_DONTNEED = 4
comptime _MADV_HUGEPAGE = 14
comptime _MADV_POPULATE_WRITE = 23


def reserve(bytes: Int) raises -> Int:
    """Reserve `bytes` of zeroed address space. Pages cost memory only once
    they are touched. Asks for 2 MB pages, which take one page fault instead
    of 512; without them the memory works the same."""
    var addr = external_call["mmap", Int](
        Int(0), bytes, c_int(_PROT_RW), c_int(_MAP_ANON_NORESERVE), c_int(-1), Int(0)
    )
    if addr == -1:
        raise Error("resource: cannot reserve memory")
    if bytes >= (1 << 21):
        _ = external_call["madvise", c_int](addr, bytes, c_int(_MADV_HUGEPAGE))
    return addr


def reserve_at(at: Int, bytes: Int) raises:
    """reserve, at a given address where nothing is mapped yet."""
    var addr = external_call["mmap", Int](
        at, bytes, c_int(_PROT_RW), c_int(_MAP_ANON_NORESERVE | _MAP_FIXED_NOREPLACE), c_int(-1), Int(0)
    )
    if addr != at:
        raise Error("resource: cannot reserve memory")
    if bytes >= (1 << 21):
        _ = external_call["madvise", c_int](addr, bytes, c_int(_MADV_HUGEPAGE))


comptime _RESTARTS = "LOJOK_RESTARTS"
comptime _MAX_RESTARTS = 20


def restart():
    """Run this program again with the same arguments, for a new memory
    layout: the allocator maps memory at random addresses before main runs,
    and may have taken the place `reserve_at` needs. Returns if that did
    not help 20 times, or if the program can't be started."""
    var tries = 0
    try:
        tries = Int(getenv(_RESTARTS, "0"))
    except:
        return
    if tries >= _MAX_RESTARTS or not setenv(_RESTARTS, String(tries + 1)):
        return
    var words = List[String]()
    for a in argv():
        words.append(String(a))
    var ptrs = List[Int]()
    for i in range(len(words)):
        ptrs.append(Int(words[i].as_c_string_span().ptr()))
    ptrs.append(0)
    var exe = String("/proc/self/exe")
    _ = external_call["execv", c_int](exe.as_c_string_span().ptr(), ptrs.unsafe_ptr())
    _ = words


def release(addr: Int, bytes: Int):
    _ = external_call["munmap", c_int](addr, bytes)


def release_pages(addr: Int, bytes: Int):
    """Empty pages of `reserve`: they read as zeros again."""
    if external_call["madvise", c_int](addr, bytes, c_int(_MADV_DONTNEED)) != 0:
        print("resource: cannot clear memory")
        exit(3)


def drop_pages(addr: Int, bytes: Int):
    """Tell the kernel we no longer need these file pages (they are reread
    from the file if touched again)."""
    var page = 4096
    var start = (addr + page - 1) // page * page
    var stop = (addr + bytes) // page * page
    if stop > start:
        _ = external_call["madvise", c_int](start, stop - start, c_int(_MADV_DONTNEED))


def populate(addr: Int, bytes: Int):
    """Get writable pages for all of a reserved range at once. A kernel that
    cannot do it (before Linux 5.14) gets them on first use, as usual."""
    _ = external_call["madvise", c_int](addr, bytes, c_int(_MADV_POPULATE_WRITE))
