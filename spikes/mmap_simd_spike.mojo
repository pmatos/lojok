from std.ffi import external_call, c_int, c_char
from std.sys import argv, exit


def main() raises:
    var path = String(argv()[1])
    var cpath = path.as_c_string_span()
    var fd = external_call["open", c_int](cpath.ptr(), c_int(0))
    if fd < 0:
        raise Error("open failed")
    var size = external_call["lseek", Int](fd, Int(0), c_int(2))
    var addr = external_call["mmap", Int](Int(0), size, c_int(1), c_int(2), fd, Int(0))
    if addr == -1:
        raise Error("mmap failed")
    _ = external_call["madvise", c_int](addr, size, c_int(2))
    var p = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=addr)
    var lines = 0
    comptime W = 64
    var i = 0
    while i + W <= size:
        var v = p.unsafe_offset(i).unsafe_load[width=W]()
        lines += Int(v.eq(SIMD[DType.uint8, W](10)).cast[DType.uint8]().reduce_add())
        i += W
    while i < size:
        if p[unsafe_offset=i] == 10:
            lines += 1
        i += 1
    print("bytes", size, "lines", lines)
    _ = external_call["munmap", c_int](addr, size)
    _ = external_call["close", c_int](fd)
