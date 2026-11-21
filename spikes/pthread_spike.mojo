from std.atomic import Atomic
from std.ffi import external_call, c_int
from std.memory import Layout, alloc, dealloc
from std.sys import argv


@inline(.never)
def deep(n: Int, seed: Int) -> Int:
    var pad = SIMD[DType.int64, 16](Int64(seed ^ n))
    if n == 0:
        return seed
    var r = deep(n - 1, seed * 31 + n)
    pad[(r & 15)] += Int64(r)
    return Int(pad.reduce_add()) ^ r


def worker(arg: Int) abi("C") -> Int:
    var counter = Pointer[Atomic[Int64], MutUntrackedOrigin](unsafe_from_address=arg)
    _ = counter[].fetch_add(Int64(deep(200_000, arg & 7) & 1) + 1)
    return 0


def main() raises:
    var nthreads = Int(String(argv()[1]))
    var stack_bytes = Int(String(argv()[2])) * 1024 * 1024
    var counter = alloc(Layout[Atomic[Int64]](length=1)).unsafe_leak()
    counter.unsafe_write(Atomic[Int64](0))
    var tids = alloc(Layout[UInt64](length=nthreads)).unsafe_leak()
    var attr = alloc(Layout[UInt8](length=64)).unsafe_leak()
    _ = external_call["pthread_attr_init", c_int](attr)
    if external_call["pthread_attr_setstacksize", c_int](attr, stack_bytes) != 0:
        raise Error("setstacksize failed")
    for t in range(nthreads):
        if external_call["pthread_create", c_int](
            tids.unsafe_offset(t), attr, worker, Int(counter)
        ) != 0:
            raise Error("pthread_create failed")
    for t in range(nthreads):
        _ = external_call["pthread_join", c_int](tids[unsafe_offset=t], Int(0))
    print("threads", nthreads, "sum", counter[].load())
