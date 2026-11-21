from max.algorithm import parallelize
from std.atomic import Atomic
from std.ffi import external_call, c_int
from std.sys import argv


@inline(.never)
def deep(n: Int, seed: Int) -> Int:
    var pad = SIMD[DType.int64, 16](Int64(seed ^ n))
    if n == 0:
        return seed
    var r = deep(n - 1, seed * 31 + n)
    pad[(r & 15)] += Int64(r)
    return Int(pad.reduce_add()) ^ r


def main() raises:
    var depth = Int(String(argv()[1]))
    var idle_ms = Int(String(argv()[2]))
    var counter = Atomic[Int64](0)
    def work(i: Int) {mut counter, depth}:
        _ = counter.fetch_add(Int64(deep(depth, i) & 1) + 1)
    parallelize(work, 8, 8)
    _ = external_call["usleep", c_int](c_int(idle_ms * 1000))
    print("sum", counter.load())
