"""A minimal pthread pool. lojok does not use max.algorithm.parallelize
because its workers have small fixed stacks (see docs/m0-spikes.md)."""

from std.atomic import Atomic
from std.ffi import external_call, c_int
from std.memory import Layout, Allocation, alloc, dealloc

comptime WORKER_STACK_BYTES = 256 * 1024 * 1024
comptime CHECKER_STACK_BYTES = 4096 * 1024 * 1024
"""The checker recurses as deeply as the terms it reduces: six perf tests
need more than 256 MiB. Only touched pages cost memory."""

comptime TaskFn = def(Int, Int) thin -> None
"""A task body: (context address, task index)."""


struct _Job:
    var next: Atomic[Int64]
    var count: Int
    var ctx: Int
    var body: TaskFn

    def __init__(out self, count: Int, ctx: Int, body: TaskFn):
        self.next = Atomic[Int64](0)
        self.count = count
        self.ctx = ctx
        self.body = body


def _worker(arg: Int) abi("C") -> Int:
    var job = Pointer[_Job, MutUntrackedOrigin](unsafe_from_address=arg)
    while True:
        var t = Int(job[].next.fetch_add(1))
        if t >= job[].count:
            return 0
        job[].body(job[].ctx, t)


struct Pool(Movable):
    """Runs body(ctx, t) for t in [0, count) on pthreads that take tasks in
    index order from a shared counter. The constructor returns at once;
    join() waits for every task."""

    var job: Allocation[_Job]
    var tids: Allocation[UInt64]
    var started: Int

    def __init__(out self, count: Int, threads: Int, ctx: Int, body: TaskFn, stack_bytes: Int = WORKER_STACK_BYTES) raises:
        self.job = alloc(Layout[_Job](length=1))
        self.job.unsafe_ptr().unsafe_write(_Job(count, ctx, body))
        var n = max(min(threads, count), 1)
        self.tids = alloc(Layout[UInt64](length=n))
        self.started = 0
        var attr_a = alloc(Layout[UInt8](length=64))
        var attr = attr_a.unsafe_ptr()
        _ = external_call["pthread_attr_init", c_int](attr)
        _ = external_call["pthread_attr_setstacksize", c_int](attr, stack_bytes)
        var jp = Int(self.job.unsafe_ptr())
        for t in range(n):
            if external_call["pthread_create", c_int](self.tids.unsafe_ptr().unsafe_offset(t), attr, _worker, jp) != 0:
                break
            self.started += 1
        _ = external_call["pthread_attr_destroy", c_int](attr)
        dealloc(attr_a^)
        if self.started == 0:
            raise Error("resource: cannot start a thread")
        if self.started == 0:
            raise Error("resource: cannot start worker threads")

    def join(mut self):
        for t in range(self.started):
            _ = external_call["pthread_join", c_int](self.tids.unsafe_ptr()[unsafe_offset=t], Int(0))
        self.started = 0

    def __deinit__(deinit self):
        for t in range(self.started):
            _ = external_call["pthread_join", c_int](self.tids.unsafe_ptr()[unsafe_offset=t], Int(0))
        dealloc(self.tids^)
        dealloc(self.job^)


def parallel_for(count: Int, threads: Int, ctx: Int, body: TaskFn) raises:
    """Run body(ctx, t) for t in [0, count) and wait. With one thread, the
    calling thread runs everything."""
    if threads <= 1 or count <= 1:
        var job = _Job(count, ctx, body)
        _ = _worker(Int(Pointer(to=job)))
        _ = job.next.load()
        return
    var pool = Pool(count, threads, ctx, body)
    pool.join()


def nap_us(us: Int):
    """Sleep for about `us` microseconds."""
    var ts = alloc(Layout[Int](length=2))
    var p = ts.unsafe_ptr()
    p.unsafe_write(us // 1_000_000)
    p.unsafe_offset(1).unsafe_write((us % 1_000_000) * 1000)
    _ = external_call["nanosleep", c_int](p, Int(0))
    dealloc(ts^)
