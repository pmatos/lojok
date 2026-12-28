"""Parallel loading.

The file is cut into chunks at line boundaries. Workers parse chunks with
Parser[True], which writes each expression node at its export id and keeps
names, levels and declarations with export ids. Two threads then take the
chunks in file order, each one behind the one before it. The main thread
checks that the chunks fit together, interns names and levels, patches the
expression operands that refer to names, levels and literal pools, finishes
those nodes and adds the declarations. The second thread does the rest for all
nodes in id order (lojok.settle).

Any irregularity raises. The caller then reloads the file sequentially into
a fresh store, so the verdict and its line number never depend on -j.
"""

from std.atomic import Atomic

from lojok.env import Env, Decl, D_INDUCT, D_CTOR, D_REC
from lojok.io import BytePtr, drop_pages, monotonic_ns, thread_cpu_ns
from lojok.loader import LineTables, Parser, Track, find_line_end, read_format
from lojok.settle import Feed, Settler
from lojok.store import Store, NODE_STEP, FIRST_NODE, node_id, node_ptr, NONE, L_PARAM, L_SUCC
from lojok.threads import Pool, nap_us

comptime CHUNK_BYTES = 16 * 1024 * 1024

comptime ParPtr = Pointer[Parser[True], MutUntrackedOrigin]
comptime StorePtr = Pointer[Store, MutUntrackedOrigin]


struct LoadStats(Movable):
    var lines: Int
    var fast_lines: Int
    var chunks: Int
    var commit_cpu_ns: Int
    var phase_ns: List[Int]
    """total, names and levels, operands, finish, declarations, waiting"""

    def __init__(out self):
        self.lines = 0
        self.fast_lines = 0
        self.chunks = 0
        self.commit_cpu_ns = 0
        self.phase_ns = List[Int]()


comptime FlagPtr = Pointer[Int64, MutUntrackedOrigin]


@fieldwise_init
struct _Ctx:
    var parsers: ParPtr
    var done: FlagPtr
    """done[t] becomes 1 once chunk t is parsed (or skipped)."""
    var abort: FlagPtr
    var st: StorePtr
    var chunks: Int
    var ends: FlagPtr
    """The id after the last node of each chunk that the main thread is done
    with."""
    var taken: FlagPtr
    """How many chunks the main thread is done with."""
    var feeds: Pointer[Feed, MutUntrackedOrigin]
    var expected: Int
    var env: Pointer[Env, MutUntrackedOrigin]
    var finish_ns: Int


def _finish(ctx: Int, t: Int):
    """The second thread."""
    var c = Pointer[_Ctx, MutUntrackedOrigin](unsafe_from_address=ctx)
    try:
        var settler = Settler(c[].st, c[].expected)
        for i in range(c[].chunks):
            while Atomic[Int64].load(c[].taken) <= Int64(i):
                if Atomic[Int64].load(c[].abort) != 0:
                    return
                nap_us(50)
            var t0 = monotonic_ns()
            var feed = c[].feeds.unsafe_offset(i)
            settler.chunk(feed[], Int(c[].ends[unsafe_offset=i]))
            feed[] = Feed()
            c[].finish_ns += monotonic_ns() - t0
        # the main thread only waits now
        c[].env[].items = settler.take_items()
    except:
        Atomic[Int64].store(c[].abort, 1)


def _finish_node(st: StorePtr, e: Int) raises:
    try:
        st[].finish(e)
    except why:
        raise why.error()


def _last_expr(p: BytePtr, size: Int) -> Int:
    """The number after the last `"ie":` near the end of the file, which
    says about how many expressions there are, or 0."""
    var i = size - 5
    var low = max(size - (1 << 20), 0)
    while i >= low:
        if p[unsafe_offset=i] == 0x22 and p[unsafe_offset=i + 1] == 0x69 and p[unsafe_offset=i + 2] == 0x65 and p[unsafe_offset=i + 3] == 0x22:
            var v = 0
            var j = i + 5
            while j < size and p[unsafe_offset=j] >= 48 and p[unsafe_offset=j] <= 57 and v <= size:
                v = v * 10 + Int(p[unsafe_offset=j]) - 48
                j += 1
            return min(v, size)
        i -= 1
    return 0


def _parse_chunk(ctx: Int, t: Int):
    var c = Pointer[_Ctx, MutUntrackedOrigin](unsafe_from_address=ctx)
    var pp = c[].parsers.unsafe_offset(t)
    if Atomic[Int64].load(c[].abort) != 0:
        pp[].failed = True
    else:
        try:
            pp[].run()
        except:
            pp[].failed = True
        drop_pages(Int(pp[].p) + pp[].start, pp[].stop - pp[].start)
    Atomic[Int64].store(c[].done.unsafe_offset(t), 1)


def _chain(mut next: UInt64, t: Track) raises:
    """Check one chunk's track against the ids bound by earlier chunks."""
    if t.has_pre and t.pre_max >= next:
        raise Error("fallback")
    if t.defined:
        if t.first != next:
            raise Error("fallback")
        next = t.next


@always_inline
def _place(i: UInt32, n: Int) raises -> Int:
    """i, an index below n that a node holds until its chunk is committed. In a
    damaged file a chunk may contain the id of another one's node and write
    over it. The chain of ids shows that, but only after the first of the two
    is committed."""
    if Int(i) >= n:
        raise Error("fallback")
    return Int(i)


@always_inline
def _map(m: List[UInt32], id: UInt32) raises -> UInt32:
    return m.unsafe_get(_place(id, len(m)))


struct _Commit:
    """State of the main thread, which commits chunks in file order."""

    var nm: List[UInt32]
    var lm: List[UInt32]
    var next_n: UInt64
    var next_l: UInt64
    var next_e: UInt64
    var base: UInt32
    var lv: List[UInt32]
    var limbs: List[UInt64]
    var lists: List[Tuple[UInt32, Bool]]
    """The level lists of the chunk, and whether they have a parameter."""

    def __init__(out self):
        self.nm = List[UInt32]()
        self.lm = List[UInt32]()
        self.nm.append(0)
        self.lm.append(0)
        self.next_n = 1
        self.next_l = 1
        self.next_e = 0
        self.base = 0
        self.lv = List[UInt32]()
        self.limbs = List[UInt64]()
        self.lists = List[Tuple[UInt32, Bool]]()

    def chunk(mut self, mut c: Parser[True], st: StorePtr, mut env: Env, mut stats: LoadStats) raises:
        if c.failed:
            raise Error("fallback")
        _chain(self.next_n, c.tn)
        _chain(self.next_l, c.tl)
        _chain(self.next_e, c.te)
        stats.lines += c.lines
        stats.fast_lines += c.fast_lines
        var t = monotonic_ns()
        self._names(c, st)
        stats.phase_ns[1] += monotonic_ns() - t
        t = monotonic_ns()
        self._operands(c, st)
        stats.phase_ns[2] += monotonic_ns() - t
        st[].count = node_id(Int(self.next_e))
        t = monotonic_ns()
        self._decls(c, env)
        stats.phase_ns[4] += monotonic_ns() - t
        c = Parser[True](c.p, c.size, st, c.start, c.stop)

    def _names(mut self, mut c: Parser[True], st: StorePtr) raises:
        if len(self.nm) < Int(self.next_n):
            self.nm.resize(Int(self.next_n), NONE)
        if len(self.lm) < Int(self.next_l):
            self.lm.resize(Int(self.next_l), NONE)
        # Store.new_str reads up to 32 bytes at a time
        c.c_name_bytes.reserve(len(c.c_name_bytes) + 32)
        var bp = BytePtr(unsafe_from_address=Int(c.c_name_bytes.unsafe_ptr()))
        for k in range(len(c.c_names)):
            var name = c.c_names.unsafe_get(k)
            var parent = _map(self.nm, name.parent)
            var id: UInt32
            if name.len == NONE:
                id = st[].new_num(parent, name.value)
            else:
                id = st[].new_str(parent, bp.unsafe_offset(Int(name.value)), Int(name.len))
            self.nm[Int(c.tn.first) + k] = id
        for k in range(len(c.c_level_id)):
            var kind = c.c_level_kind[k]
            var a: UInt32
            var b = NONE
            if kind == L_PARAM:
                a = _map(self.nm, c.c_level_a[k])
            elif kind == L_SUCC:
                a = _map(self.lm, c.c_level_a[k])
            else:
                a = _map(self.lm, c.c_level_a[k])
                b = _map(self.lm, c.c_level_b[k])
            self.lm[Int(c.c_level_id[k])] = st[].level(kind, a, b)

    def _operands(mut self, c: Parser[True], st: StorePtr) raises:
        for k in range(len(c.c_fix_sort)):
            var e = Int(c.c_fix_sort[k])
            var x = st[].node(UInt32(e))
            st[].set_node(e, x.info, _map(self.lm, x.a), x.b, x.c)
            _finish_node(st, e)
        self.lists.clear()
        for i in range(len(c.c_lists_off)):
            var o = Int(c.c_lists_off[i])
            self.lv.clear()
            for j in range(Int(c.c_lists_len[i])):
                self.lv.append(_map(self.lm, c.c_lists[o + j]))
            var l = st[].level_list(self.lv)
            self.lists.append((l, st[].level_list_has_param(l)))
        for k in range(len(c.c_fix_const)):
            var e = Int(c.c_fix_const.unsafe_get(k))
            var x = node_ptr()[unsafe_offset=e]
            var l = self.lists.unsafe_get(_place(x.b, len(self.lists)))
            st[].put_const(e, _map(self.nm, x.a), l[0], l[1])
        for k in range(len(c.c_fix_proj)):
            var e = Int(c.c_fix_proj[k])
            var x = st[].node(UInt32(e))
            st[].set_node(e, x.info, x.a, _map(self.nm, x.b), x.c)
        for k in range(len(c.c_fix_nat)):
            var e = Int(c.c_fix_nat[k])
            var x = st[].node(UInt32(e))
            var i = _place(x.a, len(c.c_nat_off))
            var o = Int(c.c_nat_off[i])
            self.limbs.clear()
            for j in range(Int(c.c_nat_len[i])):
                self.limbs.append(c.c_nat_limbs[o + j])
            st[].set_node(e, x.info, st[].nat_pool_add(self.limbs), x.b, x.c)
            _finish_node(st, e)
        for k in range(len(c.c_fix_str)):
            var e = Int(c.c_fix_str[k])
            var x = st[].node(UInt32(e))
            var i = _place(x.a, len(c.c_str_off))
            var o = Int(c.c_str_off[i])
            var sp = Span[UInt8, ImmUntrackedOrigin](
                unsafe_ptr=BytePtr(unsafe_from_address=Int(c.c_str_bytes.unsafe_ptr()) + o),
                length=Int(c.c_str_len[i]),
            )
            st[].set_node(e, x.info, st[].str_pool_add(sp), x.b, x.c)
            _finish_node(st, e)

    def _decls(mut self, c: Parser[True], mut env: Env) raises:
        for k in range(len(c.env.decls)):
            var d = c.env.decls[k]
            d.name = _map(self.nm, d.name)
            var lo = UInt32(len(env.ids))
            for j in range(Int(d.lparams_len)):
                env.ids.append(_map(self.nm, c.env.ids[Int(d.lparams_off) + j]))
            d.lparams_off = lo
            var ao = UInt32(len(env.ids))
            for j in range(Int(d.all_len)):
                env.ids.append(_map(self.nm, c.env.ids[Int(d.all_off) + j]))
            d.all_off = ao
            if d.kind == D_INDUCT:
                var co = UInt32(len(env.ids))
                for j in range(Int(d.list_len)):
                    env.ids.append(_map(self.nm, c.env.ids[Int(d.list_off) + j]))
                d.list_off = co
            elif d.kind == D_CTOR:
                d.n0 = _map(self.nm, d.n0)
            elif d.kind == D_REC:
                var ro = UInt32(len(env.rules) // 3)
                for j in range(Int(d.list_len)):
                    var q = (Int(d.list_off) + j) * 3
                    env.rules.append(_map(self.nm, c.env.rules[q]))
                    env.rules.append(c.env.rules[q + 1])
                    env.rules.append(c.env.rules[q + 2])
                d.list_off = ro
            if d.block != NONE:
                d.block += self.base
            _ = env.add(d)
        self.base += c.env.num_blocks
        env.num_blocks = self.base


def load_parallel(
    p: BytePtr, size: Int, st: StorePtr, threads: Int, chunk_bytes: Int, mut env: Env, mut stats: LoadStats,
) raises:
    """Parse chunks on `threads` workers while the calling thread commits
    them in file order."""
    read_format(p, size, st)
    var first = find_line_end(p, 0, size)
    if first >= size:
        return
    var starts = List[Int]()
    var pos = first + 1
    while pos < size:
        starts.append(pos)
        var cut = pos + chunk_bytes
        if cut >= size:
            break
        pos = find_line_end(p, cut, size) + 1
    var n = len(starts)
    stats.chunks = n
    if n == 0:
        return
    var parsers = List[Parser[True]](capacity=n)
    var tables = LineTables()
    for i in range(n):
        var stop = starts[i + 1] if i + 1 < n else size
        parsers.append(Parser[True](p, size, st, starts[i], stop))
        if st[].v438:
            parsers[i].tables = Int(Pointer(to=tables))
    var done = List[Int64](length=n, fill=0)
    var abort = List[Int64](length=1, fill=0)
    var ends = List[Int64](length=n, fill=0)
    var taken = List[Int64](length=1, fill=0)
    var feeds = List[Feed](capacity=n)
    for _ in range(n):
        feeds.append(Feed())
    var ctx = _Ctx(
        ParPtr(unsafe_from_address=Int(parsers.unsafe_ptr())),
        FlagPtr(unsafe_from_address=Int(done.unsafe_ptr())),
        FlagPtr(unsafe_from_address=Int(abort.unsafe_ptr())),
        st,
        n,
        FlagPtr(unsafe_from_address=Int(ends.unsafe_ptr())),
        FlagPtr(unsafe_from_address=Int(taken.unsafe_ptr())),
        Pointer[Feed, MutUntrackedOrigin](unsafe_from_address=Int(feeds.unsafe_ptr())),
        _last_expr(p, size) + 1,
        Pointer[Env, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=env))),
        0,
    )
    stats.phase_ns = List[Int](length=6, fill=0)
    var t0 = monotonic_ns()
    var pool = Pool(n, threads, Int(Pointer(to=ctx)), _parse_chunk)
    var behind = Pool(1, 1, Int(Pointer(to=ctx)), _finish)
    var commit = _Commit()
    var err = String()
    var c0 = thread_cpu_ns()
    for i in range(n):
        var t = monotonic_ns()
        while Atomic[Int64].load(ctx.done.unsafe_offset(i)) == 0:
            nap_us(200)
        stats.phase_ns[5] += monotonic_ns() - t
        try:
            if Atomic[Int64].load(ctx.abort) != 0:
                raise Error("fallback")
            var first = len(env.decls)
            commit.chunk(parsers[i], st, env, stats)
            feeds[i].fill(st, env, first)
            ctx.ends[unsafe_offset=i] = Int64(st[].count)
            Atomic[Int64].store(ctx.taken, Int64(i + 1))
        except e:
            err = String(e)
            Atomic[Int64].store(ctx.abort, 1)
            break
    stats.commit_cpu_ns = thread_cpu_ns() - c0
    pool.join()
    behind.join()
    if Atomic[Int64].load(ctx.abort) != 0 and err.byte_length() == 0:
        err = String("fallback")
    stats.phase_ns[3] = ctx.finish_ns
    st[].num_reps = st[].count
    st[].loading = False
    stats.phase_ns[0] = monotonic_ns() - t0
    _ = ctx.parsers  # keeps ctx and the flags alive while workers use them
    _ = len(parsers)
    _ = len(tables.by_len)
    _ = done[0]
    _ = abort[0]
    _ = ends[0]
    _ = taken[0]
    _ = len(feeds)
    if err.byte_length() > 0:
        raise Error(err)
