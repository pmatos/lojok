"""What the processes of `-j N` (lojok.check._check_forked) need to work on
memory that they share: a lock, and arrays that can move there.

Such memory has no owner. A process reads what another one wrote only after
that one made it known, with an atomic store or exchange that comes after all
its other stores, and nothing that is known ever changes but in ways that
every reader can take: a word goes from empty to its one value."""

from std.atomic import Atomic
from std.memory import unsafe_memcpy
from std.sys import size_of
from std.sys._assembly import inlined_assembly

from lojok.io import collapse, populate, release, share, sleep_while, wake


@always_inline
def _u32(addr: Int) -> Pointer[UInt32, MutUntrackedOrigin]:
    return {unsafe_from_address = addr}


@always_inline
def u32_at(addr: Int) -> Pointer[UInt32, MutUntrackedOrigin]:
    return {unsafe_from_address = addr}


@always_inline
def u64_at(addr: Int) -> Pointer[UInt64, MutUntrackedOrigin]:
    return {unsafe_from_address = addr}


@always_inline
def lock(addr: Int):
    """Take the lock that is the 32-bit word at addr: 0 when free, 1 when
    taken, 2 when a process may sleep until it is free."""
    var c = UInt32(0)
    if not Atomic[UInt32].compare_exchange(_u32(addr), c, 1):
        _lock_slow(addr)


@no_inline
def _lock_slow(addr: Int):
    var p = _u32(addr)
    # what the lock guards is short
    for _ in range(64):
        var c = UInt32(0)
        if Atomic[UInt32].load(p) == 0 and Atomic[UInt32].compare_exchange(p, c, 1):
            return
        inlined_assembly["pause", NoneType, constraints="", has_side_effect=True]()
    while True:
        var c = UInt32(1)
        if Atomic[UInt32].load(p) == 2 or Atomic[UInt32].compare_exchange(p, c, 2) or c == 2:
            sleep_while(addr, 2)
        c = 0
        if Atomic[UInt32].compare_exchange(p, c, 2):
            return


@always_inline
def unlock(addr: Int):
    if Atomic[UInt32].fetch_add(_u32(addr), 0xFFFF_FFFF) != 1:
        _unlock_slow(addr)


@no_inline
def _unlock_slow(addr: Int):
    Atomic[UInt32].store(_u32(addr), 0)
    wake(addr, 1)


comptime LARGE = 1 << 21


@always_inline
def large(a: Int, b: Int):
    """The bytes from a to b of shared memory are about to be used. When they
    reach into another stretch of 2 MB, make the stretch after that one a
    single page (large_all): nobody uses it yet, and the kernel refuses a
    stretch in which another process has just got a page."""
    if ((a - 1) ^ (b - 1)) >= LARGE:
        var next = ((b - 1) | (LARGE - 1)) + 1
        large_all(next, next + LARGE)


@no_inline
def large_all(a: Int, b: Int):
    """One page for each stretch of 2 MB from a, where one begins, to b
    (lojok.io.collapse)."""
    var at = a
    while at < b:
        # the kernel wants a page to be there
        populate(at, 4096)
        at += LARGE
    collapse(a, b - a)


@always_inline
def take_word(addr: Int, v: UInt64) -> UInt64:
    """Put v in the empty 64-bit word at addr. 0, or what the word has when it
    is not empty: nothing is stored then."""
    var seen = UInt64(0)
    _ = Atomic[UInt64].compare_exchange(u64_at(addr), seen, v)
    return seen


@always_inline
def take_half(addr: Int, v: UInt32) -> UInt32:
    """take_word for a word of 32 bits."""
    var seen = UInt32(0)
    _ = Atomic[UInt32].compare_exchange(_u32(addr), seen, v)
    return seen


@always_inline
def set_bits(addr: Int, bits: UInt32):
    """Set bits of the 32-bit word at addr, which other processes change too."""
    var p = _u32(addr)
    var seen = Atomic[UInt32].load(p)
    while (seen & bits) != bits and not Atomic[UInt32].compare_exchange(p, seen, seen | bits):
        pass


def lend[T: Copyable](mut l: List[T], cap: Int, mut own: List[Int]) raises:
    """Give a List, in place of its own memory, memory that the processes
    which this one starts by fork share, with room for cap items, and copy
    its items there. Whoever shares it keeps its length from then on: the
    List must not grow, and before it ends take_back has to give it its own
    memory again, which `own` gets here.

    A List offers no way to do this, so it is done to what a List is made of
    in the pinned Mojo: the address of its items, its capacity and their
    number, eight bytes each. Raises when the List does not look like that,
    or when there is no memory to share."""
    var w = Pointer[Int, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=l)))
    var n = len(l)
    if w[unsafe_offset=0] != Int(l.unsafe_ptr()) or w[unsafe_offset=1] != l.capacity() or w[unsafe_offset=2] != n or n > cap:
        raise Error("a List is not what lend takes it for")
    var room = share(cap * size_of[T](), lazy=True)
    if n > 0:
        unsafe_memcpy(
            dest=Pointer[T, MutUntrackedOrigin](unsafe_from_address=room),
            src=Pointer[T, MutUntrackedOrigin](unsafe_from_address=w[unsafe_offset=0]),
            count=n,
        )
    own.append(w[unsafe_offset=0])
    own.append(w[unsafe_offset=1])
    w[unsafe_offset=0] = room
    w[unsafe_offset=1] = cap


def take_back[T: Copyable](mut l: List[T], own: List[Int], k: Int):
    """Undo the k-th lend that filled `own`, if there was one: the List has
    the items again that it had then, and the shared memory is given up."""
    if 2 * k >= len(own):
        return
    var w = Pointer[Int, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=l)))
    release(w[unsafe_offset=0], w[unsafe_offset=1] * size_of[T]())
    w[unsafe_offset=0] = own[2 * k]
    w[unsafe_offset=1] = own[2 * k + 1]
