"""Hierarchical name operations used by the inductive check, following the
official `name` class."""

from lojok.io import BytePtr
from lojok.level import SPtr
from lojok.store import N_STR, N_NUM


def mk_name_str(s: SPtr, parent: UInt32, part: String) raises -> UInt32:
    var p = BytePtr(unsafe_from_address=Int(part.unsafe_ptr()))
    return s[].name_str(parent, p, 0, part.byte_length())


def name_parent(s: SPtr, n: UInt32) -> UInt32:
    return s[].nm[].recs[Int(n)].parent


def _last_str(s: SPtr, n: UInt32) -> String:
    var o = Int(s[].nm[].recs[Int(n)].off)
    var span = Span(s[].nm[].n_bytes)[o : o + Int(s[].nm[].recs[Int(n)].len)]
    return String(unsafe_from_utf8=span)


def name_append_after(s: SPtr, n: UInt32, i: Int) raises -> UInt32:
    """name::append_after(unsigned): `a.b` becomes `a.b_i`. A name that ends
    in a number gets a part of its own instead: these names never show."""
    if s[].nm[].recs[Int(n)].kind != N_STR:
        return mk_name_str(s, n, "_" + String(i))
    return mk_name_str(s, name_parent(s, n), _last_str(s, n) + "_" + String(i))


def name_concat(s: SPtr, a: UInt32, b: UInt32) raises -> UInt32:
    """a + b: the components of b appended to a."""
    if b == 0:
        return a
    var p = name_concat(s, a, name_parent(s, b))
    if s[].nm[].recs[Int(b)].kind == N_NUM:
        return s[].name_num(p, s[].nm[].num(Int(b)))
    return mk_name_str(s, p, _last_str(s, b))


def name_replace_prefix(s: SPtr, n: UInt32, prefix: UInt32, new_prefix: UInt32) raises -> UInt32:
    if n == prefix:
        return new_prefix
    if n == 0:
        return n
    var parent = name_parent(s, n)
    var p = name_replace_prefix(s, parent, prefix, new_prefix)
    if p == parent:
        return n
    if s[].nm[].recs[Int(n)].kind == N_NUM:
        return s[].name_num(p, s[].nm[].num(Int(n)))
    return mk_name_str(s, p, _last_str(s, n))


def name_is_prefix_of(s: SPtr, p: UInt32, n: UInt32) -> Bool:
    """Whether p is a prefix of n (or equal to it)."""
    var cur = n
    while True:
        if cur == p:
            return True
        if cur == 0:
            return False
        cur = name_parent(s, cur)
