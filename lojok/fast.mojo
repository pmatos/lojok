"""The fast engine: type checking on values (normalisation by evaluation).

Terms evaluate to hash-consed values: sorts, Pi and lambda closures over an
environment, neutral spines headed by a local, a constant or a projection,
and literals. Inference, reduction and conversion follow v4.36.0's rules on
these values, in the official order, or v4.38.0's when `v438` is set.

The engine may only accept. Any failure, limit or unsupported case raises,
and the caller then checks the declaration with the reference engine
(docs/m7-instructions.md). Values and caches live for a session of
declarations, and a cache entry only serves declarations after the one
that made it.
"""

from std.bit import count_leading_zeros, count_trailing_zeros, pop_count, rotate_bits_left
from std.memory import bitcast, pack_bits, unsafe_memcpy, unsafe_memset_zero
from std.collections import Set
from std.utils import StaticTuple
from std.os import abort, getenv
from std.sys import CompilationTarget, get_defined_int, llvm_intrinsic, size_of
from std.sys._assembly import inlined_assembly
from std.time import perf_counter_ns

from std.sys import exit
from std.atomic import Atomic
from lojok.io import reserve, reserve_at, release, release_pages, populate, share_at, unshare_at, clear_shared, sleep_while, wake
from lojok.shared import lock, unlock, take_word, take_half, set_bits, u32_at, u64_at, large, large_all, LARGE
from lojok.syscall import Sys, syscall
from lojok.env import Decl, D_AXIOM, D_DEF, D_THM, D_OPAQUE, D_CTOR, D_INDUCT, D_REC, HINT_REGULAR, HINT_ABBREV
from lojok.expr import has_loose_bvar, level_list_items, has_lparam, show
from lojok.kernel import TypeChecker, L_TRUE, L_FALSE, L_UNDEF, R_CONTINUE, R_UNKNOWN, R_EQUAL, R_DIFF, TMP_BIT
from lojok.level import SPtr, mk_succ, mk_imax, is_equivalent, normalizes_to_zero, has_undef_param, undef_param, is_not_zero
from lojok.level import instantiate as level_instantiate
from lojok.level import instantiate_at as level_instantiate_at
from lojok.nat import (
    NAT_MAX_FAST, OP_ADD, OP_SUB, OP_MUL, OP_POW, OP_GCD, OP_MOD, OP_DIV, OP_BEQ, OP_BLE, OP_LAND,
    OP_LOR, OP_XOR, OP_SHL, OP_SHR, OP_SUCC, OP_BYTES, op_word, op_wide,
    lit_limbs, mk_nat_lit, nat_size_bytes, nat_small, nat_add, nat_sub, nat_mul, nat_pow, nat_gcd,
    nat_mod, nat_div, nat_cmp, nat_land, nat_lor, nat_xor, nat_shl, nat_shr,
    copy_limbs, same_limbs,
)
from lojok.store import (
    binds, is_binder, is_head, Node, Masks, Reps, LPARAM_INFO, SHARED_INFO, KIND_BITS, NEAR_INFO, NEAR, _LBR_SHIFT, MASK_WIDE, node_number, node_ptr, NODES_AT, KEYS_AT, KEYS_BYTES,
    L_PARAM, NONE, E_BVAR, E_SORT, E_CONST, E_APP, E_LAM, E_PI, E_LET, E_NAT, E_STR, E_BYTES, E_PROJ, LIST_HASH, fold, mix,
)

comptime TPtr = Pointer[TypeChecker, MutUntrackedOrigin]


@always_inline
def _kind(info: UInt32) -> UInt8:
    """The kind, which for a near variable has NEAR_INFO too: see _is_bvar."""
    return info.cast[DType.uint8]()


@always_inline
def _is_kind(e: UInt32, k: UInt8) -> Bool:
    """Whether node e has the kind k, compared in memory. After a look at the
    whole info, LLVM keeps that in a register, although mostly nothing else
    needs it."""
    return node_ptr().unsafe_offset(Int(e)).unsafe_bitcast[UInt8]()[] == k


@always_inline
def _is_bvar(k: UInt8) -> Bool:
    """Whether a kind from _kind is that of a variable, near or not."""
    comptime assert E_BVAR == 0
    return (k & UInt8(KIND_BITS)) == 0


@always_inline
def _info_near(info: UInt32) -> Bool:
    """_is_near for a node with this info."""
    comptime if not HAS512:
        return _kind(info) == E_BVAR
    return (info & NEAR_INFO) != 0


@always_inline
def _is_near(e: UInt32) -> Bool:
    """Whether node e is a variable that _env_near reads, as in _is_kind. The
    others need not be found fast."""
    comptime if not HAS512:
        return _is_kind(e, E_BVAR)
    return (node_ptr().unsafe_offset(Int(e)).unsafe_bitcast[UInt8]()[] & UInt8(NEAR_INFO)) != 0


@always_inline
def _is_shared(e: UInt32) -> Bool:
    """Whether node e has SHARED_INFO, as in _is_kind."""
    comptime assert SHARED_INFO >> 8 < 256
    return (node_ptr().unsafe_offset(Int(e)).unsafe_bitcast[UInt8]()[unsafe_offset=1] & UInt8(SHARED_INFO >> 8)) != 0


@always_inline
def _down(m: UInt64) -> UInt64:
    """A binder body's mask seen from outside: drop index 0, keep bit 63."""
    return (m >> 1) | (m & (UInt64(1) << 63))

comptime COUNTS = False
"""Count evaluations and unfoldings for LOJOK_FAST_PROF. Rebuild to change."""
comptime SMALL = get_defined_int["LOJOK_SMALL", 0]()
"""A test build with -D LOJOK_SMALL=N makes the lossy caches 2^N times smaller,
so that their entries meet; 13 is the most."""
comptime FORKED = 3
"""The same for each of the processes that check together, as they need memory
of their own for these caches: 2^FORKED times smaller when there are more than
four of them (see forked_less)."""

comptime V_SORT: UInt8 = 0
comptime V_PI: UInt8 = 1
comptime V_LAM: UInt8 = 2
comptime V_LOCAL: UInt8 = 3
comptime V_CONST: UInt8 = 4
comptime V_PROJ: UInt8 = 5
comptime V_NAT: UInt8 = 6
"""A number. Below 2^64 its halves are `a` and `b`, the low one first, and `c`
is 0. For a larger one `a` indexes the checker's pool and `b` and `c` are 1."""
comptime V_STR: UInt8 = 7
comptime V_BYTES: UInt8 = 8
"""A byte array literal; `a` indexes the store's string pool."""

# a memo entry meaning "computed, no result" (no unfolding)
comptime NOV: UInt32 = 0xFFFF_FFFE

# NRec.cls: a definition or theorem to unfold; anything whnf_core reduces
comptime NC_DELTA: UInt32 = 1
comptime SCOPE = 256
# see FastChecker.landings
comptime LANDING = 8
comptime MAX_LANDINGS = 15
# the steps a recomputation of --verify-fresh may take, without --verify-budget
comptime FRESH_STEPS = 10_000
comptime NC_CORE: UInt32 = 1 << 5
# an inductive type
comptime NC_TYPE: UInt32 = 2
# a constant that reduce_nat computes with
comptime NC_NAT: UInt32 = 4
# which one: its index in TypeChecker.nat_bin_ops, OP_SUCC, or OP_BYTES for
# the operations on byte arrays
comptime NC_OP: UInt32 = 8
# an abbreviation whose applications may be numbers or truth values, see
# _gives_nat
comptime NC_NUM: UInt32 = 8
# a constructor of the natural numbers; _head has it for literals too
comptime NC_LIT: UInt32 = 1 << 6
# a definition known to have no field_of
comptime NC_NO_FIELD: UInt32 = 16
# above these flags, how early lazy delta unfolds a definition: 0 for theorems
# and opaque definitions, 1 + the height for regular ones, the most for
# abbreviations. Of two sides the greater one unfolds, equal ones both do.
comptime NC_RANK: UInt32 = 12
comptime RANK_ABBREV: UInt32 = 0xF_FFFF

# an estimate of a number's bytes that is over any limit
comptime HUGE = UInt64(1) << 62

# what _fv_use computes again: first the functions that ask a cache themselves
comptime F_TRIM = 0
comptime F_REMAP = 1
comptime F_LEVEL = 2
comptime F_LEVELS = 3
comptime F_ZETA = 4
comptime F_ZETA_ENV = 5
comptime F_CONST_TYPE = 6
comptime F_CONST_PROOF = 7
comptime F_FIELD_PROOF = 8
comptime F_RELEVANCE = 9
comptime F_CMP_MASK = 10
comptime F_THUNK = 11
# then those that don't
comptime F_DIRECT = 12
comptime F_INST = 12
comptime F_BODY = 13
comptime F_RULE = 14
comptime F_MAJOR = 15
comptime F_PROJ_FN = 16

comptime ONLY: UInt64 = 0
comptime CHECK: UInt64 = 1

# a declaration that makes more values, or takes more steps, falls back
# a session has fewer than 2^25 values when it starts a declaration
comptime MAX_VALUES = (1 << 26) + (1 << 20)
comptime DECL_VALUES = 1 << 25
comptime DECL_STEPS = 1 << 26
# the steps between two looks at how much of the thread's stack is used. Half of
# it is left then, so a step may take 8 kB of it
comptime STACK_STEPS = 1 << 18
# steps a same-head argument comparison may take before both sides unfold
# instead; heads that are not regular definitions give up sooner
comptime PROBE_BUDGET = 16384
comptime CHEAP_PROBE_BUDGET = 1024
comptime PAST = 4
comptime PROJ_CHAIN = 32
# field_of leaves a constructor application under more lets than this to
# unfold: each field would make an environment with a slot for every let
comptime FIELD_LETS = 16


struct Past(TrivialRegisterPassable):
    """Applications a side was unfolded through, as value << 1 | side."""

    var at: SIMD[DType.uint32, PAST]
    var n: Int

    def __init__(out self):
        self.at = 0
        self.n = 0


# words of the spines in a session
comptime MAX_SPINE_WORDS = 1 << 29
# words of the large numbers in a session
comptime MAX_LIMBS = 1 << 31
# loaded nodes from which workers get all pages of their tables at once
comptime OWN_PAGES_NODES = 1 << 22
# argument words on the evaluation stack
comptime MAX_STACK = 61 << 20
# Where the large arrays start, in words of 4 bytes from places near the
# checker: the first index of the stack, and the first id of each kind of
# record after record 0, which is at such a place itself. So the arrays can be
# far away while the constants in their addresses stay below 2^31.
comptime FIRST_ARG = 1 << 26
comptime FIRST_VALUE = 5 << 25
comptime FIRST_CLO = 13 << 26
comptime FIRST_SPINE = 21 << 26
comptime FIRST_ENV = 15 << 27
comptime HAS512 = CompilationTarget.has_avx512f()
"""Whether the processor this is compiled for has AVX-512 (see
docs/m7-instructions.md)."""
comptime GATHERS = not HAS512 and CompilationTarget._has_feature["avx2"]() and CompilationTarget._has_feature["bmi2"]()
comptime Near = SIMD[DType.uint32, NEAR]
comptime VALS = 16
"""The values of an environment that its record holds."""
comptime Vals = SIMD[DType.uint32, VALS]
# byte shuffles in FastChecker.packs, which only processors without AVX-512
# need
comptime PACKS = 0 if HAS512 else 5 * 16
# zeta remembers for good which values lack a local (VRec.lacks) once a
# search for that local took more steps than this
comptime ZETA_LONG = 4096
# in zetatab: the value or environment does not contain the local
comptime LACKS = NONE - 1
# Terms that read variables 63 or more binders away are trimmed to exactly
# what they read only once a declaration took this many steps: it costs more
# than it saves where little is evaluated twice.
comptime WIDE_STEPS = 1 << 16
# from how many loose variables on a term is never trimmed so
comptime WIDE_VARS = 4096
# words of wide_bits after which the next declaration starts it anew
comptime WIDE_WORDS = 1 << 22
comptime MAX_RECS = (1 << 27) - (1 << 20)
comptime MAX_ENVS = 56 << 20
# environments of a session, less than what fits (see FastChecker._grow_envs)
comptime ENV_LIMIT = MAX_ENVS - (1 << 20)
# environments that end a session; one declaration may take as many again
comptime SESSION_ENVS = 24 << 20
comptime MAX_SUBS: UInt32 = 1 << 20

# What the processes of `-j N` share when they have one set of values
# (FastChecker with SH). The records and their tables are where each process
# has them anyway; the rest is here, at SH_AT: a page of counters (H_ below),
# then at multiples of 4 GB the suspended terms, for each local its name and
# its type, the table of the locals, the level substitutions and their table,
# the large numbers and their table, and at twice that the numbers' limbs.
comptime SH_AT = 1 << 43
comptime SH_BYTES = 14 << 32
comptime SH_LZS = SH_AT + (1 << 32)
comptime SH_L_NAME = SH_AT + (2 << 32)
comptime SH_L_TYPE = SH_AT + (3 << 32)
comptime SH_LTAB = SH_AT + (4 << 32)
comptime SH_U = SH_AT + (5 << 32)
comptime SH_NL = SH_AT + (6 << 32)
comptime SH_LIMBS = SH_AT + (8 << 32)
comptime SH_FACTS = SH_AT + (12 << 32)
"""Four words for each value, by half its number: FastChecker._fact."""
comptime SH_FORCED = SH_AT + (13 << 32)
"""A word for each suspended term, by a quarter of its number."""
comptime SH_LOCALS = 3 << 20
comptime SH_LTAB_MASK = (1 << 22) - 1
comptime SH_UTAB_MASK = (4 << 20) - 1
comptime SH_NATS = 1 << 22
comptime SH_NLTAB_MASK = 4 * SH_NATS - 1
# The counters, 8 bytes each. H_LOCK guards the substitutions and the large
# numbers, H_GATE the start of a session (see FastChecker._gate).
comptime H_LOCK = SH_AT
comptime H_GATE = SH_AT + 8
comptime H_SESSION = SH_AT + 16
"""The number of the session, which a process sleeps on until it changes."""
comptime H_WANT = SH_AT + 24
"""Not 0 once a process has seen that the session should end."""
comptime H_PARKED = SH_AT + 32
comptime H_ALIVE = SH_AT + 40
comptime H_VALS = SH_AT + 64
comptime H_SPS = SH_AT + 128
comptime H_CLOS = SH_AT + 192
comptime H_LZS = SH_AT + 256
comptime H_ENVS = SH_AT + 320
comptime H_LOCALS = SH_AT + 384
comptime H_SUBS = SH_AT + 448
comptime H_NATS = SH_AT + 456
comptime H_LIMBS = SH_AT + 464
# how many records each of the tables holds
comptime H_VTAB = SH_AT + 512
comptime H_CTAB = SH_AT + 576
comptime H_ZTAB = SH_AT + 640
comptime H_ETAB = SH_AT + 704
comptime H_GTAB = SH_AT + 768
# the locals that VRec.lacks is about: how many, and then the 16 of them
# how many parts of the tables have large pages, or are getting them
comptime H_LARGE = SH_AT + 48
comptime H_ZN = SH_AT + 1024
comptime H_ZXS = SH_AT + 1032
# What a process takes at a time for itself: records, words of spines, numbers
# of locals, and places in a table.
comptime SH_RECS = 1 << 10
comptime SH_WORDS = 1 << 14
comptime SH_NAMES = 64
comptime SH_PLACES = 1 << 10

# derived rules: a definition unfolded HOT times in a session gets a rule
comptime HOT = UInt32(get_defined_int["LOJOK_HOT", 32]())
"""A test build with -D LOJOK_HOT=1 derives a rule at the first unfolding."""
comptime H_NEVER: UInt32 = 0x7FFF_FFFF
comptime H_RULE: UInt32 = 0x8000_0000
comptime MAX_DERIVATIONS = 256
comptime DERIVE_BUDGET = 1 << 16
comptime MAX_ARITY = 16
comptime MAX_SPLITS = 3
comptime MAX_CTORS = 8
comptime MAX_NODES = 64
comptime TEMPLATE_NODES = 256
# words in the compiled leaves of a session's rules, and operations in one
comptime MAX_CODE = 1 << 26
comptime MAX_OPS = 1 << 12
# operations of a compiled leaf
comptime P_CONST: UInt32 = 0
comptime P_NAT: UInt32 = 1
comptime P_LOCAL: UInt32 = 2
comptime P_PROJ: UInt32 = 3
comptime P_ENV: UInt32 = 4
comptime P_CLO: UInt32 = 5
comptime P_PI: UInt32 = 6
comptime P_LAM: UInt32 = 7
# an operand is a value or environment, or P_REG | the number of a register
comptime P_REG: UInt32 = 0xC000_0000
comptime BLOCKER_DEPTH = 8
comptime N_MISS: UInt8 = 0
comptime N_LEAF: UInt8 = 1
comptime N_SPLIT: UInt8 = 2


def _room(bytes: Int) -> Int:
    """bytes and a gap that is larger than a FastChecker."""
    return bytes + (1 << 16)


def env_int(name: StringSlice, dflt: Int) -> Int:
    var s = String(getenv(String(name)))
    if s.byte_length() == 0:
        return dflt
    var n = 0
    for c in s.as_bytes():
        n = n * 10 + Int(c) - 48
    return n


def forked_less(processes: Int) -> Int:
    """The LESS of the FastChecker of each of that many processes that check
    together: 1 for two and 2 for up to four, so that their caches together
    take as much memory as those of a single process, and FORKED for more.
    LOJOK_X_LESS sets it, as scripts/pgo.sh does to train the smallest with
    four processes."""
    var less = 1
    while (1 << less) < processes and less < FORKED:
        less += 1
    return max(1, min(FORKED, env_int("LOJOK_X_LESS", less)))


@always_inline
def _mix(a: UInt64, b: UInt64) -> UInt64:
    var x = (a ^ (b * 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9
    return x ^ (x >> 31)


def _hash_limbs(p: Pointer[UInt64, _], n: Int) -> UInt64:
    """A hash of n words, four at a time."""
    var h = UInt64(n)
    var i = 0
    if n >= 8:
        # each step multiplies the low halves and adds the high ones
        comptime K = SIMD[DType.uint64, 4](0x9E3779B1, 0x85EBCA77, 0xC2B2AE3D, 0x27D4EB2F)
        var acc = SIMD[DType.uint64, 4](0)
        while i + 4 <= n:
            var x = acc ^ p.unsafe_offset(i).unsafe_load[width=4]()
            acc = (x & 0xFFFF_FFFF) * K + (x >> 32)
            i += 4
        for j in range(4):
            h = _mix(h, acc[j])
    while i < n:
        h = _mix(h, p[unsafe_offset=i])
        i += 1
    return h


@always_inline
def _h2(a: UInt64, b: UInt64) -> UInt64:
    """_hi for two words, in 32 bits and with fewer instructions."""
    comptime if CompilationTarget._has_feature["sse4.2"]():
        var h = inlined_assembly["crc32q $1, $0", UInt64, constraints="=r,r,0", has_side_effect=False](a, UInt64(0))
        return inlined_assembly["crc32q $1, $0", UInt64, constraints="=r,r,0", has_side_effect=False](b, h)
    else:
        return _hi(a, b) >> 32


comptime BOTH = 0
comptime LOW2 = 1
comptime LOW1 = 2
comptime PAIR = 3


@always_inline
def _hash[H: Int](a: UInt64, b: UInt64) -> UInt64:
    """_h2, or for a table where that spreads the keys well enough, one step
    that takes only the low half of b (LOW2) or of a (LOW1). PAIR is for keys
    that are both below 2^32. A key is always
    compared whole, so keys with the same hash only share a slot."""
    comptime if H == LOW2:
        return _crc(b, a)
    elif H == LOW1:
        return _crc(a, b)
    elif H == PAIR:
        return _pair_hash(UInt32(a & 0xFFFF_FFFF), UInt32(b & 0xFFFF_FFFF))
    else:
        return _h2(a, b)


@always_inline
def _crc(h: UInt64, x: UInt64) -> UInt64:
    """The 32-bit hash h with the word x added to it."""
    comptime if CompilationTarget._has_feature["sse4.2"]():
        return inlined_assembly["crc32q $1, $0", UInt64, constraints="=r,r,0", has_side_effect=False](x, h)
    else:
        return _hi(h, x) >> 32


@always_inline
def _type_key(e: UInt32, env: UInt32) -> UInt64:
    """inftab's first key. The environment is in the high half: callers have
    it there already, as part of the context of the caller's own key."""
    return (UInt64(env) << 32) | UInt64(e)


@always_inline
def _pair_hash(a: UInt32, b: UInt32) -> UInt64:
    """_h2 for two 32-bit words in two instructions. crc32 alone would only see
    their exclusive or."""
    comptime if CompilationTarget._has_feature["sse4.2"]():
        return UInt64(inlined_assembly["crc32l $1, $0", UInt32, constraints="=r,r,0", has_side_effect=False](b, a * 0x9E3779B1))
    else:
        return _h2(UInt64(a), UInt64(b))


@always_inline
def _shuffle(w: SIMD[DType.uint32, 4], to: SIMD[DType.uint8, 16]) -> SIMD[DType.uint32, 4]:
    return bitcast[DType.uint32, 4](llvm_intrinsic["llvm.x86.ssse3.pshuf.b.128", SIMD[DType.uint8, 16]](bitcast[DType.uint8, 16](w), to))


@always_inline
def _unknown(n: Int) -> Int:
    """n, about which LLVM knows nothing. It turns a test of n - 4 >= 0 into
    one of n >= 4 otherwise, which takes an instruction more."""
    return inlined_assembly["", Int, constraints="=r,0", has_side_effect=False](n)


@always_inline
def _unknown(v: SIMD[DType.uint32, 4]) -> SIMD[DType.uint32, 4]:
    """v, about which LLVM knows nothing. As long as it knows of zeros in it, it
    puts a word in with a load, a shuffle and more."""
    comptime if HAS512:
        return inlined_assembly["", SIMD[DType.uint32, 4], constraints="=v,0", has_side_effect=False](v)
    return v


@always_inline
def _hi(a: UInt64, b: UInt64) -> UInt64:
    """A hash whose high bits index the tables (the low bits of a product
    mix poorly)."""
    return (a ^ (b * 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9


@always_inline
def _equal4(a: SIMD[DType.uint32, 4], b: SIMD[DType.uint32, 4]) -> UInt64:
    """Bit i set when a and b agree in lane i. The bits above are not
    meant to be read."""
    comptime if CompilationTarget.is_x86():
        var m = a.eq(b).select(SIMD[DType.uint32, 4](0xFFFF_FFFF), SIMD[DType.uint32, 4](0))
        return UInt64(UInt32(llvm_intrinsic["llvm.x86.sse.movmsk.ps", Int32](bitcast[DType.float32, 4](m))))
    else:
        return UInt64(pack_bits[DType.uint8](a.eq(b).join(SIMD[DType.bool, 4](fill=False))))


@always_inline
def _differ(a: Vals, b: Vals, m: UInt64) -> Bool:
    """Whether a and b differ in one of the words in the low bits of m."""
    return (UInt64(pack_bits[DType.uint16](a.ne(b))) & m) != 0


@always_inline
def _shifted(v: Vals, x: UInt32) -> Vals:
    """x and then the words of v but the last."""
    comptime if HAS512:
        return inlined_assembly["valignd $$15, $2, $1, $0", Vals, constraints="=v,v,v", has_side_effect=False](v, Vals(x))
    else:
        return v.shift_right[1]() | Vals(0).insert[offset=0](SIMD[DType.uint32, 4](x, 0, 0, 0))


@always_inline
def _where(m: UInt64, a: Vals, b: Vals) -> Vals:
    """The words of a in the low bits of m, and the others of b."""
    comptime if HAS512:
        return inlined_assembly["vpblendmd $1, $2, ${0}{$3}", Vals, constraints="=v,v,v,^Yk", has_side_effect=False](a, b, UInt16(m & 0xFFFF))
    else:
        comptime BITS = Vals(1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768)
        return (Vals(UInt32(m & 0xFFFF)) & BITS).ne(0).select(a, b)


@always_inline
def _spread_to(m: UInt64, w: Vals, b: Vals) -> Vals:
    """The words of w, in order, in the low bits of m, and the others of b."""
    comptime if HAS512:
        return inlined_assembly["vpexpandd $1, ${0}{$2}", Vals, constraints="=v,v,^Yk,0", has_side_effect=False](w, UInt16(m & 0xFFFF), b)
    else:
        var r = b
        var g = m & 0xFFFF
        var i = 0
        while g != 0:
            r[Int(count_trailing_zeros(g))] = w[i]
            i += 1
            g &= g - 1
        return r


@always_inline
def _pdep(a: UInt64, to: UInt64) -> UInt64:
    """The low bits of a at the places of the bits of `to`."""
    return inlined_assembly["pdepq $2, $1, $0", UInt64, constraints="=r,r,r", has_side_effect=False](a, to)


@always_inline
def _below(n: Int) -> UInt64:
    """The lowest n bits, for n from 1 to 16."""
    return UInt64(0xFFFF) >> UInt64(16 - n)


comptime _AES_KEY = SIMD[DType.uint64, 8](
    0x243F6A8885A308D3, 0x13198A2E03707344, 0xA4093822299F31D0, 0x082EFA98EC4E6C89,
    0x452821E638D01377, 0xBE5466CF34E90C6C, 0xC0AC29B7C97C50DD, 0x3F84D5B5B5470917)


@always_inline
def _wide_hash(w: Near) -> UInt64:
    """32 bits to find an entry of a WCache by. Words 8 to 11, which few terms
    have enough variables for, count less than the others."""
    comptime if HAS512 and CompilationTarget._has_feature["vaes"]():
        var x = bitcast[DType.uint64, 8](w.slice[16]())
        # a round of AES spreads a byte over a word, and the next one over
        # four of them
        x = llvm_intrinsic["llvm.x86.aesni.aesenc.512", SIMD[DType.uint64, 8]](x, _AES_KEY)
        var y = llvm_intrinsic["llvm.x86.aesni.aesenc.256", SIMD[DType.uint64, 4]](x.slice[4](), x.slice[4, offset=4]())
        return UInt64(bitcast[DType.uint32, 4](llvm_intrinsic["llvm.x86.aesni.aesenc", SIMD[DType.uint64, 2]](y.slice[2, offset=2](), y.slice[2]()))[0])
    else:
        # without words 8 to 11
        var a = bitcast[DType.uint64, 2](w.slice[4]() ^ w.slice[4, offset=4]().shuffle[1, 2, 3, 0]() ^ w.slice[4, offset=12]())
        return _crc(_crc(0, a[0]), a[1])


@always_inline
def _vals_hash(w: Vals, rest: UInt32) -> UInt64:
    """32 bits for the key of FastChecker.gtab."""
    comptime if HAS512 and CompilationTarget._has_feature["vaes"]():
        var x = bitcast[DType.uint64, 8](w)
        x = llvm_intrinsic["llvm.x86.aesni.aesenc.512", SIMD[DType.uint64, 8]](x, _AES_KEY)
        var y = llvm_intrinsic["llvm.x86.aesni.aesenc.256", SIMD[DType.uint64, 4]](x.slice[4](), x.slice[4, offset=4]())
        var z = llvm_intrinsic["llvm.x86.aesni.aesenc", SIMD[DType.uint64, 2]](y.slice[2, offset=2](), y.slice[2]())
        # the last round leaves out some words, so one more
        z = llvm_intrinsic["llvm.x86.aesni.aesenc", SIMD[DType.uint64, 2]](z, z)
        return UInt64(bitcast[DType.uint32, 4](z)[0] ^ (rest * 0x9E3779B1))
    else:
        var x = bitcast[DType.uint64, 8](w)
        var h = _crc(UInt64(rest), x[0])
        comptime for i in range(1, 8):
            h = _crc(h, x[i])
        return h & 0xFFFF_FFFF


@always_inline
def _pair(p: Pointer[UInt32, MutUntrackedOrigin], i: Int) -> UInt64:
    """Words i and i + 1 of p."""
    return bitcast[DType.uint64, 1](p.unsafe_offset(i).unsafe_load[width=2]())


def _zmap(bytes: Int) -> Int:
    """Zeroed, lazily faulted memory: no user-space fill."""
    try:
        return reserve(bytes)
    except:
        print("resource: cannot reserve memory")
        exit(3)
        return 0


struct ZArr[T: TrivialRegisterPassable](Movable, Sized):
    """A fixed array of all-zero records in anonymous memory."""

    var p: Pointer[Self.T, MutUntrackedOrigin]
    var n: Int
    var keep: Bool
    """Whether zero() clears the memory in place (see keep_pages)."""

    def __init__(out self, n: Int):
        self.n = n
        self.keep = False
        self.p = Pointer[Self.T, MutUntrackedOrigin](unsafe_from_address=_zmap(n * size_of[Self.T]()))

    def __deinit__(deinit self):
        release(Int(self.p), self.n * size_of[Self.T]())

    def __len__(self) -> Int:
        return self.n

    @always_inline
    def unsafe_get(self, i: Int) -> ref[MutUntrackedOrigin] Self.T:
        return self.p[unsafe_offset=i]

    @always_inline
    def unsafe_set(self, i: Int, v: Self.T):
        self.p[unsafe_offset=i] = v

    def keep_pages(mut self):
        """For an array that is still all zero, of a checker that runs beside
        others: get its pages now, and keep them. A page that is first read
        and then written costs two faults, and the second one interrupts
        every CPU that runs a thread of this process."""
        self.keep = True
        populate(Int(self.p), self.n * size_of[Self.T]())

    @no_inline
    def zero(mut self):
        """All records zero again. A large array gets fresh memory, whose
        pages the system zeroes when they are first touched."""
        var bytes = self.n * size_of[Self.T]()
        if self.keep:
            unsafe_memset_zero(self.p, self.n)
            return
        if bytes > (1 << 16):
            release(Int(self.p), bytes)
            self.p = Pointer[Self.T, MutUntrackedOrigin](unsafe_from_address=_zmap(bytes))
            return
        var q = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=Int(self.p))
        for i in range(bytes):
            q[unsafe_offset=i] = 0


@always_inline
def _beside[T: TrivialRegisterPassable, S: AnyType](p: Pointer[S, _], off: Int) -> Pointer[T, MutUntrackedOrigin]:
    """The array that starts off bytes from p."""
    var q = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=Int(p))
    return q.unsafe_offset(off).unsafe_bitcast[T]()


struct Beside[T: TrivialRegisterPassable, OFF: Int](Movable):
    """A fixed array OFF bytes from this object's own address, so that an
    access needs no pointer from memory. It is only valid in a FastChecker
    that is in its region (see Region)."""

    var unused: UInt64

    def __init__(out self):
        self.unused = 0

    @always_inline
    def ptr(self) -> Pointer[Self.T, MutUntrackedOrigin]:
        return _beside[Self.T](Pointer(to=self), Self.OFF)

    @always_inline
    def unsafe_get(self, i: Int) -> ref[MutUntrackedOrigin] Self.T:
        return self.ptr()[unsafe_offset=i]

    @always_inline
    def unsafe_set(self, i: Int, v: Self.T):
        self.ptr()[unsafe_offset=i] = v


@always_inline
def _at_address(a: Int) -> Pointer[UInt32, MutUntrackedOrigin]:
    return Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=a)


@always_inline
def _rec_at[T: TrivialRegisterPassable](words: Pointer[UInt32, MutUntrackedOrigin], id: Int) -> ref[MutUntrackedOrigin] T:
    """The record that starts at word id."""
    return words.unsafe_offset(id).unsafe_bitcast[T]()[]


struct IdRecsBeside[T: TrivialRegisterPassable, OFF: Int, FIRST: Int](Movable, Sized):
    """IdRecs at a fixed place, like Beside. Record 0 is at OFF, and the ids of
    the others start at FIRST, which lets OFF be small while they are far."""

    comptime WORDS = size_of[Self.T]() // 4
    var end: Int

    def __init__(out self):
        self.end = Self.FIRST

    @always_inline
    def ptr(self) -> Pointer[UInt32, MutUntrackedOrigin]:
        return _beside[UInt32](Pointer(to=self), Self.OFF)

    @always_inline
    def __len__(self) -> Int:
        """The number of records without record 0."""
        return (self.end - Self.FIRST) // Self.WORDS

    @always_inline
    def longer(self, n: Int) -> Bool:
        """Whether there are more than n records, without a division."""
        return self.end - Self.FIRST > n * Self.WORDS

    @always_inline
    def unsafe_get(self, id: Int) -> ref[MutUntrackedOrigin] Self.T:
        return _rec_at[Self.T](self.ptr(), id)

    @always_inline
    def append(mut self, v: Self.T):
        self.unsafe_get(self.end) = v
        self.end += Self.WORDS

    def clear(mut self):
        self.end = Self.FIRST


struct IdRecs[T: TrivialRegisterPassable](Movable, Sized):
    """Recs whose records are named by where they start, in words of 32 bits:
    an address can hold an id times 4, so reaching a record takes one
    instruction, where a dense number takes two more to multiply it. The ids
    are the multiples of WORDS below `end`."""

    comptime WORDS = size_of[Self.T]() // 4
    var p: Pointer[UInt32, MutUntrackedOrigin]
    var end: Int
    var cap: Int
    """The number of records there is room for, or 0 if the memory is not
    its own."""

    def __init__(out self, cap: Int, at: Int = 0):
        """With `at`, the records are in memory that is there already."""
        self.cap = cap if at == 0 else 0
        self.end = 0
        self.p = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=_zmap(cap * size_of[Self.T]()) if at == 0 else at)

    def __deinit__(deinit self):
        if self.cap > 0:
            release(Int(self.p), self.cap * size_of[Self.T]())

    @always_inline
    def __len__(self) -> Int:
        return self.end // Self.WORDS

    @always_inline
    def unsafe_get(self, id: Int) -> ref[MutUntrackedOrigin] Self.T:
        return _rec_at[Self.T](self.p, id)

    @always_inline
    def append(mut self, v: Self.T):
        """Add a record; its id is the `end` before."""
        self.unsafe_get(self.end) = v
        self.end += Self.WORDS

    def clear(mut self):
        self.end = 0


struct Recs[T: TrivialRegisterPassable](Movable, Sized):
    """A growing array of records at a fixed address: the address range for
    `cap` records is reserved up front and faulted in as records are added,
    so appending neither checks a capacity nor moves anything. The caller
    keeps len() below cap."""

    var p: Pointer[Self.T, MutUntrackedOrigin]
    var n: Int
    var cap: Int

    def __init__(out self, cap: Int):
        self.cap = cap
        self.n = 0
        self.p = Pointer[Self.T, MutUntrackedOrigin](unsafe_from_address=_zmap(cap * size_of[Self.T]()))

    def __deinit__(deinit self):
        release(Int(self.p), self.cap * size_of[Self.T]())

    @always_inline
    def __len__(self) -> Int:
        return self.n

    @always_inline
    def unsafe_get(self, i: Int) -> ref[MutUntrackedOrigin] Self.T:
        return self.p[unsafe_offset=i]

    @always_inline
    def append(mut self, v: Self.T):
        self.p[unsafe_offset=self.n] = v
        self.n += 1

    def clear(mut self):
        self.n = 0

    def drop(mut self):
        """clear(), and give the memory back."""
        release_pages(Int(self.p), self.cap * size_of[Self.T]())
        self.n = 0


struct NRec(TrivialRegisterPassable):
    """What a session knows about a constant's name: its declaration and
    how applications of it reduce. Valid while gen is the session's."""

    var idx: UInt32
    var gen: UInt32
    var cls: UInt32
    var nlps: UInt32
    var no_proof: UInt16
    """1 + a number of arguments with which it is never a proof, or 0."""
    var mask_n: UInt16
    """The number of arguments that mask is for, or 0."""
    var pj: UInt32
    """What pjtab has for it, or NONE."""
    var mask: UInt64
    """cmp_mask for mask_n arguments."""

    def __init__(out self, idx: UInt32, gen: UInt32, cls: UInt32, nlps: UInt32):
        self.idx = idx
        self.gen = gen
        self.cls = cls
        self.nlps = nlps
        self.no_proof = 0
        self.mask_n = 0
        self.pj = NONE
        self.mask = 0


@fieldwise_init
struct ProjFn(TrivialRegisterPassable):
    """A definition fun x1 .. xk => xp.idx: k, p counted from 0, and the
    structure of the projection."""

    var k: UInt32
    var pos: UInt32
    var ind: UInt32
    var idx: UInt32


@fieldwise_init
struct FieldRec(TrivialRegisterPassable):
    """A definition whose value is `fun x1 .. xk => C a1 .. an` with C a
    constructor of structure `ind` that has np parameters. There may be lets
    before C: `lets` of them, the outermost at `first`."""

    var body: UInt32
    var first: UInt32
    var lets: UInt32
    var k: UInt32
    var n: UInt32
    var ind: UInt32
    var np: UInt32


# In the tables below a slot holds its value plus one, so an all-zero slot is
# empty: whatever its key says, its value reads as NONE. NONE itself is never
# stored.


@fieldwise_init
struct Slot(TrivialRegisterPassable):
    var k1: UInt64
    var k2: UInt64
    var val: UInt32


struct Tab[H: Int = BOTH](Movable):
    """Exact 128-bit keys to 32-bit values, open addressing. Each slot is
    one record, so a probe touches one cache line."""

    var slots: ZArr[Slot]
    var mask: Int
    var room: Int
    """How many more keys fit before the table grows."""

    def __init__(out self, log2: Int = 8):
        var n = 1 << log2
        self.slots = ZArr[Slot](n)
        self.mask = n - 1
        self.room = n // 2

    def reset(mut self):
        """Empty the table, keeping its capacity."""
        if self.room < (self.mask + 1) // 2:
            self.slots.zero()
            self.room = (self.mask + 1) // 2

    def count(self) -> Int:
        return (self.mask + 1) // 2 - self.room

    @always_inline
    def find(self, a: UInt64, b: UInt64) -> Int:
        """The slot that holds the key, or the empty one where it goes."""
        var i = Int(_hash[Self.H](a, b)) & self.mask
        while True:
            ref sl = self.slots.unsafe_get(i)
            if sl.val == 0 or (sl.k1 == a and sl.k2 == b):
                return i
            i = (i + 1) & self.mask

    @always_inline
    def val(self, i: Int) -> UInt32:
        return self.slots.unsafe_get(i).val - 1

    @always_inline
    def fill(mut self, i: Int, a: UInt64, b: UInt64, v: UInt32):
        """Store a new key in slot i, which find gave for it. No other key
        may have been stored since."""
        self.slots.unsafe_set(i, Slot(a, b, v + 1))
        self.room -= 1
        if self.room < 0:
            self._grow()

    @always_inline
    def get(self, a: UInt64, b: UInt64) -> UInt32:
        return self.val(self.find(a, b))

    @always_inline
    def put(mut self, a: UInt64, b: UInt64, v: UInt32):
        var i = self.find(a, b)
        if self.val(i) == NONE:
            self.fill(i, a, b, v)
        else:
            self.slots.unsafe_get(i).val = v + 1

    @no_inline
    def _grow(mut self):
        var n = (self.mask + 1) * 2
        var old = self.slots^
        self.slots = ZArr[Slot](n)
        self.slots.keep = old.keep
        self.mask = n - 1
        self.room += n // 4
        for j in range(len(old)):
            var o = old.unsafe_get(j)
            if o.val != 0:
                self.slots.unsafe_set(self.find(o.k1, o.k2), o)


@fieldwise_init
struct Slot1(TrivialRegisterPassable):
    var k: UInt64
    var val: UInt32


struct Tab1(Movable):
    """Tab with one 64-bit key: 16-byte slots, of which up to three quarters
    are used."""

    var slots: ZArr[Slot1]
    var mask: Int
    var room: Int
    """How many more keys fit before the table grows."""

    def __init__(out self, log2: Int = 8):
        var n = 1 << log2
        self.slots = ZArr[Slot1](n)
        self.mask = n - 1
        self.room = n // 4 * 3

    def reset(mut self):
        if self.room < (self.mask + 1) // 4 * 3:
            self.slots.zero()
            self.room = (self.mask + 1) // 4 * 3

    def count(self) -> Int:
        return (self.mask + 1) // 4 * 3 - self.room

    @always_inline
    def find(self, a: UInt64) -> Int:
        var i = Int(_crc(0, a)) & self.mask
        while True:
            ref sl = self.slots.unsafe_get(i)
            if sl.val == 0 or sl.k == a:
                return i
            i = (i + 1) & self.mask

    @always_inline
    def val(self, i: Int) -> UInt32:
        return self.slots.unsafe_get(i).val - 1

    @always_inline
    def fill(mut self, i: Int, a: UInt64, v: UInt32):
        self.slots.unsafe_set(i, Slot1(a, v + 1))
        self.room -= 1
        if self.room < 0:
            self._grow()

    @always_inline
    def get(self, a: UInt64) -> UInt32:
        return self.val(self.find(a))

    @always_inline
    def put(mut self, a: UInt64, v: UInt32):
        var i = self.find(a)
        if self.val(i) == NONE:
            self.fill(i, a, v)
        else:
            self.slots.unsafe_get(i).val = v + 1

    @no_inline
    def _grow(mut self):
        var n = (self.mask + 1) * 2
        var old = self.slots^
        self.slots = ZArr[Slot1](n)
        self.slots.keep = old.keep
        self.mask = n - 1
        self.room += n // 8 * 3
        for j in range(len(old)):
            var o = old.unsafe_get(j)
            if o.val != 0:
                self.slots.unsafe_set(self.find(o.k), o)


struct Slots[TAG: Int](Movable):
    """The words of a growing table with open addressing.

    The only checker of a process has its tables at fixed places: TAG is a bit
    that all indices of a table have, so that its memory starts at 8 << TAG and
    an access needs nothing but the index. As `mask` has the bit and a hash is
    below 2^32, the instruction that turns a hash into an index sets it. With
    TAG 0 the memory is anywhere."""

    comptime BIT = 1 << Self.TAG if Self.TAG != 0 else 0
    comptime MOST = 1 << 29
    """How many words fit in a fixed place. The records of a session, whose ids
    have 32 bits, need no more."""
    var own: ZArr[UInt64]
    var mask: Int

    def __init__(out self, n: Int):
        comptime assert Self.TAG == 0 or Self.TAG >= 32
        Self._check(n)
        self.own = ZArr[UInt64](n if Self.TAG == 0 else 1)
        self.mask = (n - 1) | Self.BIT

    @staticmethod
    def claim() raises:
        """Reserves the fixed place."""
        comptime if Self.TAG != 0:
            reserve_at(8 << Self.TAG, 8 * Self.MOST)

    @staticmethod
    def vacate():
        release_pages(8 << Self.TAG, 8 * Self.MOST)

    @staticmethod
    def share() raises:
        """Have the fixed place in memory that this process shares with those
        it starts by fork."""
        share_at(8 << Self.TAG, 8 * Self.MOST, True)

    @staticmethod
    def unshare() raises:
        """Undo share()."""
        unshare_at(8 << Self.TAG, 8 * Self.MOST)

    @staticmethod
    def clear():
        """Empty the shared place for all processes."""
        clear_shared(8 << Self.TAG, 8 * Self.MOST)

    @staticmethod
    def _check(n: Int):
        if Self.TAG != 0 and n > Self.MOST:
            print("resource: a table of the checker is too large")
            exit(3)

    @always_inline
    def size(self) -> Int:
        return (self.mask ^ Self.BIT) + 1

    @always_inline
    def index(self, h: UInt64) -> Int:
        """Where to look first for a hash below 2^32."""
        # with the complement, one instruction finds the slot and leaves h
        return ~Int(h) & self.mask

    @always_inline
    def after(self, i: Int) -> Int:
        return (i + 1) & self.mask

    @always_inline
    def at(self, i: Int) -> Pointer[UInt64, MutUntrackedOrigin]:
        comptime if Self.TAG != 0:
            return {unsafe_from_address = 8 * i}
        else:
            return self.own.p.unsafe_offset(i)

    @always_inline
    def place(self) -> Int:
        """The address of the first word."""
        return Int(self.at(Self.BIT))

    @always_inline
    def low(self, i: Int) -> ref[MutUntrackedOrigin] UInt32:
        return self.at(i).unsafe_bitcast[UInt32]()[]

    @always_inline
    def high(self, i: Int) -> ref[MutUntrackedOrigin] UInt32:
        return self.at(i).unsafe_bitcast[UInt32]()[unsafe_offset=1]

    @always_inline
    def index_of(self, address: Int) -> Int:
        """The index of the word at that address."""
        comptime if Self.TAG != 0:
            return address >> 3
        else:
            return (address - Int(self.own.p)) >> 3

    def zero(mut self):
        comptime if Self.TAG != 0:
            release_pages(8 << Self.TAG, 8 * self.size())
        else:
            self.own.zero()

    def keep_pages(mut self):
        comptime if Self.TAG == 0:
            self.own.keep_pages()

    def grow(mut self) -> ZArr[UInt64]:
        """Take twice as many words, all 0. Returns the words so far."""
        var n = self.size()
        var old = ZArr[UInt64](n if Self.TAG != 0 else 2 * n)
        comptime if Self.TAG != 0:
            Self._check(2 * n)
            unsafe_memcpy(dest=old.p, src=self.at(Self.BIT), count=n)
            self.zero()
        else:
            old.keep = self.own.keep
            swap(old, self.own)
        self.mask = (2 * n - 1) | Self.BIT
        return old^


struct Ids[TAG: Int = 0](Movable):
    """The records of one kind by their key, open addressing. A slot has the
    32-bit hash of a key and above it the number of the record, or is 0 when
    empty. The key is only in the record, so whoever looks a key up compares it
    there: a lookup starts at slot(h) and goes on with after(i) until it finds
    the record or an empty slot. Record 0 of every kind is a filler that has no
    key, so what an empty slot leads to is never taken for a match."""

    var slots: Slots[Self.TAG]
    var room: Int
    """How many more records fit before the table grows."""
    var eighths: Int
    """How much of the table is used before it grows."""

    def __init__(out self, log2: Int, eighths: Int = 4):
        self.slots = Slots[Self.TAG](1 << log2)
        self.eighths = eighths
        self.room = (1 << log2) // 8 * eighths

    def reset(mut self):
        """Empty the table, keeping its capacity."""
        if self.room < self.slots.size() // 8 * self.eighths:
            self.slots.zero()
            self.room = self.slots.size() // 8 * self.eighths

    @always_inline
    def slot(self, h: UInt64) -> Int:
        return self.slots.index(h)

    @always_inline
    def after(self, i: Int) -> Int:
        return self.slots.after(i)

    @always_inline
    def hash(self, i: Int) -> UInt32:
        return self.slots.low(i)

    @always_inline
    def id(self, i: Int) -> UInt32:
        return self.slots.high(i)

    @always_inline
    def fill(mut self, i: Int, h: UInt64, id: UInt32):
        """Store a new record in slot i, the empty one that its lookup ended
        at. No other record may have been stored since."""
        self.slots.low(i) = UInt32(h)
        self.slots.high(i) = id
        self.room -= 1
        if self.room < 0:
            self._grow()

    @no_inline
    def _grow(mut self):
        var old = self.slots.grow()
        self.room += self.slots.size() // 16 * self.eighths
        for j in range(len(old)):
            var w = old.unsafe_get(j)
            if w != 0:
                var i = self.slot(w & 0xFFFF_FFFF)
                while self.slots.at(i)[] != 0:
                    i = self.after(i)
                self.slots.at(i)[] = w


@fieldwise_init
struct PSlot(TrivialRegisterPassable):
    var k1: UInt64
    var k2: UInt64
    var env: UInt32
    var val: UInt32


struct PCache[OFF: Int, LOG2: Int](Movable):
    """A lossy cache from exact keys of 64 and 64 bits, for FastChecker.endtab.
    No environment stored is 0."""

    comptime PLACES = UInt64((8 << Self.LOG2) - 8)
    var slots: Beside[PSlot, Self.OFF]

    def __init__(out self):
        self.slots = {}

    @always_inline
    def index(self, a: UInt64, b: UInt64) -> Int:
        """The slot of a key: 8 times its number, for `at`."""
        return Int(_hash[LOW1](a, b) & Self.PLACES)

    @always_inline
    def at(self, i: Int) -> ref[MutUntrackedOrigin] PSlot:
        comptime assert size_of[PSlot]() == 24
        return self.slots.ptr().unsafe_bitcast[UInt8]().unsafe_offset(3 * i).unsafe_bitcast[PSlot]()[]


comptime W_READS = 12 if HAS512 else 4
"""How many values the key of a WCache has room for."""


@fieldwise_init
struct WKey(TrivialRegisterPassable):
    """The key of an entry of a WCache. With AVX-512 it is one vector, the
    entry with result 0, and the other two fields are not used."""

    var w: Near
    var k: UInt64
    var q: UInt32


struct WCache[OFF: Int, LOG2: Int, ALONE: Bool](Movable):
    """A direct-mapped, lossy cache of values and types of terms by the values
    of their variables: up to W_READS of them, in order, then 0s. The rest of
    the key is the first copy of the term, and 32 bits for a value or 64 for a
    type, for the substitution and the like. A term of more variables has the
    environment and the term in the place of the values, and its entry is found
    by the rest of the key alone. An empty place has no node.

    With AVX-512 an entry is 16 words: twelve values and then, for a value, the
    32 bits, the first copy, the result and 0, or for a type the 64 bits, the
    result and the first copy, which is never 0. So neither is taken for the
    other, and the first copy goes straight from memory to its place. Its low
    two bits, as of any node, are 01. An entry for a term of more variables has
    the second of them turned over.

    Otherwise it is eight words: four values, 64 bits, the result and the first
    copy. For a value, the 64 bits hold the first copy and the substitution,
    and the last word is 0. The first copy tells the number of variables."""

    comptime SIZE = 64 if HAS512 else 32
    comptime PLACES = UInt64((Self.SIZE << Self.LOG2) - Self.SIZE)
    comptime RESULT = 14 if HAS512 else 6
    var slots: Beside[UInt32, Self.OFF]

    def __init__(out self):
        self.slots = {}

    @always_inline
    def key[typed: Bool, few: Bool](self, reads: Near, q: UInt32, k2: UInt64) -> WKey:
        """The key for the term with the first copy q, for its type or its
        value. There are 0s from word W_READS of reads on."""
        comptime if HAS512:
            var x = q if few else q ^ 2
            var rest: SIMD[DType.uint32, 4]
            comptime if typed:
                rest = bitcast[DType.uint32, 4](SIMD[DType.uint64, 2](k2, 0))
                rest[3] = x
            else:
                rest = _unknown(SIMD[DType.uint32, 4](UInt32(k2 & 0xFFFF_FFFF), 0, 0, 0))
                rest[1] = x
            return WKey(reads.insert[offset=NEAR - 4](rest), 0, 0)
        elif typed:
            return WKey(reads, k2, q)
        else:
            return WKey(reads, UInt64(q) | (k2 << 32), 0)

    @always_inline
    def index[few: Bool](self, w: WKey) -> Int:
        """The byte at which the place of the entry w starts. Unless `few`,
        the variables do not choose it. The verify build lets the first copy
        alone choose it, so that entries that differ in anything else meet, and
        a part of the key that is not compared shows."""
        var a: SIMD[DType.uint64, 2]
        comptime if HAS512:
            a = bitcast[DType.uint64, 2](w.w.slice[4, offset=NEAR - 4]())
        else:
            a = SIMD[DType.uint64, 2](UInt64(w.q), w.k)
        comptime if Self.ALONE:
            comptime if HAS512:
                a[0] = (a[1] if a[1] >> 32 != 0 else a[0]) >> 32
            elif not HAS512:
                if a[0] == 0:
                    a[0] = a[1] & 0xFFFF_FFFF
            return Int(_crc(0, a[0] & ~3) & Self.PLACES)
        elif HAS512:
            comptime if few:
                return Int(_wide_hash(w.w) & Self.PLACES)
            else:
                return Int(_crc(_crc(0, a[0]), a[1]) & Self.PLACES)
        else:
            var h = _crc(0, w.k ^ (UInt64(w.q) << 32))
            comptime if few:
                var x = bitcast[DType.uint64, 2](w.w.slice[4]())
                h = _crc(_crc(h, x[0]), x[1])
            return Int(h & Self.PLACES)

    @always_inline
    def at(self, i: Int) -> Pointer[UInt32, MutUntrackedOrigin]:
        return self.slots.ptr().unsafe_bitcast[UInt8]().unsafe_offset(i).unsafe_bitcast[UInt32]()

    @always_inline
    def has[few: Bool](self, i: Int, w: WKey) -> Bool:
        """Whether the entry at i has the key w, or without `few` whether it is
        for the same term."""
        var p = self.at(i)
        comptime if HAS512:
            var x = p.unsafe_load[width=NEAR]()
            return (UInt32(pack_bits[DType.uint16](x.ne(w.w).slice[16]())) & UInt32(0xBFFF if few else 0xB000)) == 0
        else:
            if p.unsafe_offset(4).unsafe_bitcast[UInt64]()[] != w.k or p[unsafe_offset=7] != w.q:
                return False
            return not few or all(p.unsafe_load[width=NEAR]().eq(w.w))

    @always_inline
    def result(self, i: Int) -> UInt32:
        return self.at(i)[unsafe_offset=Self.RESULT]

    @always_inline
    def put(self, i: Int, w: WKey, r: UInt32):
        var p = self.at(i)
        p.unsafe_store(w.w)
        comptime if not HAS512:
            p.unsafe_offset(4).unsafe_bitcast[UInt64]()[] = w.k
            p[unsafe_offset=7] = w.q
        p[unsafe_offset=Self.RESULT] = r


struct Cache[OFF: Int, LOG2: Int, H: Int = BOTH, WIDE: Bool = False, TERMS: Bool = False](Movable):
    """A direct-mapped, lossy cache from exact keys of 64 and 32 bits, or with
    WIDE 64 and 64, to 32-bit values: one probe per lookup, a colliding entry
    is overwritten. Only results that can be recomputed go here. With TERMS a key
    has a node, a value or something else that is never 0, so an empty slot does
    not match it."""

    comptime K2 = DType.uint64 if Self.WIDE else DType.uint32
    comptime BYTES = 24 if Self.WIDE else 16
    comptime MORE = UInt32(0 if Self.TERMS else 1)
    var slots: Beside[UInt8, Self.OFF]
    """The first key, the second one, and the value, plus one unless the first
    key tells an empty slot."""

    def __init__(out self):
        self.slots = {}

    @always_inline
    def get(self, a: UInt64, b: Scalar[Self.K2]) -> UInt32:
        return self.get_at(self.index(a, b), a, b)

    @always_inline
    def put(mut self, a: UInt64, b: Scalar[Self.K2], v: UInt32):
        self.put_at(self.index(a, b), a, b, v)

    @always_inline
    def index(self, a: UInt64, b: Scalar[Self.K2]) -> Int:
        """Where the slot of a key starts, for get_at and put_at: its byte, or
        with WIDE a third of it, which an address can multiply by 3."""
        var h = _hash[Self.H](a, UInt64(b))
        comptime if Self.WIDE:
            return Int(h & UInt64((8 << Self.LOG2) - 8))
        else:
            return Int(h & UInt64((Self.BYTES << Self.LOG2) - Self.BYTES))

    @always_inline
    def _slot(self, i: Int) -> Pointer[UInt8, MutUntrackedOrigin]:
        return self.slots.ptr().unsafe_offset(3 * i if Self.WIDE else i)

    @always_inline
    def has_at(self, i: Int, a: UInt64, b: Scalar[Self.K2]) -> Bool:
        """Whether slot i has this key. Without TERMS it may be empty."""
        var p = self._slot(i)
        return p.unsafe_bitcast[UInt64]()[] == a and p.unsafe_offset(8).unsafe_bitcast[Scalar[Self.K2]]()[] == b

    @always_inline
    def value_at(self, i: Int) -> UInt32:
        return self._slot(i).unsafe_offset(8 + size_of[Scalar[Self.K2]]()).unsafe_bitcast[UInt32]()[] - Self.MORE

    @always_inline
    def get_at(self, i: Int, a: UInt64, b: Scalar[Self.K2]) -> UInt32:
        if self.has_at(i, a, b):
            return self.value_at(i)
        return NONE

    @always_inline
    def put_at(mut self, i: Int, a: UInt64, b: Scalar[Self.K2], v: UInt32):
        var p = self._slot(i)
        comptime if Self.WIDE:
            p.unsafe_bitcast[Slot]()[] = Slot(a, UInt64(b), v + Self.MORE)
        else:
            p.unsafe_bitcast[UInt64]()[] = a
            p.unsafe_offset(8).unsafe_bitcast[UInt32]()[] = UInt32(b)
            p.unsafe_offset(12).unsafe_bitcast[UInt32]()[] = v + Self.MORE


@fieldwise_init
struct VRec(TrivialRegisterPassable):
    """A value. _new_val writes it as vectors."""

    var a: UInt32
    var b: UInt32
    var c: UInt32
    var d: UInt32
    var k: UInt8
    var open: UInt8
    """Whether it contains a local: 0 not known yet, else 1 no, 2 yes."""
    var lacks: UInt16
    """Bit i set when it is known not to contain the local z_xs[i]."""
    var wc: UInt32
    var wh: UInt32
    var unf: UInt32
    var ty: UInt32
    var env: UInt32
    """The environment with only this value, or 0 if there is none yet."""

    @always_inline
    def ab(self) -> UInt64:
        """a, and b above it."""
        return UInt64(self.a) | (UInt64(self.b) << 32)

    @always_inline
    def cd(self) -> UInt64:
        return UInt64(self.c) | (UInt64(self.d) << 32)


@fieldwise_init
struct SpRec(TrivialRegisterPassable):
    """A spine: the number of its items, the high half of its hash, and the
    first constant application made with it, or 0. The items follow, with zeros
    up to a multiple of four."""

    comptime WORDS = 3
    comptime LEAST = Self.WORDS + 4
    """The words of the smallest spine with an item."""
    var n: UInt32
    var hash: UInt32
    var first: UInt32


@fieldwise_init
struct CRec(TrivialRegisterPassable):
    """A closure: environment, body, substitution << 1 | typed, and the first
    Pi or lambda made with it, or 0."""

    var env: UInt32
    var body: UInt32
    var st: UInt32
    var first: UInt32

    @always_inline
    def key(self) -> UInt64:
        return UInt64(self.env) | (UInt64(self.body) << 32)


@fieldwise_init
struct ZRec(TrivialRegisterPassable):
    """A suspended evaluation and its value once forced."""

    var env: UInt32
    var e: UInt32
    var sub: UInt32
    var val: UInt32

    @always_inline
    def key(self) -> UInt64:
        return UInt64(self.env) | (UInt64(self.e) << 32)


@fieldwise_init
struct ERec(TrivialRegisterPassable):
    """An environment: its last VALS values, the last one first, then NONE, and
    the environment of the values before them. FastChecker reads and writes
    these as vectors (_nears).

    There are two kinds. An environment with ENV_KNOWN is found through its
    values in gtab, so there is only one with these values, and closures have
    no others. `rest` is always one of them. The others come from adding a value
    to an environment (push) and live until something in them is trimmed."""

    var near: StaticTuple[UInt32, VALS]
    var rest: UInt32
    var size: UInt32
    """The size, and below it ENV_KNOWN and VRec.open's state."""
    var first: UInt32
    """The first environment made by adding a value to this one, or 0."""
    var clo: UInt32
    """With ENV_KNOWN the first closure with this environment, or 0. Otherwise,
    if the environment is in etab, the one that its first value was added to."""

    @always_inline
    def head(self) -> UInt32:
        return Pointer(to=self).unsafe_bitcast[UInt32]()[]


# the low bits of ERec.size; the size is above them
comptime ENV_FLAGS: UInt32 = 7
comptime ENV_KNOWN: UInt32 = 4
comptime ENV_SHIFT = 3
comptime ENV_ONE: UInt32 = 1 << ENV_SHIFT
comptime ENV_CLOSED: UInt32 = 1
comptime ENV_OPEN: UInt32 = 2
# how deep _vopen_slow follows a value
comptime OPEN_DEPTH = 10000


struct Fault(TrivialRegisterPassable):
    """What the engine's methods raise; FastChecker.why has the reason. It
    fits a register, unlike an Error, whose words every method that can
    raise would copy at each return."""

    var code: UInt32

    @always_inline
    def __init__(out self, code: UInt32):
        self.code = code


struct FastChecker[V: Bool, ONE: Bool, LESS: Int = 0, SH: Bool = False](Movable):
    """With ONE it is the only checker of its process, and its caches are 2^LESS
    times smaller than those of a program that is a single process. With SH
    that process is one of several whose checkers have their values, closures,
    environments and all else that these name in memory they share, so that
    what one of them finds out about a value serves the others (see
    docs/m6-parallel.md, "One set of values")."""
    comptime LEAPS = Self.ONE and not Self.V and CompilationTarget.is_x86()
    """A fault does not return through its callers. It goes straight to the
    method that catches it, one of those named _try_. So no call
    needs a test, and one can be the last thing that its caller does. The
    callers' own memory is not freed, but faults are rare."""
    comptime F = Never if Self.LEAPS else Fault

    # A checker lives in a region of its own (see place). Its caches are
    # below it and the evaluation stack and the environments above, each at a
    # fixed distance from the field that names it, and all but the last array
    # start less than 2 GB away: x86 reaches them without loading an address.
    comptime XS = (2 if Self.ONE else 0) - max(SMALL, Self.LESS)
    comptime EV_K2 = DType.uint64 if Self.V else DType.uint32
    comptime L_EVTAB = (21 if HAS512 else 22) + Self.XS + (1 if Self.ONE else 0)
    comptime O_EVTAB = 0 - _room((24 if Self.V else 16) << Self.L_EVTAB)
    comptime L_INFTAB = 21 + Self.XS + (1 if Self.ONE else 0)
    comptime O_INFTAB = Self.O_EVTAB - _room(24 << Self.L_INFTAB)
    comptime L_LVTAB = 16 + Self.XS
    comptime O_LVTAB = Self.O_INFTAB - _room(16 << Self.L_LVTAB)
    comptime L_LLTAB = 18 + Self.XS
    comptime O_LLTAB = Self.O_LVTAB - _room(16 << Self.L_LLTAB)
    comptime L_EQTAB = 20 + Self.XS
    comptime O_EQTAB = Self.O_LLTAB - _room(16 << Self.L_EQTAB)
    comptime L_FAILTAB = 18 + Self.XS
    comptime O_FAILTAB = Self.O_EQTAB - _room(16 << Self.L_FAILTAB)
    comptime L_DELTAB = 18 + Self.XS
    comptime O_DELTAB = Self.O_FAILTAB - _room(16 << Self.L_DELTAB)
    comptime L_CTYTAB = 19 + Self.XS
    comptime O_CTYTAB = Self.O_DELTAB - _room(16 << Self.L_CTYTAB)
    comptime L_RHSTAB = 16 + Self.XS
    comptime O_RHSTAB = Self.O_CTYTAB - _room(16 << Self.L_RHSTAB)
    comptime L_INSTTAB = 18 + Self.XS
    comptime O_INSTTAB = Self.O_RHSTAB - _room(16 << Self.L_INSTTAB)
    comptime L_CLTAB = 18 + Self.XS + (3 if Self.ONE else 0)
    comptime O_CLTAB = Self.O_INSTTAB - _room(16 << Self.L_CLTAB)
    comptime L_TRIMTAB = 16 + Self.XS
    comptime O_TRIMTAB = Self.O_CLTAB - _room(16 << Self.L_TRIMTAB)
    comptime L_WTAB = 20 + Self.XS + (1 if Self.ONE else 0)
    comptime O_WTAB = (Self.O_TRIMTAB - _room((64 if HAS512 else 32) << Self.L_WTAB)) & ~63
    comptime L_ZETATAB = 18 + Self.XS
    comptime O_ZETATAB = Self.O_WTAB - _room(16 << Self.L_ZETATAB)
    comptime L_PROJTAB = 16 + Self.XS
    comptime O_PROJTAB = Self.O_ZETATAB - _room(16 << Self.L_PROJTAB)
    comptime L_ENDTAB = 16 + Self.XS
    comptime O_ENDTAB = Self.O_PROJTAB - _room(24 << Self.L_ENDTAB)
    comptime L_LISTTAB = 14 + Self.XS
    comptime O_LISTTAB = Self.O_ENDTAB - _room(16 << Self.L_LISTTAB)
    comptime LOW = (-Self.O_LISTTAB + 4095) & ~4095
    comptime O_PACKS = 1 << 16
    comptime O_TAILS = Self.O_PACKS + _room(16 * PACKS)
    comptime O_STACK = Self.O_TAILS + _room(16 * 4)
    comptime O_VALS = Self.O_STACK + _room(0)
    comptime O_CLOS = Self.O_VALS + _room(0)
    comptime O_SPS = Self.O_CLOS + _room(0)
    comptime O_ENVS = Self.O_SPS + _room(0)
    comptime NEAR = Self.O_ENVS + _room(0)
    """The end of the small arrays and of the records 0."""
    comptime HIGH = Self.O_ENVS + 4 * FIRST_ENV + _room(size_of[ERec]() * MAX_ENVS)
    comptime BELOW = (Self.LOW + (1 << 21) - 1) & ~((1 << 21) - 1)
    comptime AT = Self.BELOW + (1 << 21)
    """Where the only checker of a process is."""
    comptime TAG = 33 if Self.ONE and CompilationTarget._has_feature["sse4.2"]() else 0
    """The first of the Slots.TAGs of its growing tables. Only crc32 gives
    hashes of 32 bits. The tables lie above all nodes; 34 would be the place of
    the input file (io.MappedFile)."""
    comptime TAG1 = 35 if Self.TAG != 0 else 0
    comptime TAG2 = 36 if Self.TAG != 0 else 0
    comptime TAG3 = 37 if Self.TAG != 0 else 0
    comptime TAG4 = 38 if Self.TAG != 0 else 0
    comptime TAG5 = 39 if Self.SH else 0

    var tc: TPtr
    var s: SPtr

    # values
    var vals: IdRecsBeside[VRec, Self.O_VALS, FIRST_VALUE]
    var vtab: Ids[Self.TAG]

    # spines: id 0 is empty
    var sps: IdRecsBeside[SpRec, Self.O_SPS, FIRST_SPINE]
    var sp_slots: Slots[Self.TAG3]
    """hash >> 32 << 32 | id, or 0 when empty."""
    var sp_full: Int
    """The last spine for which sp_slots has room."""
    var sp_tail: Beside[SIMD[DType.uint32, 4], Self.O_TAILS]
    """Masks for the first 1 to 4 items of a group."""

    # closures and lazies
    var clos: IdRecsBeside[CRec, Self.O_CLOS, FIRST_CLO]
    var ctab: Ids[Self.TAG1]
    var lzs: IdRecs[ZRec]
    var ztab: Ids[Self.TAG5]

    # environments: id 0 is empty
    var envs: IdRecsBeside[ERec, Self.O_ENVS, FIRST_ENV]
    var etab: Ids[Self.TAG2]
    """Environments by the one before a value was added, and the value."""
    var gtab: Ids[Self.TAG4]
    """Those with ENV_KNOWN by their values, but for those of one value."""

    # level substitutions: id 0 is the identity
    var u_poff: List[UInt32]
    var u_n: List[UInt32]
    var u_ll: List[UInt32]
    var utab: Tab[]

    var l_type: List[UInt32]
    var l_env: List[UInt32]
    """The first environment made after each local."""
    var z_xs: List[UInt32]
    """The locals that zeta took long to look for, at most 16. Values
    remember which of these they lack (VRec.lacks)."""
    var z_bit: UInt16
    """The bit in VRec.lacks of the local that zeta replaces, or 0."""
    var z_met: Bool
    """Whether zeta met the local since this was last cleared."""

    var evtab: Cache[Self.O_EVTAB, Self.L_EVTAB, LOW2, WIDE = Self.V, TERMS = True]
    var inftab: Cache[Self.O_INFTAB, Self.L_INFTAB, LOW2, WIDE = True, TERMS = True]
    var lvtab: Cache[Self.O_LVTAB, Self.L_LVTAB, BOTH, TERMS = True]
    var lltab: Cache[Self.O_LLTAB, Self.L_LLTAB, PAIR, TERMS = True]
    var listtab: Cache[Self.O_LISTTAB, Self.L_LISTTAB, BOTH]
    """Lists of one to three levels, by the levels in them, with NONE in the
    places that a shorter list leaves."""
    var eqtab: Cache[Self.O_EQTAB, Self.L_EQTAB, LOW2, TERMS = True]
    var failtab: Cache[Self.O_FAILTAB, Self.L_FAILTAB, LOW2, TERMS = True]
    """Failed comparisons, by declaration."""
    var decl_no: UInt32
    var deltab: Cache[Self.O_DELTAB, Self.L_DELTAB, BOTH]
    var ctytab: Cache[Self.O_CTYTAB, Self.L_CTYTAB, BOTH]
    var rhstab: Cache[Self.O_RHSTAB, Self.L_RHSTAB, BOTH]
    var insttab: Cache[Self.O_INSTTAB, Self.L_INSTTAB, BOTH, TERMS = True]
    var endtab: PCache[Self.O_ENDTAB, Self.L_ENDTAB]
    """Where a chain of projections ends, by structure and field: the
    function, and in env 1 + how many arguments it needs (proj_end)."""
    var projtab: Cache[Self.O_PROJTAB, Self.L_PROJTAB, LOW2, TERMS = True]
    """Fields read by reduce_proj without computing the whole structure."""

    var lists: List[List[UInt32]]
    var stack: Beside[UInt32, Self.O_STACK]
    var sp: Int
    """The address of the next free word of the stack."""
    var nl_off: List[UInt32]
    var nl_len: List[UInt32]
    var nl_hash: List[UInt64]
    var nl_items: Recs[UInt64]
    var nl_slots: List[UInt32]
    var nl_mask: Int
    var lpstab: Tab[]
    var lps_id: UInt64
    var lps_key: UInt64
    """lps_id in the high half, and its low bits at the top of the low half,
    the one that is hashed. A substitution and the mode are XORed in, so that
    different ones never make the same key."""
    var decl_start: Int
    var vlimit: Int
    var elimit: Int
    """FIRST_ENV + ENV_LIMIT * WORDS: in memory, because no comparison holds
    a constant this large."""
    var climit: Int
    var zlimit: Int
    """With SH a process takes records for itself, some at a time, and vlimit,
    elimit, sp_full and these two say where those it has end."""
    var l_next: Int
    var l_end: Int
    """The same for the numbers of locals."""
    var decl_left: Int
    """With SH, how many more times a declaration may take values."""
    var mark: UInt64
    """With SH, what this process puts above a fact that it writes into
    shared memory: the number of its run of the order of names, plus one, in
    the high half."""
    var limit: UInt64
    """mark + 2^32. A fact counts only if its word is below."""
    var session: UInt64
    """The H_SESSION that this checker's caches belong to."""
    var left: Int
    """step_trip minus the ticks so far."""
    var eager: Bool
    var reltab: Tab[]
    var names: Recs[NRec]
    var names_gen: UInt32
    var rel_masks: List[UInt64]
    var cltab: Cache[Self.O_CLTAB, Self.L_CLTAB, LOW2, TERMS = True]
    var scope: ZArr[UInt32]
    """The binder types of the first SCOPE enclosing scopes."""
    var depth: Int
    var in_probe: Bool
    var probe_end: Int
    """While in_probe: the step count at which the probe runs out."""
    var step_cap: Int
    """tick fails once steps() passes this: DECL_STEPS, or probe_end."""
    var step_trip: Int
    """The lower of step_cap and poll_at."""
    var poll_at: Int
    """The steps after which a tick next looks at the stack, and calls the
    TypeChecker's _slow_tick if its slow_tick is set."""
    var probe_hit: Bool
    var n_probe_out: Int
    var x_budget: Int
    var x_wide: Int
    """WIDE_STEPS, or 0 in the verify modes, or LOJOK_X_WIDE."""
    var x_cheap: Int
    var loaded: Int
    comptime masks = Masks()
    comptime reps = Reps()
    """Store.reps: the first node that a loaded node is a copy of."""
    var sup_lo: List[UInt64]
    var sup_lo_s: List[UInt64]
    var widetab: Tab[]
    """Where in wide_bits the variables start that a loaded node with a wide
    mask reads."""
    var wide_bits: List[UInt64]
    """Bit i % 64 of a node's word i // 64 is set when it reads variable i."""
    var sup_s: Tab[]
    var trimtab: Cache[Self.O_TRIMTAB, Self.L_TRIMTAB, LOW2, TERMS = True]
    var wtab: WCache[Self.O_WTAB, Self.L_WTAB, Self.V]
    var packs: Beside[SIMD[DType.uint8, 16], Self.O_PACKS]
    """For _reads: byte shuffles by c * 16 + m, which move the words in the
    mask m of a group to places c and up and clear the rest."""
    var zetatab: Cache[Self.O_ZETATAB, Self.L_ZETATAB, BOTH, TERMS = True]
    var x_session: Int
    var env_cap: Int
    var x_rules: Bool
    var fv_on: Bool
    var fv_depth: Int
    var fv_noproj: Bool
    var fv_epoch: UInt64
    """Inside a recomputation of --verify-fresh its number, else 0. It is
    part of the keys of evtab and inftab, so no earlier entry is found."""
    var fv_epochs: UInt64
    var fv_seen: Int
    var fv_declared: ZArr[UInt64]
    """Terms of this session that _fv_params looked at, each with its list of
    parameters. A later one takes the place of an earlier one."""
    var fv_name: UInt32
    var fv_redo: Bool
    """Whether the next hit that _fv_use sees is to be computed again."""
    var fv_locals: List[UInt32]
    """The locals of the enclosing binders, for _fv_enter."""
    var x_hash: UInt64
    """The bits of a record's hash that the verify build keeps
    (LOJOK_X_HASH)."""
    var trace: Bool
    var x_verify_rules: Bool
    var hot: Tab[]
    var deriving: Bool
    var derivations: Int
    var r_arity: List[UInt32]
    var r_root: List[UInt32]
    var n_kind: List[UInt8]
    var n_a: List[UInt32]
    var n_b: List[UInt32]
    var n_c: List[UInt32]
    var b_ctor: List[UInt32]
    var b_ls: List[UInt32]
    var b_nargs: List[UInt32]
    var b_node: List[UInt32]
    var ds_id: List[UInt32]
    var ds_local: List[UInt32]
    var ds_head: List[UInt32]
    var ds_k: List[UInt32]
    var ds_n: List[UInt32]
    var code: Recs[UInt32]
    """The compiled leaves of the rules: see compile_leaf."""
    var cp_key: List[UInt64]
    var cp_reg: List[UInt32]
    var n_derives: Int
    var n_derive_fails: Int
    var n_fires: Int
    var n_fire_misses: Int
    var n_rule_checks: Int
    var x_pi_first: Bool
    var v438: Bool
    """TypeChecker.v438."""
    var str_bytes: Bool
    """TypeChecker.str_bytes."""
    var fldtab: Tab1
    """By definition: 0, or 1 + its index in flds."""
    var flds: List[FieldRec]
    var pjtab: Tab1
    """By definition: 0, or 1 + its index in pjs."""
    var pjs: List[ProjFn]
    var mptab: Tab1
    """By recursor: whether its major premise is a proof (4.38 rules)."""
    var unittab: Tab1
    """is_unit_type by type (4.38 rules)."""
    var dummy: UInt32
    var accepts: Int
    var n_session_resets: Int
    var own_pages: Bool
    """Whether to call keep_pages: only for one of several workers, and for
    an input large enough to fill the tables."""
    var prof_ns: Int
    var prof_fd: Int
    var prof_buf: List[UInt64]
    var dc: List[Int]
    var dunf: Dict[UInt32, Int]
    var dunf2: Dict[UInt32, Int]
    var st: List[Int]
    var fallbacks: Int
    var word_cap: Int
    """How many spine items end a session."""
    var val_cap: Int
    var why: String
    """What the last Fault was about."""
    var given: Decl
    """The declaration of check_decl."""
    var sorts: List[UInt32]
    """The result of _pi_sorts."""
    var landings: List[Int]
    """With LEAPS: LANDING words for each method that catches faults and is
    running, as llvm.eh.sjlj.setjmp fills them, from word LANDING up."""
    var landing: Int
    """The address of the last one, or of word 0 if there is none."""

    @staticmethod
    def claim() raises:
        """Reserves the place of the only checker of a process. Something may
        be there already (see io.restart), so main does this first."""
        comptime assert Self.ONE
        reserve_at(Self.AT - Self.BELOW, Self.BELOW + Self.HIGH)
        comptime if Self.TAG != 0:
            Slots[Self.TAG].claim()
            Slots[Self.TAG1].claim()
            Slots[Self.TAG2].claim()
            Slots[Self.TAG3].claim()
            Slots[Self.TAG4].claim()

    @staticmethod
    def vacate():
        """Empty the place of the only checker for another one."""
        comptime assert Self.ONE
        release_pages(Self.AT - Self.BELOW, Self.BELOW + Self.HIGH)
        comptime if Self.TAG != 0:
            Slots[Self.TAG].vacate()
            Slots[Self.TAG1].vacate()
            Slots[Self.TAG2].vacate()
            Slots[Self.TAG3].vacate()
            Slots[Self.TAG4].vacate()

    def drop_arrays(mut self):
        """Give back the memory of the arrays that lie outside the checker's
        place, which vacate() does not reach. The checker is of no use then."""
        self.names.drop()
        self.code.drop()
        self.nl_items.drop()
        release_pages(Int(self.lzs.p), self.lzs.cap * size_of[ZRec]())

    @staticmethod
    def place(tc: TPtr, workers: Int = 1) -> Pointer[Self, MutUntrackedOrigin]:
        """A new checker in a region of its own, which is never given back.
        For the only checker of a process, claim() has reserved it."""
        comptime assert Self.AT + Self.NEAR < 1 << 31 and Self.AT + Self.HIGH <= NODES_AT
        # the large arrays from low to high; ENDS is more than the distance
        # between their places near the checker
        comptime ENDS = Self.NEAR // 4
        # the loader's keys lie where the only checker has its values
        comptime assert Self.AT + Self.NEAR <= KEYS_AT and KEYS_AT + KEYS_BYTES <= Self.AT + Self.HIGH
        comptime assert FIRST_ARG + MAX_STACK + ENDS <= FIRST_VALUE
        comptime assert FIRST_VALUE + MAX_VALUES * (size_of[VRec]() // 4) + ENDS <= FIRST_CLO
        # the words beside the values and the suspended terms (_fact, force)
        comptime assert 4 * FIRST_CLO <= 1 << 32 and 2 * MAX_RECS * (size_of[ZRec]() // 4) <= 1 << 32
        comptime assert size_of[VRec]() == 40 and size_of[ZRec]() == 16
        comptime assert FIRST_CLO + MAX_RECS * (size_of[CRec]() // 4) + ENDS <= FIRST_SPINE
        comptime assert size_of[SpRec]() == 4 * SpRec.WORDS
        comptime assert FIRST_SPINE + MAX_SPINE_WORDS + SpRec.LEAST + ENDS <= FIRST_ENV
        # no id looks like a register in the code of a rule
        comptime assert FIRST_ENV + MAX_ENVS * (size_of[ERec]() // 4) <= Int(P_REG)
        # _remap and _trim_wide make keys of ids that are not used
        comptime assert size_of[ERec]() // 4 > 4
        var start = Self.AT - Self.BELOW
        comptime if not Self.ONE:
            start = _zmap(Self.BELOW + Self.HIGH)
        var at = Self.named(start + Self.BELOW)
        at.unsafe_write(Self(tc, workers))
        at[]._set_shuffles()
        return at

    @staticmethod
    @always_inline
    def named(address: Int) -> Pointer[Self, MutUntrackedOrigin]:
        """The checker at that address. The only checker is always at AT: as
        the compiler sees that here, it needs no register for `self`."""
        return {unsafe_from_address = Self.AT if Self.ONE else address}

    def _set_shuffles(mut self):
        for i in range(PACKS):
            var to = i >> 4
            var bytes = SIMD[DType.uint8, 16](0x80)
            for j in range(4):
                if ((i >> j) & 1) != 0:
                    if to < 4:
                        for b in range(4):
                            bytes[to * 4 + b] = UInt8(j * 4 + b)
                    to += 1
            self.packs.unsafe_set(i, bytes)
        for i in range(4):
            for j in range(4):
                self.sp_tail.unsafe_get(i)[j] = 0xFFFF_FFFF if j <= i else 0

    def __init__(out self, tc: TPtr, workers: Int = 1):
        self.tc = tc
        # one checker gets 2^25-value sessions and caches four times the base
        # (the two busiest eight times); workers share that budget, so memory
        # does not grow with the thread count
        var wk = 0
        while (1 << wk) < workers:
            wk += 1
        self.x_session = env_int("LOJOK_X_SESSION", max(20, 25 - wk))
        # the big tables start at about the size a session of this input
        # reaches, so they are not rehashed while they grow
        var lg = 0
        self.loaded = min(tc[].s[].count, tc[].s[].num_reps)
        while (1 << lg) < node_number(self.loaded):
            lg += 1
        var tl = max(12, min(self.x_session + 1, lg + 2))
        # a worker's sessions hold a third as much for their number of values
        var less = 0 if Self.ONE else 1
        self.x_rules = String(getenv("LOJOK_X_RULES")) != "0"
        self.fv_on = False
        self.fv_depth = 0
        self.fv_noproj = False
        self.fv_epoch = 0
        self.fv_epochs = 0
        self.fv_seen = 0
        self.fv_declared = ZArr[UInt64](1 << 22 if Self.V else 1)
        self.fv_name = 0
        self.fv_redo = False
        self.fv_locals = List[UInt32]()
        # the low bits, which choose the slot
        var bits = env_int("LOJOK_X_HASH", 0)
        self.x_hash = ~UInt64(0) if bits <= 0 or bits > 32 else (UInt64(1) << UInt64(bits)) - 1
        self.trace = getenv("LOJOK_FAST_TRACE").byte_length() > 0
        self.x_verify_rules = getenv("LOJOK_FAST_VERIFY_RULES").byte_length() > 0
        self.hot = Tab[](10)
        self.deriving = False
        self.derivations = 0
        self.r_arity = List[UInt32]()
        self.r_root = List[UInt32]()
        self.n_kind = List[UInt8]()
        self.n_a = List[UInt32]()
        self.n_b = List[UInt32]()
        self.n_c = List[UInt32]()
        self.b_ctor = List[UInt32]()
        self.b_ls = List[UInt32]()
        self.b_nargs = List[UInt32]()
        self.b_node = List[UInt32]()
        self.ds_id = List[UInt32]()
        self.ds_local = List[UInt32]()
        self.ds_head = List[UInt32]()
        self.ds_k = List[UInt32]()
        self.ds_n = List[UInt32]()
        self.code = Recs[UInt32](MAX_CODE)
        self.cp_key = List[UInt64]()
        self.cp_reg = List[UInt32]()
        self.n_derives = 0
        self.n_derive_fails = 0
        self.n_fires = 0
        self.n_fire_misses = 0
        self.n_rule_checks = 0
        self.s = tc[].s
        self.vals = {}
        self.sps = {}
        var sl = tl - less
        comptime if Self.SH:
            # these tables cannot grow, and all processes must give them the
            # same sizes: those that a session of a single process ends with
            comptime assert Self.ONE and not Self.V and Self.TAG != 0
            self.x_session = env_int("LOJOK_X_SESSION", 25)
            tl = max(13, self.x_session)
            self.vtab = Ids[Self.TAG](tl - 1)
            self.sp_slots = Slots[Self.TAG3](2 << tl)
            self.ctab = Ids[Self.TAG1](tl - 2)
            self.ztab = Ids[Self.TAG5](tl - 6)
            self.etab = Ids[Self.TAG2](tl - 3)
            self.gtab = Ids[Self.TAG4](tl - 1)
        else:
            self.vtab = Ids[Self.TAG](tl - 2 - less)
            self.sp_slots = Slots[Self.TAG3](1 << sl)
            self.ctab = Ids[Self.TAG1](tl - 2 - less)
            self.ztab = Ids[Self.TAG5](tl - 6)
            self.etab = Ids[Self.TAG2](max(10, tl - 2), eighths=6)
            self.gtab = Ids[Self.TAG4](max(10, tl - 1), eighths=6)
        self.sp_full = 0
        self.sp_tail = {}
        self.clos = {}
        self.lzs = IdRecs[ZRec](MAX_RECS, SH_LZS if Self.SH else 0)
        self.envs = {}
        self.u_poff = List[UInt32]()
        self.u_n = List[UInt32]()
        self.u_ll = List[UInt32]()
        self.utab = Tab[](6)
        self.l_type = List[UInt32]()
        self.l_env = List[UInt32]()
        self.z_xs = List[UInt32]()
        self.z_bit = 0
        self.z_met = False
        self.evtab = {}
        self.inftab = {}
        self.lvtab = {}
        self.lltab = {}
        self.eqtab = {}
        self.failtab = {}
        self.decl_no = 0
        self.deltab = {}
        self.ctytab = {}
        self.rhstab = {}
        self.insttab = {}
        self.projtab = {}
        self.endtab = {}
        self.listtab = {}
        self.lists = List[List[UInt32]]()
        self.stack = {}
        self.sp = Int(self.stack.ptr().unsafe_offset(FIRST_ARG))
        self.nl_off = List[UInt32]()
        self.nl_len = List[UInt32]()
        self.nl_hash = List[UInt64]()
        self.nl_items = Recs[UInt64](MAX_LIMBS)
        self.nl_slots = List[UInt32](length=64, fill=NONE)
        self.nl_mask = 63
        self.lpstab = Tab[](6)
        self.lps_id = 0
        self.lps_key = 0
        self.decl_start = 0
        self.vlimit = FIRST_VALUE + DECL_VALUES * self.vals.WORDS
        self.elimit = FIRST_ENV + ENV_LIMIT * self.envs.WORDS
        self.climit = FIRST_CLO + MAX_RECS * self.clos.WORDS
        self.zlimit = MAX_RECS * self.lzs.WORDS
        self.l_next = 0
        self.l_end = 0
        self.decl_left = 0
        self.mark = 0
        self.limit = 0
        self.session = 0
        self.eager = False
        self.reltab = Tab[](8)
        self.names = Recs[NRec](1 << 32)
        self.names_gen = 0
        self.rel_masks = List[UInt64]()
        self.cltab = {}
        self.scope = ZArr[UInt32](SCOPE)
        self.depth = 0
        self.sup_lo = List[UInt64]()
        self.sup_lo_s = List[UInt64]()
        self.widetab = Tab[](10)
        self.wide_bits = List[UInt64]()
        self.in_probe = False
        self.probe_end = 0
        self.step_cap = DECL_STEPS
        self.step_trip = DECL_STEPS
        self.left = DECL_STEPS
        self.poll_at = STACK_STEPS
        self.probe_hit = False
        self.n_probe_out = 0
        self.x_wide = env_int("LOJOK_X_WIDE", 0 if Self.V else WIDE_STEPS)
        self.x_budget = PROBE_BUDGET
        self.x_cheap = CHEAP_PROBE_BUDGET
        var xb = String(getenv("LOJOK_X_BUDGET"))
        if xb.byte_length() > 0:
            self.x_budget = 0
            for c in xb.as_bytes():
                self.x_budget = self.x_budget * 10 + Int(c) - 48
        var xc = String(getenv("LOJOK_X_CHEAP"))
        if xc.byte_length() > 0:
            self.x_cheap = 0
            for c in xc.as_bytes():
                self.x_cheap = self.x_cheap * 10 + Int(c) - 48
        self.sup_s = Tab[](10)
        self.trimtab = {}
        self.wtab = {}
        self.packs = {}
        self.zetatab = {}
        self.v438 = tc[].v438
        self.str_bytes = tc[].str_bytes
        self.fldtab = Tab1(10)
        self.flds = List[FieldRec]()
        self.pjtab = Tab1(10)
        self.pjs = List[ProjFn]()
        self.mptab = Tab1(8)
        self.unittab = Tab1(8)
        self.x_pi_first = self.v438 or getenv("LOJOK_X_PIFIRST").byte_length() > 0
        self.dummy = NONE
        self.accepts = 0
        self.n_session_resets = 0
        self.own_pages = workers > 1 and node_number(self.loaded) >= OWN_PAGES_NODES
        var pe = String(getenv("LOJOK_FAST_PROF"))
        self.prof_fd = -1
        self.prof_buf = List[UInt64](length=16, fill=0)
        if getenv("LOJOK_FAST_PROF").byte_length() > 0:
            self.prof_buf[0] = UInt64(128) << 32
            self.prof_buf[1] = 1
            self.prof_buf[5] = (UInt64(1) << 5) | (UInt64(1) << 6)
            self.prof_fd = syscall(Sys.PERF_EVENT_OPEN, Int(self.prof_buf.unsafe_ptr()), 0, -1, -1)
        self.dc = List[Int](length=16, fill=0)
        self.dunf = Dict[UInt32, Int]()
        self.dunf2 = Dict[UInt32, Int]()
        self.prof_ns = 0
        for c in pe.as_bytes():
            if c >= 48 and c <= 57:
                self.prof_ns = self.prof_ns * 10 + Int(c) - 48
        self.st = List[Int](length=16, fill=0)
        self.fallbacks = 0
        self.why = String()
        self.given = Decl.blank(D_AXIOM, 0)
        self.sorts = List[UInt32](capacity=16)
        self.landings = List[Int](length=LANDING * (MAX_LANDINGS + 1), fill=0)
        self.landing = Int(self.landings.unsafe_ptr())
        var item_cap = env_int("LOJOK_X_ITEMS", 6 if Self.ONE else 2) << (self.x_session - 1)
        self.val_cap = (1 << self.x_session) - (1 << self.x_session) // env_int("LOJOK_X_VSLACK", 32)
        # sessions of more items than usual need more of the others too
        self.val_cap = max(self.val_cap, item_cap // 3)
        self.env_cap = max(SESSION_ENVS, item_cap // 10 * 3)
        # nearly all spines are of the smallest size
        self.word_cap = min(item_cap // 4 * SpRec.LEAST, MAX_SPINE_WORDS // 2)
        self._set_sp_full()

    # ------------------------------------------------------------------
    # per-declaration state

    # ------------------------------------------------------------------
    # one set of values for several processes (SH)

    @staticmethod
    def _shared_from() -> Int:
        """The first byte of this checker's place that the processes share,
        from the first values on. It begins 2 MB, for lojok.io.collapse."""
        return (Int(Self.named(0)[].vals.ptr().unsafe_offset(FIRST_VALUE)) + (1 << 21) - 1) & ~((1 << 21) - 1)

    @staticmethod
    def share(processes: Int) raises:
        """Put what that many processes are to share into memory that this
        one shares with those it starts by fork, and begin their first
        session. The place of the only checker must be vacant."""
        comptime assert Self.SH
        var start = Self._shared_from()
        # a fact is one word that is read and written in one step (_fact)
        comptime assert FIRST_VALUE % 2 == 0
        if (Int(Self.named(0)[].vals.ptr()) & 7) != 0:
            raise Error("internal: the values are not aligned")
        share_at(start, Self.AT + Self.HIGH - start, True)
        Slots[Self.TAG].share()
        Slots[Self.TAG1].share()
        Slots[Self.TAG2].share()
        Slots[Self.TAG3].share()
        Slots[Self.TAG4].share()
        share_at(8 << Self.TAG5, 8 * Slots[Self.TAG5].MOST, False)
        share_at(SH_AT, SH_BYTES, False)
        u64_at(H_ALIVE)[] = UInt64(processes)
        Self._renew()

    @staticmethod
    def unshare():
        """After share() did not come to its end: the place of the only
        checker is vacant again, in memory of this process alone. Processes
        that kept some of it shared would write over each other's values, so
        without that memory the program ends."""
        comptime assert Self.SH
        try:
            var start = Self._shared_from()
            unshare_at(start, Self.AT + Self.HIGH - start)
            Slots[Self.TAG].unshare()
            Slots[Self.TAG1].unshare()
            Slots[Self.TAG2].unshare()
            Slots[Self.TAG3].unshare()
            Slots[Self.TAG4].unshare()
        except:
            print("resource: cannot reserve memory")
            exit(3)

    @staticmethod
    def _renew():
        """Empty all that the processes share, and begin a session: what
        begin_session does to the records, but for those with number 0, which
        every process has for itself. No other process may be at work."""
        var me = Self.named(0)
        var start = Self._shared_from()
        clear_shared(start, ((Self.AT + Self.HIGH) & ~4095) - start)
        Slots[Self.TAG].clear()
        Slots[Self.TAG1].clear()
        Slots[Self.TAG2].clear()
        Slots[Self.TAG3].clear()
        Slots[Self.TAG4].clear()
        Slots[Self.TAG5].clear()
        clear_shared(SH_AT + (1 << 32), SH_BYTES - (1 << 32))
        me[].envs.unsafe_get(FIRST_ENV) = ERec(StaticTuple[UInt32, VALS](fill=NONE), 0, 0, 0, 0)
        me[].clos.unsafe_get(FIRST_CLO) = CRec(NONE, NONE, NONE, 0)
        Pointer[ZRec, MutUntrackedOrigin](unsafe_from_address=SH_LZS)[] = ZRec(NONE, NONE, NONE, NONE)
        # the first values would lie before the first shared page
        var before = (start - Int(me[].vals.ptr().unsafe_offset(FIRST_VALUE)) + size_of[VRec]() - 1) // size_of[VRec]()
        u64_at(H_VALS)[] = UInt64(FIRST_VALUE + before * (size_of[VRec]() // 4))
        u64_at(H_SPS)[] = UInt64(FIRST_SPINE)
        u64_at(H_CLOS)[] = UInt64(FIRST_CLO + size_of[CRec]() // 4)
        u64_at(H_LZS)[] = UInt64(size_of[ZRec]() // 4)
        u64_at(H_ENVS)[] = UInt64(FIRST_ENV + size_of[ERec]() // 4)
        u64_at(H_LOCALS)[] = 0
        # substitution 0 is the identity
        u64_at(H_SUBS)[] = 1
        u64_at(H_NATS)[] = 0
        u64_at(H_LIMBS)[] = 0
        u64_at(H_VTAB)[] = 0
        u64_at(H_CTAB)[] = 0
        u64_at(H_ZTAB)[] = 0
        u64_at(H_ETAB)[] = 0
        u64_at(H_GTAB)[] = 0
        u64_at(H_ZN)[] = 0
        u64_at(H_LARGE)[] = 0
        Self._large_first(start)
        Self._large_first(Int(u64_at(SH_FACTS).unsafe_offset(Int((UInt64(FIRST_VALUE) * 0xCCCC_CCCD) >> 34))))
        Self._large_first(Int(me[].sps.ptr().unsafe_offset(FIRST_SPINE)))
        Self._large_first(Int(me[].clos.ptr().unsafe_offset(FIRST_CLO)))
        Self._large_first(Int(me[].envs.ptr().unsafe_offset(FIRST_ENV)))
        Self._large_first(SH_LZS)
        Self._large_first(SH_FORCED)
        u64_at(H_PARKED)[] = 0
        Atomic[UInt64].store(u64_at(H_WANT), 0)
        _ = Atomic[UInt64].fetch_add(u64_at(H_SESSION), 1)

    @no_inline
    def _gate(mut self) raises Self.F:
        """With SH, between two declarations: begin a session together with
        the other processes. It is this process's first one, or the session
        is to end because its records are many (H_WANT). Then all values must
        be gone for everyone at once: each process waits here until all that
        still check have come, and the last one empties what they share."""
        lock(H_GATE)
        if Atomic[UInt64].load(u64_at(H_WANT)) != 0:
            var parked = u64_at(H_PARKED)[] + 1
            if parked >= u64_at(H_ALIVE)[]:
                if self.tc[].fast_log:
                    self.report()
                Self._renew()
                unlock(H_GATE)
                wake(H_SESSION, 1 << 30)
            else:
                u64_at(H_PARKED)[] = parked
                var now = Atomic[UInt32].load(Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=H_SESSION))
                unlock(H_GATE)
                while Atomic[UInt32].load(Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=H_SESSION)) == now:
                    sleep_while(H_SESSION, now)
        else:
            unlock(H_GATE)
        self.session = Atomic[UInt64].load(u64_at(H_SESSION))
        self.begin_session()

    @staticmethod
    def retire():
        """With SH: this process checks no more. If all the others wait for
        a new session, it begins."""
        lock(H_GATE)
        var alive = u64_at(H_ALIVE)[] - 1
        u64_at(H_ALIVE)[] = alive
        var renew = alive > 0 and Atomic[UInt64].load(u64_at(H_WANT)) != 0 and u64_at(H_PARKED)[] >= alive
        if renew:
            Self._renew()
        unlock(H_GATE)
        if renew:
            wake(H_SESSION, 1 << 30)

    def _own_records(mut self):
        """With SH, begin_session for the records: this process has none of
        its own yet, and the records 0."""
        self.vals.end = FIRST_VALUE
        self.vlimit = FIRST_VALUE
        self.decl_left = DECL_VALUES // SH_RECS
        self.vals.unsafe_get(0) = VRec(NONE, NONE, NONE, NONE, 0xFF, 0, 0, 0, 0, 0, 0, 0) if Self.SH else VRec(NONE, NONE, NONE, NONE, 0xFF, 0, 0, NONE, NONE, NONE, NONE, 0)
        self.vtab.room = 0
        self.sps.end = FIRST_SPINE
        self.sp_full = FIRST_SPINE - 1
        self.sps.unsafe_get(0) = SpRec(0, 0, 0)
        self.clos.end = FIRST_CLO
        self.climit = FIRST_CLO
        self.clos.unsafe_get(0) = CRec(NONE, NONE, NONE, NONE)
        self.ctab.room = 0
        self.lzs.end = 0
        self.zlimit = 0
        self.ztab.room = 0
        self.envs.end = FIRST_ENV
        self.elimit = FIRST_ENV
        self.envs.unsafe_get(0) = ERec(StaticTuple[UInt32, VALS](fill=NONE), 0, ENV_KNOWN, FIRST_ENV, FIRST_CLO)
        self.etab.room = 0
        self.gtab.room = 0
        self.utab.reset()
        self.l_next = 0
        self.l_end = 0

    def begin_session(mut self) raises Self.F:
        """Drop every value and cache: a new session."""
        if self.own_pages and self.n_session_resets == 0:
            self.keep_pages()
        comptime if Self.SH:
            self._own_records()
        else:
            self.vals.clear()
            self.vals.unsafe_get(0) = VRec(NONE, NONE, NONE, NONE, 0xFF, 0, 0, 0, 0, 0, 0, 0) if Self.SH else VRec(NONE, NONE, NONE, NONE, 0xFF, 0, 0, NONE, NONE, NONE, NONE, 0)
            self.vtab.reset()
            self.sps.clear()
            self.sp_slots.zero()
            self.sps.unsafe_get(0) = SpRec(0, 0, 0)
            self.clos.clear()
            self.clos.unsafe_get(0) = CRec(NONE, NONE, NONE, NONE)
            self.ctab.reset()
            self.lzs.clear()
            self.lzs.append(ZRec(NONE, NONE, NONE, NONE))
            self.ztab.reset()
            self.envs.clear()
            self.etab.reset()
            self.gtab.reset()
            self.envs.unsafe_get(0) = ERec(StaticTuple[UInt32, VALS](fill=NONE), 0, ENV_KNOWN, FIRST_ENV, FIRST_CLO)
            # a filler that no value leads to: what extends the empty environment
            # is found through the value
            self.envs.append(ERec(StaticTuple[UInt32, VALS](fill=NONE), 0, 0, 0, 0))
            self.clos.append(CRec(NONE, NONE, NONE, 0))
            self.u_poff.clear()
            self.u_n.clear()
            self.u_ll.clear()
            self.utab.reset()
            self.u_poff.append(0)
            self.u_n.append(0)
            self.u_ll.append(0)
            self.l_type.clear()
            self.l_env.clear()
        self.z_xs.clear()
        var caches = Int(Pointer(to=self)) - Self.LOW
        if self.own_pages:
            if self.n_session_resets > 0:
                unsafe_memset_zero(Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=caches), Self.LOW)
        else:
            release_pages(caches, Self.LOW)
        self.fldtab.reset()
        self.flds.clear()
        self.pjtab.reset()
        self.pjs.clear()
        self.lpstab.reset()
        comptime if Self.V:
            self.fv_declared.zero()
        self.reltab.reset()
        self.names_gen += 1
        self.rel_masks.clear()
        comptime if not Self.SH:
            self.nl_off.clear()
            self.nl_len.clear()
            self.nl_hash.clear()
            self.nl_items.drop()
            self.nl_slots = List[UInt32](length=64, fill=NONE)
            self.nl_mask = 63
        self.dummy = self.mk(V_CONST, self.tc[].n_dontcare, 0, 0, 0)
        self.hot.reset()
        self.mptab.reset()
        self.unittab.reset()
        self.code.clear()
        self.r_arity.clear()
        self.r_root.clear()
        self.n_kind.clear()
        self.n_a.clear()
        self.n_b.clear()
        self.n_c.clear()
        self.b_ctor.clear()
        self.b_ls.clear()
        self.b_nargs.clear()
        self.b_node.clear()
        self.n_session_resets += 1

    def keep_pages(mut self):
        """ZArr.keep_pages for the caches and for the large tables that every
        session fills."""
        populate(Int(Pointer(to=self)) - Self.LOW, Self.LOW)
        self.vtab.slots.keep_pages()
        self.sp_slots.keep_pages()
        self.ctab.slots.keep_pages()
        self.ztab.slots.keep_pages()
        self.etab.slots.keep_pages()
        self.gtab.slots.keep_pages()

    def begin(mut self, d: Decl) raises Self.F:
        """Start a declaration. Values and caches persist across the
        declarations of a session (see docs/m7-instructions.md); the session
        starts again once it holds about 2^x_session values (LOJOK_X_SESSION)
        or word_cap words of spines (LOJOK_X_ITEMS), or env_cap environments."""
        comptime if Self.SH:
            if self.session != u64_at(H_SESSION)[] or u64_at(H_WANT)[] != 0:
                self._gate()
                self._large_tables()
        else:
            if not self.vals.longer(0) or self.vals.longer(self.val_cap) or len(self.u_poff) > Int(MAX_SUBS) // 2 or self.sps.end - FIRST_SPINE > self.word_cap or self.envs.longer(self.env_cap):
                if self.prof_fd >= 0:
                    var i0 = self._instr()
                    self.begin_session()
                    print("session", self._instr() - i0)
                else:
                    self.begin_session()
        # entries of earlier declarations have another key and stay until
        # they take up half of the room
        if self.sup_s.count() * 4 > self.sup_s.mask:
            self.sup_s.reset()
            self.sup_lo_s.clear()
        if len(self.wide_bits) > WIDE_WORDS:
            self.widetab.reset()
            self.wide_bits.clear()
        self.derivations = 0
        self.fv_on = self.tc[].verify
        self.fv_depth = 0
        self.fv_noproj = False
        self.fv_epoch = 0
        self.fv_redo = False
        self.fv_name = d.name
        self.decl_no += 1
        self.sp = Int(self.stack.ptr().unsafe_offset(FIRST_ARG))
        self.depth = 0
        self.left = self.step_trip
        self.poll_at = 0 if self.tc[].slow_tick else STACK_STEPS
        self._set_probe(False, 0)
        self.eager = False
        comptime if Self.SH:
            self.decl_left = DECL_VALUES // SH_RECS
        else:
            self.decl_start = self.vals.end
            self.vlimit = min(FIRST_VALUE + MAX_VALUES * self.vals.WORDS, self.decl_start + DECL_VALUES * self.vals.WORDS)
        self.lps_id = self.param_set(d)
        self.lps_key = (self.lps_id << 32) | ((self.lps_id & 0x7FF) << 21)

    @no_inline
    def _instr(mut self) -> Int:
        if self.prof_fd < 0:
            return Int(perf_counter_ns())
        _ = syscall(Sys.READ, self.prof_fd, Int(self.prof_buf.unsafe_ptr()), 8)
        return Int(self.prof_buf[0])

    @no_inline
    def _dbg_eval(mut self, e: UInt32, en: UInt32):
        self.dc[4] += 1
        if en == 0:
            self.dc[10] += 1
        var c = self.dunf2.get(e, 0)
        if c == 0:
            self.dc[11] += 1
        self.dunf2[e] = c + 1

    @no_inline
    def _dbg_unfold(mut self, i: UInt32):
        self.dc[3] += 1
        self.dunf[i] = self.dunf.get(i, 0) + 1

    def report(self):
        print("fast eval hits closed/open", self.st[0], self.st[1], "misses", self.st[2], self.st[3])
        print("fast infer hits closed/open", self.st[4], self.st[5], "misses", self.st[6], self.st[7])
        comptime if Self.SH:
            print("fast shared values", (Int(u64_at(H_VALS)[]) - FIRST_VALUE) // self.vals.WORDS, "spine words", Int(u64_at(H_SPS)[]) - FIRST_SPINE, "closures", (Int(u64_at(H_CLOS)[]) - FIRST_CLO) // self.clos.WORDS, "thunks", Int(u64_at(H_LZS)[]) // self.lzs.WORDS, "envs", (Int(u64_at(H_ENVS)[]) - FIRST_ENV) // self.envs.WORDS, "locals", u64_at(H_LOCALS)[], "subs", u64_at(H_SUBS)[], "numbers", u64_at(H_NATS)[], "session", u64_at(H_SESSION)[])
            print("fast shared tables vtab", u64_at(H_VTAB)[], "of", self.vtab.slots.size(), "ctab", u64_at(H_CTAB)[], "of", self.ctab.slots.size(), "ztab", u64_at(H_ZTAB)[], "of", self.ztab.slots.size(), "etab", u64_at(H_ETAB)[], "of", self.etab.slots.size(), "gtab", u64_at(H_GTAB)[], "of", self.gtab.slots.size(), "sp_slots", self.sp_slots.size())
        print("fast values", len(self.vals), "sessions", self.n_session_resets, "probes out", self.n_probe_out)
        print("fast tables vtab", self.vtab.slots.size(), "ctab", self.ctab.slots.size(), "ztab", self.ztab.slots.size(), "etab", self.etab.slots.size(), "room", self.etab.room, "gtab", self.gtab.slots.size(), "room", self.gtab.room, "envs", len(self.envs), "utab", self.utab.mask + 1, "sp_slots", self.sp_slots.size(), "hot", self.hot.mask + 1, "sup_s", self.sup_s.mask + 1)
        print("fast rules derived", self.n_derives, "failed", self.n_derive_fails, "fires", self.n_fires, "misses", self.n_fire_misses, "checked", self.n_rule_checks)

    def take(mut self) -> List[UInt32]:
        if len(self.lists) == 0:
            return List[UInt32](capacity=16)
        var l = self.lists.pop()
        l.clear()
        return l^

    def give(mut self, var l: List[UInt32]):
        if len(self.lists) < 64:
            self.lists.append(l^)

    @always_inline
    def fault(mut self, why: StaticString) -> Self.F:
        self._why(why)
        return self._faulted()

    @always_inline
    def wrap(mut self, e: Error) -> Self.F:
        """The fault for an error from outside the engine."""
        self._why(e)
        return self._faulted()

    @no_inline
    def _why(mut self, why: StaticString):
        self.why = "fast: " + String(why)

    @no_inline
    def _why(mut self, e: Error):
        self.why = String(e)

    @always_inline
    def _faulted(mut self) -> Self.F:
        """What to raise when `why` is set."""
        comptime if Self.LEAPS:
            self._leap()
        else:
            return rebind[Self.F](Fault(0))

    @no_inline
    def _leap(mut self) -> Never:
        """Go to where the last _land was called, which returns True."""
        var to = self.landing
        if to == Int(self.landings.unsafe_ptr()):
            print("internal: a fault outside of a declaration")
            exit(3)
        self.landing = to - LANDING * size_of[Int]()
        llvm_intrinsic["llvm.eh.sjlj.longjmp", NoneType](Pointer[Int, MutUntrackedOrigin](unsafe_from_address=to))
        abort()

    @always_inline
    def _land(mut self) -> Bool:
        """False, and True when it returns again because of a fault. Then the
        caller's variables may be gone: LLVM doesn't know that the code after
        the first return comes before the second. So the caller is a method
        of its own that only returns, and after the call that may fault it
        does _landed, which keeps its frame until then."""
        self.landing += LANDING * size_of[Int]()
        if self.landing > Int(self.landings.unsafe_ptr()) + MAX_LANDINGS * LANDING * size_of[Int]():
            print("internal: too many places that catch faults")
            exit(3)
        var at = Pointer[Int, MutUntrackedOrigin](unsafe_from_address=self.landing)
        at[unsafe_offset=0] = Int(llvm_intrinsic["llvm.frameaddress.p0", Pointer[UInt8, MutUntrackedOrigin]](Int32(0)))
        at[unsafe_offset=2] = Int(llvm_intrinsic["llvm.stacksave.p0", Pointer[UInt8, MutUntrackedOrigin]]())
        return llvm_intrinsic["llvm.eh.sjlj.setjmp", Int32](at) != 0

    @always_inline
    def _landed(mut self):
        self.landing -= LANDING * size_of[Int]()

    # TypeChecker's methods, with their errors as faults

    @always_inline
    def _tc_need_literal(mut self, k: UInt32) raises Self.F:
        try:
            self.tc[].need_literal(k)
        except e:
            raise self.wrap(e)

    @always_inline
    def _tc_check_nat_size(mut self, nbytes: Int) raises Self.F:
        try:
            self.tc[].check_nat_size(nbytes)
        except e:
            raise self.wrap(e)

    @always_inline
    def _tc_get_const(mut self, name: UInt32) raises Self.F -> Decl:
        try:
            return self.tc[].get_const(name)
        except e:
            raise self.wrap(e)

    @always_inline
    def _tc_is_non_rec_structure(mut self, name: UInt32) raises Self.F -> Bool:
        try:
            return self.tc[].is_non_rec_structure(name)
        except e:
            raise self.wrap(e)

    @always_inline
    def _tc_find_const(mut self, name: UInt32) raises Self.F -> UInt32:
        try:
            return self.tc[].find_const(name)
        except e:
            raise self.wrap(e)

    @always_inline
    def _tc_first_ctor(mut self, ind: UInt32) raises Self.F -> UInt32:
        try:
            return self.tc[].first_ctor(ind)
        except e:
            raise self.wrap(e)

    @always_inline
    def _tc_major_induct(mut self, d: Decl) raises Self.F -> UInt32:
        try:
            return self.tc[].major_induct(d)
        except e:
            raise self.wrap(e)

    @always_inline
    def _tc_get_count_arg(mut self, v: List[UInt64], op: String) raises Self.F -> UInt64:
        try:
            return self.tc[].get_count_arg(v, op)
        except e:
            raise self.wrap(e)

    @always_inline
    def _tc_is_def_eq_levels(mut self, l1: UInt32, l2: UInt32) raises Self.F -> Bool:
        try:
            return self.tc[].is_def_eq_levels(l1, l2)
        except e:
            raise self.wrap(e)

    @always_inline
    def ek(self, e: UInt32) -> UInt8:
        return _kind(node_ptr()[unsafe_offset=Int(e)].info)

    @always_inline
    def ea(self, e: UInt32) -> UInt32:
        return node_ptr()[unsafe_offset=Int(e)].a

    @always_inline
    def eab(self, e: UInt32) -> UInt64:
        """a, and b above it."""
        return Pointer(to=node_ptr()[unsafe_offset=Int(e)].a).unsafe_bitcast[UInt64]()[]

    @always_inline
    def eb(self, e: UInt32) -> UInt32:
        return node_ptr()[unsafe_offset=Int(e)].b

    @always_inline
    def ec(self, e: UInt32) -> UInt32:
        return node_ptr()[unsafe_offset=Int(e)].c

    @always_inline
    def elbr(self, e: UInt32) -> UInt32:
        return node_ptr()[unsafe_offset=Int(e)].info >> _LBR_SHIFT

    @always_inline
    def elp(self, e: UInt32) -> Bool:
        return (node_ptr()[unsafe_offset=Int(e)].info & LPARAM_INFO) != 0

    @always_inline
    def tick(mut self) raises Self.F:
        self.left -= 1
        if self.left < 0:
            self._over_budget()

    @always_inline
    def steps(self) -> Int:
        """The number of ticks in this declaration."""
        return self.step_trip - self.left

    @no_inline
    def _over_budget(mut self) raises Self.F:
        var steps = self.steps()
        if steps > self.poll_at:
            var here = 0
            if Int(Pointer(to=here)) < self.tc[].stack_low:
                # abandons a recomputation of _fv_fresh, like its step budget
                self.probe_hit = self.fv_depth > 0
                raise self.fault("stack limit")
            self.poll_at = steps + STACK_STEPS
            if self.tc[].slow_tick:
                try:
                    self.tc[]._slow_tick()
                except e:
                    raise self.wrap(e)
                self.poll_at = steps + self.tc[].poll_n - 1
            self.step_trip = min(self.step_cap, self.poll_at)
            self.left = self.step_trip - steps
        if steps <= self.step_cap:
            return
        if steps > DECL_STEPS:
            raise self.fault("step budget")
        self.probe_hit = True
        raise self.fault("probe budget")

    @always_inline
    def _probe_left(self) -> Int:
        return self.probe_end - self.steps()

    @always_inline
    def _set_probe(mut self, on: Bool, left: Int):
        self.in_probe = on
        var steps = self.steps()
        self.probe_end = steps + left
        self.step_cap = min(DECL_STEPS, self.probe_end) if on else DECL_STEPS
        self.step_trip = min(self.step_cap, self.poll_at)
        self.left = self.step_trip - steps

    def lparams_id(mut self, d: Decl) raises Self.F -> UInt64:
        """A small id for the list of d's universe parameters, equal for equal
        lists. 0 is the empty one."""
        var id = UInt64(0)
        for i in range(Int(d.lparams_len)):
            id = self._longer_list(id, self.tc[].env[].ids.unsafe_get(Int(d.lparams_off) + i))
        return id

    def param_set(mut self, d: Decl) raises Self.F -> UInt64:
        """lparams_id of d's universe parameters in the order of their names'
        numbers, so it is equal for equal sets of them. That is all the check
        of a level asks for."""
        var n = Int(d.lparams_len)
        var names = self.take()
        for i in range(n):
            var x = self.tc[].env[].ids.unsafe_get(Int(d.lparams_off) + i)
            names.append(x)
            var j = i
            while j > 0 and names.unsafe_get(j - 1) > x:
                names.unsafe_set(j, names.unsafe_get(j - 1))
                j -= 1
            names.unsafe_set(j, x)
        var id = UInt64(0)
        for i in range(n):
            id = self._longer_list(id, names.unsafe_get(i))
        self.give(names^)
        return id

    def _longer_list(mut self, id: UInt64, name: UInt32) -> UInt64:
        """The id of the list id with one more name at its end."""
        var i = self.lpstab.find(id, UInt64(name))
        var next = self.lpstab.val(i)
        if next == NONE:
            next = UInt32(self.lpstab.count() + 1)
            self.lpstab.fill(i, id, UInt64(name), next)
        return UInt64(next)

    # ------------------------------------------------------------------
    # values

    @always_inline
    def _sure(mut self, same: Bool) -> Bool:
        """Whether the last part of a key is the same, when its hash and all
        other parts are. With the crc32 instruction it always is: the hash is
        ((h ^ low) * x^64 + high * x^32) modulo a polynomial with a constant
        term, so x has an inverse, and h ^ low follows from the hash and high.
        The verify build looks anyway."""
        comptime if not CompilationTarget._has_feature["sse4.2"]():
            return same
        comptime if Self.V:
            if self.x_hash != ~UInt64(0):
                return same
            if not same:
                self._fv_mismatch("record key", 0, 0)
        return True

    @always_inline
    def mk[HOT: Bool = False](mut self, k: UInt8, a: UInt32, b: UInt32, c: UInt32, d: UInt32) raises Self.F -> UInt32:
        """The value with these fields. With HOT, for the busiest places, the
        code for a new one is in place instead of a call to _mk_on."""
        return self._mk[HOT](k, UInt64(a) | (UInt64(b) << 32), UInt64(c) | (UInt64(d) << 32))

    @always_inline
    def _mk[HOT: Bool = False](mut self, k: UInt8, ab: UInt64, cd: UInt64) raises Self.F -> UInt32:
        """mk with a and b, and c and d, in one word each, as in the record."""
        var h = _crc(_crc(UInt64(k), ab), cd)
        comptime if Self.V:
            h &= self.x_hash
        var i = self.vtab.slot(h)
        if self.vtab.hash(i) == UInt32(h):
            var v = self.vtab.id(i)
            ref rec = self.vals.unsafe_get(Int(v))
            if rec.ab() == ab and rec.cd() == cd and self._sure(rec.k == k):
                return v
        var r: UInt32
        comptime if HOT:
            r = self._mk_first(k, ab, cd, Int(self.vtab.slots.at(i)), h)
        else:
            r = self._mk_on(k, ab, cd, Int(self.vtab.slots.at(i)), h)
        comptime if not Self.LEAPS:
            if r == 0:
                raise self._faulted()
        return r

    @always_inline
    def mk_capp(mut self, name: UInt32, ll: UInt32, sp: UInt32) raises Self.F -> UInt32:
        """The application of a constant to spine sp. The first one made with
        a spine is found through the spine and is not in vtab."""
        if sp == 0:
            return self.mk(V_CONST, name, ll, 0, 0)
        return self._mk_capp(UInt64(name) | (UInt64(ll) << 32), sp)

    @always_inline
    def _mk_capp[HOT: Bool = False](mut self, name_ll: UInt64, sp: UInt32) raises Self.F -> UInt32:
        """mk_capp for a spine that is not empty, with ll above the name."""
        ref rec = self.sps.unsafe_get(Int(sp))
        var v = rec.first
        # value 0 is like no other
        if self.vals.unsafe_get(Int(v)).ab() == name_ll:
            return v
        if v == 0:
            v = self._new_val(V_CONST, name_ll, UInt64(sp))
            comptime if Self.SH:
                var seen = take_half(Int(Pointer(to=rec.first)), v)
                if seen == 0:
                    return v
                # another process was first: its value, or the table
                self.vals.end -= self.vals.WORDS
                if self.vals.unsafe_get(Int(seen)).ab() == name_ll:
                    return seen
            else:
                rec.first = v
                return v
        return self._mk[HOT](V_CONST, name_ll, UInt64(sp))

    @no_inline
    def _mk_on(mut self, k: UInt8, ab: UInt64, cd: UInt64, at: Int, h: UInt64) -> UInt32:
        """_mk_first for all other places."""
        return self._mk_first(k, ab, cd, at, h)

    @always_inline
    def _mk_first(mut self, k: UInt8, ab: UInt64, cd: UInt64, at: Int, h: UInt64) -> UInt32:
        """mk when the first slot, at address `at`, has another value or none;
        0 for a fault. A call that raises would cost mk a second test, also
        where it hits."""
        comptime if Self.SH:
            if self.vtab.room == 0 or self.vals.end >= self.vlimit:
                return self._mk_refill(k, ab, cd, at, h)
            return self._mk_shared(k, ab, cd, at, h)
        var slot = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=at)
        if slot[unsafe_offset=1] != 0:
            var i = self.vtab.slots.index_of(at)
            while True:
                i = self.vtab.after(i)
                var v = self.vtab.id(i)
                if self.vtab.hash(i) == UInt32(h):
                    # an empty slot leads to value 0, which is like no other
                    ref rec = self.vals.unsafe_get(Int(v))
                    if rec.ab() == ab and rec.cd() == cd and self._sure(rec.k == k):
                        return v
                if v == 0:
                    break
            slot = self.vtab.slots.at(i).unsafe_bitcast[UInt32]()
        if self.vals.end >= self.vlimit:
            return self._no_value()
        var v: UInt32
        try:
            v = self._new_val(k, ab, cd)
        except:
            return 0
        slot[unsafe_offset=0] = UInt32(h)
        slot[unsafe_offset=1] = v
        self.vtab.room -= 1
        if self.vtab.room < 0:
            return self._grow_vals(v)
        return v

    @always_inline
    def _mk_shared(mut self, k: UInt8, ab: UInt64, cd: UInt64, at: Int, h: UInt64) -> UInt32:
        """_mk_first with SH, when this process may add a value. A slot is
        read as one word, since another process may fill it at any time, and
        filled by an exchange that only an empty one takes, after the record
        is complete. Nothing is called on the way but in tail position, so
        that _mk_on needs no stack frame."""
        var i = self.vtab.slots.index_of(at)
        var v = self._mk_seek(k, ab, cd, i, h)
        if v != 0:
            return v
        var mine = self._put_val(k, ab, cd)
        if take_word(Int(self.vtab.slots.at(i)), (UInt64(mine) << 32) | h) != 0:
            return self._mk_lost(k, ab, cd, i, h)
        self.vtab.room -= 1
        return mine

    @always_inline
    def _mk_seek(self, k: UInt8, ab: UInt64, cd: UInt64, mut i: Int, h: UInt64) -> UInt32:
        """With SH: the value with these fields that vtab has from slot i on,
        or 0, and then i is the empty slot that the lookup ended at."""
        while True:
            var w = Atomic[UInt64].load(self.vtab.slots.at(i))
            if UInt32(w) == UInt32(h):
                # an empty slot leads to value 0, which is like no other
                var v = UInt32(w >> 32)
                ref rec = self.vals.unsafe_get(Int(v))
                if rec.ab() == ab and rec.cd() == cd and rec.k == k:
                    return v
            if w == 0:
                return 0
            i = self.vtab.after(i)

    @no_inline
    def _mk_lost(mut self, k: UInt8, ab: UInt64, cd: UInt64, slot: Int, h: UInt64) -> UInt32:
        """_mk_shared when another process has just filled that slot, the
        empty one that the lookup ended at: the record made for it goes back,
        and the lookup goes on from the slot, which may have this very value.

        This and the functions like it never call the one they serve again.
        Mojo compiles a function for each LESS, though it does not depend on
        it, when it is one of several that call each other, and with it all
        that call it: then the code of processes that share nothing is no
        longer what the build profile was trained on."""
        var i = slot
        while True:
            self.vals.end -= self.vals.WORDS
            var v = self._mk_seek(k, ab, cd, i, h)
            if v != 0:
                return v
            var mine = self._put_val(k, ab, cd)
            if take_word(Int(self.vtab.slots.at(i)), (UInt64(mine) << 32) | h) == 0:
                self.vtab.room -= 1
                return mine

    @no_inline
    def _mk_refill(mut self, k: UInt8, ab: UInt64, cd: UInt64, at: Int, h: UInt64) -> UInt32:
        """_mk_first with SH when this process may add no value before it
        takes its next share of them."""
        if self.vtab.room == 0:
            self.vtab.room = self._places(H_VTAB, self.vtab.slots.size())
            if self.vtab.room == 0:
                return 0
        if self.vals.end >= self.vlimit:
            try:
                _ = self._more_vals()
            except:
                return 0
        return self._mk_shared(k, ab, cd, at, h)

    @no_inline
    def _places(mut self, counter: Int, size: Int) -> Int:
        """With SH, when this process may add no more to a table of `size`
        slots: how many more it may add, of which all processes keep count at
        `counter`. 0, with the fault set, if the table is too full."""
        var n = Int(Atomic[UInt64].fetch_add(u64_at(counter), SH_PLACES)) + SH_PLACES
        if n > size // 8 * 5:
            Atomic[UInt64].store(u64_at(H_WANT), 1)
            if n > size // 8 * 7:
                try:
                    raise self.fault("table limit")
                except:
                    return 0
        return SH_PLACES

    @no_inline
    def _large_tables(mut self):
        """With SH, at the start of a session: large pages for the tables,
        which are used all over from the first moment (lojok.shared
        .large_all). The processes share the work, 16 MB at a time, before
        they go on: then few of them are in each other's way."""
        comptime PART = 8 * LARGE
        var at = Array[Int, 7](fill=SH_LTAB)
        var bytes = Array[Int, 7](fill=4 * (SH_LTAB_MASK + 1))
        at[0] = self.vtab.slots.place()
        bytes[0] = 8 * self.vtab.slots.size()
        at[1] = self.sp_slots.place()
        bytes[1] = 8 * self.sp_slots.size()
        at[2] = self.ctab.slots.place()
        bytes[2] = 8 * self.ctab.slots.size()
        at[3] = self.ztab.slots.place()
        bytes[3] = 8 * self.ztab.slots.size()
        at[4] = self.etab.slots.place()
        bytes[4] = 8 * self.etab.slots.size()
        at[5] = self.gtab.slots.place()
        bytes[5] = 8 * self.gtab.slots.size()
        while True:
            var off = Int(Atomic[UInt64].fetch_add(u64_at(H_LARGE), 1)) * PART
            var t = 0
            while t < 7 and off >= max(bytes[t], PART):
                off -= max(bytes[t], PART)
                t += 1
            if t == 7:
                return
            large_all(at[t] + off, at[t] + min(bytes[t], off + PART))

    @staticmethod
    def _large_first(addr: Int):
        """With SH: large pages for the first records of a kind, at addr, as
        large gets them for those that follow."""
        var a = addr & ~(LARGE - 1)
        large_all(a, a + 2 * LARGE)

    @no_inline
    def _take(mut self, counter: Int, n: Int, soft: Int, hard: Int) -> Int:
        """With SH: n more of what all processes count at `counter`, for this
        process alone. The first of them, or -1 if they would pass `hard`.
        Past `soft` the session is to end."""
        var at = Int(Atomic[UInt64].fetch_add(u64_at(counter), UInt64(n)))
        if at + n > soft:
            Atomic[UInt64].store(u64_at(H_WANT), 1)
            if at + n > hard:
                return -1
        return at

    @no_inline
    def _more_vals(mut self) raises Self.F -> Int:
        """With SH, when this process has no value left: the first of some
        more."""
        var w = self.vals.WORDS
        self.decl_left -= 1
        var at = self._take(H_VALS, SH_RECS * w, FIRST_VALUE + self.val_cap * w, FIRST_VALUE + MAX_VALUES * w)
        if at < 0 or self.decl_left < 0:
            raise self.fault("value limit")
        self.vals.end = at
        self.vlimit = at + SH_RECS * w
        large(Int(self.vals.ptr().unsafe_offset(at)), Int(self.vals.ptr().unsafe_offset(self.vlimit)))
        large(Int(self._fact_at[0](UInt32(at))), Int(self._fact_at[0](UInt32(self.vlimit))))
        return at

    @no_inline
    def _more_clos(mut self) raises Self.F:
        var w = self.clos.WORDS
        var at = self._take(H_CLOS, SH_RECS * w, FIRST_CLO + MAX_RECS // 4 * 3 * w, FIRST_CLO + MAX_RECS * w)
        if at < 0:
            raise self.fault("closure limit")
        self.clos.end = at
        self.climit = at + SH_RECS * w
        large(Int(self.clos.ptr().unsafe_offset(at)), Int(self.clos.ptr().unsafe_offset(self.climit)))

    @no_inline
    def _more_lazies(mut self) raises Self.F:
        var w = self.lzs.WORDS
        var at = self._take(H_LZS, SH_RECS * w, MAX_RECS // 4 * 3 * w, MAX_RECS * w)
        if at < 0:
            raise self.fault("thunk limit")
        self.lzs.end = at
        self.zlimit = at + SH_RECS * w
        large(SH_LZS + 4 * at, SH_LZS + 4 * self.zlimit)
        large(Int(u64_at(SH_FORCED).unsafe_offset(at >> 2)), Int(u64_at(SH_FORCED).unsafe_offset(self.zlimit >> 2)))

    @no_inline
    def _more_envs(mut self) -> Bool:
        """With SH, when this process has no environment left: take some.
        True, with the fault set, if there are no more."""
        var w = self.envs.WORDS
        var at = self._take(H_ENVS, SH_RECS * w, FIRST_ENV + self.env_cap * w, FIRST_ENV + ENV_LIMIT * w)
        if at < 0:
            try:
                raise self.fault("environment limit")
            except:
                return True
        self.envs.end = at
        # _new_env may make another one before the one that was asked for
        self.elimit = at + (SH_RECS - 2) * w
        large(Int(self.envs.ptr().unsafe_offset(at)), Int(self.envs.ptr().unsafe_offset(at + SH_RECS * w)))
        return False

    @always_inline
    def _env_full(self) -> Bool:
        """Whether there is no room for another environment. With SH this
        process then takes its next share of them, in a call of its own, so
        that the usual way needs no stack frame."""
        return self.envs.end >= self.elimit

    @no_inline
    def _only_refill(mut self, v: UInt32) -> UInt32:
        if self._more_envs():
            return 0
        return self._push_only_new(v)

    @no_inline
    def _first_refill(mut self, env: UInt32, v: UInt32) -> UInt32:
        if self._more_envs():
            return 0
        return self._push_first(env, v)

    @no_inline
    def _env_refill(mut self, w: Vals, rest: UInt32, size: UInt32, own: UInt32, h: UInt64, first: Int) -> UInt32:
        if self.gtab.room == 0:
            self.gtab.room = self._places(H_GTAB, self.gtab.slots.size())
            if self.gtab.room == 0:
                return 0
        if self._env_full() and self._more_envs():
            return 0
        return self._env_shared(w, rest, size, own, h, first)

    @no_inline
    def _push_refill(mut self, env: Int, v: UInt32, at: Int, h: UInt64) -> UInt32:
        if self.etab.room == 0:
            self.etab.room = self._places(H_ETAB, self.etab.slots.size())
            if self.etab.room == 0:
                return 0
        if self._env_full() and self._more_envs():
            return 0
        return self._push_on(env, v, at, h)

    @no_inline
    def _clo_refill(mut self, env: UInt32, st: UInt32, key: UInt64) raises Self.F -> UInt32:
        if self.ctab.room == 0:
            self.ctab.room = self._places(H_CTAB, self.ctab.slots.size())
            if self.ctab.room == 0:
                raise self._faulted()
        if self.clos.end >= self.climit:
            self._more_clos()
        return self._clo_look(env, st, key)

    @always_inline
    def _fact[I: Int](self, v: UInt32) -> UInt32:
        """What is known about the value v: with I from 0 to 3 its whnf_core,
        its whnf, its unfolding and its type, or NONE. With SH each is a word
        of 64 bits with a mark above it, and counts only when that mark is not
        above this process's own: then an item wrote it that comes before the
        one being checked, in the order of names, or that item itself. The
        words are kept inverted, so that memory that nobody wrote says
        nothing. Those of whnf and type are in the record, over wh and unf
        and over ty and env; the other two are beside the values."""
        comptime if Self.SH:
            # read once: the word may get a fact with another mark meanwhile
            var w = ~Atomic[UInt64].load(self._fact_at[I](v))
            return UInt32(w) if w < self.limit else NONE
        elif I == 0:
            return self.vals.unsafe_get(Int(v)).wc
        elif I == 1:
            return self.vals.unsafe_get(Int(v)).wh
        elif I == 2:
            return self.vals.unsafe_get(Int(v)).unf
        else:
            return self.vals.unsafe_get(Int(v)).ty

    @always_inline
    def _fact_at[I: Int](self, v: UInt32) -> Pointer[UInt64, MutUntrackedOrigin]:
        """With SH, where _fact[I] of v is."""
        comptime assert size_of[VRec]() == 40
        comptime if I == 1:
            return Pointer(to=self.vals.unsafe_get(Int(v)).wh).unsafe_bitcast[UInt64]()
        elif I == 3:
            return Pointer(to=self.vals.unsafe_get(Int(v)).ty).unsafe_bitcast[UInt64]()
        else:
            # two words for each value, which takes ten ids
            return u64_at(SH_FACTS + 4 * I).unsafe_offset(Int((UInt64(v) * 0xCCCC_CCCD) >> 34))

    @always_inline
    def _note[I: Int](mut self, v: UInt32, x: UInt32):
        """Set _fact[I] of v. With SH a fact with a lower mark stays: it
        serves more processes."""
        comptime if Self.SH:
            var p = self._fact_at[I](v)
            if ~p[] >= self.mark:
                p[] = ~(self.mark | UInt64(x))
        elif I == 0:
            self.vals.unsafe_get(Int(v)).wc = x
        elif I == 1:
            self.vals.unsafe_get(Int(v)).wh = x
        elif I == 2:
            self.vals.unsafe_get(Int(v)).unf = x
        else:
            self.vals.unsafe_get(Int(v)).ty = x

    @always_inline
    def _lacks(self, v: UInt32) -> ref[MutUntrackedOrigin] UInt16:
        """VRec.lacks of v. With SH its bits are about the locals at H_ZXS,
        the same for all processes: whether a value contains a local does
        not depend on who asks. A process may lose a bit that another one
        sets at the same time, and no more."""
        return self.vals.unsafe_get(Int(v)).lacks

    @always_inline
    def _only(self, v: UInt32) -> ref[MutUntrackedOrigin] UInt32:
        """VRec.env of v. With SH it is where wc is, see _fact."""
        comptime if Self.SH:
            return self.vals.unsafe_get(Int(v)).wc
        else:
            return self.vals.unsafe_get(Int(v)).env

    def set_run(mut self, run: Int):
        """With SH: from now on this process checks the run with that number
        in the order of names. It sees the facts that this run and the ones
        before it wrote."""
        self.mark = UInt64(run + 1) << 32
        self.limit = self.mark + (1 << 32)

    @no_inline
    def _no_value(mut self) -> UInt32:
        """The fault of _new_val as _mk_on returns it."""
        try:
            raise self.fault("value limit")
        except:
            return 0

    @no_inline
    def _grow_vals(mut self, v: UInt32) -> UInt32:
        """Make room after the last value, v, which is the result: as a call in
        tail position it spares _mk_on a stack frame."""
        self.vtab._grow()
        return v

    @always_inline
    def _put_val(mut self, k: UInt8, ab: UInt64, cd: UInt64) -> UInt32:
        """_new_val when there is room."""
        var id = self.vals.end
        var p = self.vals.ptr().unsafe_offset(id)
        comptime if Self.SH:
            # no only environment yet, and no fact: see _only and _fact
            p.unsafe_offset(2).unsafe_store(SIMD[DType.uint32, 8](0, 0, UInt32(k), 0, 0, 0, 0, 0))
        else:
            p.unsafe_offset(2).unsafe_store(SIMD[DType.uint32, 8](0, 0, UInt32(k), NONE, NONE, NONE, NONE, 0))
        p.unsafe_bitcast[UInt64]()[] = ab
        p.unsafe_offset(2).unsafe_bitcast[UInt64]()[] = cd
        self.vals.end = id + self.vals.WORDS
        return UInt32(id)

    @always_inline
    def _new_val(mut self, k: UInt8, ab: UInt64, cd: UInt64) raises Self.F -> UInt32:
        var id = self.vals.end
        comptime if Self.SH:
            if id >= self.vlimit:
                _ = self._more_vals()
            return self._put_val(k, ab, cd)
        if id >= self.vlimit:
            raise self.fault("value limit")
        # all that is the same for every value in one store, over cd, which
        # follows
        var p = self.vals.ptr().unsafe_offset(id)
        p.unsafe_offset(2).unsafe_store(SIMD[DType.uint32, 8](0, 0, UInt32(k), NONE, NONE, NONE, NONE, 0))
        p.unsafe_bitcast[UInt64]()[] = ab
        p.unsafe_offset(2).unsafe_bitcast[UInt64]()[] = cd
        self.vals.end += self.vals.WORDS
        return UInt32(id)

    @always_inline
    def _va(self, i: UInt32) -> UInt32:
        return self.vals.unsafe_get(Int(i)).a

    @always_inline
    def _vb(self, i: UInt32) -> UInt32:
        return self.vals.unsafe_get(Int(i)).b

    @always_inline
    def _vc(self, i: UInt32) -> UInt32:
        return self.vals.unsafe_get(Int(i)).c

    @always_inline
    def _vd(self, i: UInt32) -> UInt32:
        return self.vals.unsafe_get(Int(i)).d

    @always_inline
    def _vopen(mut self, i: UInt32) raises Self.F -> Bool:
        """Whether v contains a local. Few values are ever asked."""
        var m = self.vals.unsafe_get(Int(i)).open
        if m != 0:
            return m == 2
        return self._vopen_slow(i, 0)

    def _vopen_slow(mut self, v: UInt32, depth: Int) raises Self.F -> Bool:
        var rec = self.vals.unsafe_get(Int(v))
        if rec.open != 0:
            return rec.open == 2
        if depth > OPEN_DEPTH:
            raise self.fault("value too deep")
        var k = rec.k
        var open = k == V_LOCAL
        if k == V_PROJ:
            open = self._vopen_slow(rec.c, depth + 1)
        elif k == V_PI:
            open = self._vopen_slow(rec.a, depth + 1)
        if k == V_PI or k == V_LAM:
            open = open or self._eopen_slow(self._c_env(rec.b), depth + 1)
        elif k == V_CONST or k == V_PROJ:
            var sp = self.sps.unsafe_get(Int(self.spine(v)))
            # locals are mostly in the last arguments, after types and instances
            var j = Int(sp.n)
            while not open and j > 0:
                j -= 1
                open = self._vopen_slow(self.arg(v, j), depth + 1)
        self.vals.unsafe_get(Int(v)).open = 2 if open else 1
        return open

    def _eopen_slow(mut self, env: UInt32, depth: Int) raises Self.F -> Bool:
        if env == 0:
            return False
        if (self._esize(env) & (ENV_OPEN | ENV_CLOSED)) != 0:
            return (self._esize(env) & ENV_OPEN) != 0
        if depth > OPEN_DEPTH:
            raise self.fault("value too deep")
        var open = self._eopen_slow(self._rest(env), depth + 1)
        var i = min(Int(self._e_size(env)), VALS)
        while not open and i > 0:
            i -= 1
            open = self._vopen_slow(self._env_word(Int(env) + i), depth + 1)
        comptime if Self.SH:
            set_bits(Int(Pointer(to=self._esize(env))), ENV_OPEN if open else ENV_CLOSED)
        else:
            self._esize(env) |= ENV_OPEN if open else ENV_CLOSED
        return open

    @always_inline
    def _c_env(self, i: UInt32) -> UInt32:
        return self.clos.unsafe_get(Int(i)).env

    @always_inline
    def _c_sub(self, i: UInt32) -> UInt32:
        return self.clos.unsafe_get(Int(i)).st >> 1

    @always_inline
    def _c_body(self, i: UInt32) -> UInt32:
        return self.clos.unsafe_get(Int(i)).body

    @always_inline
    def _c_typed(self, i: UInt32) -> Bool:
        return (self.clos.unsafe_get(Int(i)).st & 1) != 0

    @always_inline
    def _z_env(self, i: UInt32) -> UInt32:
        return self.lzs.unsafe_get(Int(i)).env

    @always_inline
    def _z_sub(self, i: UInt32) -> UInt32:
        return self.lzs.unsafe_get(Int(i)).sub

    @always_inline
    def _z_e(self, i: UInt32) -> UInt32:
        return self.lzs.unsafe_get(Int(i)).e

    @always_inline
    def _e_open(mut self, i: UInt32) raises Self.F -> Bool:
        return self._eopen_slow(i, 0)

    @always_inline
    def _l_type(self, i: UInt32) -> UInt32:
        comptime if Self.SH:
            return _at_address(SH_L_TYPE)[unsafe_offset=Int(i)]
        else:
            return self.l_type.unsafe_get(Int(i))

    @always_inline
    def _esize(self, env: UInt32) -> ref[MutUntrackedOrigin] UInt32:
        return self.envs.unsafe_get(Int(env)).size

    @always_inline
    def _e_size(self, i: UInt32) -> UInt32:
        return self._esize(i) >> ENV_SHIFT

    @always_inline
    def kind(self, v: UInt32) -> UInt8:
        return self.vals.unsafe_get(Int(v)).k

    @always_inline
    def is_neu(self, v: UInt32) -> Bool:
        var k = self.kind(v)
        return k == V_LOCAL or k == V_CONST or k == V_PROJ

    @always_inline
    def spine(self, v: UInt32) -> UInt32:
        var k = self.kind(v)
        if k == V_LOCAL:
            return self.vals.unsafe_get(Int(v)).b
        if k == V_CONST:
            return self.vals.unsafe_get(Int(v)).c
        if k == V_PROJ:
            return self.vals.unsafe_get(Int(v)).d
        return 0

    @always_inline
    def nargs(self, v: UInt32) -> Int:
        return Int(self.sps.unsafe_get(Int(self.spine(v))).n)

    @always_inline
    def arg(self, v: UInt32, i: Int) -> UInt32:
        return self._sp_items(self.spine(v))[unsafe_offset=i]

    @always_inline
    def _sp_items(self, sp: UInt32) -> Pointer[UInt32, MutUntrackedOrigin]:
        return self.sps.ptr().unsafe_offset(Int(sp) + SpRec.WORDS)

    def args_into(self, v: UInt32, mut out: List[UInt32]):
        for i in range(self.nargs(v)):
            out.append(self.arg(v, i))

    def intern_spine(mut self, items: List[UInt32], start: Int, n: Int) raises Self.F -> UInt32:
        var base = self._reserve(n)
        for i in range(n):
            base[unsafe_offset=i] = items.unsafe_get(start + i)
        var sp = self.intern_spine_st(base, n)
        self.sp = Int(base)
        return sp

    def intern_spine_st(mut self, items: Pointer[UInt32, MutUntrackedOrigin], n: Int) raises Self.F -> UInt32:
        """The spine with the n items at items, on the stack. They are
        hashed, compared and copied four at a time. What follows the last one
        in its group is read, and counts as zero."""
        if n == 0:
            return 0
        return self._intern_args(items, n)

    @always_inline
    def _intern_args[LAST: Bool = False](mut self, args: Pointer[UInt32, MutUntrackedOrigin], n: Int) raises Self.F -> UInt32:
        """intern_spine_st for at least one item, at args on the stack. With
        LAST, nothing after the items is in use."""
        comptime if LAST:
            args.unsafe_offset(n).unsafe_store(SIMD[DType.uint32, 4](0))
        if n <= 4:
            return self._intern_groups[1, LAST](args, n)
        if n <= 8:
            return self._intern_groups[2, LAST](args, n)
        return self._intern_groups[0, LAST](args, n)

    @always_inline
    def _intern_groups[GROUPS: Int, ZEROS: Bool = False](mut self, args: Pointer[UInt32, MutUntrackedOrigin], n: Int) raises Self.F -> UInt32:
        """_intern_args for one or two groups of four items, or with 0 for any
        number. With ZEROS, zeros follow the items."""
        comptime LONG = GROUPS != 1
        var full = (n - 1) & ~3 if GROUPS == 0 else 4 * GROUPS - 4
        var last = args.unsafe_offset(full).unsafe_load[width=4]()
        comptime if not ZEROS:
            last &= self.sp_tail.unsafe_get(n - 1 - full)
        var h = UInt64(n)
        var i = 0
        comptime if LONG:
            while i < full:
                h = _crc(_crc(h, _pair(args, i)), _pair(args, i + 2))
                i += 4
        comptime if ZEROS:
            h = _crc(_crc(h, _pair(args, full)), _pair(args, full + 2))
        else:
            var w2 = bitcast[DType.uint64, 2](last)
            h = _crc(_crc(h, w2[0]), w2[1])
        comptime if Self.V:
            h &= self.x_hash
        var slot = self.sp_slots.index(h)
        comptime if Self.SH:
            # as _mk_shared; `made` is the id of the spine made here, or 0
            var made = 0
            while True:
                var w = Atomic[UInt64].load(self.sp_slots.at(slot))
                if w == 0:
                    if made == 0:
                        made = self.sps.end
                        if made + full > self.sp_full:
                            return self._intern_more(args, n)
                        ref sp = self.sps.unsafe_get(made)
                        sp.n = UInt32(n)
                        Pointer(to=sp.hash).unsafe_bitcast[UInt64]()[] = h
                        self.sps.end = made + full + SpRec.LEAST
                        var to = self._sp_items(UInt32(made))
                        comptime if LONG:
                            i = 0
                            while i < full:
                                to.unsafe_offset(i).unsafe_store(args.unsafe_offset(i).unsafe_load[width=4]())
                                i += 4
                        to.unsafe_offset(full).unsafe_store(last)
                    w = take_word(Int(self.sp_slots.at(slot)), (h << 32) | UInt64(made))
                    if w == 0:
                        return UInt32(made)
                if UInt32(w >> 32) == UInt32(h):
                    var id = Int(UInt32(w))
                    ref rec = self.sps.unsafe_get(id)
                    if Int(rec.n) == n:
                        var old = self._sp_items(UInt32(id))
                        comptime if LONG:
                            i = 0
                            while i < full and all(old.unsafe_offset(i).unsafe_load[width=4]().eq(args.unsafe_offset(i).unsafe_load[width=4]())):
                                i += 4
                        else:
                            i = full
                        if i == full and all(old.unsafe_offset(i).unsafe_load[width=4]().eq(last)):
                            if made != 0:
                                self.sps.end = made
                            return UInt32(id)
                slot = self.sp_slots.after(slot)
        while True:
            if self._sp_hash(slot) == UInt32(h):
                # spine 0 has no items
                var id = Int(self._sp_id(slot))
                ref rec = self.sps.unsafe_get(id)
                if Int(rec.n) == n:
                    var old = self._sp_items(UInt32(id))
                    comptime if LONG:
                        i = 0
                        while i < full and all(old.unsafe_offset(i).unsafe_load[width=4]().eq(args.unsafe_offset(i).unsafe_load[width=4]())):
                            i += 4
                    if i == full and all(old.unsafe_offset(i).unsafe_load[width=4]().eq(last)):
                        comptime if Self.V:
                            self._fv_args(UInt32(id), args, n)
                        return UInt32(id)
            if self._sp_id(slot) == 0:
                break
            slot = self.sp_slots.after(slot)
        var id = self.sps.end
        if id > self.sp_full:
            return self._intern_more(args, n)
        comptime if LONG:
            if id + full >= FIRST_SPINE + MAX_SPINE_WORDS:
                raise self.fault("spine item limit")
        ref sp = self.sps.unsafe_get(id)
        sp.n = UInt32(n)
        # with the hash, no value in first
        Pointer(to=sp.hash).unsafe_bitcast[UInt64]()[] = h
        self.sps.end = id + full + SpRec.LEAST
        var to = self._sp_items(UInt32(id))
        comptime if LONG:
            i = 0
            while i < full:
                to.unsafe_offset(i).unsafe_store(args.unsafe_offset(i).unsafe_load[width=4]())
                i += 4
        to.unsafe_offset(full).unsafe_store(last)
        self.sp_slots.at(slot)[] = (h << 32) | UInt64(id)
        return UInt32(id)

    @no_inline
    def _fv_args(mut self, id: UInt32, args: Pointer[UInt32, MutUntrackedOrigin], n: Int):
        """Compare a known argument list with the one it is to stand for, item
        by item. With LOJOK_X_HASH many different ones meet."""
        var same = Int(self.sps.unsafe_get(Int(id)).n) == n
        for i in range(n):
            if same and self._sp_items(id)[unsafe_offset=i] != args[unsafe_offset=i]:
                same = False
        if not same:
            self._fv_mismatch("argument list", 0, 0)

    @always_inline
    def _sp_id(self, slot: Int) -> ref[MutUntrackedOrigin] UInt32:
        return self.sp_slots.low(slot)

    @always_inline
    def _sp_hash(self, slot: Int) -> ref[MutUntrackedOrigin] UInt32:
        return self.sp_slots.high(slot)

    @no_inline
    def _intern_more(mut self, args: Pointer[UInt32, MutUntrackedOrigin], n: Int) raises Self.F -> UInt32:
        """_intern_args for a new spine when sp_slots is full, or with SH when
        this process has no room left for one."""
        comptime if Self.SH:
            var words = max(SH_WORDS, ((n - 1) & ~3) + 2 * SpRec.LEAST)
            # so few that seven eighths of the slots are enough
            var hard = min(MAX_SPINE_WORDS, self.sp_slots.size() // 8 * 7 * SpRec.LEAST)
            var at = self._take(H_SPS, words, FIRST_SPINE + self.word_cap, FIRST_SPINE + hard)
            if at < 0:
                raise self.fault("spine limit")
            self.sps.end = at
            self.sp_full = at + words - SpRec.LEAST
            large(Int(self.sps.ptr().unsafe_offset(at)), Int(self.sps.ptr().unsafe_offset(at + words)))
        else:
            self._grow_spines()
        return self._intern_args(args, n)

    def _set_sp_full(mut self):
        """Set the last id that a new spine can have: 11/16 of the slots are full
        by then at most, and the words of a small one fit. A session ends at
        10/16 (word_cap), so that its last declaration rarely meets this."""
        self.sp_full = FIRST_SPINE + min((self.sp_slots.size() - 1) * 11 // 16 * SpRec.LEAST, MAX_SPINE_WORDS)

    def _grow_spines(mut self) raises Self.F:
        if self.sps.end > FIRST_SPINE + MAX_SPINE_WORDS:
            raise self.fault("spine limit")
        _ = self.sp_slots.grow()
        self._set_sp_full()
        var id = FIRST_SPINE
        while id < self.sps.end:
            ref sp = self.sps.unsafe_get(id)
            var h = UInt64(sp.hash)
            var slot = self.sp_slots.index(h)
            while self.sp_slots.at(slot)[] != 0:
                slot = self.sp_slots.after(slot)
            self.sp_slots.at(slot)[] = (h << 32) | UInt64(id)
            id += ((Int(sp.n) - 1) & ~3) + SpRec.LEAST

    def with_spine(mut self, v: UInt32, sp: UInt32) raises Self.F -> UInt32:
        """The neutral v with its spine replaced by sp."""
        var k = self.kind(v)
        var i = Int(v)
        if k == V_LOCAL:
            return self.mk(V_LOCAL, self.vals.unsafe_get(i).a, sp, 0, 0)
        if k == V_CONST:
            return self.mk_capp(self.vals.unsafe_get(i).a, self.vals.unsafe_get(i).b, sp)
        var st = self.vals.unsafe_get(i).c
        return self.mk(V_PROJ, self.vals.unsafe_get(i).a, self.vals.unsafe_get(i).b, st, sp)

    def head_only(mut self, v: UInt32) raises Self.F -> UInt32:
        return self.with_spine(v, 0)

    def neu_append(mut self, v: UInt32, args: List[UInt32], start: Int, n: Int) raises Self.F -> UInt32:
        var base = self._reserve(n)
        for i in range(n):
            base[unsafe_offset=i] = args.unsafe_get(start + i)
        var r = self.neu_append_at(v, base, n)
        self.sp = Int(base)
        return r

    @always_inline
    def _reserve(mut self, n: Int) raises Self.F -> Pointer[UInt32, MutUntrackedOrigin]:
        """Room for n more words on the stack; the caller sets sp back."""
        var base = self.sp
        self.sp = base + 4 * n
        comptime END = Self.O_STACK + 4 * (FIRST_ARG + MAX_STACK)
        # below 2^31, so that an instruction can hold it
        comptime assert Self.V or Self.AT + END < 1 << 31
        if self.sp > Int(self.stack.ptr()) + 4 * (FIRST_ARG + MAX_STACK):
            raise self.fault("argument stack limit")
        return _at_address(base)

    def neu_append_at(mut self, v: UInt32, args: Pointer[UInt32, MutUntrackedOrigin], n: Int) raises Self.F -> UInt32:
        if n == 0:
            return v
        var sp = Int(self.spine(v))
        var m = Int(self.sps.unsafe_get(sp).n)
        var base = self._reserve(m + n)
        if m > 0:
            self._copy(base, self._sp_items(UInt32(sp)), m)
        self._copy(base.unsafe_offset(m), args, n)
        if m + n == 2 and self.kind(v) == V_CONST and self._vb(v) == 0:
            var r = self._nat_call(self._va(v), base, 2)
            if r != NONE:
                self.sp = Int(base)
                return r
        var nsp = self.intern_spine_st(base, m + n)
        self.sp = Int(base)
        return self.with_spine(v, nsp)

    def mk_const(mut self, name: UInt32, ll: UInt32) raises Self.F -> UInt32:
        return self.mk(V_CONST, name, ll, 0, 0)

    def mk_sort(mut self, l: UInt32) raises Self.F -> UInt32:
        return self.mk(V_SORT, l, 0, 0, 0)

    def mk_pi(mut self, dom: UInt32, clo: UInt32) raises Self.F -> UInt32:
        return self._mk_binder(V_PI, dom, clo)

    def mk_lam(mut self, lz: UInt32, clo: UInt32) raises Self.F -> UInt32:
        var z = self.lzs.unsafe_get(Int(lz))
        return self._lam(z.env, z.sub, z.e, clo)

    @always_inline
    def _lam(mut self, env: UInt32, sub0: UInt32, e: UInt32, clo: UInt32) raises Self.F -> UInt32:
        """The lambda with the domain e in env and the body clo. The first one
        made with a closure is found through it, and its thunk is not in
        ztab."""
        var sub = sub0 if (sub0 == 0 or self.elp(e)) else UInt32(0)
        ref rec = self.clos.unsafe_get(Int(clo))
        var v = rec.first
        if v == 0:
            v = self._new_val(V_LAM, UInt64(self._new_lazy(env, sub, e)) | (UInt64(clo) << 32), 0)
            comptime if Self.SH:
                var seen = take_half(Int(Pointer(to=rec.first)), v)
                if seen == 0:
                    return v
                self.vals.end -= self.vals.WORDS
                self.lzs.end -= self.lzs.WORDS
                v = seen
            else:
                rec.first = v
                return v
        if self.vals.unsafe_get(Int(v)).k == V_LAM:
            var z = self.lzs.unsafe_get(Int(self.vals.unsafe_get(Int(v)).a))
            if z.e == e and z.env == env and z.sub == sub:
                return v
        return self.mk(V_LAM, self.lazy(env, sub, e), clo, 0, 0)

    @always_inline
    def _new_lazy(mut self, env: UInt32, sub: UInt32, e: UInt32) raises Self.F -> UInt32:
        comptime if Self.SH:
            if self.lzs.end >= self.zlimit:
                self._more_lazies()
            var at = UInt32(self.lzs.end)
            self.lzs.append(ZRec(env, e, sub, NONE))
            return at
        else:
            var id = UInt32(self.lzs.end)
            if self.lzs.end >= MAX_RECS * self.lzs.WORDS:
                raise self.fault("thunk limit")
            self.lzs.append(ZRec(env, e, sub, NONE))
            return id

    @always_inline
    def _mk_binder(mut self, k: UInt8, dom: UInt32, clo: UInt32) raises Self.F -> UInt32:
        """The first binder made with a closure is found through the closure
        and is not in vtab."""
        ref rec = self.clos.unsafe_get(Int(clo))
        var v = rec.first
        if self.vals.unsafe_get(Int(v)).k == k and self.vals.unsafe_get(Int(v)).a == dom:
            return v
        if v == 0:
            v = self._new_val(k, UInt64(dom) | (UInt64(clo) << 32), 0)
            comptime if Self.SH:
                var seen = take_half(Int(Pointer(to=rec.first)), v)
                if seen == 0:
                    return v
                self.vals.end -= self.vals.WORDS
                if self.vals.unsafe_get(Int(seen)).k == k and self.vals.unsafe_get(Int(seen)).a == dom:
                    return seen
            else:
                rec.first = v
                return v
        return self.mk(k, dom, clo, 0, 0)

    def local(mut self, ty: UInt32) raises Self.F -> UInt32:
        comptime if Self.SH:
            return self.mk(V_LOCAL, self._new_local(ty, ~UInt64(0)), 0, 0, 0)
        var id = UInt32(len(self.l_type))
        self.l_type.append(ty)
        self.l_env.append(UInt32(self.envs.end))
        return self.mk(V_LOCAL, id, 0, 0, 0)

    def _new_local(mut self, ty: UInt32, name: UInt64) raises Self.F -> UInt32:
        """With SH: the number of a new local of that type. `name` is what
        enter names it by, or all ones."""
        if self.l_next == self.l_end:
            var at = self._take(H_LOCALS, SH_NAMES, SH_LOCALS // 3 * 2, SH_LOCALS)
            if at < 0:
                raise self.fault("local limit")
            self.l_next = at
            self.l_end = at + SH_NAMES
        var id = self.l_next
        _at_address(SH_L_TYPE)[unsafe_offset=id] = ty
        u64_at(SH_L_NAME)[unsafe_offset=id] = name
        self.l_next = id + 1
        return UInt32(id)

    @no_inline
    def _shared_local(mut self, n: UInt64, ty: UInt32) raises Self.F -> UInt32:
        """With SH: the local that enter gives the name n and the type ty,
        the same one in every process."""
        var t = _at_address(SH_LTAB)
        var i = Int(_crc(n, UInt64(ty))) & SH_LTAB_MASK
        var mine = NONE
        var id: UInt32
        while True:
            var w = t[unsafe_offset=i]
            if w == 0:
                if mine == NONE:
                    mine = self._new_local(ty, n)
                w = take_half(Int(t.unsafe_offset(i)), mine + 1)
                if w == 0:
                    id = mine
                    break
            id = w - 1
            if u64_at(SH_L_NAME)[unsafe_offset=Int(id)] == n and _at_address(SH_L_TYPE)[unsafe_offset=Int(id)] == ty:
                if mine != NONE:
                    self.l_next -= 1
                break
            i = (i + 1) & SH_LTAB_MASK
        return self.mk(V_LOCAL, id, 0, 0, 0)

    @always_inline
    def _same_types(self, i: Int, ty: UInt32, m: UInt32) -> UInt64:
        """How many of the eight binders from i on that are in the mask m have
        type ty."""
        var tys = self.scope.p.unsafe_offset(i).unsafe_load[width=8]()
        return UInt64(pop_count(UInt32(pack_bits[DType.uint8](tys.eq(ty))) & m))

    def enter(mut self, ty: UInt32) raises Self.F -> UInt32:
        """The local for a binder of type ty, then one level deeper. It is
        named by ty and the number of enclosing binders of type ty, so
        scopes at any depth share it, but nested scopes never do. Past
        SCOPE binders the depth names it instead."""
        var d = self.depth
        var n = UInt64(d) | (1 << 32)
        if d < SCOPE:
            n = 0
            var i = 0
            while i + 8 <= d:
                n += self._same_types(i, ty, 0xFF)
                i += 8
            n += self._same_types(i, ty, (UInt32(1) << UInt32(d - i)) - 1)
            self.scope.unsafe_set(d, ty)
        var x: UInt32
        var at = self.cltab.index(n, ty)
        if self.cltab.has_at(at, n, ty):
            x = self.cltab.value_at(at)
        else:
            comptime if Self.SH:
                x = self._shared_local(n, ty)
            else:
                x = self.local(ty)
            self.cltab.put_at(at, n, ty, x)
        comptime if Self.V:
            self._fv_enter(d, ty, x)
        self.depth = d + 1
        return x

    def clo(mut self, env: UInt32, sub0: UInt32, body: UInt32, typed: Bool) raises Self.F -> UInt32:
        var sub = sub0 if (sub0 == 0 or self.elp(body)) else UInt32(0)
        var st = (sub << 1) | (UInt32(1) if typed else UInt32(0))
        var key = (UInt64(body) << 32) | UInt64(env)
        comptime if Self.SH:
            return self._clo_shared(env, st, key)
        comptime if Self.V:
            if (self._esize(env) & ENV_KNOWN) == 0:
                self._fv_mismatch("closure environment", env, body)
                raise self.fault("closure environment")
        # the first closure with an environment is found through that and is
        # not in ctab
        var f = self.envs.unsafe_get(Int(env)).clo
        if f == 0:
            f = self._new_clo(key, st)
            self.envs.unsafe_get(Int(env)).clo = f
            return f
        if self.clos.unsafe_get(Int(f)).key() == key and self.clos.unsafe_get(Int(f)).st == st:
            return f
        var h = _crc(UInt64(st), key)
        comptime if Self.V:
            h &= self.x_hash
        var i = self.ctab.slot(h)
        # most closures are new
        while self.ctab.id(i) != 0:
            if self.ctab.hash(i) == UInt32(h):
                var c = self.ctab.id(i)
                ref rec = self.clos.unsafe_get(Int(c))
                if rec.key() == key and self._sure(rec.st == st):
                    return c
            i = self.ctab.after(i)
        var id = self._new_clo(key, st)
        self.ctab.fill(i, h, id)
        return id

    @always_inline
    def _clo_shared(mut self, env: UInt32, st: UInt32, key: UInt64) raises Self.F -> UInt32:
        """clo with SH, for its st and key."""
        if self.ctab.room == 0 or self.clos.end >= self.climit:
            return self._clo_refill(env, st, key)
        return self._clo_look(env, st, key)

    @always_inline
    def _clo_look(mut self, env: UInt32, st: UInt32, key: UInt64) raises Self.F -> UInt32:
        """_clo_shared when this process may add a closure."""
        var f = self.envs.unsafe_get(Int(env)).clo
        # an environment that came from etab still names there what it was
        # added to (_env_shared): the first closure takes that place
        if f == 0 or f >= FIRST_ENV:
            var c = self._new_clo(key, st)
            if Atomic[UInt32].compare_exchange(Pointer(to=self.envs.unsafe_get(Int(env)).clo), f, c):
                return c
            # another process was first, and f is its closure
            self.clos.end -= self.clos.WORDS
        if self.clos.unsafe_get(Int(f)).key() == key and self.clos.unsafe_get(Int(f)).st == st:
            return f
        var h = _crc(UInt64(st), key)
        var i = self.ctab.slot(h)
        # as _mk_shared
        var mine = UInt32(0)
        while True:
            var w = Atomic[UInt64].load(self.ctab.slots.at(i))
            if w == 0:
                if mine == 0:
                    mine = self._new_clo(key, st)
                w = take_word(Int(self.ctab.slots.at(i)), (UInt64(mine) << 32) | h)
                if w == 0:
                    self.ctab.room -= 1
                    return mine
            if UInt32(w) == UInt32(h):
                var c = UInt32(w >> 32)
                ref rec = self.clos.unsafe_get(Int(c))
                if rec.key() == key and rec.st == st:
                    if mine != 0:
                        self.clos.end -= self.clos.WORDS
                    return c
            i = self.ctab.after(i)

    @always_inline
    def _new_clo(mut self, key: UInt64, st: UInt32) raises Self.F -> UInt32:
        var id = UInt32(self.clos.end)
        # with SH, clo has seen to it that there is room
        comptime if not Self.SH:
            if self.clos.end >= FIRST_CLO + MAX_RECS * self.clos.WORDS:
                raise self.fault("closure limit")
        # a CRec: its key, st and no value, in two stores
        var rec = Pointer(to=self.clos.unsafe_get(self.clos.end)).unsafe_bitcast[UInt64]()
        rec[] = key
        rec[unsafe_offset=1] = UInt64(st)
        self.clos.end += self.clos.WORDS
        return id

    def lazy(mut self, env: UInt32, sub0: UInt32, e: UInt32) raises Self.F -> UInt32:
        var sub = sub0 if (sub0 == 0 or self.elp(e)) else UInt32(0)
        var key = (UInt64(e) << 32) | UInt64(env)
        var h = _crc(UInt64(sub), key)
        comptime if Self.V:
            h &= self.x_hash
        var i = self.ztab.slot(h)
        comptime if Self.SH:
            # as _mk_shared; record 0 is a filler, so `mine` is never 0
            var mine = UInt32(0)
            while True:
                var w = Atomic[UInt64].load(self.ztab.slots.at(i))
                if w == 0:
                    if mine == 0:
                        if self.ztab.room == 0:
                            self.ztab.room = self._places(H_ZTAB, self.ztab.slots.size())
                            if self.ztab.room == 0:
                                raise self._faulted()
                        mine = self._new_lazy(env, sub, e)
                    w = take_word(Int(self.ztab.slots.at(i)), (UInt64(mine) << 32) | h)
                    if w == 0:
                        self.ztab.room -= 1
                        return mine
                if UInt32(w) == UInt32(h):
                    var z = UInt32(w >> 32)
                    ref rec = self.lzs.unsafe_get(Int(z))
                    if rec.key() == key and rec.sub == sub:
                        if mine != 0:
                            self.lzs.end -= self.lzs.WORDS
                        return z
                i = self.ztab.after(i)
        while self.ztab.id(i) != 0:
            if self.ztab.hash(i) == UInt32(h):
                var z = self.ztab.id(i)
                ref rec = self.lzs.unsafe_get(Int(z))
                if rec.key() == key and self._sure(rec.sub == sub):
                    return z
            i = self.ztab.after(i)
        var id = self._new_lazy(env, sub, e)
        self.ztab.fill(i, h, id)
        return id

    def force(mut self, lz: UInt32) raises Self.F -> UInt32:
        comptime if Self.SH:
            # the value is in a word with a mark, as in _fact and _note
            var p = u64_at(SH_FORCED).unsafe_offset(Int(lz) >> 2)
            var w = ~Atomic[UInt64].load(p)
            if w < self.limit:
                return UInt32(w)
            var r = self.eval(self._z_env(lz), self._z_sub(lz), self._z_e(lz))
            if ~p[] >= self.mark:
                p[] = ~(self.mark | UInt64(r))
            return r
        else:
            var v = self.lzs.unsafe_get(Int(lz)).val
            comptime if Self.V:
                v = self._fv_use(F_THUNK, v, lz)
            if v != NONE:
                return v
            v = self.eval(self._z_env(lz), self._z_sub(lz), self._z_e(lz))
            self.lzs.unsafe_get(Int(lz)).val = v
            return v

    @always_inline
    def push[HOT: Bool = False](mut self, env: UInt32, v: UInt32) raises Self.F -> UInt32:
        """env with the value v added. The first environment made from env is
        found through env and is not in etab. HOT is as in mk."""
        var f = self.envs.unsafe_get(Int(env)).first
        if self.envs.unsafe_get(Int(f)).head() == v:
            return f
        if f == 0:
            var r: UInt32
            comptime if HOT:
                r = self._add_first(env, v)
            else:
                r = self._push_first(env, v)
            comptime if not Self.LEAPS:
                if r == 0:
                    raise self._faulted()
            return r
        if env == 0:
            return self.push_only[HOT](v)
        return self._push_other(env, v)

    @always_inline
    def push_only[HOT: Bool = False](mut self, v: UInt32) raises Self.F -> UInt32:
        """The environment with only the value v. It is found through v and is
        not in etab."""
        var x = self._only(v)
        if x != 0:
            return x
        var r: UInt32
        comptime if HOT:
            r = self._add_only(v)
        else:
            r = self._push_only_new(v)
        comptime if not Self.LEAPS:
            if r == 0:
                raise self._faulted()
        return r

    @no_inline
    def _push_only_new(mut self, v: UInt32) -> UInt32:
        return self._add_only(v)

    @always_inline
    def _add_only(mut self, v: UInt32) -> UInt32:
        """push_only when there is none yet; 0 for a fault, as in _mk_on."""
        if self._env_full():
            comptime if Self.SH:
                return self._only_refill(v)
            else:
                return self._no_env()
        var id = self._new_env(0, v)
        self._esize(id) |= ENV_KNOWN
        comptime if Self.SH:
            var seen = take_half(Int(Pointer(to=self._only(v))), id)
            if seen != 0:
                # another process made it first
                self.envs.end -= self.envs.WORDS
                return seen
        else:
            self._only(v) = id
        return id

    @no_inline
    def _push_first(mut self, env: UInt32, v: UInt32) -> UInt32:
        return self._add_first(env, v)

    @always_inline
    def _add_first(mut self, env: UInt32, v: UInt32) -> UInt32:
        """push for an environment that nothing was added to yet; 0 for a
        fault, as in _mk_on."""
        if self._env_full():
            comptime if Self.SH:
                return self._first_refill(env, v)
            else:
                return self._no_env()
        var id = self._new_env(env, v)
        comptime if Self.SH:
            if id == 0:
                return 0
            var seen = take_half(Int(Pointer(to=self.envs.unsafe_get(Int(env)).first)), id)
            if seen != 0:
                self.envs.end -= self.envs.WORDS
                return self._push_lost(env, v, seen)
        else:
            self.envs.unsafe_get(Int(env)).first = id
        return id

    @no_inline
    def _push_lost(mut self, env: UInt32, v: UInt32, first: UInt32) -> UInt32:
        """With SH, push when another process has just added a value to env
        for the first time, which made `first`. 0 for a fault."""
        if self.envs.unsafe_get(Int(first)).head() == v:
            return first
        try:
            if env == 0:
                return self.push_only(v)
            return self._push_other(env, v)
        except:
            return 0

    @no_inline
    def _no_env(mut self) -> UInt32:
        """The fault for too many environments, as _mk_on returns it."""
        try:
            raise self.fault("environment limit")
        except:
            return 0

    @always_inline
    def _new_env(mut self, env: UInt32, v: UInt32) -> UInt32:
        """The new environment with v in front of env. There must be room."""
        # first, because this may make another one
        var rest = UInt32(0)
        if self._esize(env) >= UInt32(VALS) * ENV_ONE:
            rest = self._push_rest(env)
            comptime if not Self.LEAPS:
                if rest == 0:
                    return 0
        return self._put_env(_shifted(self._nears(env), v), rest, (self._esize(env) & ~ENV_FLAGS) + ENV_ONE)

    @always_inline
    def _put_env(mut self, w: Vals, rest: UInt32, size: UInt32) -> UInt32:
        """A new record. There must be room."""
        var end = self.envs.end
        var to = self.envs.ptr().unsafe_offset(end)
        to.unsafe_store(w)
        # nothing was added to it yet, and it has no closure
        to.unsafe_offset(VALS).unsafe_store(SIMD[DType.uint32, 4](rest, size, 0, 0))
        self.envs.end = end + self.envs.WORDS
        return UInt32(end)

    @no_inline
    def _push_rest(mut self, env: UInt32) -> UInt32:
        """The environment of all but the first VALS - 1 values of env, which
        has VALS or more; 0 for a fault, as in _mk_on."""
        var rest = self._rest(env)
        var v = self._env_word(Int(env) + VALS - 1)
        if rest == 0:
            var x = self._only(v)
            return x if x != 0 else self._add_only(v)
        var next = UInt32(0)
        if self._esize(rest) >= UInt32(VALS) * ENV_ONE:
            next = self._push_rest(rest)
            comptime if not Self.LEAPS:
                if next == 0:
                    return 0
        return self._env_by(_shifted(self._nears(rest), v), next, (self._esize(rest) & ~ENV_FLAGS) + ENV_ONE + ENV_KNOWN, 0)

    # Environments by their values

    @no_inline
    def _env_by(mut self, w: Vals, rest: UInt32, size: UInt32, own: UInt32) -> UInt32:
        """The environment with ENV_KNOWN for the values w and rest, two or more
        in all. If there is none, it is own, which has these values, or for own
        0 a new one. size is ERec.size. 0 for a fault, as in _mk_on. Its only
        calls are in tail position, as in _push_on."""
        var h = _vals_hash(w, rest)
        comptime if Self.V:
            h &= self.x_hash
        var i = self.gtab.slot(h)
        comptime if Self.SH:
            if self.gtab.room == 0 or self._env_full():
                return self._env_refill(w, rest, size, own, h, i)
            return self._env_shared(w, rest, size, own, h, i)
        while True:
            var x = self.gtab.id(i)
            if self.gtab.hash(i) == UInt32(h) and not _differ(self._nears(x), w, 0xFFFF) and self._rest(x) == rest:
                return x
            if x == 0:
                break
            i = self.gtab.after(i)
        var id = own
        if own != 0:
            self._esize(own) |= ENV_KNOWN
            self.envs.unsafe_get(Int(own)).clo = 0
        else:
            if self.envs.end >= self.elimit:
                return self._no_env()
            id = self._put_env(w, rest, size)
        self.gtab.slots.low(i) = UInt32(h)
        self.gtab.slots.high(i) = id
        self.gtab.room -= 1
        if self.gtab.room < 0:
            return self._grow_known(id)
        return id

    @always_inline
    def _env_shared(mut self, w: Vals, rest: UInt32, size: UInt32, own: UInt32, h: UInt64, first: Int) -> UInt32:
        """_env_by with SH, from slot `first` of gtab on, as _mk_shared.

        own may be in etab, where its `clo` names what it was added to. It
        stays so until clo() gives own its first closure: another environment
        with these values may get into gtab before own, and then own stays
        what it was, also for etab. ENV_KNOWN comes last for the same reason."""
        var i = first
        var x = self._env_seek(w, rest, i, h)
        if x != 0:
            return x
        var id = own
        if own == 0:
            id = self._put_env(w, rest, size)
        if take_word(Int(self.gtab.slots.at(i)), (UInt64(id) << 32) | h) != 0:
            return self._env_lost(w, rest, size, own, h, i)
        self.gtab.room -= 1
        if own != 0:
            set_bits(Int(Pointer(to=self._esize(own))), ENV_KNOWN)
        return id

    @always_inline
    def _env_seek(self, w: Vals, rest: UInt32, mut i: Int, h: UInt64) -> UInt32:
        """With SH: the environment with these values that gtab has from slot
        i on, or 0, and then i is the empty slot that the lookup ended at."""
        while True:
            var s = Atomic[UInt64].load(self.gtab.slots.at(i))
            if UInt32(s) == UInt32(h):
                var x = UInt32(s >> 32)
                if not _differ(self._nears(x), w, 0xFFFF) and self._rest(x) == rest:
                    return x
            if s == 0:
                return 0
            i = self.gtab.after(i)

    @no_inline
    def _env_lost(mut self, w: Vals, rest: UInt32, size: UInt32, own: UInt32, h: UInt64, slot: Int) -> UInt32:
        """_env_shared when another process has just filled that slot, the
        empty one that the lookup ended at, as _mk_lost."""
        var i = slot
        while True:
            if own == 0:
                self.envs.end -= self.envs.WORDS
            var x = self._env_seek(w, rest, i, h)
            if x != 0:
                return x
            var id = own
            if own == 0:
                id = self._put_env(w, rest, size)
            if take_word(Int(self.gtab.slots.at(i)), (UInt64(id) << 32) | h) == 0:
                self.gtab.room -= 1
                if own != 0:
                    set_bits(Int(Pointer(to=self._esize(own))), ENV_KNOWN)
                return id

    @always_inline
    def _push_shared(mut self, env: Int, v: UInt32, at: Int, h: UInt64) -> UInt32:
        """_push_on with SH, as _mk_shared."""
        var i = self.etab.slots.index_of(at)
        while True:
            var w = Atomic[UInt64].load(self.etab.slots.at(i))
            if UInt32(w) == UInt32(h):
                var x = UInt32(w >> 32)
                ref rec = self.envs.unsafe_get(Int(x))
                if rec.head() == v and rec.clo == UInt32(env):
                    return x
            if w == 0:
                break
            i = self.etab.after(i)
        var mine = self._new_env(UInt32(env), v)
        comptime if not Self.LEAPS:
            if mine == 0:
                return 0
        self.envs.unsafe_get(Int(mine)).clo = UInt32(env)
        if take_word(Int(self.etab.slots.at(i)), (UInt64(mine) << 32) | h) != 0:
            return self._push_again(env, v, i, h)
        self.etab.room -= 1
        return mine

    @no_inline
    def _push_again(mut self, env: Int, v: UInt32, i: Int, h: UInt64) -> UInt32:
        """_push_shared when another process has just filled slot i, as
        _mk_lost."""
        self.envs.end -= self.envs.WORDS
        return self._push_on(env, v, Int(self.etab.slots.at(i)), h)

    @no_inline
    def _grow_known(mut self, id: UInt32) -> UInt32:
        """_grow_envs for gtab."""
        self.gtab._grow()
        return id

    @always_inline
    def _known_by(mut self, w: Vals, rest: UInt32, size: UInt32, own: UInt32 = 0) raises Self.F -> UInt32:
        var r = self._env_by(w, rest, size, own)
        comptime if not Self.LEAPS:
            if r == 0:
                raise self._faulted()
        return r

    def _known_env(mut self, env: UInt32) raises Self.F -> UInt32:
        """The environment with ENV_KNOWN and the values of env."""
        if (self._esize(env) & ENV_KNOWN) != 0:
            return env
        return self._known_by(self._nears(env), self._rest(env), self._esize(env) & ~ENV_FLAGS | ENV_KNOWN, env)

    @no_inline
    def _env_stack(mut self, base: Pointer[UInt32, MutUntrackedOrigin], n: Int) raises Self.F -> UInt32:
        """The environment with ENV_KNOWN for the n values from base on. What
        follows them must be readable."""
        var g = (n - 1) // VALS
        var c = n - g * VALS
        var r: UInt32
        if c == 1:
            r = self.push_only(base[unsafe_offset=n - 1])
        else:
            r = self._known_by(_where(_below(c), base.unsafe_offset(g * VALS).unsafe_load[width=VALS](), Vals(NONE)), 0, UInt32(c) * ENV_ONE + ENV_KNOWN, 0)
        while g > 0:
            g -= 1
            c += VALS
            r = self._known_by(base.unsafe_offset(g * VALS).unsafe_load[width=VALS](), r, UInt32(c) * ENV_ONE + ENV_KNOWN, 0)
        return r

    @no_inline
    def _env_from(mut self, m: UInt64, w: Near) raises Self.F -> UInt32:
        """The trimmed environment with the values w, in order, in the slots
        m."""
        if m == 1:
            return self.push_only(w[0])
        var n = 64 - Int(count_leading_zeros(m))
        var all: Vals
        comptime if HAS512:
            all = w.slice[VALS]()
        else:
            all = Vals(0).insert[offset=0](w.slice[4]())
        if n > VALS:
            return self._env_from_far(m, all, n)
        return self._known_by(_spread_to(m, all, _where(_below(n), Vals(self.dummy), Vals(NONE))), 0, UInt32(n) * ENV_ONE + ENV_KNOWN)

    @no_inline
    def _env_from_far(mut self, m: UInt64, all: Vals, n: Int) raises Self.F -> UInt32:
        var base = self._blank(n)
        var b = m
        var i = 0
        while b != 0:
            base[unsafe_offset=Int(count_trailing_zeros(b))] = all[i]
            i += 1
            b &= b - 1
        var r = self._env_stack(base, n)
        self.sp = Int(base)
        return r

    def _blank(mut self, n: Int) raises Self.F -> Pointer[UInt32, MutUntrackedOrigin]:
        """n dummies on the stack, for _env_stack. The caller sets sp back."""
        var base = self._reserve(n + VALS)
        for i in range(0, n, VALS):
            base.unsafe_offset(i).unsafe_store(Vals(self.dummy))
        return base

    @always_inline
    def _push_other(mut self, env: UInt32, v: UInt32) raises Self.F -> UInt32:
        """push for an environment that is in etab, if there is one."""
        var h = _pair_hash(env, v)
        comptime if Self.V:
            h &= self.x_hash
        var i = self.etab.slot(h)
        if self.etab.hash(i) == UInt32(h):
            var x = self.etab.id(i)
            ref rec = self.envs.unsafe_get(Int(x))
            if rec.head() == v and rec.clo == env:
                return x
        var r = self._push_on(Int(env), v, Int(self.etab.slots.at(i)), h)
        comptime if not Self.LEAPS:
            if r == 0:
                raise self._faulted()
        return r

    @no_inline
    def _push_on(mut self, env: Int, v: UInt32, at: Int, h: UInt64) -> UInt32:
        """_push_other when the first slot, at address `at`, has another
        environment or none; 0 for a fault, as in _mk_on. Its only calls are in
        tail position, so it needs no stack frame."""
        comptime if Self.SH:
            if self.etab.room == 0 or self._env_full():
                return self._push_refill(env, v, at, h)
            return self._push_shared(env, v, at, h)
        var slot = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=at)
        if slot[unsafe_offset=1] != 0:
            return self._push_after(env, v, at, h)
        return self._push_new(env, v, slot, h)

    @no_inline
    def _push_after(mut self, env: Int, v: UInt32, at: Int, h: UInt64) -> UInt32:
        """_push_on when the first slot has another environment."""
        var i = self.etab.slots.index_of(at)
        while True:
            i = self.etab.after(i)
            var x = self.etab.id(i)
            if self.etab.hash(i) == UInt32(h):
                ref rec = self.envs.unsafe_get(Int(x))
                if rec.head() == v and rec.clo == UInt32(env):
                    return x
            if x == 0:
                break
        return self._push_new(env, v, self.etab.slots.at(i).unsafe_bitcast[UInt32](), h)

    @always_inline
    def _env_place(self, env: UInt32) -> Int:
        """The address of an environment's record."""
        return Int(self.envs.ptr()) + (Int(env) << 2)

    @always_inline
    def _ctx_place(self, ctx: UInt64) -> Int:
        """_env_place for the environment in ctx, in one step: a substitution
        has no more than 30 bits."""
        comptime assert MAX_SUBS <= 1 << 30
        return Int(self.envs.ptr()) + Int(ctx >> 30)

    @always_inline
    def _env_id(self, place: Int) -> UInt32:
        return UInt32((place - Int(self.envs.ptr())) >> 2)

    @always_inline
    def _nears(self, env: UInt32) -> Vals:
        """ERec.near."""
        return self.envs.ptr().unsafe_offset(Int(env)).unsafe_load[width=VALS]()

    @always_inline
    def _rest(self, env: UInt32) -> UInt32:
        return self._env_word(Int(env) + VALS)

    @always_inline
    def _push_new(mut self, env: Int, v: UInt32, slot: Pointer[UInt32, MutUntrackedOrigin], h: UInt64) -> UInt32:
        """The new environment with v in front of env, for an empty slot."""
        if self.envs.end >= self.elimit:
            return self._no_env()
        var id = self._new_env(UInt32(env), v)
        comptime if not Self.LEAPS:
            if id == 0:
                return 0
        self.envs.unsafe_get(Int(id)).clo = UInt32(env)
        slot[unsafe_offset=0] = UInt32(h)
        slot[unsafe_offset=1] = id
        self.etab.room -= 1
        if self.etab.room < 0:
            return self._grow_envs(id)
        return id

    @no_inline
    def _grow_envs(mut self, id: UInt32) -> UInt32:
        """Make room after the last environment, id, which is the result."""
        self.etab._grow()
        return id

    @always_inline
    def _low_mask(self, e: UInt32) -> UInt8:
        return self.masks.unsafe_offset(Int(e)).unsafe_bitcast[UInt8]()[]

    @always_inline
    def _reads0(mut self, b: UInt32) raises Self.F -> Bool:
        """Whether the binder body b, a loaded node, reads its own
        variable."""
        # a variable from 63 up sets bit 63, which stays set in the masks of the
        # terms around it and moves down one bit for each binder, so bit 0 is
        # there once it is variable 0
        return self._low_mask(b) & 1 != 0

    def _has_bvar0(mut self, b: UInt32) raises Self.F -> Bool:
        """_reads0, but exact for bodies with wide masks too."""
        var m = self.sup(b)
        return (m & 1) != 0 if (m >> 63) == 0 else has_loose_bvar(self.s, b, 0)

    @always_inline
    def _bind(mut self, env: UInt32, x: UInt32, b: UInt32) raises Self.F -> UInt32:
        """env for the binder body b with x bound, or the dummy when b never
        reads it, or nothing when b is closed."""
        if self.elbr(b) == 0:
            return 0
        return self.push(env, x if self._reads0(b) else self.dummy)

    @always_inline
    def env_get(mut self, env: UInt32, i: UInt32) raises Self.F -> UInt32:
        """Slot i of env, which has one: see _root."""
        comptime if Self.V:
            if i >= self._e_size(env):
                self._fv_mismatch("slot", env, i)
                raise self.fault("loose bound variable")
        return self._env_at(env, i)

    @always_inline
    def _env_near(mut self, env: UInt32, i: UInt32) raises Self.F -> UInt32:
        """env_get for a variable that _is_near finds."""
        comptime if Self.V or not HAS512:
            if HAS512 and Int(i) >= NEAR:
                raise self.fault("far variable")
            return self.env_get(env, i)
        return self._env_word(Int(env) + Int(i))

    @always_inline
    def _env_word(self, i: Int) -> UInt32:
        """Word i of the environments. As a sum of numbers, LLVM keeps the
        addition in i together, and the load needs no other."""
        return Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=Int(self.envs.ptr()) + (i << 2))[]

    @always_inline
    def _env_at(self, env: UInt32, i: UInt32) -> UInt32:
        """env_get without the check. A slot past the end reads as NONE."""
        var x = env
        # counted below zero, so that the subtraction is the loop's test
        var n = Int(i) - VALS
        while n >= 0:
            x = self._rest(x)
            n = _unknown(n) - VALS
        # hidden again, or LLVM keeps the n before the last step for this
        return self._env_word(Int(x) + VALS + _unknown(n))

    @always_inline
    def _pack(self, w: SIMD[DType.uint32, 4], c: Int, m: UInt64) -> SIMD[DType.uint32, 4]:
        """The words of w in the mask m, in order from place c, else 0."""
        comptime if CompilationTarget._has_feature["ssse3"]():
            return _shuffle(w, self.packs.unsafe_get(c * 16 + Int(m)))
        else:
            var r = SIMD[DType.uint32, 4](0)
            var to = c
            for i in range(4):
                if ((m >> UInt64(i)) & 1) != 0:
                    r[to] = w[i]
                    to += 1
            return r

    @always_inline
    def _compress(self, near: Near, c: UInt64, m: UInt64) -> Near:
        """The values of near that are in the low bits of m, in order from word
        c. The rest is 0."""
        comptime if HAS512:
            var v = near
            v = inlined_assembly["vpcompressd $1, ${0}{$2}{z}", Near, constraints="=v,v,^Yk", has_side_effect=False](v, UInt16(m & 0xFFFF))
            if c == 0:
                return v
            return inlined_assembly["vpexpandd $1, ${0}{$2}{z}", Near, constraints="=v,v,^Yk", has_side_effect=False](v, UInt16((0xFFFF << c) & 0xFFFF))
        else:
            return Near(0).insert[offset=0](self._pack(near.slice[4](), Int(c), m & 15))

    @always_inline
    def _reads(self, env: UInt32, m: UInt64) -> Near:
        """The values that env has in the slots m, one to W_READS of them, in
        order. Unused words are 0; how many there are follows from the
        node."""
        if m < UInt64(1 << NEAR):
            return self._compress(_at_address(self._env_place(env)).unsafe_load[width=NEAR](), 0, m)
        comptime if GATHERS:
            if m < UInt64(1 << VALS):
                return self._gather(self._env_place(env), m)
        return self._reads_far(env, m)

    @always_inline
    def _gather(self, place: Int, m: UInt64) -> Near:
        """The words at place in the mask m of VALS bits, one to four of them."""
        # a digit of 16 for each bit, all of it set or not
        var digits = _pdep(m, 0x1111_1111_1111_1111) * 15
        # which bits are set, first as digits, then as bytes and words
        var which = inlined_assembly["pextq $2, $1, $0", UInt64, constraints="=r,r,r", has_side_effect=False](UInt64(0xFEDC_BA98_7654_3210), digits)
        var at = bitcast[DType.uint8, 8](_pdep(which, 0x0F0F_0F0F)).slice[4]().cast[DType.uint32]()
        var mask = Int(Pointer(to=self.sp_tail.unsafe_get(Int(pop_count(m)) - 1)))
        var w = inlined_assembly["vmovdqu ($3), %xmm15\n\tvpgatherdd %xmm15, ($1,$2,4), $0", SIMD[DType.uint32, 4], constraints="=&x,r,x,r,0,~{xmm15}", has_side_effect=True](place, at, mask, SIMD[DType.uint32, 4](0))
        return Near(0).insert[offset=0](w)

    @no_inline
    def _reads_far(self, env: UInt32, m0: UInt64) -> Near:
        """_reads for slots further out."""
        var x = env
        var m = m0
        var c = UInt64(0)
        var r = Near(0)
        while m != 0:
            var g = m & 0xFFFF
            if g != 0:
                r |= self._reads_place_on(self._env_place(x), c, g)
                c += pop_count(g)
            m >>= UInt64(VALS)
            x = self._rest(x)
        return r

    @always_inline
    def _reads_place_on(self, place: Int, c0: UInt64, m0: UInt64) -> Near:
        """The values at place in the mask m0, from word c0 on."""
        comptime if NEAR == VALS:
            return self._compress(_at_address(place).unsafe_load[width=NEAR](), c0, m0)
        else:
            var p = _at_address(place)
            var c = c0
            var m = m0
            var r = Near(0)
            while m != 0:
                var g = m & UInt64((1 << NEAR) - 1)
                if g != 0:
                    r |= self._compress(p.unsafe_load[width=NEAR](), c, g)
                    c += pop_count(g)
                m >>= UInt64(NEAR)
                p = p.unsafe_offset(NEAR)
            return r

    @always_inline
    def _find_by_values[typed: Bool](mut self, env_at: Int, e: UInt32, k2: UInt64, mut at: Int, mut w: WKey) raises Self.F -> Bool:
        """Look up the term e, in the environment with the record at env_at, in
        wtab, for its type or its value. Whether its entry is at the place `at`.
        If not, w goes there with the result."""
        var me = self.masks[unsafe_offset=Int(e)]
        # one test shows for most terms that there are few variables, all near
        comptime SMALL = UInt64(1 << min(NEAR, W_READS))
        var reads: Near
        if me < SMALL:
            reads = self._compress(Pointer[Near, MutUntrackedOrigin](unsafe_from_address=env_at).unsafe_bitcast[UInt32]().unsafe_load[width=NEAR](), 0, me)
        elif Int(pop_count(me)) > W_READS:
            var env = self._env_id(env_at)
            var q = self.reps[unsafe_offset=Int(e)]
            w = self.wtab.key[typed, False](Near(0).insert[offset=0](SIMD[DType.uint32, 4](env, e, 0, 0)), q, k2)
            at = self.wtab.index[False](w)
            comptime if Self.V:
                if self.fv_noproj:
                    return False
            var p = self.wtab.at(at)
            return self.wtab.has[False](at, w) and self.same_values(p[unsafe_offset=0], p[unsafe_offset=1], env, e)
        else:
            reads = self._reads(self._env_id(env_at), me)
        w = self.wtab.key[typed, True](reads, self.reps[unsafe_offset=Int(e)], k2)
        at = self.wtab.index[True](w)
        comptime if Self.V:
            if self.fv_noproj:
                return False
        return self.wtab.has[True](at, w)

    # ------------------------------------------------------------------
    # copies

    def remap(mut self, env: UInt32, e: UInt32, r: UInt32) raises Self.F -> UInt32:
        """The trimmed environment in which r, the node that e is a copy of,
        means what e means in env."""
        var me = self.masks[unsafe_offset=Int(e)]
        var mr = self.masks[unsafe_offset=Int(r)]
        if me == mr:
            return self.trim(env, r)
        if env == 0 or me == 0:
            return 0
        if (me | mr) < UInt64(1 << VALS):
            return self._remap_near(env, me, mr)
        # both masks in one word, or for large ones the nodes; no environment
        # has an id one to four above another's, which tells apart what
        # trimtab holds (see also _trim_wide)
        var k1 = (mr << 32) | me
        var k2 = env + 1
        if ((me | mr) >> 32) != 0:
            k1 = (UInt64(r) << 32) | UInt64(e)
            k2 = env + 2
        var hit = self.trimtab.get(k1, k2)
        comptime if Self.V:
            hit = self._fv_use(F_REMAP, hit, env, e, r)
        if hit != NONE:
            return hit
        return self._remap_far(env, me, mr, k1, k2)

    @no_inline
    def _remap_near(mut self, env: UInt32, me: UInt64, mr: UInt64) raises Self.F -> UInt32:
        """The values in the slots me of env, in order, in the slots mr, for
        masks of VALS bits."""
        if 64 - Int(count_leading_zeros(me)) > Int(self._e_size(env)):
            raise self.fault("loose bound variable")
        var n = 64 - Int(count_leading_zeros(mr))
        if n == 1:
            return self.push_only(self._env_word(Int(env) + Int(count_trailing_zeros(me))))
        var out = _where(_below(n), Vals(self.dummy), Vals(NONE))
        comptime if NEAR == VALS:
            out = _spread_to(mr, self._compress(_at_address(self._env_place(env)).unsafe_load[width=NEAR](), 0, me).slice[VALS](), out)
        else:
            var a = me
            var b = mr
            while b != 0:
                out[Int(count_trailing_zeros(b))] = self._env_word(Int(env) + Int(count_trailing_zeros(a)))
                a &= a - 1
                b &= b - 1
        return self._known_by(out, 0, UInt32(n) * ENV_ONE + ENV_KNOWN)

    @no_inline
    def _remap_far(mut self, env: UInt32, me: UInt64, mr: UInt64, k1: UInt64, k2: UInt32) raises Self.F -> UInt32:
        """_remap_near for any masks."""
        if 64 - Int(count_leading_zeros(me)) > Int(self._e_size(env)):
            raise self.fault("loose bound variable")
        var n = 64 - Int(count_leading_zeros(mr))
        var base = self._blank(n)
        var a = me
        var b = mr
        while b != 0:
            base[unsafe_offset=Int(count_trailing_zeros(b))] = self._env_at(env, UInt32(count_trailing_zeros(a)))
            a &= a - 1
            b &= b - 1
        var r = self._env_stack(base, n)
        self.sp = Int(base)
        self.trimtab.put(k1, k2, r)
        return r

    # ------------------------------------------------------------------
    # environment trimming

    @always_inline
    def sup(mut self, e: UInt32) raises Self.F -> UInt64:
        """The loose bound variables of e as a mask; bit 63 stands for every
        index from 63 up."""
        if Int(e) < self.loaded:
            return self.masks[unsafe_offset=Int(e)]
        return self._sup_slow(e)

    @always_inline
    def _root(mut self, e: UInt32) raises Self.F -> UInt32:
        """e, which must be a loaded node, and so everything below it, and
        closed. The expressions that enter evaluation and inference pass here
        once, with the empty environment. A binder's body gets one more slot
        than the binder had, and trimming keeps every slot that is read, so an
        environment always has a slot for each loose variable of the
        expression it is used with. The verify modes check that everywhere."""
        if Int(e) >= self.loaded:
            raise self.fault("scratch expression")
        if self.elbr(e) != 0:
            raise self.fault("loose bound variable")
        return e

    @no_inline
    def _fv_scope(mut self, env: UInt32, e: UInt32) raises Self.F:
        """What _root says about e and env."""
        if Int(e) >= self.loaded:
            raise self.fault("scratch expression")
        if self.elbr(e) > self._e_size(env):
            self._fv_mismatch("scope", env, e)
            raise self.fault("loose bound variable")

    @no_inline
    def _sup_slow(mut self, e: UInt32) raises Self.F -> UInt64:
        if self.elbr(e) == 0:
            return 0
        var hit = self.sup_s.get(UInt64(e), UInt64(self.decl_no))
        if hit != NONE:
            return self.sup_lo_s.unsafe_get(Int(hit))
        var k = self.ek(e)
        var m: UInt64 = 0
        if _is_bvar(k):
            var i = self.ea(e)
            m = (UInt64(1) << UInt64(i)) if i < 63 else (UInt64(1) << 63)
        elif k == E_APP:
            m = self.sup(self.ea(e)) | self.sup(self.eb(e))
        elif is_binder(k):
            m = self.sup(self.ea(e)) | _down(self.sup(self.eb(e)))
        elif k == E_LET:
            m = self.sup(self.ea(e)) | self.sup(self.eb(e)) | _down(self.sup(self.ec(e)))
        elif k == E_PROJ:
            m = self.sup(self.ea(e))
        self.sup_s.put(UInt64(e), UInt64(self.decl_no), UInt32(len(self.sup_lo_s)))
        self.sup_lo_s.append(m)
        return m

    def agree(self, o: UInt32, env: UInt32, m: UInt64) -> Bool:
        """Whether o and env hold the same value in every slot of m, which
        is exact."""
        var a = o
        var b = env
        var mm = m
        while mm != 0:
            if a == b:
                return True
            if _differ(self._nears(a), self._nears(b), mm):
                return False
            mm >>= UInt64(VALS)
            if mm == 0:
                return True
            a = self._rest(a)
            b = self._rest(b)
        return True

    @always_inline
    def same_values(mut self, o: UInt32, oe: UInt32, env: UInt32, e: UInt32) raises Self.F -> Bool:
        """Whether oe, a copy of e, reads in o the values that e reads in
        env."""
        var me = self.masks[unsafe_offset=Int(e)]
        var mo = self.masks[unsafe_offset=Int(oe)]
        if me == mo:
            if (me >> 63) != 0:
                # a node with a wide mask is a copy of itself only
                return oe == e and self._agree_wide(o, env, e)
            return self.agree(o, env, me)
        return self._same_values(o, mo, env, me)

    def _same_values(self, o: UInt32, mo0: UInt64, env: UInt32, me0: UInt64) -> Bool:
        """Whether the slots mo0 of o hold, in order, what the as many slots
        me0 of env do."""
        comptime if NEAR == VALS:
            if (mo0 | me0) < UInt64(1 << VALS):
                var x = self._compress(_at_address(self._env_place(o)).unsafe_load[width=NEAR](), 0, mo0)
                return not _differ(x.slice[VALS](), self._compress(_at_address(self._env_place(env)).unsafe_load[width=NEAR](), 0, me0).slice[VALS](), 0xFFFF)
        var mo = mo0
        var me = me0
        while me != 0:
            if self._env_at(o, UInt32(count_trailing_zeros(mo))) != self._env_at(env, UInt32(count_trailing_zeros(me))):
                return False
            mo &= mo - 1
            me &= me - 1
        return True

    def trim(mut self, env: UInt32, e: UInt32) raises Self.F -> UInt32:
        """env with every slot that e does not read replaced by the dummy and
        the slots past the last one read dropped."""
        if env == 0:
            return 0
        var m = self.masks[unsafe_offset=Int(e)]
        if m == 0:
            return 0
        if (m >> 63) != 0:
            return self._trim_wide(env, e)
        var n = 64 - Int(count_leading_zeros(m))
        var size = self._esize(env)
        if UInt32(n) > size >> ENV_SHIFT:
            raise self.fault("loose bound variable")
        var whole = (m & (m + 1)) == 0 and UInt32(n) == size >> ENV_SHIFT
        if whole and (size & ENV_KNOWN) != 0:
            return env
        if n <= VALS:
            return self._trim_near(env, m, n, env if whole else 0)
        var hit = self.trimtab.get(m, env)
        comptime if Self.V:
            hit = self._fv_use(F_TRIM, hit, env, e)
        if hit != NONE:
            return hit
        return self._trim_far(env, m, n)

    @no_inline
    def _trim_near(mut self, env: UInt32, m: UInt64, n: Int, own: UInt32) raises Self.F -> UInt32:
        """trim for a mask m of n bits, VALS or less. own is env if it is what
        it would be trimmed to."""
        if n == 1:
            return self.push_only(self._env_word(Int(env)))
        var w = _where(m, self._nears(env), _where(_below(n), Vals(self.dummy), Vals(NONE)))
        return self._known_by(w, 0, UInt32(n) * ENV_ONE + ENV_KNOWN, own)

    @no_inline
    def _trim_far(mut self, env: UInt32, m: UInt64, n: Int) raises Self.F -> UInt32:
        """trim for a mask m of n bits, more than VALS."""
        var base = self._reserve(n + VALS)
        var x = env
        for i in range(0, n, VALS):
            base.unsafe_offset(i).unsafe_store(_where(m >> UInt64(i), self._nears(x), Vals(self.dummy)))
            x = self._rest(x)
        var r = self._env_stack(base, n)
        self.sp = Int(base)
        self.trimtab.put(m, env, r)
        return r

    # A mask says of variable 63 and those above only that there are some, and
    # below a binder it may name too many of the others. Terms under many
    # binders are common in long symbolic proofs, and trimming them needs the
    # exact variables.

    @no_inline
    def _far_reads(mut self, e: UInt32) raises Self.F -> Int:
        """Where in wide_bits the variables that e reads start. e has a wide
        mask and elbr(e) of them at most."""
        var i = self.widetab.find(UInt64(e), 0)
        var at = self.widetab.val(i)
        if at != NONE:
            return Int(at)
        self.tick()
        var words = (Int(self.elbr(e)) + 63) // 64
        var l = List[UInt64](length=words, fill=0)
        var k = self.ek(e)
        if _is_bvar(k):
            var v = Int(self.ea(e))
            l[v // 64] = UInt64(1) << UInt64(v % 64)
        elif k == E_APP:
            self._wide_add(l, self.ea(e), False)
            self._wide_add(l, self.eb(e), False)
        elif k == E_LAM or k == E_PI:
            self._wide_add(l, self.ea(e), False)
            self._wide_add(l, self.eb(e), True)
        elif k == E_LET:
            self._wide_add(l, self.ea(e), False)
            self._wide_add(l, self.eb(e), False)
            self._wide_add(l, self.ec(e), True)
        elif k == E_PROJ:
            self._wide_add(l, self.ea(e), False)
        else:
            raise self.fault("unexpected expression kind")
        at = UInt32(len(self.wide_bits))
        self.wide_bits.extend(l^)
        self.widetab.put(UInt64(e), 0, at)
        comptime if Self.V:
            if self.fv_on:
                self._fv_wide(e, Int(at))
        return Int(at)

    def _wide_add(mut self, mut l: List[UInt64], e: UInt32, under: Bool) raises Self.F:
        """Add to l the variables that e reads, seen from outside a binder
        when e is under one."""
        var m = self.masks[unsafe_offset=Int(e)]
        if (m >> 63) == 0:
            l[0] |= m >> 1 if under else m
            return
        var at = self._far_reads(e)
        var words = (Int(self.elbr(e)) + 63) // 64
        for j in range(words):
            var w = self.wide_bits.unsafe_get(at + j)
            if under:
                w >>= 1
                if j + 1 < words:
                    w |= self.wide_bits.unsafe_get(at + j + 1) << 63
            # under a binder the last word may be empty and past the end
            if w != 0:
                l[j] |= w

    @no_inline
    def _agree_wide(mut self, o: UInt32, env: UInt32, e: UInt32) raises Self.F -> Bool:
        """agree for the variables of a term with a wide mask."""
        if self.steps() < self.x_wide or Int(self.elbr(e)) >= WIDE_VARS:
            return False
        var at = self._far_reads(e)
        var a = o
        var b = env
        for i in range(0, Int(self.elbr(e)), VALS):
            if a == b:
                return True
            if _differ(self._nears(a), self._nears(b), (self.wide_bits.unsafe_get(at + i // 64) >> UInt64(i % 64)) & 0xFFFF):
                return False
            a = self._rest(a)
            b = self._rest(b)
        return True

    @no_inline
    def _trim_wide(mut self, env: UInt32, e: UInt32) raises Self.F -> UInt32:
        """trim for a term with a wide mask."""
        var n = Int(self.elbr(e))
        if self.steps() < self.x_wide or n >= WIDE_VARS:
            return self._known_env(env)
        var k1 = (UInt64(e) << 32) | UInt64(e)
        var k2 = env + 3
        var hit = self.trimtab.get(k1, k2)
        comptime if Self.V:
            hit = self._fv_use(F_TRIM, hit, env, e)
        if hit != NONE:
            return hit
        if n > Int(self._e_size(env)):
            raise self.fault("loose bound variable")
        var at = self._far_reads(e)
        var base = self._reserve(n + VALS)
        var x = env
        for i in range(0, n, VALS):
            var read = self.wide_bits.unsafe_get(at + i // 64) >> UInt64(i % 64)
            base.unsafe_offset(i).unsafe_store(_where(read, self._nears(x), Vals(self.dummy)))
            x = self._rest(x)
        var r = self._env_stack(base, n)
        self.sp = Int(base)
        self.trimtab.put(k1, k2, r)
        return r

    # ------------------------------------------------------------------
    # levels

    def sub(mut self, d: Decl, ll: UInt32) raises Self.F -> UInt32:
        if d.lparams_len == 0:
            return 0
        # the key holds up to three names themselves, or for more NONE, which is
        # no name, and the number of the list
        var k1: UInt64
        var k2 = UInt64(ll)
        ref ids = self.tc[].env[].ids
        var off = Int(d.lparams_off)
        if d.lparams_len <= 3:
            k1 = (UInt64(ids.unsafe_get(off)) << 32) | UInt64(NONE)
            if d.lparams_len >= 2:
                k1 = (k1 ^ UInt64(NONE)) | UInt64(ids.unsafe_get(off + 1))
                k2 |= UInt64(ids.unsafe_get(off + 2) if d.lparams_len == 3 else NONE) << 32
        else:
            k1 = (UInt64(NONE) << 32) | self.lparams_id(d)
        var hit = self.utab.get(k1, k2)
        if hit != NONE:
            comptime if Self.V:
                if self.fv_on and self._fv_pick():
                    self._fv_sub(d, ll, hit)
            return hit
        if self._identity_sub(d, ll):
            self.utab.put(k1, k2, 0)
            return 0
        comptime if Self.SH:
            var shared = self._shared_sub(d, ll)
            self.utab.put(k1, k2, shared)
            return shared
        var id = UInt32(len(self.u_poff))
        if id >= MAX_SUBS:
            raise self.fault("level substitution limit")
        self.u_poff.append(d.lparams_off)
        self.u_n.append(UInt32(min(Int(d.lparams_len), self.tc[].num_levels(ll))))
        self.u_ll.append(ll)
        self.utab.put(k1, k2, id)
        return id

    @no_inline
    def _shared_sub(mut self, d: Decl, ll: UInt32) raises Self.F -> UInt32:
        """With SH: the substitution of the levels ll for d's parameters, the
        same number in every process. Looking one up takes no lock: a slot of
        the table gets its number once, after the substitution was written.
        They are few, so one lock is enough for adding them."""
        var n = min(Int(d.lparams_len), self.tc[].num_levels(ll))
        var off = Int(d.lparams_off)
        var ids = self.tc[].env[].ids.unsafe_ptr()
        var h = _crc(UInt64(n), UInt64(ll))
        for j in range(n):
            h = _crc(h, UInt64(ids[unsafe_offset=off + j]))
        var poff = _at_address(SH_U)
        var un = _at_address(SH_U + 4 * Int(MAX_SUBS))
        var ull = _at_address(SH_U + 8 * Int(MAX_SUBS))
        var t = _at_address(SH_U + 16 * Int(MAX_SUBS))
        var i = Int(h) & SH_UTAB_MASK
        var locked = False
        var id: UInt32
        while True:
            id = Atomic[UInt32].load(t.unsafe_offset(i))
            if id == 0:
                if not locked:
                    # the slot may get a number before the lock is taken
                    lock(H_LOCK)
                    locked = True
                    continue
                id = UInt32(u64_at(H_SUBS)[])
                if id < MAX_SUBS:
                    poff[unsafe_offset=Int(id)] = d.lparams_off
                    un[unsafe_offset=Int(id)] = UInt32(n)
                    ull[unsafe_offset=Int(id)] = ll
                    u64_at(H_SUBS)[] = UInt64(id) + 1
                    Atomic[UInt32].store(t.unsafe_offset(i), id)
                break
            if ull[unsafe_offset=Int(id)] == ll and Int(un[unsafe_offset=Int(id)]) == n:
                var o = Int(poff[unsafe_offset=Int(id)])
                var j = 0
                while j < n and ids[unsafe_offset=o + j] == ids[unsafe_offset=off + j]:
                    j += 1
                if j == n:
                    break
            i = (i + 1) & SH_UTAB_MASK
        if locked:
            unlock(H_LOCK)
        if id > MAX_SUBS // 2:
            Atomic[UInt64].store(u64_at(H_WANT), 1)
            if id >= MAX_SUBS:
                raise self.fault("level substitution limit")
        return id

    @always_inline
    def _u_poff(self, sub: Int) -> UInt32:
        """Where in the environment's ids the parameters of a substitution
        start."""
        comptime if Self.SH:
            return _at_address(SH_U)[unsafe_offset=sub]
        else:
            return self.u_poff.unsafe_get(sub)

    @always_inline
    def _u_n(self, sub: Int) -> UInt32:
        comptime if Self.SH:
            return _at_address(SH_U + 4 * Int(MAX_SUBS))[unsafe_offset=sub]
        else:
            return self.u_n.unsafe_get(sub)

    @always_inline
    def _u_ll(self, sub: Int) -> UInt32:
        comptime if Self.SH:
            return _at_address(SH_U + 8 * Int(MAX_SUBS))[unsafe_offset=sub]
        else:
            return self.u_ll.unsafe_get(sub)

    @no_inline
    def _fv_sub(mut self, d: Decl, ll: UInt32, hit: UInt32):
        """The substitution hit must put ll for d's own parameters."""
        if hit == 0:
            if not self._identity_sub(d, ll):
                self._fv_mismatch("identity levels", ll, hit)
            return
        var o = Int(self._u_poff(Int(hit)))
        var n = Int(self._u_n(Int(hit)))
        var ok = self._u_ll(Int(hit)) == ll and n == min(Int(d.lparams_len), self.tc[].num_levels(ll))
        ref ids = self.tc[].env[].ids
        for i in range(n):
            ok = ok and ids[o + i] == ids[Int(d.lparams_off) + i]
        if not ok:
            self._fv_mismatch("levels", ll, hit)

    def _identity_sub(mut self, d: Decl, ll: UInt32) -> Bool:
        """Whether ll is d's own parameter list, so instantiating is the
        identity."""
        var n = Int(d.lparams_len)
        if Int(self.s[].ll_len.unsafe_get(Int(ll))) != n:
            return False
        var o = Int(self.s[].ll_off.unsafe_get(Int(ll)))
        for i in range(n):
            var l = self.s[].ll_items.unsafe_get(o + i)
            if self.s[].l_kind.unsafe_get(Int(l)) != L_PARAM:
                return False
            if self.s[].l_a.unsafe_get(Int(l)) != self.tc[].env[].ids[Int(d.lparams_off) + i]:
                return False
        return True

    def inst_level(mut self, sub: UInt32, l: UInt32) raises Self.F -> UInt32:
        if sub == 0:
            return l
        var hit = self.lvtab.get(UInt64(l), sub)
        comptime if Self.V:
            hit = self._fv_use(F_LEVEL, hit, sub, l)
        if hit != NONE:
            return hit
        var si = Int(sub)
        var r = level_instantiate_at(self.s, l, self.tc[].env[].ids, Int(self._u_poff(si)), Int(self._u_n(si)), Int(self.s[].ll_off.unsafe_get(Int(self._u_ll(si)))))
        self.lvtab.put(UInt64(l), sub, r)
        return r

    @always_inline
    def inst_ll(mut self, sub: UInt32, ll: UInt32) raises Self.F -> UInt32:
        if sub == 0 or ll == 0:
            return ll
        var hit = self.lltab.get(UInt64(ll), sub)
        comptime if Self.V:
            hit = self._fv_use(F_LEVELS, hit, sub, ll)
        if hit != NONE:
            return hit
        return self._inst_ll_miss(sub, ll)

    @always_inline
    def _inst_node_ll(mut self, sub: UInt32, ll: UInt32) raises Self.F -> UInt32:
        """inst_ll for the levels of a node with F_LPARAM, which are not none,
        and a sub other than 0."""
        comptime if Self.V:
            var hit = self._fv_use(F_LEVELS, self.lltab.get(UInt64(ll), sub), sub, ll)
            return hit if hit != NONE else self._inst_ll_miss(sub, ll)
        else:
            var at = self.lltab.index(UInt64(ll), sub)
            if self.lltab.has_at(at, UInt64(ll), sub):
                return self.lltab.value_at(at)
            return self._inst_ll_miss(sub, ll)

    @no_inline
    def _inst_ll_miss(mut self, sub: UInt32, ll: UInt32) raises Self.F -> UInt32:
        var s = self.s
        var n = Int(s[].ll_len.unsafe_get(Int(ll)))
        if n > 3:
            return self._inst_ll_long(sub, ll, n)
        # the stack has room for these without a reservation
        var items = _at_address(self.sp)
        items.unsafe_store(SIMD[DType.uint32, 4](NONE))
        self._inst_items(sub, ll, n, items)
        var a = _pair(items, 0)
        var b = items[unsafe_offset=2]
        var r = self.listtab.get(a, b)
        comptime if Self.V:
            if r != NONE and r != self._level_list(items, n):
                self._fv_mismatch("list of levels", ll, sub)
        if r == NONE:
            r = self._level_list(items, n)
            self.listtab.put(a, b, r)
        self.lltab.put(UInt64(ll), sub, r)
        return r

    @no_inline
    def _inst_ll_long(mut self, sub: UInt32, ll: UInt32, n: Int) raises Self.F -> UInt32:
        var items = self._reserve(n)
        self._inst_items(sub, ll, n, items)
        self.sp = Int(items)
        var r = self._level_list(items, n)
        self.lltab.put(UInt64(ll), sub, r)
        return r

    @always_inline
    def _inst_items(mut self, sub: UInt32, ll: UInt32, n: Int, items: Pointer[UInt32, MutUntrackedOrigin]) raises Self.F:
        """The n levels of the list ll under sub."""
        var s = self.s
        var si = Int(sub)
        var pn = Int(self._u_n(si))
        # no list of levels is added here
        var all = s[].ll_items.unsafe_ptr()
        var have = all.unsafe_offset(Int(s[].ll_off.unsafe_get(Int(ll))))
        var give = all.unsafe_offset(Int(s[].ll_off.unsafe_get(Int(self._u_ll(si)))))
        var names = self.tc[].env[].ids.unsafe_ptr().unsafe_offset(Int(self._u_poff(si)))
        var i = 0
        while i < n:
            var x = have[unsafe_offset=i]
            if s[].l_kind.unsafe_get(Int(x)) == L_PARAM:
                var name = s[].l_a.unsafe_get(Int(x))
                var j = 0
                while j < pn:
                    if names[unsafe_offset=j] == name:
                        x = give[unsafe_offset=j]
                        break
                    j += 1
            elif s[].l_has_param.unsafe_get(Int(x)):
                x = self.inst_level(sub, x)
            items[unsafe_offset=i] = x
            i += 1

    @no_inline
    def _level_list(mut self, items: Pointer[UInt32, MutUntrackedOrigin], n: Int) -> UInt32:
        """The list of the n levels at items."""
        if n == 0:
            return 0
        var h = mix(LIST_HASH, UInt64(n))
        for i in range(n):
            h = mix(h, UInt64(self.s[].l_hash.unsafe_get(Int(items[unsafe_offset=i]))))
        comptime if Self.SH:
            return self.s[]._shared_level_list(items, n, fold(h))
        else:
            return self.s[].level_list_at(items, n, fold(h))

    # ------------------------------------------------------------------
    # evaluation

    @always_inline
    def _ctx(self, env: UInt32, sub: UInt32) -> UInt64:
        """The first key of evtab: what a term is evaluated in. The terms in
        an application share it."""
        return (UInt64(env) << 32) | UInt64(sub)

    @always_inline
    def _node_key(self, e: UInt32) -> Scalar[Self.EV_K2]:
        """The second key of evtab."""
        comptime if Self.V:
            return Scalar[Self.EV_K2](UInt64(e) | (self.fv_epoch << 32))
        return Scalar[Self.EV_K2](e)

    @always_inline
    def ev(mut self, env: UInt32, sub: UInt32, e: UInt32) raises Self.F -> UInt32:
        """eval, with near variables looked up without a call."""
        if _is_near(e):
            return self._env_near(env, self.ea(e))
        return self._eval_node(env, sub, e)

    def eval(mut self, env: UInt32, sub0: UInt32, e: UInt32) raises Self.F -> UInt32:
        if _is_near(e):
            return self._env_near(env, self.ea(e))
        return self._eval_node(env, sub0, e)

    @always_inline
    def _eval_node(mut self, env: UInt32, sub0: UInt32, e: UInt32) raises Self.F -> UInt32:
        """eval for anything but a near variable."""
        return self._eval_in(self._ctx(env, sub0), e)

    @always_inline
    def _eval_in(mut self, ctx: UInt64, e: UInt32) raises Self.F -> UInt32:
        """_eval_node with the environment and the substitution as _ctx packs
        them."""
        # only a closed term is looked at for universe parameters: with
        # variables, hardly any is met again under another substitution
        if self.elbr(e) == 0:
            return self._eval_at(ctx & 0xFFFF_FFFF if self.elp(e) else UInt64(0), e)
        return self._eval_at(ctx, e)

    @always_inline
    def _eval_at(mut self, ctx: UInt64, e: UInt32) raises Self.F -> UInt32:
        """The value for exactly this key of evtab."""
        var k = self.ek(e)
        var at = self.evtab.index(ctx, self._node_key(e))
        if self.evtab.has_at(at, ctx, self._node_key(e)):
            var hit = self.evtab.value_at(at)
            comptime if Self.V:
                if self.fv_on:
                    self._fv_eval(e, k, ctx, hit)
            return hit
        if k == E_APP:
            return self._eval_app(e, ctx, at)
        if is_binder(k):
            return self._eval_binder(e, ctx, at)
        if _is_bvar(k):
            return self.env_get(UInt32(ctx >> 32), self.ea(e))
        return self._eval_miss(e, k, ctx, at)

    @no_inline
    def _eval_miss(mut self, e: UInt32, k: UInt8, ctx: UInt64, at: Int) raises Self.F -> UInt32:
        """The value of node e in ctx, for slot at of evtab."""
        var en = UInt32(ctx >> 32)
        if _is_bvar(k):
            return self.env_get(en, self.ea(e))
        var sub = UInt32(ctx & 0xFFFF_FFFF)
        comptime if Self.V:
            self._fv_scope(en, e)
        self.tick()
        if COUNTS:
            self._dbg_eval(e, en)
        var r: UInt32
        if k == E_SORT:
            r = self.mk_sort(self.inst_level(sub, self.ea(e)))
        elif k == E_CONST:
            r = self.mk_const(self.ea(e), self.inst_ll(sub, self.eb(e)))
        elif k == E_LET:
            var v = self.eval(en, sub, self.eb(e))
            r = self.eval(self.push(en, v), sub, self.ec(e))
        elif k == E_PROJ:
            var sv = self.eval(en, sub, self.ea(e))
            r = self.proj(self.eb(e), self.ec(e), sv)
        elif k == E_NAT:
            r = self.nat_value(lit_limbs(self.s, e))
        elif k == E_STR:
            r = self.mk(V_STR, e, 0, 0, 0)
        elif k == E_BYTES:
            r = self.mk(V_BYTES, self.ea(e), 0, 0, 0)
        else:
            raise self.fault("unexpected expression kind")
            return NONE
        self.evtab.put_at(at, ctx, self._node_key(e), r)
        return r

    @no_inline
    def _eval_binder(mut self, e: UInt32, ctx: UInt64, at: Int) raises Self.F -> UInt32:
        """_eval_miss for a lambda or a Pi. Its value is made from the first
        node it is a copy of."""
        var en = UInt32(ctx >> 32)
        var sub = UInt32(ctx & 0xFFFF_FFFF)
        comptime if Self.V:
            self._fv_scope(en, e)
        var q = self.reps[unsafe_offset=Int(e)]
        var te = UInt32(0)
        var pi = 0
        var w = WKey(Near(0), 0, 0)
        if en != 0:
            if self._find_by_values[False](self._ctx_place(ctx), e, ctx, pi, w):
                var hit = self.wtab.result(pi)
                self.evtab.put_at(at, ctx, self._node_key(e), hit)
                comptime if Self.V:
                    if self.fv_on:
                        self._fv_copy(e, ctx, hit)
                return hit
            if Int(pop_count(self.masks[unsafe_offset=Int(e)])) <= W_READS:
                te = self._env_from(self.masks[unsafe_offset=Int(q)], w.w)
            else:
                te = self.remap(en, e, q)
        self.tick()
        if COUNTS:
            self._dbg_eval(e, en)
        var nd = node_ptr()[unsafe_offset=Int(q)]
        var r: UInt32
        if _kind(nd.info) == E_LAM:
            r = self._lam(te, sub, nd.a, self.clo(te, sub, nd.b, False))
        else:
            var dom = self.ev(te, sub, nd.a)
            r = self.mk_pi(dom, self.clo(te, sub, nd.b, False))
        self.evtab.put_at(at, ctx, self._node_key(e), r)
        if en != 0:
            self.wtab.put(pi, w, r)
        return r

    @no_inline
    def _eval_app(mut self, e: UInt32, ctx: UInt64, at: Int) raises Self.F -> UInt32:
        """_eval_miss for an application."""
        comptime if Self.V:
            self._fv_scope(UInt32(ctx >> 32), e)
        var pi = 0
        var w = WKey(Near(0), 0, 0)
        var place = self._ctx_place(ctx)
        if self._find_by_values[False](place, e, ctx, pi, w):
            var hit = self.wtab.result(pi)
            self.evtab.put_at(at, ctx, self._node_key(e), hit)
            comptime if Self.V:
                if self.fv_on:
                    self._fv_copy(e, ctx, hit)
            return hit
        if COUNTS:
            self._dbg_eval(e, UInt32(ctx >> 32))
        var n = Int(self.ec(e))
        # the arguments' places on the stack, which never moves
        var lo = self._reserve(n)
        var head = Int(e)
        var i = n
        while True:
            i -= 1
            ref nd = node_ptr()[unsafe_offset=head]
            var b = nd.b
            head = Int(nd.a)
            if _is_near(b):
                var j = self.ea(b)
                if HAS512 or j < UInt32(VALS):
                    lo[unsafe_offset=i] = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=place + (Int(j) << 2))[]
                else:
                    lo[unsafe_offset=i] = self._env_at(UInt32(ctx >> 32), j)
            else:
                lo[unsafe_offset=i] = self._eval_in(ctx, b)
            if i == 0:
                break
        var sub = UInt32(ctx & 0xFFFF_FFFF)
        var f = UInt32(head)
        comptime if Self.V:
            if self.ek(f) == E_APP:
                raise self.fault("argument count")
        var r: UInt32
        if _is_kind(f, E_CONST):
            r = NONE
            if n <= 2 and self.eb(f) == 0:
                r = self._nat_call(self.ea(f), lo, n)
            if r == NONE:
                var sp = self._intern_args[True](lo, n)
                var c: UInt64
                if sub != 0 and self.elp(f):
                    c = UInt64(self.ea(f)) | (UInt64(self._inst_node_ll(sub, self.eb(f))) << 32)
                else:
                    c = self.eab(f)
                r = self._mk_capp[True](c, sp)
        else:
            r = self.apply_at(self.eval(UInt32(ctx >> 32), sub, f), lo, n)
        self.sp = Int(lo)
        self.evtab.put_at(at, ctx, self._node_key(e), r)
        self.wtab.put(pi, w, r)
        return r

    # Evaluation on the argument stack. The types of a function are evaluated in
    # an environment that nothing else needs afterwards: the values of its
    # arguments. They lie on the stack, the last one first, as in ERec.near, so
    # an argument is added by one store and no record is made. `place` is the
    # address of the last one. Such an environment has no id, so evtab can't
    # know it; wtab finds terms by the values they read.

    @always_inline
    def _word_on(self, place: Int, i: UInt32) -> UInt32:
        """Variable i."""
        return Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=place + (Int(i) << 2))[]

    @always_inline
    def _reads_place(self, place: Int, m: UInt64) -> Near:
        """_reads for the values at place."""
        var p = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=place)
        if m < UInt64(1 << NEAR):
            return self._compress(p.unsafe_load[width=NEAR](), 0, m)
        comptime if GATHERS:
            if m < UInt64(1 << VALS):
                return self._gather(place, m)
        return self._reads_place_far(place, m)

    @no_inline
    def _reads_place_far(self, place: Int, m0: UInt64) -> Near:
        var m = m0
        var p = place
        var c = UInt64(0)
        var r = Near(0)
        while m != 0:
            var g = m & 0xFFFF
            if g != 0:
                r |= self._reads_place_on(p, c, g)
                c += pop_count(g)
            m >>= UInt64(VALS)
            p += 4 * VALS
        return r

    @always_inline
    def _wtab_has(self, at: Int, w: WKey) -> Bool:
        """Whether wtab knows a term with few variables."""
        comptime if Self.V:
            if self.fv_noproj:
                return False
        return self.wtab.has[True](at, w)

    @always_inline
    def _ev_on(mut self, place: Int, sub: UInt32, e: UInt32) raises Self.F -> UInt32:
        """eval of e with the variables at place."""
        var info = node_ptr()[unsafe_offset=Int(e)].info
        if _info_near(info):
            return self._word_on(place, self.ea(e))
        if (info >> _LBR_SHIFT) == 0:
            return self._eval_at(UInt64(sub) if (info & LPARAM_INFO) != 0 else UInt64(0), e)
        if _kind(info) == E_APP:
            return self._app_on(e, place, sub)
        return self._rest_on(e, place, sub)

    @no_inline
    def _rest_on(mut self, e: UInt32, place: Int, sub: UInt32) raises Self.F -> UInt32:
        """_ev_on for a term with variables that is no application."""
        var k = self.ek(e)
        if _is_bvar(k):
            return self._word_on(place, self.ea(e))
        if k == E_PROJ:
            var sv = self._ev_on(place, sub, self.ea(e))
            return self.proj(self.eb(e), self.ec(e), sv)
        var me = self.masks[unsafe_offset=Int(e)]
        if not is_binder(k) or Int(pop_count(me)) > W_READS:
            return self._wide_on(e, place, sub)
        var q = self.reps[unsafe_offset=Int(e)]
        var w = self.wtab.key[False, True](self._reads_place(place, me), q, UInt64(sub))
        var at = self.wtab.index[True](w)
        if self._wtab_has(at, w):
            comptime if Self.V:
                if self.fv_on:
                    self._fv_place(e, place, sub, self.wtab.result(at))
            return self.wtab.result(at)
        var te = self._env_from(self.masks[unsafe_offset=Int(q)], w.w)
        self.tick()
        var nd = node_ptr()[unsafe_offset=Int(q)]
        var r: UInt32
        if _kind(nd.info) == E_LAM:
            r = self._lam(te, sub, nd.a, self.clo(te, sub, nd.b, False))
        else:
            var dom = self.ev(te, sub, nd.a)
            r = self.mk_pi(dom, self.clo(te, sub, nd.b, False))
        self.wtab.put(at, w, r)
        return r

    @no_inline
    def _wide_on(mut self, e: UInt32, place: Int, sub: UInt32) raises Self.F -> UInt32:
        """_ev_on in an environment made for it, for terms of many variables
        and rare ones."""
        return self._eval_at(self._ctx(self._env_stack(_at_address(place), Int(self.elbr(e))), sub), e)

    @no_inline
    def _app_on(mut self, e: UInt32, place: Int, sub: UInt32) raises Self.F -> UInt32:
        """_eval_app with the variables at place."""
        var me = self.masks[unsafe_offset=Int(e)]
        var reads: Near
        # one test shows for most terms that there are few variables, all near
        if me < UInt64(1 << min(NEAR, W_READS)):
            reads = self._compress(Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=place).unsafe_load[width=NEAR](), 0, me)
        elif Int(pop_count(me)) > W_READS:
            return self._wide_on(e, place, sub)
        else:
            reads = self._reads_place(place, me)
        var w = self.wtab.key[False, True](reads, self.reps[unsafe_offset=Int(e)], UInt64(sub))
        var at = self.wtab.index[True](w)
        if self._wtab_has(at, w):
            comptime if Self.V:
                if self.fv_on:
                    self._fv_place(e, place, sub, self.wtab.result(at))
            return self.wtab.result(at)
        var n = Int(self.ec(e))
        var lo = self._reserve(n)
        var head = Int(e)
        var i = n
        while True:
            i -= 1
            ref nd = node_ptr()[unsafe_offset=head]
            var b = nd.b
            head = Int(nd.a)
            lo[unsafe_offset=i] = self._ev_on(place, sub, b)
            if i == 0:
                break
        var f = UInt32(head)
        var r: UInt32
        if _is_kind(f, E_CONST):
            r = NONE
            if n <= 2 and self.eb(f) == 0:
                r = self._nat_call(self.ea(f), lo, n)
            if r == NONE:
                var sp = self._intern_args[True](lo, n)
                var c: UInt64
                if sub != 0 and self.elp(f):
                    c = UInt64(self.ea(f)) | (UInt64(self._inst_node_ll(sub, self.eb(f))) << 32)
                else:
                    c = self.eab(f)
                r = self._mk_capp[True](c, sp)
        else:
            r = self.apply_at(self._ev_on(place, sub, f), lo, n)
        self.sp = Int(lo)
        self.wtab.put(at, w, r)
        return r

    @always_inline
    def _fits(self, env: UInt32) -> Bool:
        """Whether _spread can take env."""
        return self._esize(env) < UInt32(VALS + 1) * ENV_ONE

    @always_inline
    def _spread(self, env: UInt32, to: Int):
        """Put the values of env, at most VALS, at `to` and up, where there is
        room for VALS."""
        Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=to).unsafe_store(self._nears(env))

    @always_inline
    def _frame(mut self, env: UInt32, n: Int) raises Self.F -> Int:
        """The place for the values of env, which _fits, with room for n more
        before them. The caller sets sp back to n words below."""
        var place = Int(self._reserve(n + VALS)) + 4 * n
        self._spread(env, place)
        return place

    @always_inline
    def _add_on(self, mut place: Int, v: UInt32):
        place -= 4
        _at_address(place)[] = v

    def apply(mut self, f0: UInt32, args: List[UInt32], start: Int, n: Int) raises Self.F -> UInt32:
        var f = f0
        var i = start
        var end = start + n
        while i < end:
            var k = self.kind(f)
            if k == V_LAM:
                self.tick()
                var c = Int(self.vals.unsafe_get(Int(f)).b)
                var env = self.push[True](self.clos.unsafe_get(c).env, args.unsafe_get(i))
                var body = self.clos.unsafe_get(c).body
                i += 1
                while i < end and self.ek(body) == E_LAM:
                    env = self.push[True](env, args.unsafe_get(i))
                    body = self.eb(body)
                    i += 1
                f = self.eval(env, (self.clos.unsafe_get(c).st >> 1), body)
            elif k == V_LOCAL or k == V_CONST or k == V_PROJ:
                return self.neu_append(f, args, i, end - i)
            else:
                raise self.fault("application of a non-function")
        return f

    @always_inline
    def apply_args(mut self, f: UInt32, v: UInt32, k: Int) raises Self.F -> UInt32:
        """f applied to v's arguments from the k-th on."""
        return self.apply_at(f, self._sp_items(self.spine(v)).unsafe_offset(k), self.nargs(v) - k)

    def apply_at(mut self, f0: UInt32, args: Pointer[UInt32, MutUntrackedOrigin], n: Int) raises Self.F -> UInt32:
        """apply to the n arguments at args, on the stack or in a spine:
        neither ever moves."""
        var f = f0
        var i = 0
        while i < n:
            var k = self.kind(f)
            if k == V_LAM:
                self.tick()
                var c = Int(self.vals.unsafe_get(Int(f)).b)
                var env = self.clos.unsafe_get(c).env
                var body = self.clos.unsafe_get(c).body
                if self._fits(env):
                    var end = self._frame(env, n - i)
                    var base = end - 4 * (n - i)
                    self._add_on(end, args[unsafe_offset=i])
                    i += 1
                    while i < n and self.ek(body) == E_LAM:
                        self._add_on(end, args[unsafe_offset=i])
                        body = self.eb(body)
                        i += 1
                    f = self._ev_on(end, self.clos.unsafe_get(c).st >> 1, body)
                    self.sp = base
                    continue
                env = self.push(env, args[unsafe_offset=i])
                i += 1
                while i < n and self.ek(body) == E_LAM:
                    env = self.push(env, args[unsafe_offset=i])
                    body = self.eb(body)
                    i += 1
                f = self.eval(env, (self.clos.unsafe_get(c).st >> 1), body)
            elif k == V_LOCAL or k == V_CONST or k == V_PROJ:
                return self.neu_append_at(f, args.unsafe_offset(i), n - i)
            else:
                raise self.fault("application of a non-function")
        return f

    def apply1(mut self, f: UInt32, x: UInt32) raises Self.F -> UInt32:
        var l = self.take()
        l.append(x)
        var r = self.apply(f, l, 0, 1)
        self.give(l^)
        return r

    def inst(mut self, c: UInt32, x: UInt32) raises Self.F -> UInt32:
        var ci = Int(c)
        if (self.clos.unsafe_get(ci).st & 1) == 0 and self._fits(self.clos.unsafe_get(ci).env):
            var end = self._frame(self.clos.unsafe_get(ci).env, 1)
            var base = end - 4
            self._add_on(end, x)
            var r = self._ev_on(end, self.clos.unsafe_get(ci).st >> 1, self.clos.unsafe_get(ci).body)
            self.sp = base
            return r
        var env = self.push(self.clos.unsafe_get(ci).env, x)
        if ((self.clos.unsafe_get(ci).st & 1) != 0):
            return self.infer(env, (self.clos.unsafe_get(ci).st >> 1), self.clos.unsafe_get(ci).body, ONLY)
        return self.eval(env, (self.clos.unsafe_get(ci).st >> 1), self.clos.unsafe_get(ci).body)

    @always_inline
    def uses_arg(mut self, c: UInt32) raises Self.F -> Bool:
        """Whether the closure's body reads its argument (bound variable 0)."""
        return self._reads0(self.clos.unsafe_get(Int(c)).body)

    def inst_pi(mut self, p: UInt32, x: UInt32) raises Self.F -> UInt32:
        var c = self._vb(p)
        var a = x if self.uses_arg(c) else self.dummy
        if self._c_typed(c):
            return self.inst(c, a)
        var hit = self.insttab.get(UInt64(p), a)
        comptime if Self.V:
            hit = self._fv_use(F_INST, hit, c, a)
        if hit != NONE and hit != NOV:
            return hit
        var r = self.inst(c, a)
        self.insttab.put(UInt64(p), a, r)
        return r

    @always_inline
    def find(mut self, name: UInt32) raises Self.F -> UInt32:
        """TypeChecker.find_const, remembering found constants for the
        session: a constant visible to one declaration is visible to every
        later one."""
        return self.name_info(name).idx

    @always_inline
    def name_info(mut self, name: UInt32) raises Self.F -> ref[MutUntrackedOrigin] NRec:
        """The record of a name, to be read before the next call for it."""
        ref r = self.names.unsafe_get(Int(name))
        if r.gen != self.names_gen:
            self._name_miss(name)
        else:
            comptime if Self.V:
                if self.fv_on and self._fv_pick():
                    var i = self._tc_find_const(name)
                    if i != r.idx:
                        self._fv_mismatch("name", i, r.idx)
        return r

    @no_inline
    def _name_miss(mut self, name: UInt32) raises Self.F:
        """Make the record of a name. One that may yet change has generation
        0, so that it is made again each time."""
        ref r = self.names.unsafe_get(Int(name))
        var i = self._tc_find_const(name)
        if i == NONE:
            # reduce_quot goes by name alone
            r = NRec(NONE, 0, NC_CORE, 0)
            return
        var d = self.tc[].decl(i)
        var cls = NC_CORE
        if d.kind == D_DEF or d.kind == D_THM:
            cls = NC_DELTA
            if d.kind == D_DEF and d.hint == HINT_ABBREV:
                cls |= RANK_ABBREV << NC_RANK
                if self._result(d.type) != NONE:
                    cls |= NC_NUM
            elif d.kind == D_DEF and d.hint == HINT_REGULAR:
                cls |= (min(d.height, RANK_ABBREV - 2) + 1) << NC_RANK
        elif d.kind == D_INDUCT:
            cls = NC_TYPE
        elif d.kind == D_CTOR or d.kind == D_AXIOM or d.kind == D_OPAQUE:
            cls = 0
        if self.is_nat_op(name) or name == self.tc[].match_succ:
            cls |= NC_NAT | (self._op_code(name) << NC_OP)
        if name == self.tc[].match_succ or name == self.tc[].match_zero:
            cls |= NC_LIT
        r = NRec(i, self.names_gen if i < self.tc[].cur else 0, cls, d.lparams_len)

    def _op_code(self, name: UInt32) -> UInt32:
        if name == self.tc[].match_succ:
            return OP_SUCC
        for i in range(len(self.tc[].nat_bin_ops)):
            if self.tc[].nat_bin_ops.unsafe_get(i) == name:
                return UInt32(i)
        return OP_BYTES

    @always_inline
    def _is_ctor(mut self, name: UInt32) raises Self.F -> Bool:
        var i = self.find(name)
        return i != NONE and self.tc[].decl(i).kind == D_CTOR

    @always_inline
    def _decl(self, i: UInt32) -> ref[MutUntrackedOrigin] Decl:
        """TypeChecker.decl for the index of a declaration, in place. None is
        added while the engine runs."""
        var at: Int
        if i < TMP_BIT:
            at = Int(self.tc[].env[].decls.unsafe_ptr().unsafe_offset(Int(i)))
        else:
            at = Int(self.tc[].tmp.unsafe_ptr().unsafe_offset(Int(i - TMP_BIT) - self.tc[].tmp_base))
        return Pointer[Decl, MutUntrackedOrigin](unsafe_from_address=at)[]

    @always_inline
    def _items(self, v: UInt32) -> Pointer[UInt32, MutUntrackedOrigin]:
        """The arguments of v, a constant applied to some."""
        return self._sp_items(self._vc(v))

    @always_inline
    def _n_items(self, v: UInt32) -> Int:
        """nargs for an application of a constant."""
        return Int(self.sps.unsafe_get(Int(self._vc(v))).n)

    @always_inline
    def _copy(self, dst: Pointer[UInt32, MutUntrackedOrigin], src: Pointer[UInt32, MutUntrackedOrigin], n: Int):
        """Copy n words to dst, on the stack, four at a time: up to four
        more are overwritten."""
        var i = 0
        while True:
            dst.unsafe_offset(i).unsafe_store(src.unsafe_offset(i).unsafe_load[width=4]())
            i += 4
            if i >= n:
                return

    def ctor_info(mut self, v: UInt32) raises Self.F -> Decl:
        """The constructor at the head of v, or a declaration of another kind."""
        var i = self.find(self._va(v))
        if i == NONE:
            return Decl.blank(D_AXIOM, NONE)
        return self.tc[].decl(i)

    def proj(mut self, sname: UInt32, idx: UInt32, sv: UInt32) raises Self.F -> UInt32:
        if self.kind(sv) == V_CONST:
            var f = self._field(sv, sname, idx)
            if f != NONE:
                return f
        return self.mk(V_PROJ, sname, idx, sv, 0)

    @always_inline
    def _field(mut self, c: UInt32, sname: UInt32, idx: UInt32) raises Self.F -> UInt32:
        """Field idx of c, a constant applied to arguments, if that is a
        constructor of sname with this field, else NONE."""
        var i = self.find(self._va(c))
        if i == NONE:
            return NONE
        ref d = self._decl(i)
        if d.kind != D_CTOR or d.n0 != sname:
            return NONE
        var j = Int(d.n2) + Int(idx)
        return self._items(c)[unsafe_offset=j] if j < self._n_items(c) else NONE

    # ------------------------------------------------------------------
    # constants

    def const_type(mut self, i: UInt32, ll: UInt32) raises Self.F -> UInt32:
        var hit = self.ctytab.get(UInt64(i), ll)
        comptime if Self.V:
            hit = self._fv_use(F_CONST_TYPE, hit, i, ll)
        if hit != NONE:
            return hit
        var d = self.tc[].decl(i)
        var r = self.eval(0, self.sub(d, ll), self._root(d.type))
        self.ctytab.put(UInt64(i), ll, r)
        return r

    @always_inline
    def is_delta(mut self, v: UInt32) raises Self.F -> UInt32:
        if self.kind(v) != V_CONST:
            return NONE
        ref r = self.name_info(self._va(v))
        if (r.cls & NC_DELTA) == 0:
            return NONE
        return r.idx if self._level_count(self._vb(v)) == r.nlps else NONE

    @always_inline
    def _head(mut self, v: UInt32) raises Self.F -> UInt32:
        """name_info's cls for the constant at v's head. NC_LIT for a number,
        NC_CORE for a projection, which whnf_core may reduce, else 0."""
        if self.kind(v) == V_CONST:
            return self.name_info(self._va(v)).cls
        comptime assert NC_CORE == 1 << UInt32(V_PROJ) and NC_LIT == 1 << UInt32(V_NAT)
        return (UInt32(1) << UInt32(self.kind(v))) & (NC_CORE | NC_LIT)

    @always_inline
    def _delta(self, v: UInt32) -> UInt32:
        """is_delta when _head(v), which was just asked for, has NC_DELTA."""
        ref r = self.names.unsafe_get(Int(self._va(v)))
        return r.idx if self._level_count(self._vb(v)) == r.nlps else NONE

    @always_inline
    def _delta_info(mut self, v: UInt32) raises Self.F -> UInt32:
        """name_info's cls when v's head unfolds (is_delta), else 0."""
        if self.kind(v) != V_CONST:
            return 0
        ref r = self.name_info(self._va(v))
        return r.cls if (r.cls & NC_DELTA) != 0 and self._level_count(self._vb(v)) == r.nlps else 0

    @staticmethod
    @always_inline
    def _regular(cls: UInt32) -> Bool:
        var rank = cls >> NC_RANK
        return rank != 0 and rank != RANK_ABBREV

    @always_inline
    def _level_count(self, ll: UInt32) -> UInt32:
        return self.s[].ll_len.unsafe_get(Int(ll))

    def unfold(mut self, v: UInt32) raises Self.F -> UInt32:
        """The unfolding of a delta head applied to v's arguments, or NONE."""
        var m = self._fact[2](v)
        if m != NONE:
            comptime if Self.V:
                if self.fv_on:
                    self._fv_value(v, m, 2)
            return NONE if m == NOV else m
        var i = self.is_delta(v)
        if i == NONE:
            self._note[2](v, NOV)
            return NONE
        return self._unfold_new(v, i, self.proj_fn(v))

    def _unfold_new(mut self, v: UInt32, i: UInt32, pj: UInt32) raises Self.F -> UInt32:
        """unfold for v without a memo, whose head is definition i with
        proj_fn(v) = pj."""
        var ll = self._vb(v)
        if COUNTS:
            self._dbg_unfold(i)
        if self.x_rules and pj == 0 and not self.deriving:
            self._hot_count(i, ll)
        if self.trace:
            self._trace1("unf", v)
        if pj != 0:
            var r = self._unfold_proj(v, pj)
            self._note[2](v, r)
            return r
        var body = self.deltab.get(UInt64(i), ll)
        comptime if Self.V:
            body = self._fv_use(F_BODY, body, i, ll)
        if body == NONE:
            if COUNTS:
                self.dc[7] += 1
            var d = self.tc[].decl(i)
            body = self.eval(0, self.sub(d, ll), self._root(d.value))
            self.deltab.put(UInt64(i), ll, body)
        var r = self.apply_at(body, self._items(v), self._n_items(v))
        self._note[2](v, r)
        return r

    @always_inline
    def proj_fn(mut self, v: UInt32) raises Self.F -> UInt32:
        """1 + the index in pjs of the definition at v's head, if it is a
        projection function and v gives it all its arguments, else 0. The
        caller has just asked for its record."""
        ref nr = self.names.unsafe_get(Int(self._va(v)))
        var r = nr.pj
        if r == NONE:
            r = self.pjtab.get(UInt64(nr.idx))
            if r == NONE:
                r = self._proj_fn_rec(nr.idx)
            nr.pj = r
        comptime if Self.V:
            r = self._fv_use(F_PROJ_FN, r, nr.idx)
        if r != 0 and Int(self.pjs.unsafe_get(Int(r - 1)).k) > self._n_items(v):
            return 0
        return r

    @no_inline
    def _proj_fn_rec(mut self, i: UInt32) raises Self.F -> UInt32:
        var x = self._root(self.tc[].decl(i).value)
        var k: UInt32 = 0
        while self.ek(x) == E_LAM:
            x = self.eb(x)
            k += 1
        var r: UInt32 = 0
        if self.ek(x) == E_PROJ:
            var y = self.ea(x)
            if _is_bvar(self.ek(y)) and self.ea(y) < k:
                self.pjs.append(ProjFn(k, k - 1 - self.ea(y), self.eb(x), self.ec(x)))
                r = UInt32(len(self.pjs))
        self.pjtab.put(UInt64(i), r)
        return r

    def _unfold_proj(mut self, v: UInt32, pj: UInt32) raises Self.F -> UInt32:
        """The unfolding of v, whose head is projection function pj."""
        var g = self.pjs.unsafe_get(Int(pj - 1))
        var sv = self._items(v)[unsafe_offset=Int(g.pos)]
        var k = Int(g.k)
        var n = self._n_items(v) - k
        var f = self.proj(g.ind, g.idx, sv) if n == 0 or self.kind(sv) == V_CONST else NONE
        if n == 0:
            return f
        var base = self._reserve(n)
        self._copy(base, self._items(v).unsafe_offset(k), n)
        var r: UInt32
        if f != NONE:
            r = self.apply_at(f, base, n)
        else:
            var sp = self.intern_spine_st(base, n)
            r = self.mk(V_PROJ, g.ind, g.idx, sv, sp)
        self.sp = Int(base)
        return r

    def unfold_proj(mut self, v: UInt32, pj: UInt32) raises Self.F -> UInt32:
        """For v without a memo, whose head is projection function pj: the
        field that it selects, applied to v's further arguments, if the
        structure reduces to a constructor, else NONE. It counts as v's
        unfolding: the projection itself is not built."""
        var g = self.pjs.unsafe_get(Int(pj - 1))
        var k = Int(g.k)
        var items = self._items(v)
        var n = self._n_items(v) - k
        var f = self.proj_end(items[unsafe_offset=Int(g.pos)], g.ind, g.idx, n)
        if f == NONE:
            return NONE
        if n > 0:
            f = self.apply_at(f, items.unsafe_offset(k), n)
        comptime if Self.V:
            if self.fv_on and self._fv_pick():
                var w = self._unfold_proj(v, pj)
                if not self._fv_same(w, f):
                    self._fv_mismatch("projection", v, f)
        self._note[2](v, f)
        return f

    @always_inline
    def proj_end(mut self, st: UInt32, ind: UInt32, idx: UInt32, n: Int) raises Self.F -> UInt32:
        """Field idx of structure st, to be applied to n arguments, or NONE.
        While the field is itself a projection function applied to a
        structure that reduces to a constructor, that field takes its place:
        `HMul.hMul (instHMul i)` ends where `Mul.mul i` does, for all
        arguments (an idea of Diesis's, github.com/michaelreaton/Diesis)."""
        var k1 = (UInt64(st) << 32) | UInt64(idx)
        var at = self.endtab.index(UInt64(ind), k1)
        ref sl = self.endtab.at(at)
        if sl.k1 == k1 and sl.k2 == UInt64(ind) and sl.env != 0 and Int(sl.env) <= n + 1:
            comptime if Self.V:
                if self.fv_on:
                    var hit = sl.val
                    self._fv_end(st, ind, idx, n, at)
                    return hit
            return sl.val
        return self._proj_end(st, ind, idx, n, at)

    @no_inline
    def _proj_end(mut self, st: UInt32, ind: UInt32, idx: UInt32, n: Int, at: Int) raises Self.F -> UInt32:
        var f = self.reduce_proj(st, ind, idx)
        if f == NONE:
            return NONE
        var need = 0
        for _ in range(PROJ_CHAIN):
            if self.kind(f) == V_LAM:
                # fun x1 .. xm => h x1 .. xm is h, given m arguments
                var c = Int(self._vb(f))
                var x = self.clos.unsafe_get(c).body
                var m = 1
                while self.ek(x) == E_LAM:
                    x = self.eb(x)
                    m += 1
                if (self.clos.unsafe_get(c).st & 1) != 0 or m > n or m > 32:
                    break
                var j = 0
                while j < m and self.ek(x) == E_APP and _is_bvar(self.ek(self.eb(x))) and Int(self.ea(self.eb(x))) == j:
                    x = self.ea(x)
                    j += 1
                if j < m or (self.sup(x) & ((UInt64(1) << UInt64(m)) - 1)) != 0:
                    break
                var env = self.clos.unsafe_get(c).env
                for _ in range(m):
                    env = self.push(env, self.dummy)
                f = self.ev(env, self.clos.unsafe_get(c).st >> 1, x)
                need = max(need, m)
            var i = self.is_delta(f)
            var pj = self.proj_fn(f) if i != NONE else UInt32(0)
            if pj == 0:
                break
            var g = self.pjs.unsafe_get(Int(pj - 1))
            var items = self._items(f)
            var more = self._n_items(f) - Int(g.k)
            var r = self.reduce_proj(items[unsafe_offset=Int(g.pos)], g.ind, g.idx)
            if r == NONE:
                break
            if more > 0:
                r = self.apply_at(r, items.unsafe_offset(Int(g.k)), more)
            f = r
        self.endtab.at(at) = PSlot((UInt64(st) << 32) | UInt64(idx), UInt64(ind), UInt32(need + 1), f)
        return f

    def unfold_step(mut self, v: UInt32, rules: Bool) raises Self.F -> UInt32:
        """unfold, except that unfold_proj, or with rules a derived rule, may
        take several steps at once."""
        if self.deriving or self._fact[2](v) != NONE:
            return self.unfold(v)
        var i = self.is_delta(v)
        if i == NONE:
            return NONE
        var pj = self.proj_fn(v)
        if pj != 0:
            var r = self.unfold_proj(v, pj)
            if r != NONE:
                return r
        elif rules:
            var r = self.unfold_rule(v, i)
            if r != NONE:
                return r
        return self._unfold_new(v, i, pj)

    # ------------------------------------------------------------------
    # reduction

    def whnf_core(mut self, v: UInt32) raises Self.F -> UInt32:
        var k = self.kind(v)
        if k != V_CONST and k != V_PROJ:
            return v
        if k == V_CONST and (self.name_info(self._va(v)).cls & NC_CORE) == 0:
            return v
        return self._whnf_core(v, k)

    @always_inline
    def _whnf_core(mut self, v: UInt32, k: UInt8) raises Self.F -> UInt32:
        """whnf_core for a v of kind k whose _head has NC_CORE."""
        var m = self._fact[0](v)
        if m != NONE:
            comptime if Self.V:
                if self.fv_on:
                    self._fv_value(v, m, 0)
            return m
        return self._whnf_core_miss(v, k)

    @no_inline
    def _whnf_core_miss(mut self, v: UInt32, k: UInt8) raises Self.F -> UInt32:
        self.tick()
        if COUNTS:
            self.dc[1] += 1
        var r = v
        if k == V_CONST:
            var x = self.reduce_rec(v)
            if x != NONE:
                r = self.whnf_core(x)
        else:
            var f = self.reduce_proj(self._vc(v), self._va(v), self._vb(v))
            if f != NONE:
                r = self.whnf_core(self.apply_args(f, v, 0))
        self._note[0](v, r)
        return r

    def whnf(mut self, v: UInt32) raises Self.F -> UInt32:
        var k = self.kind(v)
        if k != V_CONST and k != V_PROJ:
            return v
        var m = self._fact[1](v)
        if m != NONE:
            comptime if Self.V:
                if self.fv_on:
                    self._fv_value(v, m, 1)
            return m
        return self._whnf_miss(v)

    @no_inline
    def _whnf_miss(mut self, v: UInt32) raises Self.F -> UInt32:
        var t = v
        var r: UInt32
        while True:
            self.tick()
            if COUNTS:
                self.dc[2] += 1
            r = t
            var h = self._head(t)
            if (h & NC_CORE) != 0:
                r = self._whnf_core(t, self.kind(t))
                h = self._head(r)
            if (h & NC_NAT) != 0:
                var n = self.reduce_nat(r)
                if n != NONE:
                    r = n
                    break
                if self.deriving and self._vopen(r) and self.is_nat_op(self._va(r)):
                    return r
            if (h & NC_DELTA) == 0:
                break
            t = self.unfold_step(r, self.x_rules)
            if t == NONE:
                break
        self._note[1](v, r)
        return r

    def reduce_proj(mut self, st: UInt32, sname: UInt32, idx: UInt32) raises Self.F -> UInt32:
        var c = st
        if self.kind(st) == V_CONST or self.kind(st) == V_PROJ:
            c = self._fact[1](st)
            if c == NONE and not self.deriving:
                # whnf, except that a definition whose body is a constructor
                # application gives up the one field
                var key = (UInt64(st) << 32) | UInt64(idx)
                var at = self.projtab.index(key, sname)
                var hit = self.projtab.get_at(at, key, sname)
                if hit != NONE:
                    comptime if Self.V:
                        if self.fv_on:
                            self._fv_field(st, sname, idx, hit)
                    return hit
                c = st
                var h: UInt32
                while True:
                    self.tick()
                    h = self._head(c)
                    if (h & NC_CORE) != 0:
                        c = self._whnf_core(c, self.kind(c))
                        h = self._head(c)
                    if (h & NC_DELTA) == 0:
                        break
                    var i = self._delta(c)
                    if i == NONE or ((h & NC_NAT) != 0 and self.reduce_nat(c) != NONE):
                        break
                    var u = self._fact[2](c)
                    if u == NONE or u == NOV:
                        var f = self.field_of(c, i, sname, idx) if (h & NC_NO_FIELD) == 0 else NONE
                        if f != NONE:
                            self.projtab.put_at(at, key, sname, f)
                            return f
                        u = self.unfold_step(c, self.x_rules)
                        if u == NONE:
                            break
                    c = u
                if (h & (NC_DELTA | NC_NAT)) != 0:
                    c = self.whnf(c)
                self._note[1](st, c)
            else:
                c = self.whnf(st)
        if self.kind(c) != V_CONST:
            if self.kind(c) == V_BYTES or (self.kind(c) == V_STR and self.str_bytes):
                return self.lit_proj(c, sname, idx)
            if self.kind(c) != V_STR:
                return NONE
            c = self.whnf(self.str_to_ctor(c))
            if self.kind(c) != V_CONST:
                return NONE
        return self._field(c, sname, idx)

    @no_inline
    def lit_proj(mut self, v: UInt32, sname: UInt32, idx: UInt32) raises Self.F -> UInt32:
        """v4.38.0's projections of literals: the bytes of a string and the
        data of a byte array, `Array.mk [UInt8.ofNat b, ...]`."""
        if idx != 0:
            return NONE
        if self.kind(v) == V_STR:
            if sname != self.tc[].n_string:
                return NONE
            return self.mk(V_BYTES, self.ea(self._va(v)), 0, 0, 0)
        if sname != self.tc[].n_bytes:
            return NONE
        var x = Int(self._va(v))
        var o = Int(self.s[].str_off[x])
        var k = Int(self.s[].str_len[x])
        var tc = self.tc
        var byte_t = self.mk_const(tc[].n_uint8, 0)
        var cons = self.apply1(self.mk_const(tc[].n_list_cons, tc[].ll_zero), byte_t)
        var of_nat = self.mk_const(tc[].n_uint8_of_nat, 0)
        var r = self.apply1(self.mk_const(tc[].n_list_nil, tc[].ll_zero), byte_t)
        var l = self.take()
        while k > 0:
            k -= 1
            var b = self.apply1(of_nat, self.nat_value(nat_small(UInt64(self.s[].str_bytes[o + k]))))
            l.clear()
            l.append(b)
            l.append(r)
            r = self.apply(cons, l, 0, 2)
        l.clear()
        l.append(byte_t)
        l.append(r)
        r = self.apply(self.mk_const(tc[].n_array_mk, tc[].ll_zero), l, 0, 2)
        self.give(l^)
        return r

    def major_prop(mut self, ri: UInt32, d: Decl, major: UInt32) raises Self.F -> Bool:
        """Whether the major premise of recursor ri is a proof, which
        v4.38.0 does not reduce."""
        var c = self.mptab.get(UInt64(ri))
        comptime if Self.V:
            c = self._fv_use(F_MAJOR, c, ri)
        if c == NONE:
            c = self._major_sort(d)
            self.mptab.put(UInt64(ri), c)
        if c == 2:
            return self.is_prop_type(self.type_of(major))
        return c == 1

    @no_inline
    def _major_sort(mut self, d: Decl) raises Self.F -> UInt32:
        """1 when the inductive type of recursor d is always in Prop, 0 when
        it never is, and 2 when its declared type does not tell."""
        if d.k:
            return 1
        var ind = self._tc_get_const(self._tc_major_induct(d))
        var r = self.strip_pis(ind.type, Int(ind.n0 + ind.n1))
        if r == NONE or self.ek(r) != E_SORT:
            return 2
        if normalizes_to_zero(self.s, self.ea(r)):
            return 1
        return 0 if is_not_zero(self.s, self.ea(r)) else 2

    def str_to_ctor(mut self, v: UInt32) raises Self.F -> UInt32:
        """String.ofList of the literal's characters, as values."""
        var x = self.s[].node(self._va(v))
        var o = Int(self.s[].str_off[Int(x.a)])
        var n = Int(self.s[].str_len[Int(x.a)])
        var cs = List[UInt32]()
        var i = 0
        while i < n:
            var c = UInt32(self.s[].str_bytes[o + i])
            var len_: Int
            var cp: UInt32
            if c < 0x80:
                len_ = 1
                cp = c
            elif (c & 0xE0) == 0xC0:
                len_ = 2
                cp = c & 0x1F
            elif (c & 0xF0) == 0xE0:
                len_ = 3
                cp = c & 0x0F
            elif (c & 0xF8) == 0xF0:
                len_ = 4
                cp = c & 0x07
            else:
                raise self.fault("string literal is not valid UTF-8")
                return NONE
            if i + len_ > n:
                raise self.fault("string literal is not valid UTF-8")
            for j in range(1, len_):
                var cc = UInt32(self.s[].str_bytes[o + i + j])
                if (cc & 0xC0) != 0x80:
                    raise self.fault("string literal is not valid UTF-8")
                cp = (cp << 6) | (cc & 0x3F)
            cs.append(cp)
            i += len_
        var tc = self.tc
        var char_t = self.mk_const(tc[].n_char, 0)
        var cons = self.apply1(self.mk_const(tc[].n_list_cons, tc[].ll_zero), char_t)
        var of_nat = self.mk_const(tc[].n_char_of_nat, 0)
        var r = self.apply1(self.mk_const(tc[].n_list_nil, tc[].ll_zero), char_t)
        var k = len(cs)
        var l = self.take()
        while k > 0:
            k -= 1
            var ch = self.apply1(of_nat, self.nat_value(nat_small(UInt64(cs[k]))))
            l.clear()
            l.append(ch)
            l.append(r)
            r = self.apply(cons, l, 0, 2)
        self.give(l^)
        return self.apply1(self.mk_const(tc[].n_string_of_list, 0), r)

    def nat_value(mut self, limbs: List[UInt64]) raises Self.F -> UInt32:
        """The literal value with these limbs (normalised, least significant
        first). Large values live in this checker's pool, so they outlive
        the store's scratch nodes."""
        return self._nat_value(limbs.unsafe_ptr(), len(limbs))

    def _nat_value(mut self, src: Pointer[UInt64, _], n0: Int) raises Self.F -> UInt32:
        var n = n0
        while n > 0 and src[unsafe_offset=n - 1] == 0:
            n -= 1
        if n == 0:
            return self.nat_of(0)
        if n == 1:
            return self.nat_of(src[])
        var h = _hash_limbs(src, n)
        comptime if Self.SH:
            return self.mk(V_NAT, self._shared_nat(src, n, h), 1, 1, 0)
        if (len(self.nl_off) + 1) * 2 > self.nl_mask + 1:
            var m = (self.nl_mask + 1) * 2
            self.nl_slots = List[UInt32](length=m, fill=NONE)
            self.nl_mask = m - 1
            for id in range(len(self.nl_off)):
                var sl = Int(self.nl_hash[id]) & self.nl_mask
                while self.nl_slots[sl] != NONE:
                    sl = (sl + 1) & self.nl_mask
                self.nl_slots[sl] = UInt32(id)
        var slot = Int(h) & self.nl_mask
        while self.nl_slots[slot] != NONE:
            var id = Int(self.nl_slots[slot])
            if self.nl_hash[id] == h and Int(self.nl_len[id]) == n:
                var old = self.nl_items.p.unsafe_offset(Int(self.nl_off[id]))
                if same_limbs(old, src, n):
                    return self.mk(V_NAT, UInt32(id), 1, 1, 0)
            slot = (slot + 1) & self.nl_mask
        var o = len(self.nl_items)
        if o + n > MAX_LIMBS:
            raise self.fault("number limit")
        var id = UInt32(len(self.nl_off))
        self.nl_off.append(UInt32(o))
        self.nl_len.append(UInt32(n))
        self.nl_hash.append(h)
        copy_limbs(self.nl_items.p.unsafe_offset(o), src, n)
        self.nl_items.n += n
        self.nl_slots[slot] = id
        return self.mk(V_NAT, id, 1, 1, 0)

    @no_inline
    def _shared_nat(mut self, src: Pointer[UInt64, _], n: Int, h: UInt64) raises Self.F -> UInt32:
        """With SH: the number of the large literal with the n limbs at src,
        the same in every process; as _shared_sub."""
        var off = _at_address(SH_NL)
        var lens = _at_address(SH_NL + 4 * SH_NATS)
        var hashes = u64_at(SH_NL + 8 * SH_NATS)
        var t = _at_address(SH_NL + 16 * SH_NATS)
        var limbs = u64_at(SH_LIMBS)
        var i = Int(h) & SH_NLTAB_MASK
        var id = NONE
        var locked = False
        while True:
            var w = Atomic[UInt32].load(t.unsafe_offset(i))
            if w == 0:
                if not locked:
                    lock(H_LOCK)
                    locked = True
                    continue
                var count = Int(u64_at(H_NATS)[])
                var o = Int(u64_at(H_LIMBS)[])
                if count < SH_NATS and o + n <= MAX_LIMBS:
                    off[unsafe_offset=count] = UInt32(o)
                    lens[unsafe_offset=count] = UInt32(n)
                    hashes[unsafe_offset=count] = h
                    copy_limbs(limbs.unsafe_offset(o), src, n)
                    u64_at(H_NATS)[] = UInt64(count + 1)
                    u64_at(H_LIMBS)[] = UInt64(o + n)
                    Atomic[UInt32].store(t.unsafe_offset(i), UInt32(count + 1))
                    id = UInt32(count)
                break
            var x = Int(w - 1)
            if hashes[unsafe_offset=x] == h and Int(lens[unsafe_offset=x]) == n and same_limbs(limbs.unsafe_offset(Int(off[unsafe_offset=x])), src, n):
                id = UInt32(x)
                break
            i = (i + 1) & SH_NLTAB_MASK
        if locked:
            unlock(H_LOCK)
        if id == NONE:
            raise self.fault("number limit")
        return id

    @always_inline
    def _n_len(self, id: UInt32) -> UInt32:
        """How many limbs the large literal with that number has."""
        comptime if Self.SH:
            return _at_address(SH_NL + 4 * SH_NATS)[unsafe_offset=Int(id)]
        else:
            return self.nl_len.unsafe_get(Int(id))

    @always_inline
    def _n_limbs(self, id: UInt32) -> Pointer[UInt64, MutUntrackedOrigin]:
        """Its limbs."""
        comptime if Self.SH:
            return u64_at(SH_LIMBS).unsafe_offset(Int(_at_address(SH_NL)[unsafe_offset=Int(id)]))
        else:
            return self.nl_items.p.unsafe_offset(Int(self.nl_off.unsafe_get(Int(id))))

    def nat_limbs(self, v: UInt32) -> List[UInt64]:
        var out = List[UInt64](capacity=1 if self._is_word(v) else Int(self._n_len(self._va(v))))
        if self._is_word(v):
            var x = self._word(v)
            if x != 0:
                out.append(x)
            return out^
        var a = self._va(v)
        out.extend(Span(unsafe_ptr=self._n_limbs(a), length=Int(self._n_len(a))))
        return out^

    def reduce_rec(mut self, v: UInt32) raises Self.F -> UInt32:
        var name = self._va(v)
        if self.tc[].quot_init and (name == self.tc[].n_quot_lift or name == self.tc[].n_quot_ind):
            return self.reduce_quot(v, name)
        var nv = self._n_items(v)
        if nv == 0:
            return NONE
        var ri = self.find(name)
        if ri == NONE:
            return NONE
        ref d = self._decl(ri)
        if d.kind != D_REC:
            return NONE
        var major_idx = Int(d.n0 + d.n2 + d.n3 + d.n1)
        if major_idx >= nv:
            return NONE
        # without large elimination there are no rules (4.38)
        if self.v438 and d.list_len == 0:
            return NONE
        var vp = self._items(v)
        var major = vp[unsafe_offset=major_idx]
        if d.k:
            major = self.to_ctor_when_k(d, major)
        if not self.v438 or not self.major_prop(ri, d, major):
            major = self.whnf(major)
        var mk = self.kind(major)
        var cname = NONE
        var margs = 0
        if mk == V_NAT:
            # as Nat.zero, or Nat.succ of the number before
            major = self.nat_pred(major)
            cname = self.tc[].n_nat_zero if major == NONE else self.tc[].n_nat_succ
            margs = 0 if major == NONE else 1
        elif mk == V_STR and not self.str_bytes:
            major = self.whnf(self.str_to_ctor(major))
        else:
            major = self.to_ctor_when_structure(d, major)
        if mk != V_NAT:
            if self.kind(major) != V_CONST:
                return NONE
            cname = self._va(major)
            margs = self._n_items(major)
        var rule_j = -1
        ref rules = self.tc[].env[].rules
        for j in range(Int(d.list_len)):
            if rules.unsafe_get(3 * (Int(d.list_off) + j)) == cname:
                rule_j = j
                break
        if rule_j < 0:
            return NONE
        var rl = self.tc[].rule(d, rule_j)
        var nfields = Int(rl[1])
        if nfields > margs:
            return NONE
        var ll = self._vb(v)
        if self.tc[].num_levels(ll) != Int(d.lparams_len):
            return NONE
        var rk1 = (UInt64(ri) << 32) | UInt64(rule_j)
        var rhs = self.rhstab.get(rk1, ll)
        comptime if Self.V:
            rhs = self._fv_use(F_RULE, rhs, ri, UInt32(rule_j), ll)
        if rhs == NONE:
            rhs = self.eval(0, self.sub(d, ll), self._root(rl[2]))
            self.rhstab.put(rk1, ll, rhs)
        # the parameters, motives and minor premises, the fields, and what
        # follows the major premise
        var npre = Int(d.n0 + d.n2 + d.n3)
        var post = nv - major_idx - 1
        var n = npre + nfields + post
        var base = self._reserve(n)
        self._copy(base, vp, npre)
        if nfields > 0:
            if mk == V_NAT:
                base[unsafe_offset=npre] = major
            else:
                self._copy(base.unsafe_offset(npre), self._items(major).unsafe_offset(margs - nfields), nfields)
        if post > 0:
            self._copy(base.unsafe_offset(npre + nfields), vp.unsafe_offset(major_idx + 1), post)
        var r = self.apply_at(rhs, base, n)
        self.sp = Int(base)
        return r

    def reduce_quot(mut self, v: UInt32, name: UInt32) raises Self.F -> UInt32:
        var mk_pos = 5 if name == self.tc[].n_quot_lift else 4
        if self.nargs(v) <= mk_pos:
            return NONE
        var mk = self.whnf(self.arg(v, mk_pos))
        if self.kind(mk) != V_CONST or self._va(mk) != self.tc[].n_quot_mk or self.nargs(mk) != 3:
            return NONE
        var r = self.apply1(self.arg(v, 3), self.arg(mk, 2))
        var rest = self.take()
        for j in range(mk_pos + 1, self.nargs(v)):
            rest.append(self.arg(v, j))
        r = self.apply(r, rest, 0, len(rest))
        self.give(rest^)
        return r

    def first_ctor_of(mut self, t: UInt32) raises Self.F -> UInt32:
        """The first constructor of the inductive at the head of type t, as a
        constant value at t's levels, or NONE."""
        if self.kind(t) != V_CONST:
            return NONE
        var c = self._tc_first_ctor(self._va(t))
        if c == NONE:
            return NONE
        return self.mk_const(c, self._vb(t))

    def to_ctor_when_k(mut self, d: Decl, e: UInt32) raises Self.F -> UInt32:
        if self.deriving and self._vopen(e):
            return e
        var app_type = self.whnf(self.type_of(e))
        if self.kind(app_type) != V_CONST or self._va(app_type) != self._tc_major_induct(d):
            return e
        var c = self.first_ctor_of(app_type)
        if c == NONE:
            return e
        var np = min(Int(d.n0), self.nargs(app_type))
        var l = self.take()
        self.args_into(app_type, l)
        var new = self.apply(c, l, 0, np)
        self.give(l^)
        var new_type = self.type_of(new)
        if not self.def_eq(app_type, new_type):
            return e
        return new

    def to_ctor_when_structure(mut self, d: Decl, e: UInt32) raises Self.F -> UInt32:
        if self.kind(e) == V_CONST and self._is_ctor(self._va(e)):
            return e
        var induct = self._tc_major_induct(d)
        if not self._tc_is_non_rec_structure(induct):
            return e
        if self.deriving and self._vopen(e):
            return e
        var e_type = self.whnf(self.type_of(e))
        if self.kind(e_type) != V_CONST or self._va(e_type) != induct:
            return e
        if not self.v438 and self.is_prop_type(e_type):
            return e
        return self.expand_eta_struct(e_type, e)

    def expand_eta_struct(mut self, e_type: UInt32, e: UInt32) raises Self.F -> UInt32:
        var I = self._va(e_type)
        var c = self._tc_first_ctor(I)
        if c == NONE:
            return e
        var cv = self._tc_get_const(c)
        if cv.kind != D_CTOR:
            raise self.fault("first constructor of a structure is not a constructor")
        var l = self.take()
        var np = min(Int(cv.n2), self.nargs(e_type))
        for j in range(np):
            l.append(self.arg(e_type, j))
        for i in range(Int(cv.n3)):
            l.append(self.proj(I, UInt32(i), e))
        var r = self.apply(self.mk_const(c, self._vb(e_type)), l, 0, len(l))
        self.give(l^)
        return r

    # ------------------------------------------------------------------
    # Nat literals

    def nat_val(mut self, v: UInt32) raises Self.F -> UInt32:
        """The literal that v reduces to, or NONE."""
        var w = self.whnf(v)
        if self.kind(w) == V_NAT:
            return w
        if (
            self.kind(w) == V_CONST and self._va(w) == self.tc[].match_zero
            and self._vb(w) == 0 and self.nargs(w) == 0
        ):
            return self.nat_of(0)
        return NONE

    @always_inline
    def _is_word(self, v: UInt32) -> Bool:
        """Whether v is a number below 2^64."""
        ref rec = self.vals.unsafe_get(Int(v))
        return rec.k == V_NAT and rec.c == 0

    @always_inline
    def _known(self, v: UInt32) -> UInt32:
        """The number that v is already known to reduce to, else v."""
        var w = self._fact[1](v)
        return w if w != NONE and self.kind(w) == V_NAT else v

    @always_inline
    def _word(self, v: UInt32) -> UInt64:
        """The value of v, for which _is_word holds."""
        ref rec = self.vals.unsafe_get(Int(v))
        return (UInt64(rec.b) << 32) | UInt64(rec.a)

    def nat_of(mut self, x: UInt64) raises Self.F -> UInt32:
        return self.mk(V_NAT, UInt32(x & 0xFFFF_FFFF), UInt32(x >> 32), 0, 0)

    def nat_op_word(mut self, op: UInt32, x: UInt64, y: UInt64) raises Self.F -> UInt32:
        """reduce_nat's operation op on numbers below 2^64, or NONE for what
        is left to the general code: a result that does not fit 64 bits, and
        any number if the limit on their size is near."""
        var r = UInt64(0)
        if not op_word(op, x, y, r):
            return NONE
        if op == OP_BEQ or op == OP_BLE:
            return self.mk_const(self.tc[].n_bool_true if r != 0 else self.tc[].n_bool_false, 0)
        return self.nat_of(r) if self.tc[].nat_max >= NAT_MAX_FAST else NONE

    @always_inline
    def _is_wide(self, v: UInt32) -> Bool:
        """Whether the number v is below 2^128."""
        return self._is_word(v) or self._n_len(self._va(v)) == 2

    @always_inline
    def _wide(self, v: UInt32) -> UInt128:
        """The value of v, for which _is_wide holds."""
        if self._is_word(v):
            return self._word(v).cast[DType.uint128]()
        var p = self._n_limbs(self._va(v))
        return (p[unsafe_offset=1].cast[DType.uint128]() << 64) | p[].cast[DType.uint128]()

    @no_inline
    def nat_op_wide(mut self, op: UInt32, x: UInt128, y: UInt128) raises Self.F -> UInt32:
        """nat_op_word for numbers below 2^128 and results that are."""
        var r = UInt128(0)
        if not op_wide(op, x, y, r):
            return NONE
        if op == OP_BEQ or op == OP_BLE:
            return self.mk_const(self.tc[].n_bool_true if r != 0 else self.tc[].n_bool_false, 0)
        if self.tc[].nat_max < NAT_MAX_FAST:
            return NONE
        var limbs = Array[UInt64, 2](fill=r.cast[DType.uint64]())
        limbs[1] = (r >> 64).cast[DType.uint64]()
        return self._nat_value(limbs.unsafe_ptr(), 2)

    @always_inline
    def _nat_call(mut self, name: UInt32, args: Pointer[UInt32, MutUntrackedOrigin], n: Int) raises Self.F -> UInt32:
        """What constant name, without levels, gives for the n values at args,
        1 or 2 of them, if it is one of reduce_nat's operations and they are
        numbers below 2^64, else NONE. Computing it before it is needed takes
        a bounded number of steps and saves making the application."""
        var cls = self.name_info(name).cls
        if (cls & NC_NAT) == 0:
            return NONE
        return self._nat_call_op((cls >> NC_OP) & 15, args[unsafe_offset=0], args[unsafe_offset=n - 1], n)

    @no_inline
    def _nat_call_op(mut self, op: UInt32, x0: UInt32, y0: UInt32, n: Int) raises Self.F -> UInt32:
        if (n == 1) != (op == OP_SUCC):
            return NONE
        var x = self._known(x0)
        var y = self._known(y0)
        if self._is_word(x) and self._is_word(y):
            var r = NONE
            if n == 2:
                r = self.nat_op_word(op, self._word(x), self._word(y))
            elif self._word(x) != ~UInt64(0) and self.tc[].nat_max >= 8:
                r = self.nat_of(self._word(x) + 1)
            # of these only powers and shifts can be large
            if r != NONE or (op != OP_POW and op != OP_SHL):
                return r
        if op == OP_ADD or op == OP_MUL or op == OP_POW or op == OP_SHL or op == OP_SUCC:
            self._nat_limit(op, x, y)
        return NONE

    @no_inline
    def _nat_limit(mut self, op: UInt32, x: UInt32, y: UInt32) raises Self.F:
        """Leaves a number that may be over the size limit, operation op on x
        and y, to the reference engine. Two sides that differ only in what
        _nat_call computed early are one value here, but Lean computes both
        and may refuse."""
        var left = 64
        if self._op_bytes(op, x, y, left) > self.tc[].nat_max and not self._vopen(x) and not self._vopen(y):
            raise self.fault("number that Lean may refuse to compute")

    def _numeral(self, v: UInt32) -> UInt32:
        """The number that v is known to be or, as OfNat.ofNat Nat n _, stands
        for, else v. Only for estimates."""
        var x = self._known(v)
        if self.kind(x) == V_CONST and self.nargs(x) == 3 and self._va(x) == self.tc[].n_of_nat:
            var a = self.arg(x, 1)
            if self.kind(a) == V_NAT:
                return a
        return x

    def _nat_bytes(mut self, v: UInt32, mut left: Int) raises Self.F -> UInt64:
        """At most how many bytes the number v takes, if it is built from
        numbers with reduce_nat's operations, and 8 for anything else. After
        left operations v is computed instead."""
        var x = self._numeral(v)
        if self.kind(x) == V_CONST and self._vb(x) == 0:
            var cls = self.name_info(self._va(x)).cls
            var op = (cls >> NC_OP) & 15
            var n = self.nargs(x)
            if (cls & NC_NAT) != 0 and op != OP_BYTES and n == (1 if op == OP_SUCC else 2):
                left -= 1
                if left >= 0:
                    return self._op_bytes(op, self.arg(x, 0), self.arg(x, n - 1), left)
                if not self._vopen(x):
                    x = self.whnf(x)
        if self.kind(x) == V_NAT and not self._is_word(x):
            return 8 * UInt64(self._n_len(self._va(x)))
        return 8

    def _op_bytes(mut self, op: UInt32, x: UInt32, y: UInt32, mut left: Int) raises Self.F -> UInt64:
        """_nat_bytes for operation op on x and y. For a power it is Lean's
        own estimate."""
        var a = self._nat_bytes(x, left)
        if op == OP_POW or op == OP_SHL:
            var e = self._numeral(y)
            if self.kind(e) == V_CONST and self._vb(e) == 0 and (self.name_info(self._va(e)).cls & NC_NAT) != 0 and not self._vopen(e):
                e = self.whnf(e)
            if self.kind(e) != V_NAT:
                return 8
            # Lean refuses a second argument of 2^32 or more
            if not self._is_word(e) or self._word(e) >= (1 << 32) or a >= (1 << 31):
                return HUGE
            var b = self._numeral(x)
            if self._is_word(b) and self._word(b) <= UInt64(1 if op == OP_POW else 0):
                return 8
            var k = self._word(e)
            return a + k // 8 + 8 if op == OP_SHL else max(a * k, 8)
        if op == OP_SUB or op == OP_DIV or op == OP_MOD or op == OP_SHR or op == OP_LAND:
            return a
        var b = self._nat_bytes(y, left)
        if op == OP_MUL:
            return min(a + b, HUGE)
        return max(a, b) + UInt64(8 if op == OP_ADD or op == OP_SUCC else 0)

    def nat_lit(mut self, var r: List[UInt64]) raises Self.F -> UInt32:
        self._tc_check_nat_size(nat_size_bytes(r))
        return self.nat_value(r)

    @always_inline
    def _maybe_nat_op(self, v: UInt32) -> Bool:
        """Whether reduce_nat has to look at v at all."""
        if self.kind(v) != V_CONST or self._vb(v) != 0:
            return False
        var n = self.nargs(v)
        return n == 1 or n == 2

    @always_inline
    def reduce_nat(mut self, v: UInt32) raises Self.F -> UInt32:
        """The literal that v, an operation on literals, computes, or NONE."""
        if self.kind(v) != V_CONST or self._vb(v) != 0:
            return NONE
        var cls = self.name_info(self._va(v)).cls
        if (cls & NC_NAT) == 0:
            return NONE
        return self._reduce_nat(v, (cls >> NC_OP) & 15)

    def _reduce_nat(mut self, v: UInt32, op: UInt32) raises Self.F -> UInt32:
        var n = self.nargs(v)
        if op == OP_SUCC:
            if n != 1:
                return NONE
            var x = self.nat_val(self.arg(v, 0))
            if x == NONE:
                return NONE
            if self._is_word(x) and self._word(x) != ~UInt64(0) and self.tc[].nat_max >= 8:
                return self.nat_of(self._word(x) + 1)
            return self.nat_lit(nat_add(self.nat_limbs(x), nat_small(1)))
        if op == OP_BYTES:
            return self._reduce_bytes(v)
        if n != 2:
            return NONE
        var x1 = self.nat_val(self.arg(v, 0))
        if x1 == NONE:
            return NONE
        var x2 = self.nat_val(self.arg(v, 1))
        if x2 == NONE:
            return NONE
        if self._is_word(x1) and self._is_word(x2):
            var r = self.nat_op_word(op, self._word(x1), self._word(x2))
            if r != NONE:
                return r
        if self._is_wide(x1) and self._is_wide(x2):
            var r = self.nat_op_wide(op, self._wide(x1), self._wide(x2))
            if r != NONE:
                return r
        return self._reduce_large(op, x1, x2)

    @no_inline
    def _reduce_bytes(mut self, v: UInt32) raises Self.F -> UInt32:
        """reduce_nat for v4.38.0's operations on byte array literals."""
        var n = self.nargs(v)
        var name = self._va(v)
        if not self.v438:
            return NONE
        if n == 1 and name == self.tc[].n_bytes_size:
            var ba = self.whnf(self.arg(v, 0))
            if self.kind(ba) != V_BYTES:
                return NONE
            return self.nat_of(UInt64(self.s[].str_len[Int(self._va(ba))]))
        if n != 2 or name != self.tc[].n_bytes_get:
            return NONE
        var ba = self.whnf(self.arg(v, 0))
        if self.kind(ba) != V_BYTES:
            return NONE
        var at = self.nat_val(self.arg(v, 1))
        if at == NONE:
            return NONE
        var x = Int(self._va(ba))
        var b = UInt64(0)
        if self._is_word(at) and self._word(at) < UInt64(self.s[].str_len[x]):
            b = UInt64(self.s[].str_bytes[Int(self.s[].str_off[x]) + Int(self._word(at))])
        return self.nat_of(b)

    @no_inline
    def _reduce_large(mut self, op: UInt32, x1: UInt32, x2: UInt32) raises Self.F -> UInt32:
        """Operation op on the numbers x1 and x2 of any size."""
        var v1 = self.nat_limbs(x1)
        var v2 = self.nat_limbs(x2)
        if op == OP_BEQ or op == OP_BLE:
            var c = nat_cmp(v1, v2)
            var t = (c == 0) if op == OP_BEQ else (c <= 0)
            return self.mk_const(self.tc[].n_bool_true if t else self.tc[].n_bool_false, 0)
        var r: List[UInt64]
        if op == OP_ADD:
            r = nat_add(v1, v2)
        elif op == OP_SUB:
            r = nat_sub(v1, v2)
        elif op == OP_MUL:
            r = nat_mul(v1, v2)
        elif op == OP_POW:
            var k = self._tc_get_count_arg(v2, "Nat.pow")
            if nat_cmp(v1, nat_small(1)) > 0 and k != 0 and UInt64(nat_size_bytes(v1)) > self.tc[].nat_max // k:
                raise self.wrap(Error("kernel: the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size"))
            r = nat_pow(v1, k)
        elif op == OP_GCD:
            r = nat_gcd(v1, v2)
        elif op == OP_MOD:
            r = nat_mod(v1, v2)
        elif op == OP_DIV:
            r = nat_div(v1, v2)
        elif op == OP_LAND:
            r = nat_land(v1, v2)
        elif op == OP_LOR:
            r = nat_lor(v1, v2)
        elif op == OP_XOR:
            r = nat_xor(v1, v2)
        elif op == OP_SHL:
            if len(v1) == 0:
                r = List[UInt64]()
            else:
                var k = self._tc_get_count_arg(v2, "Nat.shiftLeft")
                self._tc_check_nat_size(nat_size_bytes(v1) + Int(k // 8) + 1)
                r = nat_shl(v1, k)
        else:
            r = nat_shr(v1, v2)
        return self.nat_lit(r^)

    # ------------------------------------------------------------------
    # inference

    def ensure_sort(mut self, t: UInt32) raises Self.F -> UInt32:
        if self.kind(t) == V_SORT:
            return self._va(t)
        var w = self.whnf(t)
        if self.kind(w) == V_SORT:
            return self._va(w)
        raise self.fault("type expected")
        return NONE

    def ensure_pi(mut self, t: UInt32) raises Self.F -> UInt32:
        if self.kind(t) == V_PI:
            return t
        # rare, so that it may load the kind again
        var w = self.whnf(UInt32(_unknown(Int(t))))
        if self.kind(w) == V_PI:
            return w
        raise self.fault("function expected")
        return NONE

    def is_prop_type(mut self, t: UInt32) raises Self.F -> Bool:
        """Whether the type t lives in Prop."""
        return normalizes_to_zero(self.s, self.ensure_sort(self.type_of(t)))

    def check_level(mut self, l: UInt32) raises Self.F:
        if undef_param(self.s, l, self.tc[].lps):
            raise self.fault("undefined universe level parameter")

    @always_inline
    def check_level_list(mut self, ll: UInt32) raises Self.F:
        var k1 = UInt64(ll) | (UInt64(1) << 32)
        if self.lltab.get(k1, UInt32(self.lps_id)) != NONE:
            comptime if Self.V:
                if self.fv_on and self._fv_pick():
                    self._check_level_list(ll)
            return
        self._check_level_list(ll)
        self.lltab.put(k1, UInt32(self.lps_id), 1)

    @no_inline
    def _check_level_list(mut self, ll: UInt32) raises Self.F:
        var o = Int(self.s[].ll_off.unsafe_get(Int(ll)))
        for j in range(Int(self.s[].ll_len.unsafe_get(Int(ll)))):
            self.check_level(self.s[].ll_items.unsafe_get(o + j))

    def infer(mut self, env: UInt32, var sub: UInt32, e0: UInt32, mode: UInt64) raises Self.F -> UInt32:
        var e = e0
        var k = self.ek(e)
        if _is_bvar(k):
            var v = self.env_get(env, self.ea(e))
            if self.kind(v) == V_LOCAL and self._vb(v) == 0:
                return self._l_type(self._va(v))
            return self.type_of(v)
        comptime if Self.V:
            self._fv_scope(env, e)
        var en = env if self.elbr(e) > 0 else UInt32(0)
        if en != 0 and binds(k):
            var q = self.reps[unsafe_offset=Int(e)]
            en = self.remap(en, e, q)
            e = q
        var k1 = _type_key(e, en)
        # as in _eval_node, an open term keeps the substitution
        var hl = en != 0 or self.elp(e)
        var lp = self.lps_key if hl else UInt64(0)
        if not hl:
            sub = 0
        var kc = lp ^ ((UInt64(sub) << 1) | CHECK)
        comptime if Self.V:
            if self.fv_epoch != 0 and mode == ONLY:
                kc = self._only_key(sub)
        var at = self.inftab.index(k1, kc)
        if self.inftab.has_at(at, k1, kc):
            var hit = self.inftab.value_at(at)
            comptime if Self.V:
                if self.fv_on:
                    self._fv_infer(sub, e, k, en, k1, kc, hit)
            return hit
        var kp = kc
        if mode == ONLY:
            kp = self._only_key(sub)
            at = self.inftab.index(k1, kp)
            if self.inftab.has_at(at, k1, kp):
                var hit = self.inftab.value_at(at)
                comptime if Self.V:
                    if self.fv_on:
                        self._fv_infer(sub, e, k, en, k1, kc, hit)
                return hit
        if k == E_APP:
            return self._infer_app[CHECK](k1, kp, at) if mode == CHECK else self._infer_app[ONLY](k1, kp, at)
        if k == E_PI:
            return self._infer_pi(sub, mode, k1, kp)
        return self._infer_miss(sub, e, mode, k, en, k1, kp)

    @always_inline
    def _only_key(self, sub: UInt32) -> UInt64:
        """The second key of inftab for a type that is not checked. An epoch
        starts above the bits of sub, and never meets the keys of CHECK, which
        differ in the lowest bit."""
        comptime if Self.V:
            return (UInt64(sub) << 1) | ONLY | (self.fv_epoch << 24)
        return (UInt64(sub) << 1) | ONLY

    @no_inline
    def _infer_pi(mut self, sub: UInt32, mode: UInt64, k1: UInt64, kp: UInt64) raises Self.F -> UInt32:
        """The type of the Pi and environment in k1, for the key k1 and kp.
        The binders that follow one another are entered together."""
        var e = UInt32(k1 & 0xFFFF_FFFF)
        var en = UInt32(k1 >> 32)
        var base = self.sp
        var d0 = self.depth
        while True:
            self.tick()
            var nd = node_ptr()[unsafe_offset=Int(e)]
            var s1 = self.ensure_sort(self.infer(en, sub, nd.a, mode))
            self._reserve(1)[] = s1
            var x = self.enter(self.ev(en, sub, nd.a))
            e = nd.b
            en = self._bind(en, x, e)
            if self.ek(e) != E_PI:
                break
        var s2 = self.ensure_sort(self.infer(en, sub, e, mode))
        comptime if Self.V:
            if self.sp - base != 4 * (self.depth - d0):
                raise self.fault("sorts on the stack")
        self.depth = d0
        # mk_imax(l, 0) is 0
        while self.sp > base and s2 != 0:
            self.sp -= 4
            s2 = mk_imax(self.s, _at_address(self.sp)[], s2)
        self.sp = base
        var r = self.mk_sort(s2)
        self.inftab.put(k1, kp, r)
        return r

    @no_inline
    def _infer_miss(mut self, sub: UInt32, e: UInt32, mode: UInt64, k: UInt8, en: UInt32, k1: UInt64, kp: UInt64) raises Self.F -> UInt32:
        var proj = en != 0 and k == E_PROJ
        var pi = 0
        var w = WKey(Near(0), 0, 0)
        if proj:
            if self._find_by_values[True](self._env_place(en), e, kp, pi, w):
                var hit = self.wtab.result(pi)
                self.inftab.put(k1, kp, hit)
                comptime if Self.V:
                    if self.fv_on:
                        self._fv_copy_type(sub, e, k, en, k1, hit)
                return hit
        self.tick()
        if COUNTS:
            self.dc[12] += 1
        var r: UInt32
        if k == E_SORT:
            if mode == CHECK:
                self.check_level(self.ea(e))
            r = self.mk_sort(mk_succ(self.s, self.inst_level(sub, self.ea(e))))
        elif k == E_CONST:
            return self._infer_const(e, sub, mode, k1, kp)
        elif k == E_LAM:
            if mode == CHECK:
                _ = self.ensure_sort(self.infer(en, sub, self.ea(e), CHECK))
            var dom = self.eval(en, sub, self.ea(e))
            if mode == CHECK:
                var d0 = self.depth
                var x = self.enter(dom)
                _ = self.infer(self._bind(en, x, self.eb(e)), sub, self.eb(e), CHECK)
                self.depth = d0
            r = self.mk_pi(dom, self.clo(en, sub, self.eb(e), True))
        elif k == E_PI:
            return self._infer_pi(sub, mode, k1, kp)
        elif k == E_LET:
            if mode == CHECK:
                _ = self.ensure_sort(self.infer(en, sub, self.ea(e), CHECK))
                var tv = self.eval(en, sub, self.ea(e))
                var at = self.infer(en, sub, self.eb(e), CHECK)
                if not self.def_eq(at, tv):
                    raise self.fault("let value type mismatch")
            var v = self.eval(en, sub, self.eb(e))
            r = self.infer(self.push(en, v), sub, self.ec(e), mode)
        elif k == E_PROJ:
            if mode == CHECK:
                _ = self.infer(en, sub, self.ea(e), CHECK)
            var sv = self.eval(en, sub, self.ea(e))
            r = self.proj_type(self.eb(e), self.ec(e), sv)
        elif k == E_NAT:
            if not self.tc[].cur > self.tc[].nat_at:
                self._tc_need_literal(E_NAT)
            self._tc_check_nat_size(nat_size_bytes(lit_limbs(self.s, e)))
            r = self.mk_const(self.tc[].n_nat, 0)
        elif k == E_STR:
            if not self.tc[].cur > self.tc[].str_at:
                self._tc_need_literal(E_STR)
            r = self.mk_const(self.tc[].n_string, 0)
        elif k == E_BYTES:
            if not self.tc[].cur > self.tc[].bytes_at:
                self._tc_need_literal(E_BYTES)
            r = self.mk_const(self.tc[].n_bytes, 0)
        else:
            raise self.fault("unexpected expression kind")
            return NONE
        self.inftab.put(k1, kp, r)
        if proj:
            self.wtab.put(pi, w, r)
        return r

    def replace_local(mut self, x: UInt32, v: UInt32, t: UInt32) raises Self.F -> UInt32:
        """t with the local x replaced by the value v."""
        self.z_bit = 0
        comptime if Self.SH:
            # the count is stored after the local that it counts
            var n = Int(Atomic[UInt64].load(u64_at(H_ZN)))
            for i in range(n):
                if u32_at(H_ZXS)[unsafe_offset=i] == x:
                    self.z_bit = UInt16(1) << UInt16(i)
            self.z_met = False
            var before = self.steps()
            var r = self.zeta(x, v, t)
            if self.z_bit == 0 and self.steps() - before > ZETA_LONG and n < 16:
                self._lacks_too(x)
            return r
        else:
            for i in range(len(self.z_xs)):
                if self.z_xs[i] == x:
                    self.z_bit = UInt16(1) << UInt16(i)
            self.z_met = False
            var before = self.steps()
            var r = self.zeta(x, v, t)
            if self.z_bit == 0 and self.steps() - before > ZETA_LONG and len(self.z_xs) < 16:
                self.z_xs.append(x)
            return r

    @no_inline
    def _lacks_too(mut self, x: UInt32):
        """With SH: give the local x a bit of VRec.lacks, if one is left and
        no other process just did."""
        lock(H_LOCK)
        var n = Int(u64_at(H_ZN)[])
        var has = n == 16
        for i in range(n):
            if u32_at(H_ZXS)[unsafe_offset=i] == x:
                has = True
        if not has:
            u32_at(H_ZXS)[unsafe_offset=n] = x
            Atomic[UInt64].store(u64_at(H_ZN), UInt64(n + 1))
        unlock(H_LOCK)

    # The three functions below leave z_met set when they met x. What they
    # return is their argument itself when they did not.

    def zeta(mut self, x: UInt32, v: UInt32, t: UInt32) raises Self.F -> UInt32:
        """t with the local x replaced by the value v. A value is made after
        everything in it, so one older than x can't contain x."""
        comptime if Self.SH:
            # the ids of a process's values say nothing about their age
            if (self._lacks(t) & self.z_bit) != 0:
                return t
        else:
            if t < x or (self._lacks(t) & self.z_bit) != 0:
                comptime if Self.V:
                    if self.fv_on:
                        self._fv_lacks(x, t)
                return t
        if not self._vopen(t):
            return t
        var kx = (UInt64(x) << 32) | UInt64(v)
        var hit = self.zetatab.get(kx, t)
        comptime if Self.V:
            hit = self._fv_use(F_ZETA, hit, x, v, t)
        if hit != NONE:
            if hit == LACKS:
                comptime if Self.V:
                    if self.fv_on:
                        self._fv_lacks(x, t)
                return t
            self.z_met = True
            return hit
        self.tick()
        var outer = self.z_met
        self.z_met = False
        var k = self.kind(t)
        var r = t
        if k == V_PI:
            var dom = self.zeta(x, v, self._va(t))
            var c = self.zeta_clo(x, v, self._vb(t))
            if self.z_met:
                r = self.mk_pi(dom, c)
        elif k == V_LAM:
            var dom = self.zeta_lazy(x, v, self._va(t))
            var c = self.zeta_clo(x, v, self._vb(t))
            if self.z_met:
                r = self.mk_lam(dom, c)
        elif k == V_LOCAL or k == V_CONST or k == V_PROJ:
            var of: UInt32 = 0
            if k == V_PROJ:
                of = self.zeta(x, v, self._vc(t))
            elif k == V_LOCAL and self._va(t) == self._va(x):
                self.z_met = True
            var n = self.nargs(t)
            var l = self.take()
            for j in range(n):
                l.append(self.zeta(x, v, self.arg(t, j)))
            if self.z_met:
                # What is built here may be computed at once, and that may
                # infer types. ONLY mode replaces no local, but if it did,
                # this walk would still go on for x.
                var bit = self.z_bit
                if k == V_PROJ:
                    r = self.proj(self._va(t), self._vb(t), of)
                elif k == V_CONST:
                    r = self.mk(V_CONST, self._va(t), self._vb(t), 0, 0)
                elif self._va(t) == self._va(x):
                    r = v
                else:
                    r = self.mk(V_LOCAL, self._va(t), 0, 0, 0)
                if n != 0:
                    r = self.apply(r, l, 0, n)
                self.z_bit = bit
                self.z_met = True
            self.give(l^)
        if self.z_met:
            self.zetatab.put(kx, t, r)
        else:
            self.zetatab.put(kx, t, LACKS)
            self._lacks(t) |= self.z_bit
            self.z_met = outer
        return r

    def zeta_env(mut self, x: UInt32, v: UInt32, env: UInt32) raises Self.F -> UInt32:
        comptime if Self.SH:
            if not self._e_open(env):
                return env
        else:
            if env < self.l_env.unsafe_get(Int(self._va(x))) or not self._e_open(env):
                return env
        # the top bit keeps the entries for environments from those for values
        var kx = (UInt64(x) << 32) | UInt64(v) | (1 << 63)
        var hit = self.zetatab.get(kx, env)
        comptime if Self.V:
            hit = self._fv_use(F_ZETA_ENV, hit, x, v, env)
        if hit != NONE:
            if hit == LACKS:
                comptime if Self.V:
                    if self.fv_on:
                        self._fv_lacks(x, env)
                return env
            self.z_met = True
            return hit
        var outer = self.z_met
        self.z_met = False
        var rest = self.zeta_env(x, v, self._rest(env))
        var n = Int(self._e_size(env))
        var base = self._reserve(VALS)
        base.unsafe_store(self._nears(env))
        for i in reversed(range(min(n, VALS))):
            base[unsafe_offset=i] = self.zeta(x, v, base[unsafe_offset=i])
        self.sp = Int(base)
        if not self.z_met:
            self.zetatab.put(kx, env, LACKS)
            self.z_met = outer
            return env
        var r: UInt32
        if n == 1:
            r = self.push_only(base[])
        else:
            r = self._known_by(base.unsafe_load[width=VALS](), rest, UInt32(n) * ENV_ONE + ENV_KNOWN)
        self.zetatab.put(kx, env, r)
        return r

    def zeta_clo(mut self, x: UInt32, v: UInt32, c: UInt32) raises Self.F -> UInt32:
        var ci = Int(c)
        var env = self.clos.unsafe_get(ci).env
        var env2 = self.zeta_env(x, v, env)
        if env2 == env:
            return c
        return self.clo(env2, (self.clos.unsafe_get(ci).st >> 1), self.clos.unsafe_get(ci).body, ((self.clos.unsafe_get(ci).st & 1) != 0))

    def zeta_lazy(mut self, x: UInt32, v: UInt32, lz: UInt32) raises Self.F -> UInt32:
        var env = self._z_env(lz)
        var env2 = self.zeta_env(x, v, env)
        if env2 == env:
            return lz
        return self.lazy(env2, self._z_sub(lz), self._z_e(lz))

    @no_inline
    def infer_redex(mut self, env: UInt32, sub: UInt32, f: UInt32, a: UInt32) raises Self.F -> UInt32:
        """The type of (fun x => body) a in Check mode: body is checked once
        under a local, and a's value is substituted into its type, so a
        ladder of redexes never infers the bodies below it again."""
        var ty = self.ea(f)
        var body = self.eb(f)
        _ = self.ensure_sort(self.infer(env, sub, ty, CHECK))
        var dom = self.eval(env, sub, ty)
        var at = self.infer(env, sub, a, CHECK)
        var ok: Bool
        if self.is_eager_reduce(a):
            var saved = self.eager
            self.eager = True
            ok = self.def_eq(at, dom)
            self.eager = saved
        else:
            ok = self.def_eq(at, dom)
        if not ok:
            raise self.fault("application type mismatch")
        var uses = False
        if self.elbr(body) > 0:
            var m = self.sup(body)
            uses = (m & 1) != 0 or (m >> 63) != 0
        var d0 = self.depth
        var x = self.enter(dom)
        var t = self.infer(self.push(env, x), sub, body, CHECK)
        self.depth = d0
        if not uses:
            return t
        return self.replace_local(x, self.ev(env, sub, a), t)

    @no_inline
    def _infer_app[M: UInt64](mut self, k1: UInt64, kp: UInt64, at: Int) raises Self.F -> UInt32:
        """The type in mode M of the application and environment in k1, for
        the key k1, kp and slot at of inftab."""
        var e = UInt32(k1 & 0xFFFF_FFFF)
        var en = UInt32(k1 >> 32)
        var pi = 0
        var w = WKey(Near(0), 0, 0)
        if self._find_by_values[True](self._env_place(en), e, kp, pi, w):
            var hit = self.wtab.result(pi)
            self.inftab.put_at(at, k1, kp, hit)
            comptime if Self.V:
                if self.fv_on:
                    self._fv_copy_type(UInt32(kp & 0x1F_FFFF) >> 1, e, E_APP, en, k1, hit)
            return hit
        self.tick()
        if COUNTS:
            self.dc[12] += 1
        var sub = UInt32(kp & 0x1F_FFFF) >> 1
        # the values of an environment may follow the arguments
        var base = self._reserve(Int(self.ec(e)) + VALS)
        # what this key leaves out, no part of the term has either
        var kc = kp if M == CHECK else self.lps_key ^ ((UInt64(sub) << 1) | CHECK)
        # the arguments, last one first; a shared partial application is
        # inferred on its own, so its other uses find the result
        var i = base
        while True:
            i[] = self.eb(e)
            i = i.unsafe_offset(1)
            e = self.ea(e)
            # only an application can lack this flag
            if _is_shared(e):
                break
        self.sp = Int(i) + 4 * VALS
        var info = node_ptr()[unsafe_offset=_unknown(Int(e))].info
        var ft: UInt32
        var more = True
        if M == CHECK and not is_head(_kind(info)) and _kind(info) == E_LAM:
            i = i.unsafe_offset(-1)
            ft = self.infer_redex(en, sub, e, i[])
            more = Int(i) > Int(base)
        else:
            ft = self._head_type[M](en, sub, kc, e, info)
        while more:
            i = _at_address(_unknown(Int(i) - 4))
            var p = self.ensure_pi(ft)
            var c = self._vb(p)
            var cr = self.clos.unsafe_get(Int(c))
            var x = self._arg[M](en, sub, kc, i[], self._va(p), cr.body)
            if (cr.st & 1) != 0 or not self._fits(cr.env):
                i = _at_address(self._walk_env[M](en, sub, kc, Int(i), Int(base), c, x))
                ft = i[]
                more = Int(i) > Int(base)
                continue
            # follow the codomain's own binders with the remaining arguments,
            # without building the Pi values between
            # the values take the places of the arguments
            var tsub = cr.st >> 1
            self._spread(cr.env, Int(i) + 4)
            i[] = x
            var tb = cr.body
            while Int(i) > Int(base):
                var tn = node_ptr()[unsafe_offset=Int(tb)]
                if _kind(tn.info) != E_PI:
                    break
                var dom = self._ev_on(Int(i), tsub, tn.a) if M == CHECK else UInt32(0)
                i = _at_address(_unknown(Int(i) - 4))
                tb = tn.b
                i[] = self._arg[M](en, sub, kc, i[], dom, tb)
            ft = self._ev_on(Int(i), tsub, tb)
            more = Int(i) > Int(base)
        self.sp = Int(base)
        self.inftab.put_at(at, k1, kp, ft)
        self.wtab.put(pi, w, ft)
        return ft

    @no_inline
    def _walk_env[M: UInt64](mut self, en: UInt32, sub: UInt32, kc: UInt64, at: Int, base: Int, c: UInt32, x: UInt32) raises Self.F -> Int:
        """The steps of _infer_app after the argument at `at` with the value x,
        for a codomain c that is inferred, or has an environment that _spread
        can't take. Where it stops, the place of the last argument used, is the
        result, with the type there."""
        var i = at
        var cr = self.clos.unsafe_get(Int(c))
        if (cr.st & 1) != 0:
            _at_address(i)[] = self.inst(c, x)
            return i
        var tsub = cr.st >> 1
        var tenv = self.push(cr.env, x)
        var tb = cr.body
        while i > base:
            var tn = node_ptr()[unsafe_offset=Int(tb)]
            if _kind(tn.info) != E_PI:
                break
            i -= 4
            tb = tn.b
            var dom = self.ev(tenv, tsub, tn.a) if M == CHECK else UInt32(0)
            tenv = self.push(tenv, self._arg[M](en, sub, kc, _at_address(i)[], dom, tb))
        _at_address(i)[] = self.ev(tenv, tsub, tb)
        return i

    @always_inline
    def _head_type[M: UInt64](mut self, env: UInt32, sub: UInt32, kc0: UInt64, f: UInt32, info: UInt32) raises Self.F -> UInt32:
        """infer, with near variables, constants and applications looked up without
        a call."""
        var k = _kind(info)
        if M != CHECK or not is_head(k):
            if _info_near(info):
                var v = self._env_near(env, self.ea(f))
                if self.kind(v) == V_LOCAL and self._vb(v) == 0:
                    return self._l_type(self._va(v))
                return self.type_of(v)
            return self._infer_call(env, sub, f, M)
        comptime if Self.V:
            self._fv_scope(env, f)
        if (info >> _LBR_SHIFT) != 0:
            return self._head_type_at(env, sub, kc0, f, k)
        if (info & LPARAM_INFO) != 0:
            return self._head_type_at(0, sub, kc0, f, k)
        return self._head_type_at(0, 0, CHECK, f, k)

    @always_inline
    def _head_type_at(mut self, env: UInt32, su: UInt32, kc: UInt64, f: UInt32, k: UInt8) raises Self.F -> UInt32:
        """The type of a constant or an application, with exactly these keys."""
        var k1 = _type_key(f, env)
        var at = self.inftab.index(k1, kc)
        if self.inftab.has_at(at, k1, kc):
            var t = self.inftab.value_at(at)
            comptime if Self.V:
                if self.fv_on:
                    self._fv_infer(su, f, k, env, k1, kc, t)
            return t
        if k == E_CONST:
            return self._infer_const(f, su, CHECK, k1, kc)
        return self._infer_app[CHECK](k1, kc, at)

    @no_inline
    def _infer_const(mut self, e: UInt32, sub: UInt32, mode: UInt64, k1: UInt64, kp: UInt64) raises Self.F -> UInt32:
        """The type of the constant e, for the key k1 and kp."""
        self.tick()
        if COUNTS:
            self.dc[12] += 1
        ref c = self.name_info(self.ea(e))
        if c.idx == NONE:
            raise self.fault("unknown constant")
        var ll = self.eb(e)
        if c.nlps != self._level_count(ll):
            raise self.fault("incorrect number of universe levels")
        if ll != 0:
            if mode == CHECK:
                self.check_level_list(ll)
            ll = self.inst_ll(sub, ll)
        var r = self.const_type(c.idx, ll)
        self.inftab.put(k1, kp, r)
        return r

    @no_inline
    def _infer_call(mut self, env: UInt32, sub: UInt32, e: UInt32, mode: UInt64) raises Self.F -> UInt32:
        return self.infer(env, sub, e, mode)

    @always_inline
    def _arg[M: UInt64](mut self, env: UInt32, sub0: UInt32, kc0: UInt64, a: UInt32, dom: UInt32, body: UInt32) raises Self.F -> UInt32:
        """The value of the argument a, or the dummy when body, the binder's,
        does not use it. In Check mode a must have type dom."""
        var info = node_ptr()[unsafe_offset=Int(a)].info
        var k = _kind(info)
        if _info_near(info):
            var v = self._env_near(env, self.ea(a))
            if M == CHECK:
                var at = self._l_type(self._va(v)) if self.kind(v) == V_LOCAL and self._vb(v) == 0 else self.type_of(v)
                if at != dom:
                    self._arg_type(a, at, dom)
            return v if self._reads0(body) else self.dummy
        if M != CHECK:
            return self._eval_node(env, sub0, a) if self._reads0(body) else self.dummy
        if not is_head(k):
            return self._arg_other(env, sub0, a, dom, body)
        comptime if Self.V:
            self._fv_scope(env, a)
        if self.elbr(a) > 0:
            return self._arg_at(env, UInt64(sub0), kc0, a, dom, body)
        if self.elp(a):
            return self._arg_at(0, UInt64(sub0), kc0, a, dom, body)
        return self._arg_at(0, 0, CHECK, a, dom, body)

    @always_inline
    def _arg_at(mut self, env: UInt32, sub: UInt64, kc: UInt64, a: UInt32, dom: UInt32, body: UInt32) raises Self.F -> UInt32:
        """_arg in Check mode for a constant or an application, with exactly
        these keys."""
        var k = self.ek(a)
        var k1 = _type_key(a, env)
        var at = self.inftab.index(k1, kc)
        var ty = self.inftab.value_at(at)
        if not self.inftab.has_at(at, k1, kc):
            if k == E_APP:
                ty = self._infer_app[CHECK](k1, kc, at)
            else:
                ty = self._infer_const(a, UInt32(sub), CHECK, k1, kc)
        else:
            comptime if Self.V:
                if self.fv_on:
                    self._fv_infer(UInt32(sub), a, k, env, k1, kc, ty)
        if ty != dom:
            self._arg_type(a, ty, dom)
        if not self._reads0(body):
            return self.dummy
        var ctx = self._ctx(env, UInt32(sub))
        at = self.evtab.index(ctx, Scalar[Self.EV_K2](a))
        if self.evtab.has_at(at, ctx, Scalar[Self.EV_K2](a)):
            var v = self.evtab.value_at(at)
            comptime if Self.V:
                if self.fv_on:
                    self._fv_eval(a, k, ctx, v)
            return v
        if k != E_APP:
            return self._eval_miss(a, k, ctx, at)
        return self._eval_app(a, ctx, at)

    @no_inline
    def _arg_other(mut self, env: UInt32, sub: UInt32, a: UInt32, dom: UInt32, body: UInt32) raises Self.F -> UInt32:
        """_arg in Check mode for anything but a near variable, a constant or an
        application."""
        if self.ek(a) == E_LAM and self.kind(dom) == V_PI:
            self.check_lam(env, sub, a, dom)
        else:
            var at = self.infer(env, sub, a, CHECK)
            if at != dom:
                self._arg_type(a, at, dom)
        return self._eval_node(env, sub, a) if self._reads0(body) else self.dummy

    @always_inline
    def _arg_type(mut self, a: UInt32, at: UInt32, dom: UInt32) raises Self.F:
        """The argument a of type at must have type dom."""
        var ok: Bool
        if self.is_eager_reduce(a):
            var saved = self.eager
            self.eager = True
            ok = self.def_eq(at, dom)
            self.eager = saved
        else:
            ok = self.def_eq(at, dom)
        if not ok:
            raise self.fault("application type mismatch")

    def check_lam(mut self, env0: UInt32, sub0: UInt32, e0: UInt32, ty: UInt32) raises Self.F:
        """The lambda e must have the Pi type ty. Its body is checked under
        the binder and its type compared with the codomain there, so the
        lambda's own type is never built."""
        var e = self.reps[unsafe_offset=Int(e0)]
        var env = self.remap(env0, e0, e) if self.elbr(e) > 0 else UInt32(0)
        var hl = self.elp(e)
        var sub = sub0 if hl else UInt32(0)
        var k1 = _type_key(e, env)
        var kc = (self.lps_key if hl else UInt64(0)) ^ ((UInt64(sub) << 1) | CHECK)
        var kl = kc | (UInt64(1) << 63)
        if self.inftab.get(k1, kl) == ty:
            comptime if Self.V:
                if self.fv_on:
                    self._fv_lam(env, sub, e, ty)
            return
        self._check_lam_miss(env, sub, e, ty)
        self.inftab.put(k1, kl, ty)

    @always_inline
    def _check_lam_miss(mut self, env0: UInt32, sub: UInt32, e0: UInt32, ty0: UInt32) raises Self.F:
        var e = e0
        var ty = ty0
        var env = env0
        var d0 = self.depth
        while self.ek(e) == E_LAM and self.kind(ty) == V_PI:
            self.tick()
            var de = self.ea(e)
            _ = self.ensure_sort(self.infer(env, sub, de, CHECK))
            var dom = self.ev(env, sub, de)
            if dom != self._va(ty) and not self.def_eq(dom, self._va(ty)):
                raise self.fault("application type mismatch")
            var x = self.enter(dom)
            var c = self._vb(ty)
            e = self.eb(e)
            env = self._bind(env, x, e)
            if self._c_typed(c):
                ty = self.inst(c, x)
                continue
            self._lam_walk(env, sub, e, self._bind(self._c_env(c), x, self._c_body(c)), self._c_sub(c), self._c_body(c), False)
            self.depth = d0
            return
        var at = self.infer(env, sub, e, CHECK)
        if at != ty and not self.def_eq(at, ty):
            raise self.fault("application type mismatch")
        self.depth = d0

    def _lam_walk(
        mut self, env0: UInt32, sub: UInt32, e0: UInt32, tenv0: UInt32, tsub: UInt32, t0: UInt32, checked: Bool
    ) raises Self.F:
        """e0 must have the type that the node t0 stands for in tenv0. The
        binders of the two are entered together. With checked, t0 in tenv0 was
        inferred in Check mode in this declaration, and so were its domains,
        each under locals of the same types."""
        var e = e0
        var env = env0
        var t = t0
        var tenv = tenv0
        var d0 = self.depth
        while self.ek(e) == E_LAM and self.ek(t) == E_PI:
            self.tick()
            var de = self.ea(e)
            var same = env == tenv
            var same_dom = same and de == self.ea(t) and sub == tsub
            if not (same_dom and checked):
                _ = self.ensure_sort(self.infer(env, sub, de, CHECK))
            var dom = self.ev(env, sub, de)
            if not same_dom:
                var dt = self.ev(tenv, tsub, self.ea(t))
                if dom != dt and not self.def_eq(dom, dt):
                    raise self.fault("application type mismatch")
            var x = self.enter(dom)
            e = self.eb(e)
            env = self._bind(env, x, e)
            t = self.eb(t)
            if same and self._reads0(t) == self._reads0(e) and (self.elbr(t) == 0) == (self.elbr(e) == 0):
                tenv = env
            else:
                tenv = self._bind(tenv, x, t)
        var ty = self.ev(tenv, tsub, t)
        if self.ek(e) == E_LAM and self.kind(ty) == V_PI:
            self.check_lam(env, sub, e, ty)
        else:
            var at = self.infer(env, sub, e, CHECK)
            if at != ty and not self.def_eq(at, ty):
                raise self.fault("application type mismatch")
        self.depth = d0

    @always_inline
    def is_eager_reduce(self, e: UInt32) -> Bool:
        if self.ek(e) != E_APP or self.ek(self.ea(e)) != E_APP:
            return False
        var f = self.ea(self.ea(e))
        return self.ek(f) == E_CONST and self.ea(f) == self.tc[].n_eager

    def type_of(mut self, v: UInt32) raises Self.F -> UInt32:
        var m = self._fact[3](v)
        if m != NONE:
            comptime if Self.V:
                if self.fv_on:
                    self._fv_value(v, m, 3)
            return m
        return self._type_of_miss(v)

    @no_inline
    def _type_of_miss(mut self, v: UInt32) raises Self.F -> UInt32:
        self.tick()
        var k = self.kind(v)
        var r: UInt32
        if k == V_SORT:
            r = self.mk_sort(mk_succ(self.s, self._va(v)))
        elif k == V_NAT:
            r = self.mk_const(self.tc[].n_nat, 0)
        elif k == V_STR:
            r = self.mk_const(self.tc[].n_string, 0)
        elif k == V_BYTES:
            r = self.mk_const(self.tc[].n_bytes, 0)
        elif k == V_PI:
            var dom = self._va(v)
            var s1 = self.ensure_sort(self.type_of(dom))
            var d0 = self.depth
            var b = self.inst(self._vb(v), self.enter(dom))
            var s2 = self.ensure_sort(self.type_of(b))
            self.depth = d0
            r = self.mk_sort(mk_imax(self.s, s1, s2))
        elif k == V_LAM:
            var c = Int(self._vb(v))
            var dom = self.force(self._va(v))
            r = self.mk_pi(dom, self.clo(self.clos.unsafe_get(c).env, (self.clos.unsafe_get(c).st >> 1), self.clos.unsafe_get(c).body, True))
        else:
            var t: UInt32
            if k == V_LOCAL:
                t = self._l_type(self._va(v))
            elif k == V_CONST:
                var i = self.find(self._va(v))
                if i == NONE:
                    raise self.fault("unknown constant")
                t = self.const_type(i, self._vb(v))
            else:
                t = self.proj_type(self._va(v), self._vb(v), self._vc(v))
            r = self.pi_result(t, v)
        self._note[3](v, r)
        return r

    def pi_result(mut self, t0: UInt32, v: UInt32) raises Self.F -> UInt32:
        """The type of v, whose head has type t0. The binders that follow one
        another in a codomain are entered together, without building the Pi
        values between."""
        var t = t0
        var n = self.nargs(v)
        var j = 0
        while j < n:
            var c = self._vb(self.ensure_pi(t))
            var b = self._c_body(c)
            if not self._c_typed(c) and self._fits(self._c_env(c)):
                var end = self._frame(self._c_env(c), n - j)
                var base = end - 4 * (n - j)
                self._add_on(end, self.arg(v, j))
                j += 1
                while j < n and self.ek(b) == E_PI:
                    b = self.eb(b)
                    self._add_on(end, self.arg(v, j))
                    j += 1
                t = self._ev_on(end, self._c_sub(c), b)
                self.sp = base
                continue
            var env = self.push(self._c_env(c), self.arg(v, j) if self.uses_arg(c) else self.dummy)
            j += 1
            if self._c_typed(c):
                t = self.infer(env, self._c_sub(c), b, ONLY)
                continue
            while j < n and self.ek(b) == E_PI:
                b = self.eb(b)
                env = self.push(env, self.arg(v, j) if self._reads0(b) else self.dummy)
                j += 1
            t = self.ev(env, self._c_sub(c), b)
        return t

    def proj_type(mut self, sname: UInt32, idx32: UInt32, sv: UInt32) raises Self.F -> UInt32:
        var idx = Int(idx32)
        var st = self.type_of(sv)
        var ty = self.whnf(st)
        if self.kind(ty) != V_CONST:
            raise self.fault("invalid projection")
        var I_name = self._va(ty)
        if I_name != sname:
            raise self.fault("invalid projection")
        var I_info = self._tc_get_const(I_name)
        if I_info.kind != D_INDUCT or I_info.list_len != 1:
            raise self.fault("invalid projection")
        self.tc[].note_metadata(I_info)
        if self.v438 and not I_info.has_proj:
            raise self.fault("invalid projection")
        if self.nargs(ty) != Int(I_info.n0 + I_info.n1):
            raise self.fault("invalid projection")
        var ci = self.find(self.tc[].env[].ids[Int(I_info.list_off)])
        if ci == NONE:
            raise self.fault("unknown constructor")
        var r = self.const_type(ci, self._vb(ty))
        for i in range(Int(I_info.n0)):
            var p = self.ensure_pi(r)
            r = self.inst_pi(p, self.arg(ty, i))
        var is_prop = not self.v438 and self.is_prop_type(ty)
        for i in range(idx):
            var p = self.ensure_pi(r)
            var c = self._vb(p)
            if self._has_bvar0(self._c_body(c)):
                if is_prop and not self.is_prop_type(self._va(p)):
                    raise self.fault("invalid projection")
                r = self.inst(c, self.proj(I_name, UInt32(i), sv))
            else:
                r = self.inst(c, self.dummy)
        var p = self.ensure_pi(r)
        var dom = self._va(p)
        if is_prop and not self.is_prop_type(dom):
            raise self.fault("invalid projection")
        return dom

    # ------------------------------------------------------------------
    # definitional equality

    def def_eq(mut self, t: UInt32, s: UInt32) raises Self.F -> Bool:
        if t == s:
            return True
        var a = min(t, s)
        var b = max(t, s)
        var key = (UInt64(a) << 32) | UInt64(b)
        var hit = self.eqtab.get(key, 0)
        if hit != NONE:
            comptime if Self.V:
                if hit == 1 and self.fv_on:
                    self._fv_eq(t, s, a, b)
            return hit == 1
        return self._def_eq_miss(t, s, key)

    @no_inline
    def _def_eq_miss(mut self, t: UInt32, s: UInt32, key: UInt64) raises Self.F -> Bool:
        """def_eq for distinct values, whose key in eqtab has no entry."""
        if COUNTS:
            self.dc[0] += 1
        self.tick()
        var q = self._quick(t, s)
        var r = q == L_TRUE if q != L_UNDEF else self._def_eq_slow(t, s)
        if COUNTS and not r and (self.kind(t) == V_LAM or self.kind(s) == V_LAM):
            self.dc[9] += 1
        if r or (not self.deriving and self.kind(t) != V_LAM and self.kind(s) != V_LAM):
            self.eqtab.put(key, 0, UInt32(1) if r else UInt32(0))
        return r

    def levels_eq(mut self, l1: UInt32, l2: UInt32) raises Self.F -> Bool:
        return l1 == l2 or self._tc_is_def_eq_levels(l1, l2)

    def lit_eq(self, t: UInt32, s: UInt32) -> Bool:
        if self.kind(t) == V_NAT:
            return t == s
        if self.kind(t) == V_BYTES:
            return self.s[].pool_eq(self._va(t), self._va(s))
        return self.s[].lit_eq(self._va(t), self._va(s))

    def quick(mut self, t: UInt32, s: UInt32) raises Self.F -> Int:
        if t == s:
            return L_TRUE
        var a = min(t, s)
        var b = max(t, s)
        if self.eqtab.get((UInt64(a) << 32) | UInt64(b), 0) == 1:
            comptime if Self.V:
                if self.fv_on:
                    self._fv_eq(t, s, a, b)
            return L_TRUE
        return self._quick(t, s)

    @always_inline
    def _quick(mut self, t: UInt32, s: UInt32) raises Self.F -> Int:
        """quick for distinct values with no entry in eqtab."""
        var k = self.kind(t)
        comptime NEUTRAL = UInt32((1 << Int(V_LOCAL)) | (1 << Int(V_CONST)) | (1 << Int(V_PROJ)))
        if (NEUTRAL >> UInt32(k)) & 1 == 0 and k == self.kind(s):
            if k == V_LAM or k == V_PI:
                return L_TRUE if self.def_eq_binding(t, s) else L_FALSE
            if k == V_SORT:
                return L_TRUE if is_equivalent(self.s, self._va(t), self._va(s)) else L_FALSE
            if k == V_NAT or k == V_STR or k == V_BYTES:
                return L_TRUE if self.lit_eq(t, s) else L_FALSE
        return L_UNDEF

    def def_eq_binding(mut self, t0: UInt32, s0: UInt32) raises Self.F -> Bool:
        var d0 = self.depth
        var r = self._def_eq_binding(t0, s0)
        self.depth = d0
        return r

    def _def_eq_binding(mut self, t0: UInt32, s0: UInt32) raises Self.F -> Bool:
        var k = self.kind(t0)
        var t = t0
        var s = s0
        while True:
            var dt: UInt32
            var ds: UInt32
            if k == V_PI:
                dt = self._va(t)
                ds = self._va(s)
            else:
                if self._va(t) == self._va(s) and self._vb(t) == self._vb(s):
                    return True
                dt = self.force(self._va(t))
                ds = self.force(self._va(s))
            if dt != ds and not self.def_eq(dt, ds):
                return False
            var ct = self._vb(t)
            var cs = self._vb(s)
            if ct == cs:
                return True
            var x = self.enter(ds) if (self.uses_arg(ct) or self.uses_arg(cs)) else self.dummy
            t = self.inst(ct, x)
            s = self.inst(cs, x)
            if self.kind(t) != k or self.kind(s) != k:
                break
        return self.def_eq(t, s)

    def is_named(self, v: UInt32, name: UInt32) -> Bool:
        return self.kind(v) == V_CONST and self._va(v) == name

    def def_eq_core(mut self, t: UInt32, s: UInt32) raises Self.F -> Bool:
        self.tick()
        var r = self.quick(t, s)
        if r != L_UNDEF:
            return r == L_TRUE
        return self._def_eq_slow(t, s)

    def _def_eq_slow(mut self, t: UInt32, s: UInt32) raises Self.F -> Bool:
        """def_eq_core after quick did not decide."""
        var r: Int
        var ht = self._head(t)
        var hs: UInt32
        if self.kind(t) == V_CONST and self.kind(s) == V_CONST and self._va(t) == self._va(s):
            hs = ht
            var name = self._va(t)
            var st = self._vc(t)
            var ss = self._vc(s)
            var n = self.sps.unsafe_get(Int(st)).n
            if (
                (ht & (NC_TYPE | NC_DELTA)) != 0 and n == self.sps.unsafe_get(Int(ss)).n and n > 0
                and self.levels_eq(self._vb(t), self._vb(s))
            ):
                if (ht & NC_TYPE) != 0:
                    # two applications of one type: neither reduces, neither
                    # is a proof and no eta rule applies, so the arguments
                    # decide
                    return self._args_eq(st, ss, name)
                if self.probe(t, s, name, self.x_budget if self._regular(ht) else self.x_cheap):
                    if (ht & (NC_NAT | NC_NUM)) != 0 and ((ht & NC_NAT) != 0 or self._gives_nat(t, self.find(name))):
                        self._size_check(t)
                        self._size_check(s)
                    return True
        else:
            hs = self._head(s)
            if self.is_named(s, self.tc[].n_bool_true) and self.nargs(s) == 0 and (self.eager or not self._vopen(t)):
                var w = self.whnf(t)
                if self.is_named(w, self.tc[].n_bool_true) and self.nargs(w) == 0:
                    return True
        var pi_first = self.x_pi_first
        if pi_first:
            r = self.proof_irrel(t, s)
            if r != L_UNDEF:
                return r == L_TRUE
        var t_n = t
        var s_n = s
        if ((ht | hs) & NC_CORE) != 0:
            if (ht & NC_CORE) != 0:
                t_n = self._whnf_core(t, self.kind(t))
                ht = self._head(t_n)
            if (hs & NC_CORE) != 0:
                s_n = self._whnf_core(s, self.kind(s))
                hs = self._head(s_n)
            if t_n != t or s_n != s:
                r = self.quick(t_n, s_n)
                if r != L_UNDEF:
                    return r == L_TRUE
        if not pi_first:
            r = self.proof_irrel(t_n, s_n)
            if r != L_UNDEF:
                return r == L_TRUE
        r = self.lazy_delta(t_n, s_n, ht, hs)
        if r != L_UNDEF:
            return r == L_TRUE
        var kt = self.kind(t_n)
        var ks = self.kind(s_n)
        if kt == V_CONST and ks == V_CONST and self.nargs(t_n) == 0 and self.nargs(s_n) == 0:
            if self._va(t_n) == self._va(s_n) and self.levels_eq(self._vb(t_n), self._vb(s_n)):
                return True
        if kt == V_LOCAL and ks == V_LOCAL and self.nargs(t_n) == 0 and self.nargs(s_n) == 0:
            if self._va(t_n) == self._va(s_n):
                return True
        if kt == V_PROJ and ks == V_PROJ and self.nargs(t_n) == 0 and self.nargs(s_n) == 0:
            if self._va(t_n) == self._va(s_n) and self._vb(t_n) == self._vb(s_n):
                if self.def_eq(self._vc(t_n), self._vc(s_n)):
                    return True
        if self.def_eq_app(t_n, s_n):
            return True
        if self.eta(t_n, s_n) or self.eta(s_n, t_n):
            return True
        if self.eta_struct(t_n, s_n) or self.eta_struct(s_n, t_n):
            return True
        if self.v438:
            return self.unit_like_438(t_n, s_n)
        r = self.string_expand(t_n, s_n)
        if r != L_UNDEF:
            return r == L_TRUE
        r = self.string_expand(s_n, t_n)
        if r != L_UNDEF:
            return r == L_TRUE
        return self.unit_like(t_n, s_n)

    def _result(self, ty0: UInt32) -> UInt32:
        """What a function of the declared type ty0 returns: 0 for a natural
        number or a truth value, 1 plus the argument's place for a type that
        is one of its arguments, else NONE."""
        var ty = ty0
        var n: UInt32 = 0
        while self.ek(ty) == E_PI:
            ty = self.eb(ty)
            n += 1
        if self.ek(ty) == E_CONST and (self.ea(ty) == self.tc[].n_nat or self.ea(ty) == self.tc[].n_bool):
            return 0
        if _is_bvar(self.ek(ty)) and self.ea(ty) < n:
            return n - self.ea(ty)
        return NONE

    @no_inline
    def _gives_nat(mut self, v: UInt32, i: UInt32) raises Self.F -> Bool:
        """Whether v, an application of definition i, is a natural number or a
        truth value, judged from i's declared type."""
        var r = self._result(self.tc[].decl(i).type)
        if r == 0 or r == NONE:
            return r == 0
        if Int(r) > self.nargs(v):
            return False
        var a = self.arg(v, Int(r) - 1)
        return self.is_named(a, self.tc[].n_nat) or self.is_named(a, self.tc[].n_bool)

    @no_inline
    def _size_check(mut self, v: UInt32) raises Self.F:
        """Computes the number that v stands for where Lean's kernel does, for
        a v that equal arguments already showed to be equal to another value.
        Lean unfolds an abbreviation and computes an operation on closed
        numbers before it compares arguments, so it refuses a number over the
        size limit there. The fault leaves the verdict to the reference
        engine, which works in Lean's order."""
        if self.deriving:
            return
        var x = v
        while self.kind(x) == V_CONST and (self.eager or not self._vopen(x)):
            var cls = self.name_info(self._va(x)).cls
            if (cls & NC_NAT) != 0:
                _ = self.reduce_nat(x)
                return
            if self._delta_info(x) == 0 or self._regular(cls):
                return
            x = self.unfold_whnf(x)

    def strip_pis(self, ty0: UInt32, n: Int) -> UInt32:
        """The declared type ty0 with n leading Pi binders removed, or NONE."""
        var ty = ty0
        for _ in range(n):
            if self.ek(ty) != E_PI:
                return NONE
            ty = self.eb(ty)
        return ty

    def const_proof(mut self, i: UInt32, nargs: Int) raises Self.F -> UInt32:
        """What declaration i's type alone says about applications to nargs
        arguments: 1 when they are never proofs, 2 plus the level of the sort
        their type lives in, in i's parameters, or 0 when it does not show."""
        var key2 = UInt64(nargs) | (UInt64(2) << 40)
        var hit = self.reltab.get(UInt64(i), key2)
        comptime if Self.V:
            hit = self._fv_use(F_CONST_PROOF, hit, i, UInt32(nargs))
        if hit != NONE:
            return hit
        var doms = self.take()
        var ty = self.tc[].decl(i).type
        while len(doms) < nargs and self.ek(ty) == E_PI:
            doms.append(self.ea(ty))
            ty = self.eb(ty)
        var r: UInt32 = 0
        if len(doms) == nargs:
            r = self._level_code(self.sort_level(ty, doms, True))
        self.give(doms^)
        self.reltab.put(UInt64(i), key2, r)
        return r

    def field_proof(mut self, sname: UInt32, idx: UInt32, nargs: Int) raises Self.F -> UInt32:
        """const_proof for projection idx of structure sname applied to nargs
        arguments, with the level in the structure's parameters."""
        var k1 = (UInt64(idx) << 32) | UInt64(sname)
        var key2 = UInt64(nargs) | (UInt64(3) << 40)
        var hit = self.reltab.get(k1, key2)
        comptime if Self.V:
            hit = self._fv_use(F_FIELD_PROOF, hit, sname, idx, UInt32(nargs))
        if hit != NONE:
            return hit
        var r: UInt32 = 0
        var i = self.find(sname)
        if i != NONE:
            var d = self.tc[].decl(i)
            var c = NONE
            if d.kind == D_INDUCT and d.list_len == 1:
                c = self.find(self.tc[].env[].ids[Int(d.list_off)])
            if c != NONE:
                var n = Int(d.n0) + Int(idx)
                var doms = self.take()
                var ty = self.tc[].decl(c).type
                while len(doms) < n and self.ek(ty) == E_PI:
                    doms.append(self.ea(ty))
                    ty = self.eb(ty)
                if len(doms) == n and self.ek(ty) == E_PI:
                    ty = self.ea(ty)
                    while len(doms) < n + nargs and self.ek(ty) == E_PI:
                        doms.append(self.ea(ty))
                        ty = self.eb(ty)
                    if len(doms) == n + nargs:
                        r = self._level_code(self.sort_level(ty, doms, True))
                self.give(doms^)
        self.reltab.put(k1, key2, r)
        return r

    def _level_code(self, l: UInt32) -> UInt32:
        if l == NONE:
            return 0
        return UInt32(1) if is_not_zero(self.s, l) else l + 2

    def not_proof(mut self, v: UInt32) raises Self.F -> Bool:
        """Whether v is certainly not a proof, judged from declared types
        only, so proof irrelevance can be skipped."""
        var k = self.kind(v)
        if k == V_SORT or k == V_PI or k == V_NAT or k == V_STR or k == V_BYTES:
            return True
        if k == V_CONST:
            ref nr = self.name_info(self._va(v))
            var i = nr.idx
            if i == NONE:
                return False
            var n = self.sps.unsafe_get(Int(self._vc(v))).n
            if UInt32(nr.no_proof) == n + 1:
                comptime if Self.V:
                    if self.fv_on and self.const_proof(i, Int(n)) != 1:
                        self._fv_mismatch("never a proof", v, n)
                return True
            var c = self.const_proof(i, Int(n))
            if c == 1 and n < 0xFFFF:
                nr.no_proof = UInt16(n + 1)
            if c < 2:
                return c == 1
            if self._fact[3](v) != NONE:
                return False
            return is_not_zero(self.s, self.inst_level(self.sub(self.tc[].decl(i), self._vb(v)), c - 2))
        if k == V_PROJ:
            return self.field_proof(self._va(v), self._vb(v), self.nargs(v)) == 1
        if k == V_LOCAL and self.nargs(v) == 0:
            var t = self._l_type(self._va(v))
            var tk = self.kind(t)
            if tk == V_SORT:
                return True
            if tk == V_CONST:
                return self.sort_kind_is_type(t)
        return False

    def sort_kind_is_type(mut self, t: UInt32) raises Self.F -> Bool:
        """t is the type of a local: whether t's own type is a sort that is
        never Prop, so the local is no proof."""
        var i = self.find(self._va(t))
        if i == NONE:
            return False
        var r = self.strip_pis(self.tc[].decl(i).type, self.nargs(t))
        return r != NONE and self.ek(r) == E_SORT and is_not_zero(self.s, self.ea(r))

    def proof_irrel(mut self, t: UInt32, s: UInt32) raises Self.F -> Int:
        if self.not_proof(t):
            return L_UNDEF
        var tt = self.type_of(t)
        if not self.is_prop_type(tt):
            return L_UNDEF
        return L_TRUE if self.def_eq(tt, self.type_of(s)) else L_FALSE

    def heads_eq(mut self, t: UInt32, s: UInt32) raises Self.F -> Bool:
        var k = self.kind(t)
        if k != self.kind(s):
            return False
        if k == V_LOCAL:
            return self._va(t) == self._va(s)
        if k == V_CONST:
            return self._va(t) == self._va(s) and self.levels_eq(self._vb(t), self._vb(s))
        if k == V_PROJ:
            return (
                self._va(t) == self._va(s) and self._vb(t) == self._vb(s)
                and self.def_eq(self._vc(t), self._vc(s))
            )
        return False

    def args_eq(mut self, t: UInt32, s: UInt32) raises Self.F -> Bool:
        return self._args_eq(self.spine(t), self.spine(s), NONE)

    @always_inline
    def _args_eq(mut self, st: UInt32, ss: UInt32, name: UInt32) raises Self.F -> Bool:
        """Whether two spines have equal items, where those that cmp_mask for
        the constant called name leaves out count as equal. The caller has
        just asked for name's record. All items count for NONE."""
        if st == ss:
            return True
        ref a = self.sps.unsafe_get(Int(st))
        ref b = self.sps.unsafe_get(Int(ss))
        var n = a.n
        if b.n != n:
            return False
        var m = ~UInt64(0)
        if name != NONE:
            # items past 63 always matter
            m = self._mask(name, n) | (UInt64(1) << 63)
        var x = self._sp_items(st)
        var y = self._sp_items(ss)
        # four at a time: past the last item both spines have zeros
        var left = Int32(n)
        while True:
            var differ = ~_equal4(x.unsafe_load[width=4](), y.unsafe_load[width=4]()) & 15 & m
            while differ != 0:
                var k = Int(count_trailing_zeros(differ))
                if not self.def_eq(x[unsafe_offset=k], y[unsafe_offset=k]):
                    return False
                differ &= differ - 1
            left -= 4
            if left <= 0:
                return True
            m = UInt64(Int64(m) >> 4)
            x = x.unsafe_offset(4)
            y = y.unsafe_offset(4)

    @always_inline
    def _mask(mut self, name: UInt32, n: UInt32) raises Self.F -> UInt64:
        """cmp_mask for n arguments, at least one, of the constant called
        name, whose record is up to date."""
        ref r = self.names.unsafe_get(Int(name))
        if UInt32(r.mask_n) == n:
            comptime if Self.V:
                if self.fv_on and self.cmp_mask(r.idx, Int(n)) != r.mask:
                    self._fv_mismatch("mask", name, n)
            return r.mask
        return self._mask_miss(name, n)

    @no_inline
    def _mask_miss(mut self, name: UInt32, n: UInt32) raises Self.F -> UInt64:
        ref r = self.names.unsafe_get(Int(name))
        var m = self.cmp_mask(r.idx, Int(n))
        r.mask_n = UInt16(n) if n <= 0xFFFF else 0
        r.mask = m
        return m

    def relevance(mut self, i: UInt32, n: Int) raises Self.F -> UInt64:
        """Bit j set when argument j (of n) of definition i may matter: its
        body, under the first n lambdas, reads it. Arguments past 63 and
        past the lambdas always matter."""
        var hit = self.reltab.get(UInt64(i), UInt64(n))
        comptime if Self.V:
            hit = self._fv_use(F_RELEVANCE, hit, i, UInt32(n))
        if hit != NONE:
            return self.rel_masks[Int(hit)]
        var d = self.tc[].decl(i)
        var body = d.value
        var consumed = 0
        while consumed < n and consumed < 63 and self.ek(body) == E_LAM:
            body = self.eb(body)
            consumed += 1
        var m = self.sup(body)
        var r: UInt64
        if (m >> 63) != 0:
            r = ~UInt64(0)
        else:
            r = ~UInt64(0) << UInt64(consumed)
            for j in range(consumed):
                if ((m >> UInt64(consumed - 1 - j)) & 1) != 0:
                    r |= UInt64(1) << UInt64(j)
        self.reltab.put(UInt64(i), UInt64(n), UInt32(len(self.rel_masks)))
        self.rel_masks.append(r)
        return r

    @no_inline
    def _try_probe(mut self, t: UInt32, s: UInt32, name: UInt32) -> Int:
        """args_eq_rel, or 2 for a fault."""
        comptime if Self.LEAPS:
            if self._land():
                return 2
        var r: Bool
        try:
            r = self.args_eq_rel(t, s, name)
        except:
            return 2
        comptime if Self.LEAPS:
            self._landed()
        return Int(r)

    def probe(mut self, t: UInt32, s: UInt32, name: UInt32, budget: Int) raises Self.F -> Bool:
        """args_eq_rel for two applications of a definition within a step
        budget. Running out counts as a difference, so the caller unfolds."""
        var a = min(t, s)
        var b = max(t, s)
        var fk = (UInt64(a) << 32) | UInt64(b)
        if self.failtab.get(fk, self.decl_no) != NONE:
            return False
        if self.in_probe:
            return self.args_eq_rel(t, s, name)
        var sp = self.sp
        var d0 = self.depth
        var e0 = self.eager
        self._set_probe(True, budget)
        var r = False
        if self.trace:
            self._trace2("probe+", t, s)
        var got = self._try_probe(t, s, name)
        r = got == 1
        if got == 2:
            self._set_probe(False, 0)
            if not self.probe_hit:
                raise self._faulted()
            self.probe_hit = False
            self.n_probe_out += 1
            if self.trace:
                print("probe- out")
            self.sp = sp
            self.depth = d0
            self.eager = e0
        if self.trace and self.in_probe:
            print("probe-", r)
        self._set_probe(False, 0)
        if not r and not self.deriving:
            self.failtab.put(fk, self.decl_no, 1)
        return r

    def prop_dom(mut self, e: UInt32, doms: List[UInt32]) raises Self.F -> Bool:
        """Whether the binder domain e, under binders whose domains are doms
        (innermost last), is a proposition by declared types alone."""
        var l = self.sort_level(e, doms, True)
        return l != NONE and normalizes_to_zero(self.s, l)

    def sort_level(mut self, e: UInt32, doms: List[UInt32], inst: Bool) raises Self.F -> UInt32:
        """A level that is zero exactly when the type e, under binders whose
        domains are doms (innermost last), is a proposition, or NONE: e's
        head, a constant or a bound variable, has a type that ends in a sort
        after its arguments. With inst the level is in the parameters of the
        declaration that e is from, otherwise possibly in its head's."""
        var loc = self.take()
        var x = e
        while self.ek(x) == E_PI:
            loc.append(self.ea(x))
            x = self.eb(x)
        var h = x
        var k = 0
        while self.ek(h) == E_APP:
            h = self.ea(h)
            k += 1
        var ty = NONE
        var hk = self.ek(h)
        var j = NONE
        if hk == E_CONST:
            j = self.find(self.ea(h))
            if j != NONE:
                ty = self.tc[].decl(j).type
        elif _is_bvar(hk):
            var idx = Int(self.ea(h))
            var nl = len(loc)
            if idx < nl:
                ty = loc[nl - 1 - idx]
            elif idx - nl < len(doms):
                ty = doms[len(doms) - 1 - (idx - nl)]
        elif hk == E_SORT and k == 0:
            self.give(loc^)
            return mk_succ(self.s, self.ea(h))
        self.give(loc^)
        if ty == NONE:
            return NONE
        var r = self.strip_pis(ty, k)
        if r == NONE or self.ek(r) != E_SORT:
            return NONE
        var l = self.ea(r)
        if inst and j != NONE:
            var d = self.tc[].decl(j)
            if Int(d.lparams_len) != self.tc[].num_levels(self.eb(h)):
                return NONE
            l = level_instantiate_at(self.s, l, self.tc[].env[].ids, Int(d.lparams_off), Int(d.lparams_len), Int(self.s[].ll_off.unsafe_get(Int(self.eb(h)))))
        return l

    @always_inline
    def cmp_mask(mut self, i: UInt32, n: Int) raises Self.F -> UInt64:
        """Bit j set when argument j (of n) of constant i must be compared
        for two applications of i to be equal. Arguments a definition's body
        never reads are skipped, but not those of an opaque constant, which
        never unfolds. So are proofs whose proposition reads only arguments
        that are compared or are such proofs themselves."""
        var key2 = UInt64(n) | (UInt64(1) << 40)
        var hit = self.reltab.get(UInt64(i), key2)
        comptime if Self.V:
            hit = self._fv_use(F_CMP_MASK, hit, i, UInt32(n))
        if hit != NONE:
            return self.rel_masks[Int(hit)]
        return self._cmp_mask_miss(i, n, key2)

    @no_inline
    def _cmp_mask_miss(mut self, i: UInt32, n: Int, key2: UInt64) raises Self.F -> UInt64:
        var d = self.tc[].decl(i)
        var rel = ~UInt64(0)
        if d.value != NONE and (d.kind == D_DEF or d.kind == D_THM):
            rel = self.relevance(i, n)
        var skip: UInt64 = 0
        var doms = List[UInt32]()
        var ty = d.type
        var j = 0
        while j < n and j < 63 and self.ek(ty) == E_PI:
            var dom = self.ea(ty)
            if self.prop_dom(dom, doms):
                var m = self.sup(dom)
                var ok = (m >> 63) == 0
                var q = 0
                while ok and m != 0:
                    if (m & 1) != 0:
                        var idx = j - 1 - q
                        if idx < 0 or (((rel >> UInt64(idx)) & 1) == 0 and ((skip >> UInt64(idx)) & 1) == 0):
                            ok = False
                    m >>= 1
                    q += 1
                if ok:
                    skip |= UInt64(1) << UInt64(j)
            # Lean compares an unused number too, and may refuse to compute it
            elif self.ek(dom) == E_CONST and self.ea(dom) == self.tc[].n_nat:
                rel |= UInt64(1) << UInt64(j)
            doms.append(dom)
            ty = self.eb(ty)
            j += 1
        var r = rel & ~skip
        self.reltab.put(UInt64(i), key2, UInt32(len(self.rel_masks)))
        self.rel_masks.append(r)
        return r

    def args_eq_rel(mut self, t: UInt32, s: UInt32, name: UInt32) raises Self.F -> Bool:
        """args_eq for two applications of the constant called name, skipping
        what cmp_mask leaves out. The caller has just asked for its record."""
        return self._args_eq(self._vc(t), self._vc(s), name)

    def def_eq_app(mut self, t: UInt32, s: UInt32) raises Self.F -> Bool:
        if not self.is_neu(t) or not self.is_neu(s):
            return False
        var n = self.nargs(t)
        if n == 0 or n != self.nargs(s):
            return False
        if not self.heads_eq(t, s):
            return False
        if self.kind(t) == V_CONST:
            var name = self._va(t)
            if self.find(name) != NONE:
                return self.args_eq_rel(t, s, name)
        return self.args_eq(t, s)

    def is_nat_zero(self, v: UInt32) -> Bool:
        if self.kind(v) == V_NAT:
            return self._va(v) == 0 and self._vb(v) == 0
        return self.is_named(v, self.tc[].match_zero) and self._vb(v) == 0 and self.nargs(v) == 0

    def nat_pred(mut self, v: UInt32) raises Self.F -> UInt32:
        if self.kind(v) == V_NAT:
            if self._va(v) == 0 and self._vb(v) == 0:
                return NONE
            if self._is_word(v):
                return self.nat_of(self._word(v) - 1)
            return self.nat_value(nat_sub(self.nat_limbs(v), nat_small(1)))
        if self.is_named(v, self.tc[].match_succ) and self._vb(v) == 0 and self.nargs(v) == 1:
            return self.arg(v, 0)
        return NONE

    def offset(mut self, t: UInt32, s: UInt32) raises Self.F -> Int:
        if self.is_nat_zero(t) and self.is_nat_zero(s):
            return L_TRUE
        var pt = self.nat_pred(t)
        if pt == NONE:
            return L_UNDEF
        var ps = self.nat_pred(s)
        if ps == NONE:
            return L_UNDEF
        return L_TRUE if self.def_eq_core(pt, ps) else L_FALSE

    def unfold_whnf(mut self, v: UInt32) raises Self.F -> UInt32:
        var u = self.unfold_step(v, False)
        if u == NONE:
            raise self.fault("unfold failed after is_delta")
        return self.whnf_core(u)

    def met_past(mut self, t: UInt32, s: UInt32, past: Past) raises Self.F -> Bool:
        """A side that reaches a head the other side unfolded through equals
        that earlier form when their arguments are equal."""
        for q in range(past.n):
            var p = past.at[q] >> 1
            var cur = t if (past.at[q] & 1) != 0 else s
            if self.kind(cur) != V_CONST or self._va(cur) != self._va(p) or self.nargs(cur) != self.nargs(p):
                continue
            if self.find(self._va(p)) == NONE:
                continue
            if self.levels_eq(self._vb(cur), self._vb(p)) and self.probe(cur, p, self._va(p), self.x_budget):
                return True
        return False

    @no_inline
    def _tname(mut self, v: UInt32) -> String:
        var k = self.kind(v)
        if k == V_CONST:
            return self.s[].name_to_string(self._va(v)) + " " + String(self.nargs(v))
        if k == V_PI:
            return "pi"
        if k == V_LAM:
            return "lam"
        if k == V_SORT:
            return "sort"
        if k == V_LOCAL:
            return "local " + String(self.nargs(v))
        if k == V_PROJ:
            return "proj " + String(self.nargs(v))
        return "lit"

    @no_inline
    def _trace1(mut self, tag: String, t: UInt32):
        print(tag, self._tname(t))

    @no_inline
    def _trace2(mut self, tag: String, t: UInt32, s: UInt32):
        print(tag, self._tname(t), "|", self._tname(s))

    def finish(mut self, v: UInt32, o: UInt32, o_head: UInt32, past: Past, right: UInt32) raises Self.F -> UInt32:
        """The next form of v when the other side, o, with this _head, is in normal form.
        That is v's own normal form, whichever steps lead there, unless v may
        meet a form that o had (past, with right 1 for the right side). Next
        to a natural number v takes single steps, so that offset can take off
        what both have."""
        if (o_head & NC_LIT) != 0:
            return self.unfold_whnf(v)
        for q in range(past.n):
            if (past.at[q] & 1) == right:
                return self.unfold_whnf(v)
        var r = self.whnf(v)
        if r == v:
            raise self.fault("unfold failed after is_delta")
        return r

    def lazy_delta(mut self, mut t: UInt32, mut s: UInt32, t_head: UInt32, s_head: UInt32) raises Self.F -> Int:
        """Unfolds t and s, whose _head is given, until they are equal, differ
        or have no definition at the head. A constant with the wrong number
        of levels does not unfold: that is a fault."""
        var ht = t_head
        var hs = s_head
        var past = Past()
        while True:
            if ((ht | hs) & (NC_LIT | NC_NAT)) != 0:
                if (ht & hs & NC_LIT) != 0:
                    var r = self.offset(t, s)
                    if r != L_UNDEF:
                        return r
                if (self._maybe_nat_op(t) or self._maybe_nat_op(s)) and (self.eager or not (self._vopen(t) or self._vopen(s))):
                    var tv = self.reduce_nat(t)
                    if tv != NONE:
                        return L_TRUE if self.def_eq_core(tv, s) else L_FALSE
                    var sv = self.reduce_nat(s)
                    if sv != NONE:
                        return L_TRUE if self.def_eq_core(t, sv) else L_FALSE
            if past.n > 0 and self.met_past(t, s, past):
                return L_TRUE
            if COUNTS:
                self.dc[6] += 1
            if self.trace:
                self._trace2("lds", t, s)
            if (ht & hs & NC_DELTA) == 0:
                if (ht & NC_DELTA) != 0:
                    t = self.finish(t, s, hs, past, 1)
                    ht = self._head(t)
                elif (hs & NC_DELTA) != 0:
                    s = self.finish(s, t, ht, past, 0)
                    hs = self._head(s)
                else:
                    return L_UNDEF
            elif (ht >> NC_RANK) > (hs >> NC_RANK):
                if past.n < PAST and self._regular(ht) and self.nargs(t) > 0:
                    past.at[past.n] = t << 1
                    past.n += 1
                t = self.unfold_whnf(t)
                ht = self._head(t)
            elif (ht >> NC_RANK) < (hs >> NC_RANK):
                if past.n < PAST and self._regular(hs) and self.nargs(s) > 0:
                    past.at[past.n] = (s << 1) | 1
                    past.n += 1
                s = self.unfold_whnf(s)
                hs = self._head(s)
            else:
                var name = self._va(t)
                if name == self._va(s) and self._regular(ht) and self.nargs(t) > 0 and self.nargs(s) > 0:
                    if self.levels_eq(self._vb(t), self._vb(s)) and self.find(name) != NONE and self.probe(t, s, name, self.x_budget):
                        return L_TRUE
                t = self.unfold_whnf(t)
                s = self.unfold_whnf(s)
                ht = self._head(t)
                hs = self._head(s)
            var r = self.quick(t, s)
            if r != L_UNDEF:
                return r

    def proj_core(mut self, c: UInt32, sname: UInt32, idx: UInt32) raises Self.F -> UInt32:
        """reduce_proj_core: the field when c is a constructor application."""
        var x = c
        if self.kind(x) == V_BYTES or (self.kind(x) == V_STR and self.str_bytes):
            return self.lit_proj(x, sname, idx)
        if self.kind(x) == V_STR:
            x = self.whnf(self.str_to_ctor(x))
        if self.kind(x) != V_CONST:
            return NONE
        var d = self.ctor_info(x)
        if d.kind != D_CTOR or d.n0 != sname:
            return NONE
        var j = Int(d.n2) + Int(idx)
        if j < self.nargs(x):
            return self.arg(x, j)
        return NONE

    def field_of(mut self, v: UInt32, i: UInt32, sname: UInt32, idx: UInt32) raises Self.F -> UInt32:
        """Field idx of v, an application of definition i, if i's body is a
        constructor application, else NONE. The other fields are not
        evaluated."""
        var r = self.fldtab.get(UInt64(i))
        if r == NONE:
            r = self._field_rec(i)
            self.fldtab.put(UInt64(i), r)
        if r == 0:
            self.name_info(self._va(v)).cls |= NC_NO_FIELD
            return NONE
        var g = self.flds.unsafe_get(Int(r - 1))
        var j = g.np + idx
        if g.ind != sname or Int(g.k) != self.nargs(v) or j >= g.n or g.lets > FIELD_LETS:
            return NONE
        var items = self._items(v)
        var x = g.body
        for _ in range(Int(g.n - 1 - j)):
            x = self.ea(x)
        x = self.eb(x)
        var sub = self.sub(self.tc[].decl(i), self._vb(v))
        if g.lets != 0:
            var env: UInt32 = 0
            for q in range(Int(g.k)):
                env = self.push(env, items[unsafe_offset=q])
            env = self._field_lets(g, env, sub, x)
            r = self.ev(env, sub, x)
        else:
            var end = self._frame(0, Int(g.k))
            var base = end - 4 * Int(g.k)
            for q in range(Int(g.k)):
                self._add_on(end, items[unsafe_offset=q])
            r = self._ev_on(end, sub, x)
            self.sp = base
        comptime if Self.V:
            if self.fv_on and self._fv_pick():
                var w = self.unfold(v)
                if w == NONE or not self._fv_same(self.proj_core(w, sname, idx), r):
                    self._fv_mismatch("field", v, r)
        return r

    def _field_lets(mut self, g: FieldRec, env0: UInt32, sub: UInt32, x: UInt32) raises Self.F -> UInt32:
        """env0 with the values of g's lets, or the dummy for those that x
        does not need."""
        var m = Int(g.lets)
        var base = self._reserve(m)
        var e = g.first
        for q in range(m):
            base[unsafe_offset=q] = self.eb(e)
            e = self.ec(e)
        var read = self.sup(x)
        var need: UInt64 = 0
        for q in reversed(range(m)):
            var here = (read & 1) != 0 or (read >> 63) != 0
            read = _down(read)
            if here:
                need |= UInt64(1) << UInt64(q)
                read |= self.sup(base[unsafe_offset=q])
        var env = env0
        for q in range(m):
            var used = ((need >> UInt64(q)) & 1) != 0
            env = self.push(env, self.ev(env, sub, base[unsafe_offset=q]) if used else self.dummy)
        self.sp = Int(base)
        return env

    def _field_rec(mut self, i: UInt32) raises Self.F -> UInt32:
        var x = self._root(self.tc[].decl(i).value)
        var k: UInt32 = 0
        while self.ek(x) == E_LAM:
            x = self.eb(x)
            k += 1
        var first = x
        var lets: UInt32 = 0
        while self.ek(x) == E_LET and lets < 63:
            x = self.ec(x)
            lets += 1
        var f = x
        var n: UInt32 = 0
        while self.ek(f) == E_APP:
            f = self.ea(f)
            n += 1
        if n == 0 or self.ek(f) != E_CONST:
            return 0
        var ci = self.find(self.ea(f))
        if ci == NONE:
            return 0
        var d = self.tc[].decl(ci)
        if d.kind != D_CTOR:
            return 0
        self.flds.append(FieldRec(x, first, lets, k, n, d.n0, d.n2))
        return UInt32(len(self.flds))

    def eta(mut self, t: UInt32, s: UInt32) raises Self.F -> Bool:
        if self.kind(t) != V_LAM or self.kind(s) == V_LAM:
            return False
        var st = self.whnf(self.type_of(s))
        if self.kind(st) != V_PI:
            return False
        var d = self._va(st)
        var td = self.force(self._va(t))
        if td != d and not self.def_eq(td, d):
            return False
        var d0 = self.depth
        var x = self.enter(d)
        var a = self.inst(self._vb(t), x)
        var b = self.apply1(s, x)
        var r = self.def_eq(a, b)
        self.depth = d0
        return r

    def eta_struct(mut self, t: UInt32, s: UInt32) raises Self.F -> Bool:
        if self.kind(s) != V_CONST:
            return False
        var c = self.ctor_info(s)
        if c.kind != D_CTOR:
            return False
        var np = Int(c.n2)
        if self.nargs(s) != np + Int(c.n3):
            return False
        # two applications of one constructor were compared field by field
        if self.kind(t) == V_CONST and self._va(t) == self._va(s) and self.nargs(t) == self.nargs(s):
            return False
        if not self._tc_is_non_rec_structure(c.n0):
            return False
        if not self.def_eq(self.type_of(t), self.type_of(s)):
            return False
        # The types are equal, so the parameters are. A field that is a proof
        # then has the same proposition on both sides once the fields before
        # it are equal (cmp_mask), and needs no comparison.
        var m = self.cmp_mask(self.find(self._va(s)), self.nargs(s))
        for i in range(Int(c.n3)):
            if np + i < 63 and ((m >> UInt64(np + i)) & 1) == 0:
                continue
            var p = self.proj(c.n0, UInt32(i), t)
            if not self.def_eq(p, self.arg(s, np + i)):
                return False
        return True

    def string_expand(mut self, t: UInt32, s: UInt32) raises Self.F -> Int:
        if (
            self.kind(t) == V_STR and self.is_named(s, self.tc[].n_string_of_list)
            and self._vb(s) == 0 and self.nargs(s) == 1
        ):
            return L_TRUE if self.def_eq_core(self.whnf(self.str_to_ctor(t)), s) else L_FALSE
        return L_UNDEF

    def unit_like(mut self, t: UInt32, s: UInt32) raises Self.F -> Bool:
        var tt = self.whnf(self.type_of(t))
        if self.kind(tt) != V_CONST or not self._tc_is_non_rec_structure(self._va(tt)):
            return False
        var I_info = self._tc_get_const(self._va(tt))
        var ctor = self._tc_get_const(self.tc[].env[].ids[Int(I_info.list_off)])
        if ctor.n3 != 0:
            return False
        return self.def_eq_core(tt, self.type_of(s))

    def unit_like_438(mut self, t: UInt32, s: UInt32) raises Self.F -> Bool:
        var tt = self.whnf(self.type_of(t))
        return self.is_unit_type(tt) and self.def_eq_core(tt, self.type_of(s))

    def is_unit_type(mut self, t: UInt32) raises Self.F -> Bool:
        """TypeChecker.is_unit_like: t is `A1 -> ... -> An -> I As` for a type
        I with eta whose fields are all propositions or unit-like."""
        var hit = self.unittab.get(UInt64(t))
        if hit != NONE:
            comptime if Self.V:
                if self.fv_on and self._fv_pick():
                    self.fv_depth += 1
                    var d1 = self.depth
                    var want = hit
                    try:
                        want = UInt32(1) if self._is_unit_type(t) else UInt32(0)
                    except err:
                        self.fv_depth -= 1
                        raise err^
                    self.depth = d1
                    self.fv_depth -= 1
                    if want != hit:
                        self._fv_mismatch("unit type", want, hit)
            return hit == 1
        var d0 = self.depth
        var r = self._is_unit_type(t)
        self.depth = d0
        self.unittab.put(UInt64(t), UInt32(1) if r else UInt32(0))
        return r

    @no_inline
    def _is_unit_type(mut self, t0: UInt32) raises Self.F -> Bool:
        self.tick()
        var t = self.whnf(t0)
        while self.kind(t) == V_PI:
            t = self.whnf(self.inst_pi(t, self.enter(self._va(t))))
        if self.kind(t) != V_CONST or not self._tc_is_non_rec_structure(self._va(t)):
            return False
        var c = self.first_ctor_of(t)
        if c == NONE:
            return False
        var ct = self.type_of(c)
        for j in range(self.nargs(t)):
            ct = self.inst_pi(self.ensure_pi(ct), self.arg(t, j))
        ct = self.whnf(ct)
        while self.kind(ct) == V_PI:
            var dom = self._va(ct)
            if not self.is_prop_type(dom) and not self.is_unit_type(dom):
                return False
            ct = self.whnf(self.inst_pi(ct, self.enter(dom)))
        return True


    # ------------------------------------------------------------------
    # cache verification (--verify-caches, --verify-sample N, ...)
    #
    # Every Nth hit of a cache or memo is recomputed one level deep: the
    # entry itself is bypassed, nested lookups still use the caches. The
    # recomputation must give the same value, or one def_eq to it.

    @no_inline
    def _fv_pick(mut self) -> Bool:
        if self.fv_depth > 0:
            return False
        self.tc[].hits += 1
        self.fv_seen += 1
        if self.fv_seen % self.tc[].verify_every != 0:
            return False
        self.tc[].verified += 1
        return True

    @no_inline
    def _fv_params(mut self, d: Decl, e: UInt32) raises Self.F:
        """An accepted term e must only have universe parameters that the
        declaration d has. A cached type says so without looking, and the
        recomputed ones are not checked, so this goes through e itself. It
        remembers terms by the ordered list, not by the set that is tested."""
        var list = self.lparams_id(d)
        var todo = self.take()
        todo.append(e)
        while len(todo) != 0:
            var x = todo.pop()
            if not self.elp(x):
                continue
            var key = (list << 32) | UInt64(x)
            ref seen = self.fv_declared.unsafe_get(Int(_h2(key, 0) & ((1 << 22) - 1)))
            if seen == key:
                continue
            seen = key
            var k = self.ek(x)
            var bad = False
            if k == E_SORT:
                bad = has_undef_param(self.s, self.ea(x), self.tc[].lps)
            elif k == E_CONST:
                var o = Int(self.s[].ll_off.unsafe_get(Int(self.eb(x))))
                for j in range(Int(self.s[].ll_len.unsafe_get(Int(self.eb(x))))):
                    bad = bad or has_undef_param(self.s, self.s[].ll_items.unsafe_get(o + j), self.tc[].lps)
            else:
                todo.append(self.ea(x))
                if k != E_PROJ:
                    todo.append(self.eb(x))
                if k == E_LET:
                    todo.append(self.ec(x))
            if bad:
                self._fv_mismatch("undeclared universe parameter", x, UInt32(list))
        self.give(todo^)

    @no_inline
    def _fv_mismatch(mut self, what: String, a: UInt32, b: UInt32):
        self.tc[].mismatches += 1
        print("fast cache mismatch:", what, "in", self.s[].name_to_string(self.fv_name), a, b)

    @no_inline
    def _fv_same(mut self, a: UInt32, b: UInt32) -> Bool:
        """a and b are equal values, or def_eq outside any probe budget."""
        if a == b:
            return True
        if a == NONE or b == NONE:
            return False
        var ip = self.in_probe
        var pl = self._probe_left()
        var sp = self.sp
        var d0 = self.depth
        var e0 = self.eager
        var bit = self.z_bit
        var met = self.z_met
        self._set_probe(False, 0)
        self.fv_depth += 1
        var ok = False
        try:
            ok = self.def_eq(a, b)
        except:
            ok = False
            self.sp = sp
        self.fv_depth -= 1
        self._set_probe(ip, pl)
        self.probe_hit = False
        self.depth = d0
        self.eager = e0
        self.z_bit = bit
        self.z_met = met
        return ok

    @no_inline
    def _fv_eval(mut self, e: UInt32, k: UInt8, ctx: UInt64, hit: UInt32) raises Self.F:
        if not self._fv_pick():
            return
        if self.tc[].fresh:
            self._fv_fresh(UInt32(ctx & 0xFFFF_FFFF), e, k, UInt32(ctx >> 32), hit, False)
            return
        self.fv_depth += 1
        var saved = self.fv_noproj
        self.fv_noproj = True
        var r: UInt32 = NONE
        try:
            var at = self.evtab.index(ctx, Scalar[Self.EV_K2](e))
            if k == E_APP:
                r = self._eval_app(e, ctx, at)
            elif is_binder(k):
                r = self._eval_binder(e, ctx, at)
            else:
                r = self._eval_miss(e, k, ctx, at)
        except err:
            self.fv_depth -= 1
            self.fv_noproj = saved
            self.evtab.put(ctx, Scalar[Self.EV_K2](e), hit)
            raise err^
        self.fv_depth -= 1
        self.fv_noproj = saved
        self.evtab.put(ctx, Scalar[Self.EV_K2](e), hit)
        if not self._fv_same(r, hit):
            self._fv_mismatch("eval", r, hit)

    @no_inline
    def _fv_copy(mut self, e: UInt32, ctx: UInt64, hit: UInt32) raises Self.F:
        """Check a value that wtab gave for another copy of the term."""
        self._fv_eval(e, self.ek(e), ctx, hit)

    @no_inline
    def _fv_place(mut self, e: UInt32, place: Int, sub: UInt32, hit: UInt32) raises Self.F:
        """Check a value that wtab gave for a term with the variables at
        place."""
        self._fv_copy(e, self._ctx(self._env_stack(_at_address(place), Int(self.elbr(e))), sub), hit)

    @no_inline
    def _fv_copy_type(mut self, sub: UInt32, e: UInt32, k: UInt8, en: UInt32, k1: UInt64, hit: UInt32) raises Self.F:
        """Check a type that wtab gave for another copy of the term."""
        self._fv_infer(sub, e, k, en, k1, 0, hit)

    @no_inline
    def _fv_fresh(mut self, sub: UInt32, e: UInt32, k: UInt8, en: UInt32, hit: UInt32, typ: Bool) raises Self.F:
        """Recompute a value, or a type with typ, without any earlier entry of
        evtab, inftab and wtab at any depth, within a step budget. The
        memos that belong to a value, such as its normal form, still count."""
        var ip = self.in_probe
        var pl = self._probe_left()
        var ph = self.probe_hit
        var steps = self.steps()
        var sp = self.sp
        var d0 = self.depth
        var e0 = self.eager
        var saved = self.fv_noproj
        var budget = self.tc[].verify_budget
        self.fv_epochs += 1
        self.fv_epoch = self.fv_epochs
        self.fv_noproj = True
        self.fv_depth += 1
        self._set_probe(True, budget if budget > 0 else FRESH_STEPS)
        var r: UInt32 = NONE
        var over = False
        try:
            if typ:
                var kp = self._only_key(sub)
                var k1 = _type_key(e, en)
                if k == E_APP:
                    r = self._infer_app[ONLY](k1, kp, self.inftab.index(k1, kp))
                else:
                    r = self._infer_miss(sub, e, ONLY, k, en, k1, kp)
            else:
                var ctx = self._ctx(en, sub)
                var at = self.evtab.index(ctx, self._node_key(e))
                if k == E_APP:
                    r = self._eval_app(e, ctx, at)
                elif is_binder(k):
                    r = self._eval_binder(e, ctx, at)
                else:
                    r = self._eval_miss(e, k, ctx, at)
        except:
            over = self.probe_hit
            self.sp = sp
        self.fv_epoch = 0
        self.fv_noproj = saved
        self.fv_depth -= 1
        # the steps of the recomputation don't count
        self.left = self.step_trip - steps
        self.poll_at = steps
        self._set_probe(ip, pl)
        self.probe_hit = ph
        self.depth = d0
        self.eager = e0
        if over:
            self.tc[].verified -= 1
            self.tc[].abandoned += 1
            return
        if not self._fv_same(r, hit):
            self._fv_mismatch("fresh type" if typ else "fresh value", r, hit)

    @no_inline
    def _fv_end(mut self, st: UInt32, ind: UInt32, idx: UInt32, n: Int, at: Int) raises Self.F:
        """Recompute the projection chain's end in endtab's slot at."""
        if not self._fv_pick():
            return
        var old = self.endtab.at(at)
        self.fv_depth += 1
        var r: UInt32 = NONE
        try:
            r = self._proj_end(st, ind, idx, n, at)
        except err:
            self.fv_depth -= 1
            self.endtab.at(at) = old
            raise err^
        self.fv_depth -= 1
        self.endtab.at(at) = old
        if not self._fv_same(r, old.val):
            self._fv_mismatch("projection chain", r, old.val)

    @no_inline
    def _fv_infer(mut self, sub: UInt32, e: UInt32, k: UInt8, en: UInt32, k1: UInt64, kc: UInt64, hit: UInt32) raises Self.F:
        if not self._fv_pick():
            return
        if self.tc[].fresh:
            self._fv_fresh(sub, e, k, en, hit, True)
            return
        self.fv_depth += 1
        var saved = self.fv_noproj
        self.fv_noproj = True
        var r: UInt32 = NONE
        try:
            var kp = (UInt64(sub) << 1) | ONLY
            if k == E_APP:
                r = self._infer_app[ONLY](k1, kp, self.inftab.index(k1, kp))
            else:
                r = self._infer_miss(sub, e, ONLY, k, en, k1, kp)
        except err:
            self.fv_depth -= 1
            self.fv_noproj = saved
            raise err^
        self.fv_depth -= 1
        self.fv_noproj = saved
        if not self._fv_same(r, hit):
            self._fv_mismatch("infer", r, hit)

    @no_inline
    def _fv_lam(mut self, env: UInt32, sub: UInt32, e: UInt32, ty: UInt32) raises Self.F:
        if not self._fv_pick():
            return
        self.fv_depth += 1
        var saved = self.fv_noproj
        self.fv_noproj = True
        try:
            self._check_lam_miss(env, sub, e, ty)
        except err:
            self.fv_depth -= 1
            self.fv_noproj = saved
            self._fv_mismatch("lambda", e, ty)
            raise err^
        self.fv_depth -= 1
        self.fv_noproj = saved

    @no_inline
    def _fv_value(mut self, v: UInt32, m: UInt32, which: Int) raises Self.F:
        """Recompute a per-value memo: 0 whnf_core, 1 whnf, 2 unfold, 3 type."""
        if not self._fv_pick():
            return
        self._fv_restore(v, NONE, which)
        self.fv_depth += 1
        var r: UInt32 = NONE
        try:
            if which == 0:
                r = self.whnf_core(v)
            elif which == 1:
                r = self.whnf(v)
            elif which == 2:
                r = self.unfold(v)
            else:
                r = self.type_of(v)
        except err:
            self.fv_depth -= 1
            self._fv_restore(v, m, which)
            raise err^
        self.fv_depth -= 1
        self._fv_restore(v, m, which)
        var want = NONE if (which == 2 and m == NOV) else m
        if not self._fv_same(r, want):
            self._fv_mismatch("memo " + String(which), r, want)

    @no_inline
    def _fv_enter(mut self, d: Int, ty: UInt32, x: UInt32):
        """x is the local for a binder of type ty in d others: it must have
        that type and not be the local of one of them."""
        while len(self.fv_locals) <= d:
            self.fv_locals.append(NONE)
        var ok = self.l_type.unsafe_get(Int(self._va(x))) == ty
        for i in range(d):
            ok = ok and self.fv_locals[i] != x
        if not ok:
            self._fv_mismatch("local", x, ty)
        self.fv_locals[d] = x

    @no_inline
    def _fv_use(mut self, which: Int, hit: UInt32, a: UInt32, b: UInt32 = 0, c: UInt32 = 0) raises Self.F -> UInt32:
        """What a cache gave, after computing it again from the arguments of
        the function that asks. That function is called for it, and then NONE
        makes its own look into the cache a miss."""
        if hit == NONE or hit == NOV:
            return hit
        if self.fv_redo:
            self.fv_redo = False
            return NONE
        if not self.fv_on or not self._fv_pick():
            return hit
        var d0 = self.depth
        var bit = self.z_bit
        var met = self.z_met
        self.fv_depth += 1
        self.fv_redo = which < F_DIRECT
        var ok: Bool
        try:
            ok = self._fv_again(which, hit, a, b, c)
        except err:
            self.fv_depth -= 1
            self.fv_redo = False
            self.z_bit = bit
            self.z_met = met
            raise err^
        self.fv_depth -= 1
        self.depth = d0
        self.z_bit = bit
        self.z_met = met
        if not ok or self.fv_redo:
            self.fv_redo = False
            self._fv_mismatch("entry of kind " + String(which) + " for", a, b)
        return hit

    def _fv_again(mut self, which: Int, hit: UInt32, a: UInt32, b: UInt32, c: UInt32) raises Self.F -> Bool:
        """Whether hit is what the function for which gives now."""
        if which == F_TRIM:
            return self.trim(a, b) == hit
        if which == F_REMAP:
            return self.remap(a, b, c) == hit
        if which == F_LEVEL:
            return self.inst_level(a, b) == hit
        if which == F_LEVELS:
            return self.inst_ll(a, b) == hit
        if which == F_ZETA:
            self.z_met = False
            var t = self.zeta(a, b, c)
            return self.z_met and self._fv_same(t, hit if Int(hit) < self.vals.end else NONE)
        if which == F_ZETA_ENV:
            self.z_met = False
            var env = self.zeta_env(a, b, c)
            return self.z_met and self._fv_same_env(env, hit)
        if which == F_CONST_TYPE:
            return self._fv_same(self.const_type(a, b), hit)
        if which == F_CONST_PROOF:
            return self.const_proof(a, Int(b)) == hit
        if which == F_FIELD_PROOF:
            return self.field_proof(a, b, Int(c)) == hit
        if which == F_RELEVANCE:
            var m = self.rel_masks[Int(hit)]
            return self.relevance(a, Int(b)) == m
        if which == F_CMP_MASK:
            var m = self.rel_masks[Int(hit)]
            return self.cmp_mask(a, Int(b)) == m
        if which == F_THUNK:
            return self._fv_same(self.force(a), hit)
        if which == F_INST:
            return self._fv_same(self.inst(a, b), hit)
        if which == F_BODY:
            var d = self.tc[].decl(a)
            return self._fv_same(self.eval(0, self.sub(d, b), self._root(d.value)), hit)
        if which == F_RULE:
            var d = self.tc[].decl(a)
            return self._fv_same(self.eval(0, self.sub(d, c), self._root(self.tc[].rule(d, Int(b))[2])), hit)
        if which == F_MAJOR:
            return self._major_sort(self.tc[].decl(a)) == hit
        var r = self._proj_fn_rec(a)
        if r == 0 or hit == 0:
            return r == hit
        var p = self.pjs.unsafe_get(Int(r - 1))
        var q = self.pjs.unsafe_get(Int(hit - 1))
        return p.k == q.k and p.pos == q.pos and p.ind == q.ind and p.idx == q.idx

    def _fv_same_env(mut self, a: UInt32, b: UInt32) -> Bool:
        """_fv_same for the values in two environments."""
        var x = a
        var y = b
        if Int(max(a, b)) >= self.envs.end or self._e_size(x) != self._e_size(y):
            return False
        if x == y:
            return True
        for i in range(self._e_size(x)):
            if not self._fv_same(self._env_at(x, i), self._env_at(y, i)):
                return False
        return True

    @no_inline
    def _fv_field(mut self, st: UInt32, sname: UInt32, idx: UInt32, hit: UInt32) raises Self.F:
        """Read a remembered field again, from the whole structure."""
        if not self._fv_pick():
            return
        self.fv_depth += 1
        var r: UInt32 = NONE
        try:
            r = self.proj_core(self.whnf(st), sname, idx)
        except err:
            self.fv_depth -= 1
            raise err^
        self.fv_depth -= 1
        if not self._fv_same(r, hit):
            self._fv_mismatch("field memo", r, hit)

    @no_inline
    def _fv_wide(mut self, e: UInt32, at: Int) raises Self.F:
        """Find the variables that e reads again, without masks."""
        if not self._fv_pick():
            return
        var n = Int(self.elbr(e))
        var l = List[UInt64](length=(n + 63) // 64, fill=0)
        # terms, with the number of binders that they are under above them
        var seen = Set[UInt64]()
        var todo: List[UInt64] = [UInt64(e)]
        while len(todo) > 0:
            var i = todo.pop()
            if i in seen:
                continue
            if len(seen) == FRESH_STEPS:
                self.tc[].verified -= 1
                self.tc[].abandoned += 1
                return
            seen.add(i)
            var x = UInt32(i & 0xFFFF_FFFF)
            var under = i >> 32
            if UInt64(self.elbr(x)) <= under:
                continue
            var k = self.ek(x)
            if _is_bvar(k):
                var v = Int(UInt64(self.ea(x)) - under)
                l[v // 64] |= UInt64(1) << UInt64(v % 64)
                continue
            todo.append((under << 32) | UInt64(self.ea(x)))
            if k == E_LAM or k == E_PI:
                todo.append(((under + 1) << 32) | UInt64(self.eb(x)))
            elif k == E_APP or k == E_LET:
                todo.append((under << 32) | UInt64(self.eb(x)))
            if k == E_LET:
                todo.append(((under + 1) << 32) | UInt64(self.ec(x)))
        for j in range(len(l)):
            if l[j] != self.wide_bits[at + j]:
                self._fv_mismatch("variables", e, UInt32(j))
                return

    @no_inline
    def _fv_lacks(mut self, x: UInt32, t: UInt32) raises Self.F:
        """Look for the local x in t, which is said to lack it."""
        if not self._fv_pick():
            return
        var xid = self._va(x)
        # values and environments, whose ids are above those of all values
        var seen = Set[UInt32]()
        var todo: List[UInt32] = [t]
        while len(todo) > 0:
            var i = todo.pop()
            if i in seen:
                continue
            if len(seen) == FRESH_STEPS:
                self.tc[].verified -= 1
                self.tc[].abandoned += 1
                return
            seen.add(i)
            var env: UInt32 = 0
            if i >= FIRST_ENV:
                for j in range(min(Int(self._e_size(i)), VALS)):
                    todo.append(self._env_word(Int(i) + j))
                env = self._rest(i)
            else:
                var k = self.kind(i)
                if k == V_LOCAL and self._va(i) == xid:
                    self._fv_mismatch("lacks a local", x, t)
                    return
                if k == V_PI:
                    todo.append(self._va(i))
                elif k == V_LAM:
                    var dom = self._z_env(self._va(i))
                    if dom != 0:
                        todo.append(dom)
                elif k == V_PROJ:
                    todo.append(self._vc(i))
                if k == V_PI or k == V_LAM:
                    env = self._c_env(self._vb(i))
                elif k == V_LOCAL or k == V_CONST or k == V_PROJ:
                    for j in range(self.nargs(i)):
                        todo.append(self.arg(i, j))
            if env != 0:
                todo.append(env)

    def _fv_restore(mut self, v: UInt32, m: UInt32, which: Int):
        if which == 0:
            self._note[0](v, m)
        elif which == 1:
            self._note[1](v, m)
        elif which == 2:
            self._note[2](v, m)
        else:
            self._note[3](v, m)

    @no_inline
    def _fv_eq(mut self, t: UInt32, s: UInt32, a: UInt32, b: UInt32) raises Self.F:
        if not self._fv_pick():
            return
        var key = (UInt64(a) << 32) | UInt64(b)
        self.eqtab.put(key, 0, NONE)
        self.fv_depth += 1
        var r = False
        try:
            r = self.def_eq_core(t, s)
        except err:
            self.fv_depth -= 1
            self.eqtab.put(key, 0, 1)
            raise err^
        self.fv_depth -= 1
        self.eqtab.put(key, 0, 1)
        if not r:
            self._fv_mismatch("def_eq", t, s)

    # ------------------------------------------------------------------
    # derived rules
    #
    # Evaluating f x̄ on fresh locals and splitting on the constructors of
    # each local a recursor blocks on gives a tree of guards whose leaves
    # are reducts of f x̄[σ]. Reduction commutes with substitution, so a
    # leaf instantiated at arguments that pass the guards is a reduct of
    # the call. Only whnf fires rules: lazy delta keeps unfolding one step.

    def is_nat_op(self, name: UInt32) -> Bool:
        var n = len(self.tc[].nat_bin_ops)
        if 8 <= n <= 16:
            # nearly every name is none of them
            var p = self.tc[].nat_bin_ops.unsafe_ptr()
            var any = p.unsafe_load[width=8]().eq(name) | p.unsafe_offset(n - 8).unsafe_load[width=8]().eq(name)
            if any.reduce_or():
                return True
            return self.v438 and (name == self.tc[].n_bytes_size or name == self.tc[].n_bytes_get)
        for j in range(n):
            if self.tc[].nat_bin_ops[j] == name:
                return True
        return self.v438 and (name == self.tc[].n_bytes_size or name == self.tc[].n_bytes_get)

    def nat_backed(self, name: UInt32) -> Bool:
        if self.is_nat_op(name):
            return True
        var p = self.s[].nm[].recs[Int(name)].parent
        return p != NONE and self.is_nat_op(p)

    def _hot_count(mut self, i: UInt32, ll: UInt32):
        var st = self.hot.get(UInt64(i), UInt64(ll))
        if st == NONE:
            self.hot.put(UInt64(i), UInt64(ll), 1)
        elif st < HOT:
            self.hot.put(UInt64(i), UInt64(ll), st + 1)

    def unfold_rule(mut self, v: UInt32, i: UInt32) raises Self.F -> UInt32:
        """What a derived rule for definition i makes of v, or NONE. It may
        jump several steps at once and is not memoised as v's unfolding."""
        var ll = self._vb(v)
        var st = self.hot.get(UInt64(i), UInt64(ll))
        if st == NONE or st == H_NEVER or (st < H_RULE and st < HOT):
            return NONE
        if st < H_RULE:
            st = self.derive(i, ll)
            self.hot.put(UInt64(i), UInt64(ll), st)
            if st == H_NEVER:
                return NONE
        var r = self.fire(st & ~H_RULE, v)
        if r != NONE and self.x_verify_rules:
            self._check_rule(v, r)
        return r

    @no_inline
    def _check_rule(mut self, v: UInt32, r: UInt32) raises Self.F:
        self.n_rule_checks += 1
        var u = self.unfold(v)
        var ok = u != NONE and self.def_eq(r, u)
        if not ok:
            print("rule mismatch:", self.s[].name_to_string(self._va(v)))
            raise self.wrap(Error("lojok: derived rule disagrees with unfolding"))

    @no_inline
    @no_inline
    def _try_explore(mut self, f: UInt32, arity: Int, nodes: Int, mut root: UInt32) -> Bool:
        """explore, or False for a fault."""
        comptime if Self.LEAPS:
            if self._land():
                return False
        try:
            root = self.explore(f, arity, 0, nodes)
        except:
            return False
        comptime if Self.LEAPS:
            self._landed()
        return True

    def derive(mut self, i: UInt32, ll: UInt32) raises Self.F -> UInt32:
        var d = self.tc[].decl(i)
        if self.nat_backed(d.name):
            return H_NEVER
        var arity = 0
        var e = d.value
        while self.ek(e) == E_LAM:
            arity += 1
            e = self.eb(e)
        if arity == 0 or arity > MAX_ARITY or self.derivations >= MAX_DERIVATIONS:
            return H_NEVER
        self.derivations += 1
        var f = self.deltab.get(UInt64(i), ll)
        comptime if Self.V:
            f = self._fv_use(F_BODY, f, i, ll)
        if f == NONE:
            f = self.eval(0, self.sub(d, ll), self._root(d.value))
            self.deltab.put(UInt64(i), ll, f)
        var sp = self.sp
        var d0 = self.depth
        var e0 = self.eager
        var ip = self.in_probe
        var pl = self._probe_left()
        var budget = min(DERIVE_BUDGET, pl) if ip else DERIVE_BUDGET
        self._set_probe(True, budget)
        self.deriving = True
        self.ds_id.clear()
        self.ds_local.clear()
        self.ds_head.clear()
        self.ds_k.clear()
        self.ds_n.clear()
        for _ in range(arity):
            self._ds_push()
        var nodes = len(self.n_kind)
        var branches = len(self.b_ctor)
        var root = NONE
        if not self._try_explore(f, arity, nodes, root):
            root = NONE
            self.sp = sp
        self.depth = d0
        self.eager = e0
        self.deriving = False
        self.probe_hit = False
        self._set_probe(ip, (pl - (budget - self._probe_left())) if ip else pl)
        if root == NONE or self.n_kind[Int(root)] == N_MISS:
            self.n_kind.resize(nodes, 0)
            self.n_a.resize(nodes, 0)
            self.n_b.resize(nodes, 0)
            self.n_c.resize(nodes, 0)
            self.b_ctor.resize(branches, 0)
            self.b_ls.resize(branches, 0)
            self.b_nargs.resize(branches, 0)
            self.b_node.resize(branches, 0)
            self.n_derive_fails += 1
            return H_NEVER
        self.n_derives += 1
        self.r_arity.append(UInt32(arity))
        self.r_root.append(root)
        return H_RULE | UInt32(len(self.r_arity) - 1)

    def _ds_push(mut self) raises Self.F:
        var x = self.local(self.dummy)
        self.ds_id.append(self._va(x))
        self.ds_local.append(x)
        self.ds_head.append(NONE)
        self.ds_k.append(0)
        self.ds_n.append(0)

    def _ds_truncate(mut self, k: Int):
        self.ds_id.resize(k, 0)
        self.ds_local.resize(k, 0)
        self.ds_head.resize(k, 0)
        self.ds_k.resize(k, 0)
        self.ds_n.resize(k, 0)

    def _node(mut self, k: UInt8, a: UInt32, b: UInt32, c: UInt32) -> UInt32:
        self.n_kind.append(k)
        self.n_a.append(a)
        self.n_b.append(b)
        self.n_c.append(c)
        return UInt32(len(self.n_kind) - 1)

    def resolve(mut self, i: Int) raises Self.F -> UInt32:
        var h = self.ds_head[i]
        if h == NONE:
            return self.ds_local[i]
        var k = Int(self.ds_k[i])
        var n = Int(self.ds_n[i])
        var l = self.take()
        for j in range(k, k + n):
            l.append(self.resolve(j))
        var r = self.apply(h, l, 0, n)
        self.give(l^)
        return r

    def explore(mut self, f: UInt32, arity: Int, depth: Int, base: Int) raises Self.F -> UInt32:
        if len(self.n_kind) - base >= MAX_NODES:
            raise self.fault("derive nodes")
        var args = self.take()
        for j in range(arity):
            args.append(self.resolve(j))
        var app = self.apply(f, args, 0, arity)
        self.give(args^)
        var r = self.whnf(app)
        if depth >= MAX_SPLITS:
            return self._leaf(r)
        var bl = self.blocker(r)
        if bl[0] < 0:
            return self._leaf(r)
        var slot = bl[0]
        var rd = self.tc[].decl(bl[1])
        var rll = bl[2]
        var ind = self._tc_major_induct(rd)
        var idecl = self._tc_get_const(ind)
        if idecl.kind != D_INDUCT:
            return self._leaf(r)
        var nl = Int(idecl.lparams_len)
        var nls = self.tc[].num_levels(rll)
        var cls = rll
        if nls == nl + 1:
            var items = self.tc[].levels(rll)
            var tail = List[UInt32]()
            for j in range(1, len(items)):
                tail.append(items[j])
            cls = self.s[].level_list(tail)
        elif nls != nl:
            return self._leaf(r)
        var nctors = Int(idecl.list_len)
        if nctors > MAX_CTORS:
            return self._leaf(r)
        var bc = List[UInt32]()
        var bn = List[UInt32]()
        var bnode = List[UInt32]()
        for q in range(nctors):
            var c = self.tc[].env[].ids[Int(idecl.list_off) + q]
            var cd = self._tc_get_const(c)
            if cd.kind != D_CTOR:
                return self._leaf(r)
            var n = Int(cd.n2) + Int(cd.n3)
            var k = len(self.ds_id)
            for _ in range(n):
                self._ds_push()
            self.ds_head[slot] = self.mk_const(c, cls)
            self.ds_k[slot] = UInt32(k)
            self.ds_n[slot] = UInt32(n)
            var node = self.explore(f, arity, depth + 1, base)
            self.ds_head[slot] = NONE
            self._ds_truncate(k)
            bc.append(c)
            bn.append(UInt32(n))
            bnode.append(node)
        var start = len(self.b_ctor)
        for q in range(nctors):
            self.b_ctor.append(bc[q])
            self.b_ls.append(cls)
            self.b_nargs.append(bn[q])
            self.b_node.append(bnode[q])
        return self._node(N_SPLIT, UInt32(slot), UInt32(start), UInt32(nctors))

    def blocker(mut self, r0: UInt32) raises Self.F -> Tuple[Int, UInt32, UInt32]:
        """The unsplit slot whose local is the major a recursor in r0 waits
        on, with the recursor and its levels."""
        var r = r0
        for _ in range(BLOCKER_DEPTH):
            var k = self.kind(r)
            if k == V_CONST:
                var ri = self.find(self._va(r))
                if ri == NONE:
                    return (-1, NONE, NONE)
                var d = self.tc[].decl(ri)
                if d.kind != D_REC:
                    return (-1, NONE, NONE)
                var mi = Int(d.n0 + d.n2 + d.n3 + d.n1)
                if mi >= self.nargs(r) or (self.v438 and self.major_prop(ri, d, self.arg(r, mi))):
                    return (-1, NONE, NONE)
                var m = self.whnf(self.arg(r, mi))
                if self.kind(m) == V_LOCAL and self.nargs(m) == 0:
                    var id = self._va(m)
                    for j in range(len(self.ds_id)):
                        if self.ds_id[j] == id and self.ds_head[j] == NONE:
                            return (j, ri, self._vb(r))
                    return (-1, NONE, NONE)
                r = m
            elif k == V_PROJ:
                r = self.whnf(self._vc(r))
            else:
                return (-1, NONE, NONE)
        return (-1, NONE, NONE)

    def template_size(mut self, v: UInt32) raises Self.F -> Int:
        var n = 0
        self._tsize(v, n)
        return n

    def _leaf(mut self, r: UInt32) raises Self.F -> UInt32:
        if self.template_size(r) > TEMPLATE_NODES:
            return self._node(N_MISS, r, 0, 0)
        return self._node(N_LEAF, self.compile_leaf(r), 0, 0)

    def _tsize(mut self, v: UInt32, mut n: Int) raises Self.F:
        if not self._vopen(v) or n > TEMPLATE_NODES:
            return
        n += 1
        var k = self.kind(v)
        if k == V_LOCAL or k == V_CONST or k == V_PROJ:
            if k == V_PROJ:
                self._tsize(self._vc(v), n)
            for j in range(self.nargs(v)):
                self._tsize(self.arg(v, j), n)
        elif k == V_PI:
            self._tsize(self._va(v), n)
            n += Int(self._e_size(self._c_env(self._vb(v))))
        elif k == V_LAM:
            n += Int(self._e_size(self._z_env(self._va(v)))) + Int(self._e_size(self._c_env(self._vb(v))))

    # A leaf t is compiled into straight-line code that builds t with the
    # rule's variables replaced, each open part of t once. Registers first
    # hold the values of the variables, in the order in which fire finds them
    # (the order of ds_id), then the results of the operations. A leaf's code
    # is: the number of variables, of operations, the operand that is the
    # result, and the operations with their operands.

    @always_inline
    def _emit(mut self, w: UInt32) raises Self.F:
        if len(self.code) >= MAX_CODE:
            raise self.fault("rule code limit")
        self.code.append(w)

    def compile_leaf(mut self, t: UInt32) raises Self.F -> UInt32:
        self.cp_key.clear()
        self.cp_reg.clear()
        var at = len(self.code)
        for _ in range(3):
            self._emit(0)
        var r = self._cp_value(t)
        self.code.unsafe_get(at) = UInt32(len(self.ds_id))
        self.code.unsafe_get(at + 1) = UInt32(len(self.cp_key))
        self.code.unsafe_get(at + 2) = r
        return UInt32(at)

    def _cp_find(self, key: UInt64) -> UInt32:
        for i in range(len(self.cp_key)):
            if self.cp_key[i] == key:
                return self.cp_reg[i]
        return NONE

    def _cp_done(mut self, key: UInt64) raises Self.F -> UInt32:
        """The register of the operation just emitted, which builds key."""
        if len(self.cp_key) >= MAX_OPS:
            raise self.fault("rule code limit")
        var r = P_REG | UInt32(len(self.ds_id) + len(self.cp_key))
        self.cp_key.append(key)
        self.cp_reg.append(r)
        return r

    def _cp_value(mut self, t: UInt32) raises Self.F -> UInt32:
        """The operand for t, after the operations that build it."""
        if not self._vopen(t):
            return t
        self.tick()
        var key = UInt64(t) << 1
        var hit = self._cp_find(key)
        if hit != NONE:
            return hit
        var k = self.kind(t)
        if k == V_PI:
            var dom = self._cp_value(self._va(t))
            var c = self._cp_clo(self._vb(t))
            self._emit(P_PI)
            self._emit(dom)
            self._emit(c)
            return self._cp_done(key)
        if k == V_LAM:
            var lz = self._va(t)
            var env = self._cp_env(self._z_env(lz))
            var c = self._cp_clo(self._vb(t))
            self._emit(P_LAM)
            self._emit(env)
            self._emit(self._z_sub(lz))
            self._emit(self._z_e(lz))
            self._emit(c)
            return self._cp_done(key)
        if k != V_LOCAL and k != V_CONST and k != V_PROJ:
            return t
        var n = self.nargs(t)
        var head = NONE
        if k == V_LOCAL:
            for j in range(len(self.ds_id)):
                if self.ds_id[j] == self._va(t):
                    head = P_REG | UInt32(j)
                    break
            if head == NONE:
                head = self.mk(V_LOCAL, self._va(t), 0, 0, 0)
            if n == 0:
                return head
        elif k == V_PROJ:
            head = self._cp_value(self._vc(t))
        var args = self.take()
        for j in range(n):
            args.append(self._cp_value(self.arg(t, j)))
        var op = P_LOCAL
        if k == V_PROJ:
            op = P_PROJ
        elif k == V_CONST:
            op = P_CONST
            if n <= 2 and self._vb(t) == 0 and (self.name_info(self._va(t)).cls & NC_NAT) != 0:
                op = P_NAT
        self._emit(op | (UInt32(n) << 3))
        if k == V_LOCAL:
            self._emit(head)
        else:
            self._emit(self._va(t))
            self._emit(self._vb(t))
            if k == V_PROJ:
                self._emit(head)
        for j in range(n):
            self._emit(args[j])
        self.give(args^)
        return self._cp_done(key)

    def _cp_env(mut self, env: UInt32) raises Self.F -> UInt32:
        if env == 0 or not self._e_open(env):
            return env
        var key = (UInt64(env) << 1) | 1
        var hit = self._cp_find(key)
        if hit != NONE:
            return hit
        var n = Int(self._e_size(env))
        var vals = self.take()
        for j in range(n):
            vals.append(self._cp_value(self._env_at(env, UInt32(j))))
        self._emit(P_ENV | (UInt32(n) << 3))
        for j in range(n):
            self._emit(vals[j])
        self.give(vals^)
        return self._cp_done(key)

    def _cp_clo(mut self, c: UInt32) raises Self.F -> UInt32:
        """The operand for closure c. Its key is that of no value: they are
        below 2^33."""
        var env = self._cp_env(self._c_env(c))
        if env == self._c_env(c):
            return c
        var key = (UInt64(1) << 40) | UInt64(c)
        var hit = self._cp_find(key)
        if hit != NONE:
            return hit
        self._emit(P_CLO | ((self.clos.unsafe_get(Int(c)).st & 1) << 3))
        self._emit(env)
        self._emit(self._c_sub(c))
        self._emit(self.clos.unsafe_get(Int(c)).body)
        return self._cp_done(key)

    @no_inline
    def fire(mut self, rule: UInt32, v: UInt32) raises Self.F -> UInt32:
        """What the rule makes of v, or NONE. A caught fault leaves the stack
        to the one who catches it."""
        var ri = Int(rule)
        var arity = Int(self.r_arity[ri])
        var na = self._n_items(v)
        if na < arity:
            return NONE
        var base = self._reserve(arity)
        self._copy(base, self._items(v), arity)
        var node = Int(self.r_root[ri])
        while True:
            var nk = self.n_kind.unsafe_get(node)
            if nk == N_LEAF:
                break
            if nk == N_SPLIT:
                var w = self.whnf(base[unsafe_offset=Int(self.n_a.unsafe_get(node))])
                var b = self.guard_match(w, Int(self.n_b.unsafe_get(node)), Int(self.n_c.unsafe_get(node)))
                if b != NONE:
                    node = Int(b)
                    continue
            self.n_fire_misses += 1
            self.sp = Int(base)
            return NONE
        self.n_fires += 1
        var r = self._run(Int(self.n_a.unsafe_get(node)), base)
        self.sp = Int(base)
        if na == arity:
            return r
        return self.apply_at(r, self._items(v).unsafe_offset(arity), na - arity)

    @always_inline
    def _operand(self, w: UInt32, base: Pointer[UInt32, MutUntrackedOrigin]) -> UInt32:
        return base[unsafe_offset=Int(w & ~P_REG)] if w >= P_REG else w

    @always_inline
    def _run(mut self, at: Int, base: Pointer[UInt32, MutUntrackedOrigin]) raises Self.F -> UInt32:
        """The value of the leaf whose code is at at, with the variables on
        the stack from base on, up to its top."""
        var code = self.code.p
        var ops = Int(code[unsafe_offset=at + 1])
        self.left -= ops
        if self.left < 0:
            self._over_budget()
        var out = self._reserve(ops)
        var pc = at + 3
        for i in range(ops):
            var w = code[unsafe_offset=pc]
            var op = w & 7
            var r: UInt32
            if op <= P_PROJ:
                var n = Int(w >> 3)
                var a = code[unsafe_offset=pc + 1]
                pc += 3 if op <= P_NAT else (2 if op == P_LOCAL else 4)
                var args = self._reserve(n)
                for j in range(n):
                    args[unsafe_offset=j] = self._operand(code[unsafe_offset=pc + j], base)
                if op <= P_NAT:
                    r = NONE
                    if op == P_NAT:
                        r = self._nat_call(a, args, n)
                    if r == NONE:
                        r = self._mk_capp(UInt64(a) | (UInt64(code[unsafe_offset=pc - 1]) << 32), self.intern_spine_st(args, n))
                else:
                    var head = self._operand(code[unsafe_offset=pc - 1], base)
                    if op == P_PROJ:
                        head = self.proj(a, code[unsafe_offset=pc - 2], head)
                    r = self.apply_at(head, args, n)
                self.sp = Int(args)
                pc += n
            elif op == P_ENV:
                var n = Int(w >> 3)
                var vals = self._reserve(n + VALS)
                for j in range(n):
                    vals[unsafe_offset=j] = self._operand(code[unsafe_offset=pc + 1 + j], base)
                r = self._env_stack(vals, n)
                self.sp = Int(vals)
                pc += 1 + n
            elif op == P_CLO:
                r = self.clo(self._operand(code[unsafe_offset=pc + 1], base), code[unsafe_offset=pc + 2], code[unsafe_offset=pc + 3], (w >> 3) != 0)
                pc += 4
            elif op == P_PI:
                r = self.mk_pi(self._operand(code[unsafe_offset=pc + 1], base), self._operand(code[unsafe_offset=pc + 2], base))
                pc += 3
            else:
                r = self._lam(self._operand(code[unsafe_offset=pc + 1], base), code[unsafe_offset=pc + 2], code[unsafe_offset=pc + 3], self._operand(code[unsafe_offset=pc + 4], base))
                pc += 5
            out[unsafe_offset=i] = r
        return self._operand(code[unsafe_offset=at + 2], base)

    def guard_match(mut self, w0: UInt32, start: Int, n: Int) raises Self.F -> UInt32:
        """The branch for w0, whose fields are put on the stack, or NONE."""
        var w = w0
        if self.kind(w) == V_STR and not self.str_bytes:
            w = self.whnf(self.str_to_ctor(w))
        if self.kind(w) == V_NAT:
            var zero = self._va(w) == 0 and self._vb(w) == 0
            var c = self.tc[].n_nat_zero if zero else self.tc[].n_nat_succ
            for q in range(start, start + n):
                if self.b_ctor[q] == c:
                    if not zero:
                        if self.b_nargs[q] != 1:
                            return NONE
                        var p = self.nat_pred(w)
                        self._reserve(1)[] = p
                    elif self.b_nargs[q] != 0:
                        return NONE
                    return self.b_node[q]
            return NONE
        if self.kind(w) != V_CONST:
            return NONE
        var c = self._va(w)
        for q in range(start, start + n):
            if self.b_ctor.unsafe_get(q) == c:
                var m = self._n_items(w)
                if self.b_ls.unsafe_get(q) != self._vb(w) or m != Int(self.b_nargs.unsafe_get(q)):
                    return NONE
                if m > 0:
                    self._copy(self._reserve(m), self._items(w), m)
                return self.b_node.unsafe_get(q)
        return NONE

    # ------------------------------------------------------------------
    # declarations
    def check_decl(mut self, d: Decl) raises:
        """Accept d or raise. The caller has run TypeChecker.begin."""
        self.given = d
        if not self.passes(Pointer[Decl, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=self.given)))):
            raise Error(self.why)

    @no_inline
    def passes(mut self, d: Pointer[Decl, MutUntrackedOrigin]) -> Bool:
        """Whether d, which is no local, is accepted. If not, why says the reason. The caller has
        run TypeChecker.begin."""
        comptime if Self.LEAPS:
            if self._land():
                return False
        try:
            self._check_profiled(d)
            comptime if Self.V:
                self._fv_params(d[], d[].type)
                if d[].kind != D_AXIOM:
                    self._fv_params(d[], d[].value)
        except:
            return False
        comptime if Self.LEAPS:
            self._landed()
        return True

    def _check_profiled(mut self, d: Pointer[Decl, MutUntrackedOrigin]) raises Self.F:
        if self.prof_ns == 0:
            self._check_decl(d)
            return
        var i0 = self._instr()
        var v0 = len(self.vals)
        self._check_decl(d)
        var dt = self._instr() - i0
        if dt >= self.prof_ns:
            print("prof", dt, self.steps(), len(self.vals) - v0, self.s[].name_to_string(d[].name))
            if COUNTS:
                print("  defeq", self.dc[0], "whnf_core", self.dc[1], "whnf_it", self.dc[2], "unfold", self.dc[3], "eval", self.dc[4], "lazy_step", self.dc[6], "delta_body", self.dc[7], "eq_hit", self.dc[8], "lam_neq", self.dc[9], "ev_closed", self.dc[10], "ev_distinct", self.dc[11], "infer", self.dc[12])
                var top2 = List[Tuple[Int, UInt32]]()
                for e in self.dunf2.items():
                    top2.append((e.value, e.key))
                sort(top2)
                var j2 = len(top2)
                var shown2 = 0
                while j2 > 0 and shown2 < 6:
                    j2 -= 1
                    shown2 += 1
                    print("   ev", top2[j2][0], top2[j2][1], self.ek(top2[j2][1]), show(self.s, top2[j2][1], 6))
                var top = List[Tuple[Int, UInt32]]()
                for e in self.dunf.items():
                    top.append((e.value, e.key))
                sort(top)
                var j = len(top)
                var shown = 0
                while j > 0 and shown < 12:
                    j -= 1
                    shown += 1
                    print("   unf", top[j][0], self.s[].name_to_string(self.tc[].decl(top[j][1]).name))
        if COUNTS:
            for q in range(16):
                self.dc[q] = 0
            self.dunf.clear()
            self.dunf2.clear()

    def _check_decl(mut self, at: Pointer[Decl, MutUntrackedOrigin]) raises Self.F:
        # a Decl as an argument would be passed field by field
        ref d = at[]
        self.begin(d)
        var o = Int(d.lparams_off)
        var n = Int(d.lparams_len)
        for i in range(n):
            for j in range(i + 1, n):
                if self.tc[].env[].ids.unsafe_get(o + i) == self.tc[].env[].ids.unsafe_get(o + j):
                    raise self.fault("duplicate universe level parameter")
        var srt = self.ensure_sort(self.infer(0, 0, self._root(d.type), CHECK))
        if d.kind == D_AXIOM:
            return
        if d.kind == D_THM and not normalizes_to_zero(self.s, srt):
            raise self.fault("theorem type is not Prop")
        self._lam_walk(0, 0, self._root(d.value), 0, 0, d.type, True)

    @no_inline
    def pi_sorts(mut self, d: Decl, mut out: List[UInt32]) raises:
        """check_decl for an axiom d. out gets the universe level of each
        domain of its type."""
        if not self._try_pi_sorts(d):
            raise Error(self.why)
        out.clear()
        for l in self.sorts:
            out.append(l)

    @no_inline
    def _try_pi_sorts(mut self, d: Decl) -> Bool:
        """passes for _pi_sorts, which leaves its result in self.sorts. A
        list of the caller's would not do: LLVM may keep its fields in
        registers during a call that cannot see it, and a fault loses them."""
        comptime if Self.LEAPS:
            if self._land():
                return False
        try:
            self._pi_sorts(d)
            comptime if Self.V:
                self._fv_params(d, d.type)
        except:
            return False
        comptime if Self.LEAPS:
            self._landed()
        return True

    def _pi_sorts(mut self, d: Decl) raises Self.F:
        """_infer_pi for d's type and the empty environment, which keeps the
        levels instead of the result."""
        self.sorts.clear()
        self.begin(d)
        var e = self._root(d.type)
        var en = UInt32(0)
        while self.ek(e) == E_PI:
            self.tick()
            var dom = self.ea(e)
            var l = self.ensure_sort(self.infer(en, 0, dom, CHECK))
            self.sorts.append(l)
            var x = self.enter(self.ev(en, 0, dom))
            e = self.eb(e)
            en = self._bind(en, x, e)
        _ = self.ensure_sort(self.infer(en, 0, e, CHECK))
        self.depth = 0

    @no_inline
    def check_term(mut self, d: Decl, e: UInt32) raises:
        """Check the closed term e with d's universe parameters, or raise."""
        if not self._try_term(d, e):
            raise Error(self.why)

    @no_inline
    def _try_term(mut self, d: Decl, e: UInt32) -> Bool:
        """passes for a term."""
        comptime if Self.LEAPS:
            if self._land():
                return False
        try:
            self.begin(d)
            _ = self.infer(0, 0, self._root(e), CHECK)
            comptime if Self.V:
                self._fv_params(d, e)
        except:
            return False
        comptime if Self.LEAPS:
            self._landed()
        return True


def fast_check_term(mut tc: TypeChecker, d: Decl, e: UInt32) raises:
    """check_term of tc's fast engine. d's universe parameters must differ."""
    if tc.verify:
        if tc.fast_one:
            FastChecker[True, True].named(tc.fast)[].check_term(d, e)
        else:
            FastChecker[True, False].named(tc.fast)[].check_term(d, e)
    elif tc.forked:
        if tc.shared:
            FastChecker[False, True, FORKED, True].named(tc.fast)[].check_term(d, e)
        elif tc.less == FORKED:
            FastChecker[False, True, FORKED].named(tc.fast)[].check_term(d, e)
        elif tc.less == 2:
            FastChecker[False, True, 2].named(tc.fast)[].check_term(d, e)
        else:
            FastChecker[False, True, 1].named(tc.fast)[].check_term(d, e)
    elif tc.fast_one:
        FastChecker[False, True].named(tc.fast)[].check_term(d, e)
    else:
        FastChecker[False, False].named(tc.fast)[].check_term(d, e)


def fast_pi_sorts(mut tc: TypeChecker, d: Decl, mut out: List[UInt32]) raises:
    """pi_sorts of tc's fast engine. d's universe parameters must differ."""
    if tc.verify:
        if tc.fast_one:
            FastChecker[True, True].named(tc.fast)[].pi_sorts(d, out)
        else:
            FastChecker[True, False].named(tc.fast)[].pi_sorts(d, out)
    elif tc.forked:
        if tc.shared:
            FastChecker[False, True, FORKED, True].named(tc.fast)[].pi_sorts(d, out)
        elif tc.less == FORKED:
            FastChecker[False, True, FORKED].named(tc.fast)[].pi_sorts(d, out)
        elif tc.less == 2:
            FastChecker[False, True, 2].named(tc.fast)[].pi_sorts(d, out)
        else:
            FastChecker[False, True, 1].named(tc.fast)[].pi_sorts(d, out)
    elif tc.fast_one:
        FastChecker[False, True].named(tc.fast)[].pi_sorts(d, out)
    else:
        FastChecker[False, False].named(tc.fast)[].pi_sorts(d, out)


def fast_check_decl(mut tc: TypeChecker, d: Decl) raises:
    """check_decl of tc's fast engine."""
    if tc.verify:
        if tc.fast_one:
            FastChecker[True, True].named(tc.fast)[].check_decl(d)
        else:
            FastChecker[True, False].named(tc.fast)[].check_decl(d)
    elif tc.forked:
        if tc.shared:
            FastChecker[False, True, FORKED, True].named(tc.fast)[].check_decl(d)
        elif tc.less == FORKED:
            FastChecker[False, True, FORKED].named(tc.fast)[].check_decl(d)
        elif tc.less == 2:
            FastChecker[False, True, 2].named(tc.fast)[].check_decl(d)
        else:
            FastChecker[False, True, 1].named(tc.fast)[].check_decl(d)
    elif tc.fast_one:
        FastChecker[False, True].named(tc.fast)[].check_decl(d)
    else:
        FastChecker[False, False].named(tc.fast)[].check_decl(d)
