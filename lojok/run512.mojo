"""The loader's loop for lines of terms, in assembly for AVX-512 VBMI.

A line is read whole (see the tables in lines.mojo): one comparison says which
of its bytes come after '9', a few of these bits name its shape, and the shape
has the shuffle that brings every byte to its place. Two app lines are done
together. They share the check of the text, the three multiplications that
make numbers of the digits, and one comparison with the greatest numbers that
they may have, which for a line's own id is the id that it must have. A second
comparison says which numbers are exactly that, and so whether both ids are
right; with these bits a jump goes to the code for the nodes. A lam or
forallE line is read as two halves in the same way.

The nodes are made as TermTables.put_app and put_binder make them, and nothing
else is written: any line that is not exactly as lean4export writes it, that
is wrong, or whose node is of a rare kind ends the loop in front of that
line, and the loader reads it in the usual way.

Reading lines like this is leaner's way (github.com/CarterT27/leaner-public,
Apache-2.0, scripts/fast_parser.c); the code is written anew for lojok's
nodes and tables. It is assembly because the compiler has no way to say that
a jump table follows a comparison of vectors, and because it would hold the
many constants in registers that the loop needs."""

from std.sys._assembly import inlined_assembly

from lojok.lines import (
    K_NINES, K_LOW, K_BOTH, K_TEXT, K_SPAN, K_TENS, K_HUNDREDS, K_MYRIADS, K_TWO, K_ONE, K_IDX, K_FADD, K_REC, K_BITS,
    K_SEEN, K_UPPER, K_NOTC, K_FIELDS, K_SOLO, S_P, S_N, S_PARTS, S_MASK, S_NEW, S_DUE, SH_APPS, SH_NEXT,
    K_HEAD_BITS, K_REST_BITS, K_LAM_BOTH, K_LAM_ADD, K_UNDER, K_KEEP, SH_HEADS, SH_RESTS, HEAD_COUNT, REST_COUNT,
    B_TEXT, B_SPAN, B_NINE, B_NEXT, LAM_FROM, CONST_NAME, SH_NAMED, SH_LISTED,
    S_NAMES, S_DECLARED, S_DECLARED_LEN, S_KEYS, S_LISTS, S_LISTS_MASK,
)
from lojok.store import E_APP, E_LAM, E_LET, E_PI, E_STR, FIRST_NODE, KIND_BITS, NODES_AT, PARTS_AT, Masks, NodeKeys, Reps, SHARED_INFO, USED_INFO

# Registers:
#   rdi          where the next line starts
#   r8           the tables, with what the loop goes on from
#   r9, r10      the parts of the table of copies, and its mask
#   r11          the id of the next node
#   r15          the jump tables
#   rax, rcx     the shapes of two lines, or of the halves of one
#   rdx, rsi     the function and the argument of a node, or the type and
#                the body
#   rbx, r12, r13, r14  a node's mask, parts and place in the table of copies
#   zmm16 to 20  '9's, the constants of a shape, the shuffle of two lines,
#                the greatest numbers, where a node's fields are
#   ymm21        what a node has from both operands
#   zmm22, 23    the shuffles of the halves of a lam and a forallE line
#   k3 to k7     the masks K_SOLO, K_FIELDS, K_NOTC, K_UPPER, K_SEEN

comptime _CLOBBERS = (
    "~{rax},~{rcx},~{rdx},~{rsi},~{rdi},~{rbx},~{r9},~{r10},~{r11},~{r12},~{r13},~{r14},~{r15},"
    "~{zmm0},~{zmm1},~{zmm2},~{zmm3},~{zmm4},~{zmm5},~{zmm6},~{zmm7},"
    "~{zmm16},~{zmm17},~{zmm18},~{zmm19},~{zmm20},~{zmm21},~{zmm22},~{zmm23},"
    "~{k1},~{k2},~{k3},~{k4},~{k5},~{k6},~{k7},~{flags},~{memory}"
)


def _at(k: Int) -> String:
    """A constant or a field of the tables."""
    return String(k) + "(%r8)"


def _l(name: String) -> String:
    """A label of this copy of the code."""
    return ".L" + name + "${:uid}"


def _rec(field: Int, reg: StaticString) -> String:
    """A field of the record of the node whose id is in a register."""
    return String(0x6FFF_FFF8 + field) + "(,%" + String(reg) + ",8)"


def _shape(field: Int, reg: StaticString) -> String:
    """A field of the shape of an app line whose index is in a register."""
    return String(SH_APPS + field) + "(%r8,%" + String(reg) + ",4)"


def _half_of(table: Int, field: Int, reg: StaticString) -> String:
    """The same for a half of a binder line."""
    return String(table + field) + "(%r8,%" + String(reg) + ",8)"


def _line(shape: StaticString, to: StaticString) -> String:
    """Read the app line at rdi by its shape, less the text that it must
    have, and go on to the next one."""
    return (
        "vpcmpltub (%rdi), %zmm16, %k1{%k7}\n"
        "kmovq %k1, %" + String(shape) + "\n"
        "pextq " + _at(K_BITS) + ", %" + String(shape) + ", %" + String(shape) + "\n"
        "vmovdqu64 " + _shape(0, shape) + ", %" + String(to) + "\n"
        "vpermi2b (%rdi), %zmm17, %" + String(to) + "\n"
        "addq " + _shape(SH_NEXT, shape) + ", %rdi\n"
        "vpsubb " + _at(K_TEXT) + ", %" + String(to) + ", %" + String(to) + "\n"
    )


def _half(table: Int, bits: Int, start: Int, shape: StaticString, to: StaticString, k: StaticString) -> String:
    """Read a half of a binder line, `start` bytes after rdi, by its shape,
    and go on to what follows it. The mask k gets what is not as it must
    be."""
    var s = String(shape)
    var z = String(to)
    var at = String(start) + "(%rdi)"
    return (
        "vpcmpltub " + at + ", %zmm16, %" + String(k) + "{%k7}\n"
        "kmovq %" + String(k) + ", %" + s + "\n"
        "pextq " + _at(bits) + ", %" + s + ", %" + s + "\n"
        "vmovdqu64 " + _half_of(table, 0, shape) + ", %" + z + "\n"
        "vpermi2b " + at + ", %zmm17, %" + z + "\n"
        "vpsubb " + _half_of(table, B_TEXT, shape) + ", %" + z + ", %" + z + "\n"
        "vpcmpnleub " + _half_of(table, B_SPAN, shape) + ", %" + z + ", %" + String(k) + "\n"
        "addq " + _half_of(table, B_NEXT, shape) + ", %rdi\n"
    )


def _numbers(nine: String) -> String:
    """From the digits in zmm1 to 4 times the numbers in zmm2, and to k2 what
    is too great, with k1 for the text."""
    return (
        "vpmaddubsw " + _at(K_TENS) + ", %zmm1, %zmm2\n"
        "vpmaddwd " + _at(K_HUNDREDS) + ", %zmm2, %zmm2\n"
        "vpmullq " + _at(K_MYRIADS) + ", %zmm2, %zmm2\n"
        + nine
        + "vpcmpnleud %zmm19, %zmm2, %k2{%k6}\n"
        "kortestq %k1, %k2\n"
    )


def _probe(i: String, by: Int) -> String:
    """CopyTable.first for the node r11 + by with the parts r12 and r13, as
    far as it finds them: the node gets the one that is there. _probe_rest
    has the rest."""
    return (
        _l("probe" + i) + ":\n"
        "rorxq $$32, %r12, %rbx\n"
        "crc32q %r13, %rbx\n"
        "andq %r10, %rbx\n"
        "cmpq %r12, (%r9,%rbx,4)\n"
        "jne " + _l("miss" + i) + "\n"
        "cmpq %r13, 8(%r9,%rbx,4)\n"
        "jne " + _l("miss" + i) + "\n"
        + _l("found" + i) + ":\n"
        "movl -0x80000000(%r9,%rbx), %edx\n"
        + _l("copy" + i) + ":\n"
        "movl %edx, " + _rec(8 * by + 24, "r11") + "\n"
    )


def _parts(to: String, mask: StaticString) -> String:
    """The parts in r12 and r13, which have the masks of the operands, where
    these may be longer than 32 bits. In the usual case they are not, and the
    upper half of an operand's mask is 0: one instruction then reads it
    together with the operand's first node. The mask for r13 is another one
    under a binder, in r14."""
    var r = String("")
    for k in range(2):
        var part = String("r12") if k == 0 else String("r13")
        r += (
            "pextq %" + (String("rbx") if k == 0 else String(mask)) + ", %" + part + ", %" + part + "\n"
            "movl " + (_rec(24, "rdx") if k == 0 else _rec(24, "rsi")) + ", %eax\n"
            "shlq $$32, %rax\n"
            "orq %rax, %" + part + "\n"
        )
    return r + "jmp " + _l(to) + "\n"


def _probe_rest(i: String, by: Int, kind: Int, new_to: String) -> String:
    """What _probe seldom does, away from its path. Another node has the
    place: the next one, around the table. A free place: the parts go there,
    and CopyTable._behind looks for a first node that has no place, which
    could only be the node after the later one of the operands' first nodes,
    r14. It is one if it is of this kind (0 app, 1 lam, 2 forallE), its mask
    is exact and its parts are these; a node that is not ready for a search
    is none, or is this node itself. With none the node is new, and the code
    goes on at new_to."""
    var mark = String("")
    var wide = String("")
    var even = String("")
    if kind != 0:
        mark = "btsq $$" + String(33 if kind == 2 else 31) + ", %rdx\n"
        wide = "leaq 1(%rsi,%rsi), %rsi\n"
    if kind == 2:
        even = "andl $$-3, %r14d\n"
    return (
        _l("miss" + i) + ":\n"
        "cmpl $$0, -0x80000000(%r9,%rbx)\n"
        "je " + _l("put" + i) + "\n"
        "addq $$4, %rbx\n"
        "andq %r10, %rbx\n"
        "cmpq %r12, (%r9,%rbx,4)\n"
        "jne " + _l("miss" + i) + "\n"
        "cmpq %r13, 8(%r9,%rbx,4)\n"
        "jne " + _l("miss" + i) + "\n"
        "jmp " + _l("found" + i) + "\n"
        + _l("put" + i) + ":\n"
        "movq %r12, (%r9,%rbx,4)\n"
        "movq %r13, 8(%r9,%rbx,4)\n"
        "movq %r12, %r14\n"
        "cmpq %r13, %r12\n"
        "cmovbq %r13, %r14\n"
        "shrq $$32, %r14\n"
        + even
        + "cmpb $$" + String(3 + kind) + ", " + _rec(32, "r14") + "\n"
        "jne " + _l("none" + i) + "\n"
        "movq " + _rec(48, "r14") + ", %rsi\n"
        "movl " + _rec(36, "r14") + ", %eax\n"
        "movq " + _rec(16, "rax") + ", %rdx\n"
        "pextq %rsi, %rdx, %rdx\n"
        "movl " + _rec(24, "rax") + ", %eax\n"
        "shlq $$32, %rax\n"
        "orq %rax, %rdx\n"
        + mark
        + "cmpq %rdx, %r12\n"
        "jne " + _l("none" + i) + "\n"
        "testq %rsi, %rsi\n"
        "js " + _l("none" + i) + "\n"
        "movl " + _rec(40, "r14") + ", %eax\n"
        "movq " + _rec(16, "rax") + ", %rdx\n"
        + wide
        + "pextq %rsi, %rdx, %rdx\n"
        "movl " + _rec(24, "rax") + ", %eax\n"
        "shlq $$32, %rax\n"
        "orq %rax, %rdx\n"
        "cmpq %rdx, %r13\n"
        "jne " + _l("none" + i) + "\n"
        "movl " + _rec(56, "r14") + ", %edx\n"
        "movl %edx, -0x80000000(%r9,%rbx)\n"
        "jmp " + _l("copy" + i) + "\n"
        + _l("none" + i) + ":\n"
        "leal " + String(by) + "(%r11), %edx\n"
        "movl %edx, -0x80000000(%r9,%rbx)\n"
        "jmp " + _l(new_to) + "\n"
    )


def _app(id: StaticString, by: Int, x: StaticString) -> String:
    """Make the node r11 + by of the application whose fields are in the
    vector x: TermTables.put_app without the search for its first copy. The
    record has the node itself as that."""
    var i = String(id)
    return (
        "vpextrd $$1, %xmm" + String(x) + ", %edx\n"
        "vpextrd $$2, %xmm" + String(x) + ", %esi\n"
        # count the use of the function
        "testb $$8, " + _rec(1, "rdx") + "\n"
        "jne " + _l("shared" + i) + "\n"
        "addl $$0x400, " + _rec(0, "rdx") + "\n"
        + _l("marked" + i) + ":\n"
        "vmovdqu " + _rec(0, "rdx") + ", %ymm5\n"
        "vpmaxud " + _rec(0, "rsi") + ", %ymm5, %ymm6\n"
        "vpternlogd $$0xC8, " + _rec(0, "rsi") + ", %ymm21, %ymm5{%k5}\n"
        "vpternlogd $$0xF8, " + _at(K_REC + 32) + ", %ymm6, %ymm5\n"
        "vpaddd %ymm" + String(x) + ", %ymm5, %ymm5\n"
        "vmovdqu %ymm5, " + _rec(8 * by, "r11") + "\n"
    )


def _look(id: StaticString, by: Int) -> String:
    """The search for the first copy of the application r11 + by, whose
    operands are rdx and rsi."""
    var i = String(id)
    return (
        "movq " + _rec(8 * by + 16, "r11") + ", %rbx\n"
        "leaq -1(%rbx), %r12\n"
        "cmpq $$0x3FFFFFFE, %r12\n"
        "ja " + _l("rare" + i) + "\n"
        + _l("look" + i) + ":\n"
        "movq " + _rec(16, "rdx") + ", %r12\n"
        "pextq %rbx, %r12, %r12\n"
        "orq " + _rec(20, "rdx") + ", %r12\n"
        "movq " + _rec(16, "rsi") + ", %r13\n"
        "pextq %rbx, %r13, %r13\n"
        "orq " + _rec(20, "rsi") + ", %r13\n"
        + _probe(i, by)
    )


def _app_rest(id: StaticString, odd: String) -> String:
    """What _app seldom needs, away from its path: a function that is used
    already, which no let or string may be."""
    var i = String(id)
    return (
        _l("shared" + i) + ":\n"
        "testb $$0x18, " + _rec(0, "rdx") + "\n"
        "je " + _l("marked" + i) + "\n"
        "jmp " + _l(odd) + "\n"
    )


def _look_rest(id: StaticString, by: Int, new_to: String) -> String:
    """And what _look seldom needs. A closed node, or one whose mask is not
    exact or has many variables, is its own first copy: CopyTable.fill."""
    var i = String(id)
    return (
        _probe_rest(i, by, 0, new_to)
        + _l("rare" + i) + ":\n"
        "testq %rbx, %rbx\n"
        "jle " + _l(new_to) + "\n"
        "popcntq %rbx, %r12\n"
        "cmpq $$30, %r12\n"
        "ja " + _l(new_to) + "\n"
        "movq " + _rec(16, "rdx") + ", %r12\n"
        "movq " + _rec(16, "rsi") + ", %r13\n"
        + _parts("probe" + i, "rbx")
    )


def _binder(pi: Bool, new: Bool, nine: Bool) -> String:
    """Read the lam or forallE line at rdi and make its node:
    TermTables.put_binder. `new` says that the node before it is its own
    first copy."""
    var kind = 1 if pi else 0
    var s = String("_new") if new else String("_copy")
    var i = (String("pi") if pi else String("lam")) + s
    var heads = SH_HEADS + 512 * HEAD_COUNT * kind
    var rests = SH_RESTS + 512 * REST_COUNT * kind
    var nines = String("")
    if nine:
        nines = (
            "vpaddd " + _half_of(heads, B_NINE, "rax") + ", %zmm2, %zmm2\n"
            "vpaddd " + _half_of(rests, B_NINE, "rcx") + ", %zmm2, %zmm2\n"
        )
    var r = _l(i) + ":\n"
    if not pi:
        # the shape does not have `{"ie":`
        r += (
            "cmpl $$0x6569227B, (%rdi)\njne " + _l("end" + s) + "\n"
            "cmpw $$0x3A22, 4(%rdi)\njne " + _l("end" + s) + "\n"
        )
    r += (
        _half(heads, K_HEAD_BITS + 16 * kind, 0 if pi else LAM_FROM, "rax", "zmm0", "k1")
        + _half(rests, K_REST_BITS + 16 * kind, 0, "rcx", "zmm1", "k2")
        + "vpermt2b %zmm0, %zmm" + String(22 + kind) + ", %zmm1\n"
        "korq %k1, %k2, %k1\n"
        + _numbers(nines)
        + "jne " + _l("back" + i) + "\n"
        "vpcmpnltuq %zmm19, %zmm2, %k2\n"
        "vpaddd " + _at(K_ONE) + ", %zmm19, %zmm19\n"
        "kmovw %k2, %edx\n"
        "jmpq *" + _binders_at(new, pi) + "(%r15,%rdx,8)\n"
        + _l("far" + i) + ":\n"
    )
    # The record: the variables of the body's mask move one down, and its lbr,
    # as a number with a sign. Then the greater of both lbr and of both keys,
    # and all flags and variables that are in one of them. The node is its own
    # first copy until another is found.
    var made = (
        "vpermd %zmm2, %zmm20, %zmm3{%k4}{z}\n"
        "vpaddd " + _at(K_LAM_ADD + 32 * kind) + ", %ymm3, %ymm3\n"
        "vpextrd $$1, %xmm3, %edx\n"
        "vpextrd $$2, %xmm3, %esi\n"
        "vmovdqu " + _rec(0, "rdx") + ", %ymm5\n"
        "vmovdqu " + _rec(0, "rsi") + ", %ymm6\n"
        "vpsraq $$1, %ymm6, %ymm6{%k4}\n"
        "vpsubd " + _at(K_UNDER) + ", %ymm6, %ymm7\n"
        "vpmaxsd %ymm7, %ymm5, %ymm7\n"
        "vpor %ymm6, %ymm5, %ymm5\n"
        "vpternlogd $$0xD8, " + _at(K_REC + 32) + ", %ymm7, %ymm5\n"
        "vpternlogd $$0xEC, " + _at(K_KEEP) + ", %ymm3, %ymm5\n"
        "vmovdqu %ymm5, " + _rec(0, "r11") + "\n"
    )
    r += (
        made
        + "movq " + _rec(16, "r11") + ", %rbx\n"
        "leaq -1(%rbx), %r14\n"
        "cmpq $$0x3FFFFFFE, %r14\n"
        "ja " + _l("rare" + i) + "\n"
        + _l("look" + i) + ":\n"
        "movq " + _rec(16, "rdx") + ", %r12\n"
        "pextq %rbx, %r12, %r12\n"
        "orq " + _rec(20, "rdx") + ", %r12\n"
        "leaq 1(%rbx,%rbx), %rbx\n"
        "movq " + _rec(16, "rsi") + ", %r13\n"
        "pextq %rbx, %r13, %r13\n"
        "orq " + _rec(20, "rsi") + ", %r13\n"
        + _l("mark" + i) + ":\n"
        "btsq $$" + String(33 if pi else 31) + ", %r12\n"
        + _probe(i, 0)
        + "addq $$4, %r11\n"
        + _next(False)
    )
    if new:
        # its body or its type is the node before it, which no earlier node
        # has: no search. A mask that is not exact is left to
        # TermTables.odd_binder.
        r += (
            _l("near" + i) + ":\n"
            + made
            + "cmpl $$0, " + _rec(20, "r11") + "\n"
            "js " + _l("odd" + i) + "\n"
        )
    return (
        r
        + _l("first" + i) + ":\n"
        "addq $$4, %r11\n"
        + _next(True)
        + _probe_rest(i, 0, 1 + kind, "first" + i)
        # a closed node is its own first copy, and so is one with many
        # variables
        + _l("rare" + i) + ":\n"
        "testq %rbx, %rbx\n"
        "je " + _l("first" + i) + "\n"
        "js " + _l("odd" + i) + "\n"
        "popcntq %rbx, %r14\n"
        "cmpq $$30, %r14\n"
        "ja " + _l("first" + i) + "\n"
        "leaq 1(%rbx,%rbx), %r14\n"
        "movq " + _rec(16, "rdx") + ", %r12\n"
        "movq " + _rec(16, "rsi") + ", %r13\n"
        + _parts("mark" + i, "r14")
        + _l("odd" + i) + ":\n"
        "vpsubd " + _at(K_ONE) + ", %zmm19, %zmm19\n"
        + _l("back" + i) + ":\n"
        "subq " + _half_of(rests, B_NEXT, "rcx") + ", %rdi\n"
        "subq " + _half_of(heads, B_NEXT, "rax") + ", %rdi\n"
        "jmp " + _l("end" + s) + "\n"
    )


def _const(new: Bool, nine: Bool) -> String:
    """Read the const line at rdi and make its node, if its level list is one
    whose text was met before and its name is declared. The first bytes after
    '9' behind the start of its name are u, s, a colon, the bracket that opens
    the list and, as a list has only digits and commas, the one that closes it. Nothing
    changes until all is known to be right."""
    var s = String("_new") if new else String("_copy")
    var end = _l("end" + s) + "\n"
    var nines = String("")
    if nine:
        nines = "vpaddd " + _at(SH_LISTED + B_NINE) + ", %zmm2, %zmm2\n"
    var rest = String(CONST_NAME) + "(%rdi,%rcx)"
    return (
        _l("const" + s) + ":\n"
        "vpcmpltub (%rdi), %zmm16, %k1\n"
        "kmovq %k1, %rdx\n"
        "shrq $$" + String(CONST_NAME) + ", %rdx\n"
        "tzcntq %rdx, %rax\n"
        "blsrq %rdx, %rdx\n"
        "blsrq %rdx, %rdx\n"
        "blsrq %rdx, %rdx\n"
        "blsrq %rdx, %rdx\n"
        "tzcntq %rdx, %rcx\n"
        # the text of the list with its last bracket, then zeros
        "blsmskq %rdx, %rdx\n"
        "leal 5(%rax), %ebx\n"
        "shrxq %rbx, %rdx, %rdx\n"
        "kmovd %edx, %k2\n"
        "vmovdqu8 " + String(CONST_NAME + 5) + "(%rdi,%rax), %ymm4{%k2}{z}\n"
        # LevelText.place
        "vextracti128 $$1, %ymm4, %xmm5\n"
        "vaesenc %xmm5, %xmm4, %xmm5\n"
        "vaesenc %xmm4, %xmm5, %xmm5\n"
        "vmovq %xmm5, %rbx\n"
        "andq " + _at(S_LISTS_MASK) + ", %rbx\n"
        "addq " + _at(S_LISTS) + ", %rbx\n"
        "vpcmpneqd (%rbx), %ymm4, %k2\n"
        "shll $$6, %eax\n"
        "vmovdqu64 " + _half_of(SH_NAMED, 0, "rax") + ", %zmm0\n"
        "vpermi2b (%rdi), %zmm17, %zmm0\n"
        "vpsubb " + _half_of(SH_NAMED, B_TEXT, "rax") + ", %zmm0, %zmm0\n"
        "vpcmpnleub " + _half_of(SH_NAMED, B_SPAN, "rax") + ", %zmm0, %k1\n"
        "korq %k1, %k2, %k1\n"
        "vmovdqu64 " + _at(SH_LISTED) + ", %zmm1\n"
        "vpermi2b " + rest + ", %zmm17, %zmm1\n"
        "vpsubb " + _at(SH_LISTED + B_TEXT) + ", %zmm1, %zmm1\n"
        "vpcmpnleub " + _at(SH_LISTED + B_SPAN) + ", %zmm1, %k2\n"
        "korq %k1, %k2, %k1\n"
        "vpaddb %zmm0, %zmm1, %zmm1{%k3}{z}\n"
        + _numbers(nines)
        + "jne " + end
        + "vpcmpnltuq %zmm19, %zmm2, %k2\n"
        "kmovw %k2, %edx\n"
        "testb $$0x10, %dl\n"
        "je " + end
        # the name, what declares it and the key of that
        + "vextracti32x4 $$3, %zmm2, %xmm3\n"
        "vpextrd $$1, %xmm3, %edx\n"
        "movq " + _at(S_NAMES) + ", %rsi\n"
        "movl (%rsi,%rdx), %edx\n"
        "cmpq " + _at(S_DECLARED_LEN) + ", %rdx\n"
        "jae " + end
        + "movq " + _at(S_DECLARED) + ", %rsi\n"
        "movl (%rsi,%rdx,4), %esi\n"
        "cmpl $$-1, %esi\n"
        "je " + end
        + "movq " + _at(S_KEYS) + ", %rax\n"
        "movl (%rax,%rsi,4), %eax\n"
        "vmovdqu 32(%rbx), %xmm3\n"
        "vpinsrd $$1, %edx, %xmm3, %xmm3\n"
        "vmovdqu %xmm3, " + _rec(0, "r11") + "\n"
        "movq $$0, " + _rec(16, "r11") + "\n"
        "movl %r11d, " + _rec(24, "r11") + "\n"
        "movl %eax, " + _rec(28, "r11") + "\n"
        "vpaddd " + _at(K_ONE) + ", %zmm19, %zmm19\n"
        "addq " + _at(SH_LISTED + B_NEXT) + ", %rdi\n"
        "addq %rcx, %rdi\n"
        "addq $$4, %r11\n"
        + _next(True)
    )


def _two(new: Bool) -> String:
    """The jump table for two app lines, by which of their numbers are the
    greatest that they may be: the args (bits 0 and 1), the fns (2 and 3) and
    the own ids (4 and 5), which must be. An arg or a fn that is the node
    before needs no search if that node is its own first copy; `new` says
    that of the node before the first line."""
    var r = String("")
    for i in range(64):
        var to = String("no_two_new") if new else String("no_two_copy")
        if i >= 48:
            var near1 = new and (i & 5) != 0
            var near2 = (i & 10) != 0
            if near1:
                to = String("two_ss") if near2 else String("two_sl")
            else:
                to = String("two_lx") if near2 else String("two_ll")
        r += ".quad " + _l(to) + "\n"
    return r


def _one(new: Bool) -> String:
    """The same for one app line, with the bits 0, 2 and 4."""
    var r = String("")
    for i in range(32):
        var to = String("no_one_new") if new else String("no_one_copy")
        if i == 0x10 or i == 0x11 or i == 0x14 or i == 0x15:
            to = String("one_s") if new and (i & 5) != 0 else String("one_l")
        r += ".quad " + _l(to) + "\n"
    return r


def _kinds(new: Bool, app: Bool) -> String:
    """The jump table for the next line, by its third byte. An app line goes
    to the end if it is not for the code that reads two lines."""
    var s = String("_new") if new else String("_copy")
    var r = String("")
    for c in range(256):
        var to = String("end")
        if c == 97 and app:
            to = String("lines")
        elif c == 105:
            to = String("lam")
        elif c == 102:
            to = String("pi")
        elif c == 99:
            to = String("const")
        r += ".quad " + _l(to + s) + "\n"
    return r


def _binders(new: Bool, pi: Bool) -> String:
    """The jump table for a binder line, by the bits of _one."""
    var i = (String("pi") if pi else String("lam")) + (String("_new") if new else String("_copy"))
    var r = String("")
    for k in range(32):
        var to = String("odd")
        if k & 0x10 != 0:
            to = String("near") if new and k & 5 != 0 else String("far")
        r += ".quad " + _l(to + i) + "\n"
    return r


# The tables at r15: for each `new`, those of _two, _one, _kinds with and
# without app lines, and _binders for lam and forallE.
comptime _TABLES = 8 * (64 + 32 + 256 + 256 + 32 + 32)


def _tables(new: Bool) -> String:
    return _two(new) + _one(new) + _kinds(new, True) + _kinds(new, False) + _binders(new, False) + _binders(new, True)


def _tables_at(new: Bool) -> Int:
    return 0 if new else _TABLES


def _binders_at(new: Bool, pi: Bool) -> String:
    return String(_tables_at(new) + 8 * (64 + 32 + 2 * 256 + (32 if pi else 0)))


def _next(new: Bool, app: Bool = True) -> String:
    """Go on to the next line, whatever its kind."""
    return (
        "movzbl 2(%rdi), %eax\n"
        "jmpq *" + String(_tables_at(new) + 8 * (64 + 32 + (0 if app else 256))) + "(%r15,%rax,8)\n"
    )


def _nine(shape: StaticString, second: Bool, nine: Bool) -> String:
    """Add what the ninth digits of an app line are worth."""
    if not nine:
        return String("")
    return "vpaddd " + _shape(128 if second else 64, shape) + ", %zmm2, %zmm2\n"


comptime _FIELDS = "vpermd %zmm2, %zmm20, %zmm3{%k4}{z}\nvpaddd " + _at(K_FADD) + ", %zmm3, %zmm3\n"


def _pair(new: Bool, nine: Bool) -> String:
    """Read two app lines, and go to the code for their nodes."""
    return (
        _line("rax", "zmm0")
        + _line("rcx", "zmm1")
        + "vpmaxub %zmm0, %zmm1, %zmm2\n"
        "vpcmpnleub " + _at(K_SPAN) + ", %zmm2, %k1\n"
        "vpermt2b %zmm0, %zmm18, %zmm1\n"
        + _numbers(_nine("rax", False, nine) + _nine("rcx", True, nine))
        + "jne " + _l("line" + (String("_new") if new else String("_copy"))) + "\n"
        "vpcmpnltuq %zmm19, %zmm2, %k2\n"
        "vpaddd " + _at(K_TWO) + ", %zmm19, %zmm19\n"
        "kmovw %k2, %edx\n"
        + _FIELDS
        + "vextracti64x4 $$1, %zmm3, %ymm4\n"
        "jmpq *" + String(_tables_at(new)) + "(%r15,%rdx,8)\n"
    )


def _lines(new: Bool, nine: Bool) -> String:
    """The loop where the node before the next line is its own first copy,
    or where it is not or need not be: the lines are read, and the nodes
    made by the code that the tables name."""
    var s = String("_new") if new else String("_copy")
    return (
        _l("next" + s) + ":\n"
        + _next(new)
        # two app lines
        + _l("lines" + s) + ":\n"
        + _pair(new, nine)
        # the second own id is not the next one, or the first: undo, and
        # try the first line
        + _l("no_two" + s) + ":\n"
        "vpsubd " + _at(K_TWO) + ", %zmm19, %zmm19\n"
        # one app line, which zmm0 has: back to the end of it
        + _l("line" + s) + ":\n"
        "subq " + _shape(SH_NEXT, "rcx") + ", %rdi\n"
        "cmpq $$0, " + _shape(SH_NEXT, "rax") + "\n"
        "je " + _l("other" + s) + "\n"
        "vpcmpnleub " + _at(K_SPAN) + ", %zmm0, %k1\n"
        "vmovdqu8 %zmm0, %zmm1{%k3}{z}\n"
        + _numbers(_nine("rax", False, nine))
        + "jne " + _l("back" + s) + "\n"
        "vpcmpnltuq %zmm19, %zmm2, %k2\n"
        "vpaddd " + _at(K_ONE) + ", %zmm19, %zmm19\n"
        "kmovw %k2, %edx\n"
        + _FIELDS
        + "jmpq *" + String(_tables_at(new) + 512) + "(%r15,%rdx,8)\n"
        + _l("no_one" + s) + ":\n"
        "vpsubd " + _at(K_ONE) + ", %zmm19, %zmm19\n"
        + _l("back" + s) + ":\n"
        "subq " + _shape(SH_NEXT, "rax") + ", %rdi\n"
        "jmp " + _l("end" + s) + "\n"
        + _l("other" + s) + ":\n"
        + _next(new, False)
        + _l("end" + s) + ":\n"
        "movq $$" + String(1 if new else 0) + ", " + _at(S_NEW) + "\n"
        "jmp " + _l("end") + "\n"
        + _binder(False, new, nine)
        + _binder(True, new, nine)
        + _const(new, nine)
    )


def _code(nine: Bool) -> String:
    return (
        ".pushsection .data.rel.ro,\"aw\",@progbits\n.p2align 3\n"
        + _l("to") + ":\n"
        + _tables(True)
        + _tables(False)
        + ".popsection\n"
        "movq " + _at(S_P) + ", %rdi\n"
        "movq " + _at(S_N) + ", %r11\n"
        "movq " + _at(S_PARTS) + ", %r9\n"
        "movq " + _at(S_MASK) + ", %r10\n"
        "vmovdqu64 " + _at(K_NINES) + ", %zmm16\n"
        "vmovdqu64 " + _at(K_LOW) + ", %zmm17\n"
        "vmovdqu64 " + _at(K_BOTH) + ", %zmm18\n"
        "vmovdqu64 " + _at(S_DUE) + ", %zmm19\n"
        "vmovdqu64 " + _at(K_IDX) + ", %zmm20\n"
        "vmovdqu64 " + _at(K_REC) + ", %ymm21\n"
        "vmovdqu64 " + _at(K_LAM_BOTH) + ", %zmm22\n"
        "vmovdqu64 " + _at(K_LAM_BOTH + 64) + ", %zmm23\n"
        "kmovq " + _at(K_SOLO) + ", %k3\n"
        "kmovw " + _at(K_FIELDS) + ", %k4\n"
        "kmovw " + _at(K_NOTC) + ", %k5\n"
        "kmovw " + _at(K_UPPER) + ", %k6\n"
        "kmovq " + _at(K_SEEN) + ", %k7\n"
        "leaq " + _l("to") + "(%rip), %r15\n"
        "cmpq $$0, " + _at(S_NEW) + "\n"
        "je " + _l("next_copy") + "\n"
        "jmp " + _l("next_new") + "\n"
        + _lines(True, nine)
        + _lines(False, nine)
        # Two app lines. Both nodes come after their operands' first nodes:
        # no search.
        + _l("two_ss") + ":\n"
        + _app("1a", 0, "3")
        + _l("skip2") + ":\n"
        + _app("2a", 4, "4")
        + _l("two_new") + ":\n"
        "addq $$8, %r11\n"
        + _pair(True, nine)
        # only the first does
        + _l("two_sl") + ":\n"
        + _app("1b", 0, "3")
        + "jmp " + _l("look2") + "\n"
        # only the second does, if the first is new
        + _l("two_lx") + ":\n"
        + _app("1c", 0, "3")
        + _look("1c", 0)
        + _app("2c", 4, "4")
        + _look("2c", 4)
        + "addq $$8, %r11\n"
        + _pair(False, nine)
        # neither
        + _l("two_ll") + ":\n"
        + _app("1d", 0, "3")
        + _look("1d", 0)
        + _l("look2") + ":\n"
        + _app("2b", 4, "4")
        + _look("2b", 4)
        + "addq $$8, %r11\n"
        + _pair(False, nine)
        # one app line
        + _l("one_s") + ":\n"
        + _app("3a", 0, "3")
        + _l("one_new") + ":\n"
        "addq $$4, %r11\n"
        + _next(True)
        + _l("one_l") + ":\n"
        + _app("3b", 0, "3")
        + _look("3b", 0)
        + "addq $$4, %r11\n"
        + _next(False)
        # the ways out in front of an app line that was gone past: its
        # function may not be used. What the node before is, is not kept
        # here.
        + _l("odd1") + ":\n"
        "subq " + _shape(SH_NEXT, "rcx") + ", %rdi\n"
        "vpsubd " + _at(K_ONE) + ", %zmm19, %zmm19\n"
        + _l("odd3") + ":\n"
        "vpsubd " + _at(K_ONE) + ", %zmm19, %zmm19\n"
        "subq " + _shape(SH_NEXT, "rax") + ", %rdi\n"
        "jmp " + _l("end_copy") + "\n"
        + _l("odd2") + ":\n"
        "subq " + _shape(SH_NEXT, "rcx") + ", %rdi\n"
        "vpsubd " + _at(K_ONE) + ", %zmm19, %zmm19\n"
        "addq $$4, %r11\n"
        "jmp " + _l("end_copy") + "\n"
        + _app_rest("1a", "odd1")
        + _app_rest("2a", "odd2")
        + _app_rest("1b", "odd1")
        + _app_rest("1c", "odd1")
        + _look_rest("1c", 0, "skip2")
        + _app_rest("2c", "odd2")
        + _look_rest("2c", 4, "two_new")
        + _app_rest("1d", "odd1")
        + _look_rest("1d", 0, "look2")
        + _app_rest("2b", "odd2")
        + _look_rest("2b", 4, "two_new")
        + _app_rest("3a", "odd3")
        + _app_rest("3b", "odd3")
        + _look_rest("3b", 0, "one_new")
        + _l("end") + ":\n"
        "movq %rdi, " + _at(S_P) + "\n"
        "movq %r11, " + _at(S_N) + "\n"
        "vmovdqu64 %zmm19, " + _at(S_DUE) + "\n"
    )


comptime _EIGHT = _code(False)
comptime _NINE = _code(True)


@no_inline
def run512[NINE: Bool](tables: Int):
    """Read app, lam and forallE lines from S_P of the tables on, for as long
    as they are as lean4export writes them and S_DUE allows, into the nodes
    from S_N on. Both then say where that ended. Numbers of 9 digits need
    NINE."""
    # the numbers that the code has
    comptime assert NODES_AT - 8 * FIRST_NODE == 0x6FFF_FFF8
    comptime assert Masks.AT == 16 and Reps.AT == 24 and NodeKeys.AT == 28
    comptime assert PARTS_AT == 0x8000_0000
    comptime assert SHARED_INFO == 0x800 and USED_INFO == 0x400 and (E_LET | E_STR) == 0x18
    comptime assert E_APP == 3 and E_LAM == 4 and E_PI == 5 and KIND_BITS == 0x7F
    comptime if NINE:
        inlined_assembly[_NINE, NoneType, constraints="{r8}," + _CLOBBERS, has_side_effect=True](tables)
    else:
        inlined_assembly[_EIGHT, NoneType, constraints="{r8}," + _CLOBBERS, has_side_effect=True](tables)
