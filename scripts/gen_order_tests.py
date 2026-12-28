"""Write small files for the order of names (lojok/order.mojo): what it may
move, what it may not, and files in which a declaration uses one that is
declared later or not at all. scripts/compare_orders.py checks them in both
orders, down to the declaration that the message names."""
from export_file import File, block


def start():
    f = File()
    f.type = f.sort(f.lit(1))
    f.axiom("Base.T", f.type)
    f.T = f.const("Base.T")
    f.axiom("Base.t", f.T)
    f.t = f.const("Base.t")
    f.prop = f.sort(0)
    f.false = f.pi(f.prop, f.var(0))
    return f


# Names from the end of the alphabet have the lower numbers, so their
# namespaces come first in the order.
f = start()
for i in range(6):
    for space in "ZYX":
        before = "Base.t" if space == "Z" and i == 0 else f"{'ZYX'['ZYX'.index(space) - 1]}.in.c{i if space != 'Z' else i - 1}"
        f.define(f"{space}.in.c{i}", f.T, f.const(before))
f.save("woven", True)

# In the order of names the second fault comes first: X.in.fine has the
# namespace of X.in.first, and Z.in.second that of Z.in.start.
f = start()
f.define("Z.in.start", f.T, f.t)
f.define("X.in.first", f.T, f.type)
f.define("Z.in.second", f.T, f.prop)
f.save("two_faults", False, "X.in.first is the first fault")

f = start()
f.define("Z.in.start", f.T, f.t)
f.define("X.in.fine", f.T, f.const("Z.in.start"))
f.define("Z.in.fault", f.T, f.const("X.in.fine"))
f.define("X.in.fault", f.T, f.prop)
f.define("Z.in.last", f.pi(f.T, f.T), f.const("Z.in.start"))
f.save("fault_in_a_later_sweep", False)

f = start()
f.define("A.in.loop", f.false, f.const("A.in.loop"))
f.save("proof_by_itself", False)

f = start()
f.define("Z.in.one", f.false, f.const("A.in.two"))
f.define("A.in.two", f.false, f.const("Z.in.one"))
f.save("proofs_by_each_other", False)

f = start()
later = f.const("A.in.two")
f.define("Z.in.start", f.T, f.t)
f.define("Z.in.one", f.false, later)
f.define("A.in.two", f.false, f.const("Z.in.one"))
f.save("met_long_before", False)

# The loader takes a constant that is not declared yet for one of the block
# that comes next.
f = start()
f.const("B.in.B")
early = f.pi(f.const("B.in.B"), f.false)
f.define("Z.in.one", f.pi(early, f.false), f.lam(early, f.var(0)))
block(f, [("B.in.B", f.type, [("B.in.B.mk", f.const("B.in.B"), 0)])])
f.save("type_used_before_its_block", False)

f = start()
other = f.const("A.in.other")
f.B = f.const("B.in.B")
block(f, [("B.in.B", f.type, [("B.in.B.mk", f.pi(other, f.B), 1)])])
f.define("A.in.other", f.type, f.B)
f.save("block_with_a_later_constant", False)

f = start()
f.B = f.const("B.in.B")
block(f, [("B.in.B", f.type, [("B.in.B.mk", f.B, 0)])])
f.define("Z.in.one", f.B, f.const("B.in.B.mk"))
f.define("A.in.two", f.B, f.const("Z.in.one"))
f.axiom("Z.in.P", f.pi(f.B, f.prop))
f.axiom("Z.in.h", f.app(f.const("Z.in.P"), f.const("B.in.B.mk")))
f.define("Z.in.three", f.app(f.const("Z.in.P"), f.const("A.in.two")), f.const("Z.in.h"))
f.save("around_a_block", True)

f = start()
f.B = f.const("B.in.B")
f.define("Z.in.start", f.T, f.t)
block(f, [("B.in.B", f.type, [("B.in.B.mk", f.pi(f.pi(f.B, f.T), f.B), 1)])])
f.define("Z.in.one", f.pi(f.B, f.B), f.lam(f.B, f.var(0)))
f.save("block_with_a_fault", False)

f = start()
f.define("Z.in.one", f.T, f.const("A.in.nowhere"))
f.save("never_declared", False)

f = start()
f.axiom("Z.in.unsafe", f.T)
f.lines[-1] = f.lines[-1].replace('"isUnsafe":false', '"isUnsafe":true')
f.define("A.in.one", f.T, f.const("Z.in.unsafe"))
f.save("uses_an_unsafe_axiom", False)

# At -j N a process checks the blocks before the definitions that they use are
# checked. This one unfolds an ill-typed term whose reduction never ends.
for grows in (False, True):
    f = start()
    f.recursors = True
    twice = f.app(f.var(0), f.var(0))
    w = f.lam(f.type, f.app(twice, f.var(0)) if grows else twice)
    f.define("Z.in.sort", f.sort(f.lit(2)), f.app(w, w))
    f.axiom("Z.in.type", f.const("Z.in.sort"))
    f.B = f.const("B.in.B")
    block(f, [("B.in.B", f.type, [("B.in.B.mk", f.pi(f.const("Z.in.type"), f.B), 1)])])
    f.save("block_without_end" + "_that_grows" * grows, False, "Z.in.sort is no sort")
