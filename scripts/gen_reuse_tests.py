"""Write small declaration files in which one term is evaluated at 256 values
of its variables, and then at other universe levels and values, against a term
without variables that says what it has to be. They catch a value that a cache
keeps for too long, or for more uses than it is right for."""
from export_file import File


class Term:
    """Builds a term for two levels and values of the variables. With `bad`, one
    place in it has the level below, or the value of another variable."""

    def __init__(self, f, levels, xs, g, bad=None):
        self.f, self.levels, self.xs, self.g, self.bad = f, levels, xs, g, bad
        self.places = 0

    def odd(self):
        self.places += 1
        return self.places - 1 == self.bad

    def level(self, k, which):
        """The first or the second level, and k more."""
        if self.odd():
            k -= 1
        l = self.levels[which]
        for _ in range(k):
            l = self.f.put("il", {"succ": l})
        return l if k >= 0 else self.f.levels_below[l]

    def x(self, i):
        return self.xs[(i + 1) % len(self.xs) if self.odd() else i]

    def const(self, name, k=0):
        return self.f.const(name, self.level(k, 0), self.level(2 - k % 2, 1))

    def app(self, k, *args):
        """An application of the constant C, for so many arguments."""
        return self.f.app(self.const("C%d" % len(args), k), *args)

    def closed(self, k):
        return self.const("k", k)

    def under(self, body, *more):
        """A lambda whose body has the variables one further out."""
        inner = Term(self.f, self.levels, [self.f.up(x) for x in self.xs], self.f.up(self.g), self.bad)
        inner.places = self.places
        r = self.f.lam(self.f.const("A"), body(inner, self.f.var(0)))
        self.places = inner.places
        return r


def shared(t):
    x = t.app(0, t.x(0))
    return t.app(1, x, t.app(1, x), x)


SHAPES = {
    # one application of a constant: up to four arguments, and up to eight
    "one_1": (2, lambda t: t.app(0, t.x(0))),
    "one_2": (2, lambda t: t.app(1, t.x(1), t.x(0))),
    "one_4": (2, lambda t: t.app(0, t.closed(1), t.x(0), t.closed(0), t.x(1))),
    "one_5": (5, lambda t: t.app(0, *[t.x(i) for i in range(5)])),
    "one_8": (2, lambda t: t.app(2, t.x(0), t.closed(0), t.x(1), t.closed(1), t.closed(2), t.x(0), t.x(1), t.closed(0))),
    # several steps, with more constants than fit one vector
    "steps": (2, lambda t: t.app(0, t.app(1, t.x(0)), t.app(2, t.x(1), t.closed(0)))),
    "closed": (2, lambda t: t.app(0, *[t.closed(k) for k in range(5)], t.app(3, t.x(0)), t.x(1), t.closed(5))),
    "long_9": (2, lambda t: t.app(1, t.x(0), *[t.closed(k) for k in range(6)], t.app(0, t.x(1)), t.x(1))),
    "long_16": (4, lambda t: t.app(0, *[t.x(i % 4) if i % 3 else t.closed(i % 2) for i in range(16)])),
    "shared": (2, shared),
    # an application of a variable, and what is evaluated by itself
    "apply": (2, lambda t: t.app(0, t.f.app(t.g, t.app(1, t.x(0)), t.x(1)), t.closed(0))),
    "binder": (2, lambda t: t.app(0, t.f.app(t.f.const("all"), t.under(lambda s, z: s.app(1, z, s.x(1), s.closed(0)))), t.x(0))),
    "beta": (2, lambda t: t.app(1, t.f.app(t.under(lambda s, z: s.app(0, z, s.x(0))), t.x(1)), t.closed(1))),
    # the first variable is the last that one vector of an environment holds, or
    # one further out
    "slots_16": (15, lambda t: t.app(0, t.x(0), t.x(14), t.closed(0), t.x(7))),
    "slots_17": (16, lambda t: t.app(0, t.x(0), t.x(15), t.closed(0), t.x(7))),
    # a lambda in it reads a variable more than 63 binders out
    "far": (70, lambda t: t.app(0, t.x(68), t.f.app(t.f.const("all"), t.under(lambda s, z: s.app(1, z, s.x(0), s.closed(0)))), t.x(69))),
}
STEPS = 8


class ReuseFile(File):
    def __init__(self):
        super().__init__()
        self.levels_below = {self.lit(k + 1): self.lit(k) for k in range(12)}

    def up(self, e):
        """The variable e, or a constant, below one more binder."""
        return self.var(self.nodes[e]["bvar"] + 1) if "bvar" in self.nodes[e] else e


def reuse_file(size, shape, bad=None):
    """bad: a place in the last theorem's term that is wrong, or "levels" for
    those of `often`, or "values" for those of the theorem before. Also returns how many places there
    are."""
    f = ReuseFile()
    ps = ("u", "v")
    u, v = f.param("u"), f.param("v")
    prop = f.sort(0)
    f.axiom("A", f.sort(f.lit(1)))
    A = f.const("A")
    AAA = f.pi(A, A, A)
    for n in (1, 2, 3, 4, 5, 8, 9, 16):
        f.axiom("C%d" % n, f.pi(*[A] * n, A), ps)
    f.axiom("k", A, ps)
    f.axiom("all", f.pi(f.pi(A, A), A))
    f.axiom("c", AAA)
    f.axiom("d", AAA)
    for x in ("l", "r"):
        f.axiom(x, f.pi(A, A))
    values = [f.const("a%d" % i) for i in range(size)]
    for i in range(size):
        f.axiom("a%d" % i, A)
    f.axiom("P", f.pi(A, prop))
    P = f.const("P")

    # F0 is the term as a function of its variables, and G0 has another one with
    # the same value, whose variables are one further out. F8 takes F0 at 256
    # values of the first variable. Comparing it with G8 evaluates both at each
    # of them, at the levels 1 and 2.
    top = f.pi(*[A] * size, AAA, A)
    xs = [f.var(size - i) for i in range(size)]
    f.define("F0", top, f.lam(*[A] * size, AAA, shape(Term(f, (u, v), xs, f.var(0)))), ps)
    inner = shape(Term(f, (u, v), [f.var(0)] + [f.up(x) for x in xs[1:]], f.var(1)))
    f.define("G0", top, f.lam(*[A] * size, AAA, f.app(f.lam(A, inner), xs[0])), ps)
    for i in range(STEPS):
        for F in "FG":
            half = lambda side: f.app(f.const("%s%d" % (F, i), u, v), f.app(f.const(side), xs[0]), *xs[1:], f.var(0))
            f.define("%s%d" % (F, i + 1), top, f.lam(*[A] * size, AAA, f.app(f.const("c"), half("l"), half("r"))), ps)
    d = f.const("d")
    whole = [f.app(P, f.app(f.const("%s%d" % (F, STEPS), f.lit(1), f.lit(2)), *values, d)) for F in "FG"]
    f.define("often", f.pi(*whole), f.lam(whole[0], f.var(0)))

    # each theorem has other levels, and the values rotated by one, so what is out
    # of date is wrong
    def state(i):
        turn = i % size
        flipped = f.lam(A, A, f.app(d, f.var(0), f.var(1)))
        return (f.lit(2 + i), f.lit(3 + i)), values[turn:] + values[:turn], d if i % 2 else flipped

    for i in range(6):
        levels, now, g = state(i)
        given = f.app(P, f.app(f.const("F0", *levels), *now, g))
        if i == 5 and bad == "levels":
            levels = f.lit(1), f.lit(2)
        if i == 5 and bad == "values":
            now = state(i - 1)[1]
        term = Term(f, levels, now, g, bad if i == 5 else None)
        f.define("t%d" % i, f.pi(given, f.app(P, shape(term))), f.lam(given, f.var(0)))
    return f, term.places


if __name__ == "__main__":
    for name, (size, shape) in SHAPES.items():
        f, places = reuse_file(size, shape)
        f.save(name, True)
        for bad in ("levels", "values", *sorted({0, places // 2, places - 1})):
            reuse_file(size, shape, bad)[0].save("%s_%s_wrong" % (name, bad), False)
