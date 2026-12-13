"""Exact small unconstrained minimax certificates and sorted-window checks."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement


@dataclass(frozen=True)
class Cubic:
    """a + b*z + c*z^2, z the real cube root of two."""

    a: Q = Q()
    b: Q = Q()
    c: Q = Q()

    def __add__(self, right):
        y = lift(right)
        return Cubic(self.a+y.a, self.b+y.b, self.c+y.c)

    __radd__ = __add__

    def __neg__(self):
        return Cubic(-self.a, -self.b, -self.c)

    def __sub__(self, right):
        return self+(-lift(right))

    def __rsub__(self, left):
        return lift(left)+(-self)

    def __mul__(self, right):
        x, y = self, lift(right)
        return Cubic(x.a*y.a+2*(x.b*y.c+x.c*y.b),
                     x.a*y.b+x.b*y.a+2*x.c*y.c,
                     x.a*y.c+x.b*y.b+x.c*y.a)

    __rmul__ = __mul__

    def sign(self):
        # The two non-real conjugates contribute a positive product.
        a, b, c = self.a, self.b, self.c
        norm = a**3+2*b**3+4*c**3-6*a*b*c
        assert bool(norm) == bool(a or b or c)
        return int(norm > 0)-int(norm < 0)

    def data(self):
        return self.a, self.b, self.c


def lift(x):
    return x if isinstance(x, Cubic) else Cubic(Q(x))


def values_and_derivatives(values):
    """Differentiate a whole pane, using the right neighbor at every seam."""
    L = len(values)
    half = Q(1, 2)
    for j in range(L-2):
        if j == 0:
            t, i, change = -1, 0, ()
        elif j == L-3:
            t, i, change = 1, L-4, ()
        else:
            t, i, change = (values[j-1]+values[j+3])*half, j, (j-1, j+3)
        fee = 0
        gradient = [0] * L
        for l in range(i, i+4):
            r = values[l]-t
            fee += r*r*Q(1, 4)
            gradient[l] += r*half
            for index in change:
                gradient[index] -= r*Q(1, 4)
        yield fee, tuple(gradient)


def exact_small():
    x = Cubic(Q(), Q(1))
    v, w = 2-x, x*x-1
    assert x*x*x == lift(2)
    half = Q(1, 2)
    small = [
        ([0]*4, [half, half], Q(1)),
        ([-1, 0, 0, 0, 1], [half, 0, half], Q(3, 4)),
        ([-1, -1, 0, 0, 1, 1], [half, 0, 0, half], half),
        ([-1, -v, -w, 0, w, v, 1], [v*half, 0, 1-v, 0, v*half],
         (v*v+2*w*w)*Q(1, 4)),
    ]
    out = {}
    for vals, weights, value in small:
        vals, weights, value = list(map(lift, vals)), list(map(lift, weights)), lift(value)
        assert all((b-a).sign() >= 0 for a, b in zip(vals, vals[1:]))
        assert sum(weights) == lift(1) and all(x.sign() >= 0 for x in weights)
        fees, gradient = zip(*values_and_derivatives(vals))
        assert all((value-f).sign() >= 0 for f in fees)
        assert sum(a*b for a, b in zip(fees, weights)) == value
        for g in zip(*gradient):
            assert sum(a*b for a, b in zip(g, weights)) == lift(0)
        out[str(len(vals))] = {
            "value": value.data(), "fees": [f.data() for f in fees],
            "weights": [p.data() for p in weights],
            "tight": [j for j, f in enumerate(fees) if f == value],
        }
    return out


def sorted_check():
    """Check ties and repeated names by searching every four-subset."""
    palettes = tests = subsets = 0
    for L in range(4, 10):
        choices = tuple(combinations(range(L), 4))
        for vals in combinations_with_replacement(range(-2, 3), L):
            # Twice-scaled targets keep every comparison integral.
            knots = [-4]+[a+b for a, b in zip(vals, vals[4:])]+[4]
            palettes += 1
            for i, (left, right) in enumerate(zip(knots, knots[1:])):
                for t in range(left, right+1):
                    d = [(2*v-t)**2 for v in vals]
                    assert sum(d[i:i+4]) == min(d[a]+d[b]+d[c]+d[e]
                                                for a, b, c, e in choices)
                    tests += 1
                    subsets += len(choices)
    return dict(palettes=palettes, targets=tests, comparisons=subsets)
