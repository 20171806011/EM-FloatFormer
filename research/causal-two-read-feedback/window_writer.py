"""Compile a certified rational palette into an integer online controller.

Only offline comparison uses Q(sqrt(10)) and square-root inequalities.
The deployed tables contain integer names and rational commands/answers.
"""
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q

from plateau import doubling_closure, edges


def sgn(q):
    return int(q > 0)-int(q < 0)


@dataclass(frozen=True)
class Rad:
    a: Q
    b: Q

    def __add__(self, other):
        return Rad(self.a+other.a, self.b+other.b)

    def __sub__(self, other):
        return Rad(self.a-other.a, self.b-other.b)

    def __mul__(self, other):
        return Rad(self.a*other.a+10*self.b*other.b, self.a*other.b+self.b*other.a)

    def times(self, scalar):
        return Rad(self.a*scalar, self.b*scalar)

    def sign(self):
        if self.a*self.b >= 0:
            return sgn(self.a+self.b)
        return sgn(self.a)*sgn(self.a**2-10*self.b**2)


def amplitude_squared(v):
    """Square of R+d*v = (1-v)*sqrt(5)+2*(1+v)*sqrt(2)."""
    assert -1 <= v <= 1
    return Rad(5*(1-v)**2+8*(1+v)**2, 4*(1-v*v))


def q_squared(v):
    return amplitude_squared(v)-Rad(Q(16), Q())


def compare_mix(A, B, j, q):
    """Sign of (1-j/16) sqrt(A)+(j/16) sqrt(B)-q, A,B>0."""
    assert q >= 0 and 0 <= j <= 16
    u, v = Q(16-j, 16), Q(j, 16)
    gap = Rad(q*q, 0) - A.times(u*u) - B.times(v*v)
    if gap.sign() < 0:
        return 1
    return ((A*B).times(4*(u*v)**2) - gap*gap).sign()


def last_true(upper, test):
    low, high = 0, upper+1
    assert test(low)
    while high-low > 1:
        mid = (low+high)//2
        if test(mid):
            low = mid
        else:
            high = mid
    assert test(low) and (low == upper or not test(low+1))
    return low


def signed_amplitude(v, y, digits):
    h = 1 << digits
    sq = amplitude_squared(v)
    below = lambda i: (sq-Rad(Q(i*i, h*h), 0)).sign()
    m = last_true(6*h, lambda i: below(i) >= 0)
    if y < 0 and below(m) > 0:
        m += 1
    return Q(y*m, h)


def quantize_segment(A, B, j, scale):
    index = last_true(scale, lambda i: compare_mix(A, B, j, 2+Q(2*i, scale)) >= 0)
    return Q(index, scale)


def quantize_bearing(A, B, j, scale):
    # h=y/(4+sqrt(16+y^2)) satisfies y=8h/(1-h^2).
    code = last_true(scale-1, lambda i: compare_mix(
        A, B, j, Q(8*i*scale, scale**2-i**2)) >= 0)
    return code


def decode(code, scale, label):
    den = scale*scale+code*code
    return Q(scale*scale-code*code, den), Q(label*2*scale*code, den)


def key(z, y):
    return 2*int(z == 1)+int(y == 1)


def decode_key(k):
    return 2*((k//2) % 2)-1, 2*(k % 2)-1


class OnlinePalette:
    """The methods advance, hand, probe, save, answer read no previous state."""

    def __init__(self, palette, depth, split=True):
        assert len(palette) >= 4 and depth >= 0
        assert all(isinstance(v, Q) for v in palette)
        assert sorted(palette) == list(palette)
        self.split = bool(split)
        self.scale = 1 << (depth+14)
        seam = [Q(-1)] + [(x+y)/2 for x, y in zip(palette, palette[4:])] + [Q(1)]
        sq = list(map(q_squared, seam))
        cuts, codes = [], []
        for A, B in zip(sq, sq[1:]):
            for j in range(16):
                cuts.append(quantize_segment(A, B, j, 1 << (depth+6)))
                codes.append(quantize_bearing(A, B, 16 if j == 15 else j, self.scale))
        assert cuts[0] == 0 and cuts == sorted(cuts)
        self.cuts = tuple(cuts)+(Q(1),)
        self.codes = tuple(codes)
        self.labels = doubling_closure(c for c in cuts if c < 1)
        self.transition = edges(self.labels)
        self.bucket = tuple(bisect_right(cuts, x)-1 for x in self.labels)
        self.responses = tuple((8*decode_key(i)[0],
                                signed_amplitude(v, decode_key(i)[1], depth+14))
                               for i, v in enumerate(palette))

    def program(self):
        return dict(split=self.split, scale=self.scale, transitions=self.transition,
                    selections=self.bucket, bearings=self.codes,
                    reports=[(a, str(b)) for a, b in self.responses])

    def widths(self):
        c = 2 if self.split else 1
        return c*len(self.labels), 2*c*len(self.codes), len(self.responses)

    @staticmethod
    def start():
        return 1, 0

    def advance(self, pre, digit, mode):
        return mode if self.split else 1, self.transition[pre[1]][digit]

    @staticmethod
    def first(pre):
        return (Q(1), Q(0))

    def hand(self, pre, z):
        return pre[0], self.bucket[pre[1]], z

    def probe(self, mid):
        mode, segment, z = mid
        return decode(self.codes[segment], self.scale, mode*z)

    @staticmethod
    def save(mid, y):
        _, segment, z = mid
        i = segment//16
        return i+((key(z, y)-i) % 4)

    def answer(self, last, task):
        return Q(self.responses[last][task], 32)
