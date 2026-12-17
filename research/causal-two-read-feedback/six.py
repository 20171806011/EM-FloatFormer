"""Exact arithmetic and deployment for six final labels.

Coefficients use the ordered real tower sqrt(2), sqrt(5), sqrt(89),
sqrt(113), sqrt(4 sqrt(10)-3).  Sign tests reduce to the smaller tower
by squaring only when the two terms have opposite signs.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

from plateau import doubling_closure, edges


def put(data, mask, c):
    data[mask] = data.get(mask, Q(0))+c
    if not data[mask]:
        del data[mask]


@lru_cache(None)
def monomial(a, b):
    common = a & b
    mask = a ^ b
    c = 1
    for bit, square in ((1, 2), (2, 5), (4, 89), (8, 113)):
        if common & bit:
            c *= square
    if not common & 16:
        return ((mask, c),)
    # Replace the square of the last radical, then reduce sqrt(10).
    return ((mask, -3*c),) + tuple((m, 4*c*v) for m, v in monomial(mask, 3))


def scalar(x):
    return x if isinstance(x, Surd) else Surd({0: Q(x)} if x else {})


class Surd:
    def __init__(self, values):
        self.v = values

    def __add__(self, other):
        a = dict(self.v)
        for m, x in scalar(other).v.items():
            put(a, m, x)
        return Surd(a)

    __radd__ = __add__

    def __neg__(self):
        return Surd({m: -x for m, x in self.v.items()})

    def __sub__(self, other):
        return self + (-scalar(other))

    def __rsub__(self, other):
        return scalar(other) + (-self)

    def __mul__(self, other):
        a = {}
        for i, x in self.v.items():
            for j, y in scalar(other).v.items():
                for m, c in monomial(i, j):
                    put(a, m, c*x*y)
        return Surd(a)

    __rmul__ = __mul__

    def sq(self):
        return self*self

    def sign(self):
        return sign(tuple(sorted(self.v.items())))


@lru_cache(50000)
def sign(coeff):
    if not coeff:
        return 0
    m, x = coeff[-1]
    if m == 0:
        return 1 if x > 0 else -1
    bit = 1 << (m.bit_length()-1)
    p = Surd({i: c for i, c in coeff if i < bit})
    q = Surd({i-bit: c for i, c in coeff if i >= bit})
    a, b = p.sign(), q.sign()
    if not a or not b or a == b:
        return a or b
    return a*(p.sq()-Surd({bit: Q(1)}).sq()*q.sq()).sign()


R2, R5, R89, R113, ROOT = (Surd({1 << i: Q(1)}) for i in range(5))
A, B = 2*R5, 4*R2
MEAN = (A+B)*Q(1, 2)
GATE = (ROOT-2)*Q(1, 2)
FLOOR = (B-A).sq()*Q(1, 8)
RADII = (A, R89*Q(1, 2), MEAN, R113*Q(1, 2), B)
INV = (A*Q(1, 20), R89*Q(2, 89), (2*R2-R5)*Q(1, 3), R113*Q(2, 113), B*Q(1, 32))
SLOPES = (scalar(2), scalar(Q(5, 2)), ROOT, scalar(Q(7, 2)), scalar(4))
AMPS = (MEAN, A, B)
NEG = ((0, 0), (1, 0), (2, 0), (4, 0))
POS = ((0, 1), (1, 1), (2, 1), (2, 2), (3, 2), (4, 2))
LEFT_TAG = (0, 1, 2, 2, 2, 3)
STATIC = tuple(map(Q, ("1/8", "1/4", "3/8", "1/2", "5/8", "11/16", "3/4", "13/16")))
CUTS = (scalar(0), scalar(Q(1, 8)), scalar(Q(3, 8)), GATE,
        scalar(Q(11, 16)), scalar(Q(13, 16)), scalar(1))


def floor_gate(n):
    d, l = 1 << n, 0
    r = d
    while l+1 < r:
        m = (l+r)//2
        if (GATE-Q(m, d)).sign() < 0:
            r = m
        else:
            l = m
    assert (GATE-Q(l, d)).sign() > 0 and (GATE-Q(l+1, d)).sign() < 0
    return Q(l, d)


def lane(x, tag):
    """Squared Euclidean distance to the actual two-component response."""
    i, a = tag
    radius = AMPS[a]
    scale = radius*INV[i]
    return (4-4*scale).sq()+(2+2*scalar(x)-scale*SLOPES[i]).sq()


def row_cost(x, i):
    return (lane(x, NEG[LEFT_TAG[i]])+lane(x, POS[i]))*Q(1, 2)


class Six:
    def __init__(self, n):
        gate = floor_gate(n)
        self.cuts = doubling_closure(STATIC+(gate,))
        self.table = edges(self.cuts)
        self.rows = []
        for x in self.cuts:
            if x < Q(1, 8):
                i = 0
            elif x < Q(3, 8):
                i = 1
            elif x < gate:
                i = 2
            elif x < Q(11, 16):
                i = 3
            elif x < Q(13, 16):
                i = 4
            else:
                i = 5
            self.rows.append(i)

    def hand(self, state, z):
        e, j = state
        i = self.rows[j]
        return (e, z, LEFT_TAG[i] if z < 0 else i)

    @staticmethod
    def second(tag):
        e, z, j = tag
        i = (NEG if z < 0 else POS)[j][0]
        return (4*INV[i], e*z*SLOPES[i]*INV[i])

    @staticmethod
    def save(tag, y):
        _, z, j = tag
        return ((NEG if z < 0 else POS)[j][1], y)

    @staticmethod
    def report(last, question):
        r, y = last
        return scalar(8 if r else -8) if question == "U" else y*AMPS[r]


def small_cover():
    """All pairs on five angular axes with one or two available radii."""
    eps = Q(1, 10**8)
    points = [0, Q(13, 50), GATE-eps, GATE+eps, Q(153, 200), 1]
    left = [(i, 0) for i in range(5)]
    right = list(product(range(5), (1, 2)))
    cap = FLOOR + Q(1, 10**40)
    possible = []
    for x in points:
        l = [lane(x, a) for a in left]
        r = [lane(x, a) for a in right]
        possible.append([(i, j) for i, j in product(range(5), range(10))
                         if (l[i]+r[j]-2*cap).sign() <= 0])
    front = {(0, 0)}
    for choices in possible:
        front = {(tags | (1 << i) | (1 << (5+j)), rows | (1 << (10*i+j)))
                 for tags, rows in front for i, j in choices}
    minimum = (min(rows.bit_count() for _, rows in front),
               min(tags.bit_count() for tags, _ in front))
    assert minimum == (6, 10)
    return {"min_rows_tags": minimum, "possible_pairs_per_witness": list(map(len, possible)),
            "final_masks": len(front)}


def check_six():
    assert (ROOT.sq()-(4*R2*R5-3)).sign() == 0
    assert (MEAN.sq()-16-ROOT.sq()).sign() == 0
    assert (2*FLOOR-13+4*R2*R5).sign() == 0
    for i, r in enumerate(RADII):
        assert (r*INV[i]-1).sign() == 0
        assert (r.sq()-16-SLOPES[i].sq()).sign() == 0
    sign_matrix = [[(row_cost(x, i)-FLOOR).sign() for x in CUTS] for i in range(6)]
    contacts = []
    for i, row in enumerate(sign_matrix):
        for j in (i, i+1):
            assert row[j] <= 0
            if not row[j]:
                contacts.append((i, j))
    assert contacts == [(0, 0), (2, 3), (3, 3), (5, 6)]
    sizes = {}
    for n in (0, 1, 4, 8, 16, 32, 64, 128):
        w = Six(n)
        sizes[str(n)] = len(w.cuts)
        assert len(w.cuts) <= n+9
        ext = w.cuts+(Q(1),)
        for j, x in enumerate(w.cuts):
            i = w.rows[j]
            for z in (x, ext[j+1]):
                assert (row_cost(z, i)-FLOOR-Q(24, 1 << n)).sign() <= 0
            for b, dest in enumerate(w.table[j]):
                assert ext[dest] <= (x+b)/2 and (ext[j+1]+b)/2 <= ext[dest+1]
        if n == 8:
            for j, x in enumerate(w.cuts):
                for e, z in product((-1, 1), repeat=2):
                    tag = w.hand((e, j), z)
                    a, b = w.second(tag)
                    assert (a.sq()+b.sq()-1).sign() == 0
                    for y in (-1, 1):
                        last = w.save(tag, y)
                        assert (w.report(last, "U")-8*z).sign() == 0
                        assert (y*w.report(last, "V")).sign() > 0
    return {"signs_of_fee_minus_floor": sign_matrix, "exact_contact_indices": contacts,
            "floor_gate_64": floor_gate(64), "online_sizes": sizes,
            "six_point_subproblem": small_cover()}
