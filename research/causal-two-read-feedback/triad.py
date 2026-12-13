"""Three-point and two-wing example. Exact two-sided certificates, L=4 through 8.

The Newton iteration only proposes rational prices. Neither side of the
certificate depends on convergence, derivatives, or the location of a maximum.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product

import prices
import wedge


def pole(x):
    return wedge.chart((Q(x, 8),))


def target(x):
    return (Q(4),)+wedge.scale(3, pole(x))


TRIAD = (-1, 0, 1)
VECTORS = tuple(map(target, TRIAD))
SIDES = (0, 1)
DELTA = Q(36, 65)
ROUTE = ((0, 3), (0, 2), (1, 2))


def dyadic(x, k=152):
    return Q((x*(1 << k))//1, 1 << k)


def witness(p, l):
    assert min(*p, 1-sum(p)) > Q(1, 100)
    ties = (4-l//2, (8-l)//2)
    shape, amount, roots, factors = [], [], [], []
    for r, z in enumerate(wedge.B):
        g = 1-p[1-r]
        h = p[r]/g
        vector = tuple((1-h)*x+h*y for x, y in zip(target(0), target(z), strict=True))
        assert wedge.sq(vector) == 25-h*(1-h)*DELTA
        d = prices.upper_root(wedge.sq(vector), 164)
        roots.append(d)
        # Stereographic coordinates use a rounded radius in the denominator.
        u = wedge.scale(1/(d+4), vector[1:])
        shape.extend((wedge.chart(u), wedge.scale(Q(1, 5), target(-z))))
        factors.append((h, 6/((d+4)*(1+wedge.sq(u)))))
        tie = g*d+(1-g)*5
        amount.extend(tuple(tuple(tie if y < ties[r] else val for y in SIDES)
                            for val in (d, Q(5))))
    labels, book, save = {}, [], []
    for j in range(4):
        slot = []
        for y in SIDES:
            code = (j//2, y, amount[j][y])
            if code not in labels:
                labels[code] = len(book)
                book.append(code)
            slot.append(labels[code])
        save.append(tuple(slot))
    assert len(book) == l
    t = prices.Wiring(ROUTE, tuple(save), (0, 0, 1, 1), tuple(e[:2] for e in book))
    prices.assert_valid(t)
    return t, tuple(shape), tuple(book), tuple(factors)


def fee(witness_data, s, x):
    t, shape, book, _ = witness_data
    c = Q()
    for j in t.route[s]:
        for i in t.save[j]:
            p = book[i][2]
            c += wedge.dist(target(x), wedge.scale(p, shape[j]))/4
    return c


def residual(p, l):
    w = witness(p, l)
    a, m, b = [fee(w, s, x) for s, x in enumerate(TRIAD)]
    return (a-m, b-m)


def propose(l):
    p = (Q(29, 100),)*2
    h = Q(1, 2**72)
    for step in range(7):
        a, b = residual(p, l)
        if max(abs(a), abs(b)) < Q(1, 2**120):
            return p
        ax, bx = residual((p[0]+h, p[1]), l)
        ay, by = residual((p[0], p[1]+h), l)
        dx, dy, ex, ey = (ax-a)/h, (ay-a)/h, (bx-b)/h, (by-b)/h
        det = dx*ey-dy*ex
        p = dyadic(p[0]-(ey*a-dy*b)/det), dyadic(p[1]-(dx*b-ex*a)/det)
    return p


def adversary(p, l):
    tests = {(p[0], 1-sum(p), p[1]), (p[1], 1-sum(p), p[0]), (Q(1, 3),)*3}
    for j in range(3):
        tests.add(tuple(Q(i != j, 2) for i in range(3)))
    low, worst, count = Q(100), None, 0
    for t in prices.layouts(3, 4, l):
        charge = max(prices.dual(w, VECTORS, (0, 1, 2), t) for w in tests)
        count += 1
        if charge < low:
            low, worst = charge, t
    assert worst is not None
    return low, count


def direct(w, s, x):
    t, shape, book, _ = w
    panels, answers = {}, {}
    for r, z in enumerate(wedge.B):
        j = t.route[s][r]
        panels[z] = (shape[j][0],)+wedge.scale(z, shape[j][1:])
        for y0, y in enumerate(wedge.B):
            a, b, p = book[t.save[j][y0]]
            answers[z, y] = (8*wedge.B[a], wedge.anchor(9, wedge.B[b]*p))
    raw = wedge.run(wedge.poles(pole(x)), 1, panels, answers)
    assert raw.extra == fee(w, s, x)
    return raw.extra


def wings(w):
    """A polynomial certificate for every real point of either wing."""
    _, shape, book, factors = w
    for r, z in enumerate(wedge.B):
        h, scale = factors[r]
        assert Q(3, 10) < h < Q(1, 2)
        shared = sum(book[i][2] for i in w[0].save[2*r])/2
        other = sum(book[i][2] for i in w[0].save[2*(1-r)+1])/2
        base, end = (1-h)*scale*shared, h*scale*shared+Q(3, 5)*other
        # Check actual coefficients of the rational table, without ideal rotations.
        vec = wedge.plus(wedge.scale(shared, shape[2*r][1:]),
                         wedge.scale(other, shape[2*(1-r)+1][1:]))
        assert vec == wedge.plus(wedge.scale(base, pole(0)), wedge.scale(end, pole(z)))
        assert 0 < end <= 3*base
        # For x=z*q in the wing, q in [1/2,1], endpoint cost minus
        # cost at x is 384*(1-q)*(base*(1+q)-end*(1-q))/(65*(64+q^2)).
        # Clear denominators. The numerator has degree <=2. Check identity
        # on three distinct rationals. End <= 3*base proves non-negativity.
        for q in [Q(0), Q(1, 2), Q(7, 8)]:
            delta = fee(w, z+1, z)-fee(w, z+1, z*q)
            assert 65*(64+q*q)*delta == 384*(1-q)*(base*(1+q)-end*(1-q))


def check_triad():
    assert wedge.dist(target(0), target(-1)) == wedge.dist(target(0), target(1)) == DELTA
    assert wedge.dist(target(-1), target(1)) >= 2*DELTA
    data, previous = {}, Q(1)
    for l in range(4, 9):
        p = propose(l)
        w = witness(p, l)
        low, n = adversary(p, l)
        upper = max(direct(w, s, x) for s, x in enumerate(TRIAD))
        wings(w)
        assert all(direct(w, z+1, z*q) <= upper
                   for z, q in product(wedge.B, (Q(1, 2), Q(9, 13))))
        assert low <= upper < previous
        lo, hi = prices.lower_decimal(low, 30), prices.upper_decimal(upper, 30)
        assert lo <= hi < previous and hi-lo <= Q(2, 10**30)
        previous = lo
        data[str(l)] = {
            "prices": p, "incidence_patterns": n, "lower": lo, "upper": hi,
            "rational_controller_sha256": sha256(repr(w).encode("ascii")).hexdigest(),
            "raw_checks": 7
        }
    assert sum(x["incidence_patterns"] for x in data.values()) == 683
    return data


if __name__ == "__main__":
    for l, v in check_triad().items():
        print(l, v["lower"], v["upper"])
