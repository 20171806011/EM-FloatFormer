"""Exact multiplicative weights and a digital compiler for a fixed discrete layout.

Training needs only weighted sums, dyadic rounding and rational comparisons.
Run-time commands are decoded from integers indexed by persistent names.
"""
from fractions import Fraction as Q
from math import gcd
from typing import NamedTuple

from prices import upper_root, assert_valid, dual
from wedge import sq, dot, scale, plus, chart


class Variables(NamedTuple):
    point: tuple
    radius: tuple


class Solved(NamedTuple):
    table: Variables
    lower: Q
    upper: Q
    best_step_lower: Q
    observed_weights: int
    length: int


def capacity(v, j):
    i, k = j
    return (v[i]+v[k])/2


def costs(lifts, rows, t, v):
    """Evaluate the legal cone point. The half circuit keeps its muted lane."""
    for j, x in enumerate(v.point):
        g = capacity(v.radius, t.save[j])
        assert sq(x) <= g*g and 0 <= g <= 5
    assert all(0 <= p <= 5 for p in v.radius)
    y = []
    for u, row in zip(lifts, rows, strict=True):
        d = sq(u)
        for j in t.route[row]:
            a, b = t.save[j]
            adjust = (v.radius[a]**2+v.radius[b]**2)/4-dot(u, v.point[j])
            d += adjust/2 if t.half else adjust
        assert 0 <= d <= 100
        y.append(d)
    return tuple(y)


def oracle(k, weights, lifts, rows, t):
    """A lower quote and a feasible primal response, both exactly rational."""
    assert_valid(t)
    n = len(lifts[0])
    G = [[Q() for _ in range(n)] for _ in t.roles]
    g = [Q() for _ in t.roles]
    baseline = Q()
    for y, row, w in zip(lifts, rows, weights, strict=True):
        baseline += w*sq(y)
        for j in t.route[row]:
            g[j] += w/2
            G[j] = plus(G[j], scale(w/2, y))
    assert sum(g) == 1
    A = []
    for mass, v in zip(g, G, strict=True):
        length = mass*upper_root(sq(v)/mass**2, k) if mass else Q()
        assert length**2 >= sq(v) and 4*mass <= length <= 5*mass
        A.append(length)
    B, Z = [Q() for _ in t.label], [Q() for _ in t.label]
    for j, pair in enumerate(t.save):
        for l in pair:
            B[l] += A[j]/2
            Z[l] += g[j]/2
    assert sum(Z) == 1
    p = tuple(u/v if v else Q() for u, v in zip(B, Z, strict=True))
    gamma = [capacity(p, pair) for pair in t.save]
    X = tuple(scale(a/b if b else Q(), v) for a, b, v in zip(gamma, A, G, strict=True))
    table = Variables(X, p)
    gain = dot(B, p)
    quote = baseline-(gain/2 if t.half else gain)
    value = costs(lifts, rows, t, table)
    deviation = dot(weights, value)-quote
    check = sum((a*b-dot(x, v) for a, b, x, v in zip(gamma, A, X, G, strict=True)), Q())
    assert deviation == (check if t.half else 2*check)
    assert 0 <= deviation <= Q(20, 2**k)
    assert quote == dual(weights, lifts, rows, t, bits=k, conditional=True)
    return table, value, quote


def train(k, lifts, rows, t, rounds=None):
    """Return the proven fixed-step pair and an additional early stopping bound."""
    n = len(rows)
    T = n.bit_length()*4**k if rounds is None else rounds
    assert n and T > 0
    pot = (1,)*n
    counts = {}
    cache = {}
    for _ in range(T):
        if pot not in cache:
            w = tuple(Q(x, sum(pot)) for x in pot)
            cache[pot] = oracle(k, w, lifts, rows, t)
        counts[pot] = counts.get(pot, 0)+1
        _, value, _ = cache[pot]
        m = tuple(v*(4**k+(-((-c*2**k)//100))) for v, c in zip(pot, value, strict=True))
        factor = gcd(*m)
        pot = tuple(x//factor for x in m)
    # Exact average without storing the whole trajectory.
    P = [[Q() for _ in lifts[0]] for _ in t.roles]
    R = [Q() for _ in t.label]
    lower = Q()
    for pos, count in counts.items():
        tab, _, credit = cache[pos]
        for j, u in enumerate(tab.point):
            P[j] = plus(P[j], scale(Q(count, T), u))
        R = plus(R, scale(Q(count, T), tab.radius))
        lower += Q(count, T)*credit
    v = Variables(tuple(P), R)
    upper = max(costs(lifts, rows, t, v))
    strongest = max(cell[2] for cell in cache.values())
    assert lower <= strongest <= upper
    if rounds is None:
        assert upper <= lower+Q(320, 2**k)
    return Solved(v, lower, upper, strongest, len(cache), T)


def stereographic_floor(n, a, d):
    """floor(n*a/(1+sqrt(d))) exactly, including negative coordinates."""
    def valid(m):
        b = n*a-m
        if m >= 0:
            return b >= 0 and b*b >= m*m*d
        return b >= 0 or b*b <= m*m*d

    lo, hi = -n, n+1
    assert d >= 0 and valid(lo) and not valid(hi)
    while lo+1 < hi:
        t = (lo+hi)//2
        if valid(t):
            lo = t
        else:
            hi = t
    assert valid(lo) and not valid(lo+1)
    return lo


class Digits(NamedTuple):
    k: int
    hand: tuple
    direction: tuple
    save: tuple
    first: tuple
    second: tuple


def encode(k, t, v):
    d = len(v.point[0])-1
    n = 1 << (k+d.bit_length())
    out = []
    for j, x in enumerate(v.point):
        c = capacity(v.radius, t.save[j])
        q = scale(Q(2*t.roles[j]-1)/c if c else Q(), x[1:])
        out.append(tuple(stereographic_floor(n, a, 1-sq(q)) for a in q))
    if t.half:
        hand = tuple((len(out), j) for j, _ in t.route)
        save = ((1, 2),)*len(out)+((0, 0),)
        out.append((0,)*d)
        z = (0, 1, 1)
        y = (0, (-v.radius[0]*(1 << k))//1, (v.radius[0]*(1 << k))//1)
    else:
        hand, save = t.route, t.save
        z = tuple(e for e, _ in t.label)
        y = tuple((val*(2*b-1)*(1 << k))//1
                  for val, (_, b) in zip(v.radius, t.label, strict=True))
    code = Digits(k, hand, tuple(out), save, z, y)
    assert all(isinstance(i, int) and abs(i) <= n for row in code.direction for i in row)
    assert all(isinstance(i, int) and abs(i) <= 5*(1 << k) for i in code.second)
    return code


def execution(code, m):
    panels, answers = {}, {}
    d = len(code.direction[0])
    n = 1 << (code.k+d.bit_length())
    for z in (-1, 1):
        j = code.hand[m][z > 0]
        panels[z] = chart(tuple(Q(a, n) for a in code.direction[j]))
        for y in (-1, 1):
            l = code.save[j][y > 0]
            answers[z, y] = (8*(2*code.first[l]-1), Q(code.second[l], 1 << code.k))
    return panels, answers
