"""Exact tests of the new geometric criterion and same-marginal separation.
Uses Fraction arithmetic only. No files or network. Run python3 -B physical.py.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

SIGNS = (-1, 1)


def step(x, y, b):
    # X_i = x_i / lambda^(n-i), likewise Y_i.
    # Thus the algebraic multiplier cancels in the normalized coordinates.
    assert len(x) == len(y) >= 2
    return (x[1:] + ((x[0]+b)/2,),
            (b*y[1],) + y[2:] + ((y[0]+1)/2,))


def formula(seq, n):
    # Independent chunk formula in reverse time, vs forward two-ring dynamics.
    x = y = Q(0)
    for j in range(len(seq) % n, len(seq), n):
        x = (x + seq[j])/2
        y = seq[j+n-1]*(1+y)/2
    return x, y


def ring(n):
    assert n >= 2
    z = (Q(0),)*n
    layer = {(): (z, z)}
    count = checks = 0
    for t in range(2*n+1):
        count += len(layer)
        a, b = Counter(), Counter()
        for w, (x, y) in layer.items():
            u, v = x[0], y[0]
            a[u] += 1
            b[v] += 1
            assert (u, v) == formula(w, n)
            assert max(map(abs, x+y)) < 1
            if t < n:
                assert u == v == 0
            else:
                assert w[-n]*u > 0 and w[-1]*v > 0
        assert a == b and sum(a.values()) == 2**t
        if t == n:
            for u, v in combinations(layer, 2):
                k = next(i for i in range(n) if u[i] != v[i])
                xu, yu = layer[u]
                xv, yv = layer[v]
                for _ in range(k):
                    xu, yu = step(xu, yu, 1)
                    xv, yv = step(xv, yv, 1)
                assert xu[0]*xv[0] == Q(-1, 4)
                assert xu[0]*u[k] > 0 and xv[0]*v[k] > 0
                checks += 1
        if t != 2*n:
            layer = {w+(s,): step(x,y,s) for w,(x,y) in layer.items() for s in SIGNS}
    m = 2**n
    assert checks == m*(m-1)//2
    print('rings', n, 'histories', count, 'multisets', 2*n+1,
          'distinct_pairs_split', checks, 'reference/current_names', m, 2)
    return count, checks


def maps(x, letters):
    for s in letters:
        x = (1+s*x)/2
    return x


def reflection():
    # A signed affine pullback, not the two increasing dyadic branches.
    # Independent cardinality proof: box certificate + four history clique.
    theta = Q(2, 5)
    points = (Q(), Q(1, 5), theta, Q(3, 5), Q(1))
    pieces = tuple(zip(points, points[1:]))
    assert points[0] == 0 and points[-1] == 1
    # Each interval is assigned both A or both B modes. Images may share endpoints.
    wiring = []
    for lo, hi in pieces:
        assert hi <= theta or lo >= theta
        row = []
        for sign in SIGNS:
            a, b = sorted(maps(x, (sign,)) for x in (lo, hi))
            row.append(next(k for k, (l, r) in enumerate(pieces) if l <= a <= b <= r))
        wiring.append(tuple(row))
    assert wiring == [(2, 2), (1, 3), (1, 3), (0, 3)]
    witnesses = tuple(next((w, maps(Q(),w)) for w in product(SIGNS,repeat=4)
                           if lo < maps(Q(),w) < hi) for lo, hi in pieces)
    gap = Q(1)
    for (_, x), (_, y) in combinations(witnesses, 2):
        best = max(min(a, b) for k in range(4) for w in product(SIGNS, repeat=k)
                   for u,v in [(maps(x,w), maps(y,w))]
                   for a,b in [(theta-min(u,v), max(u,v)-theta)])
        assert best > 0
        gap = min(gap,best)
    print('reflection', 'writer', wiring, 'witnesses', [str(v) for _, v in witnesses],
          'minimum_split_margin', gap, 'exact m=4 K=4 L=4 when e<', Q(3,256)*gap)
    # Recover all signed support endpoints from a finite seed/periodic dictionary
    # (the angle itself is not part of the writer state).
    cells = {r*point for point in points for r in SIGNS}
    recovered = set()
    for k in range(5):
        for u in product(SIGNS, repeat=k):
            recovered.update({s*maps(Q(),u) for s in SIGNS})
            for l in range(1,5-k):
                for c in product(SIGNS, repeat=l):
                    b = maps(Q(), c)
                    a = maps(Q(1),c)-b
                    x = b/(1-a)
                    assert maps(x,c) == x
                    recovered.update({s*maps(x,u) for s in SIGNS})
    assert cells <= recovered
    print('reflection endpoints', len(cells), 'all obtained by seed or loop length <= 4')


if __name__ == '__main__':
    counts = [ring(n) for n in range(2,8)]
    print('totals', *map(sum,zip(*counts)))
    reflection()
    print('PASS: exact finite physical checks only')

