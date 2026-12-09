#!/usr/bin/env python3
"""Independent exact Fraction enumeration; no inputs, external packages or measurements."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

SIGNS = (-1, 1)


def rows(connection, device=1, environment=1):
    """Fully labeled simulator; the deployment audit cannot see the latent fields."""
    s = connection if (device, environment) == (1, 1) else 1
    for x, y, f, u0, u1, w in product(SIGNS, repeat=6):
        a = x + u0
        b = y + f
        t = x + Q(s*(y-f)+u1, 2)
        yield (x, y, a, b, t, y+w)


def distribution(panel, ids):
    return Counter(tuple(row[i] for i in ids) for row in panel)


def mean(p, fn):
    return sum(fn(*row) for row in p)/Q(len(p))


def risk(p, sgn, weight):
    return mean(p, lambda x,y,a,b,t,r: (a+weight*(t-a)+sgn*b-(x+sgn*y))**2)


def example():
    observed = [list(rows(s)) for s in SIGNS]
    assert all(len(p) == 64 for p in observed)
    for d,e in [(0,0), (0,1), (1,0)]:
        assert Counter(rows(-1,d,e)) == Counter(rows(1,d,e))
    for ids in [(0,1), (0,2), (0,4), (1,3), (2,3,4), (0,2,3,4)]:
        assert distribution(observed[0], ids) == distribution(observed[1], ids)
    for panel in observed:
        assert distribution(panel, (1,3)) == distribution(panel, (1,5))
    assert distribution(observed[0], (2,3,4,5)) != distribution(observed[1], (2,3,4,5))
    print("Identical complete labeled controls: 3 patterns x 64 episodes.")
    print("Held alias: 2 worlds x 64 states; full report and same-axis calibration laws match.")
    total_blends = 0
    for s,p in zip(SIGNS, observed):
        v0 = mean(p, lambda x,y,a,b,t,r: (a-x)**2)
        v1 = mean(p, lambda x,y,a,b,t,r: (t-x)**2)
        vf = mean(p, lambda x,y,a,b,t,r: (b-y)**2)
        assert (v0,v1,vf) == (1,Q(3,4),1)
        delta = v0-v1
        k = mean(p, lambda x,y,a,b,t,r: (t-a)*b)
        m = mean(p, lambda x,y,a,b,t,r: (t-a)*y)
        l = mean(p, lambda x,y,a,b,t,r: (t-a)*r)
        c = mean(p, lambda x,y,a,b,t,r: (t-a)*(b-y))
        vd = mean(p, lambda x,y,a,b,t,r: (t-a)**2)
        assert (k,m,l,c,vd) == (0,Q(s,2),Q(s,2),Q(-s,2),Q(7,4))
        assert (risk(p,1,0),risk(p,-1,0)) == (2,2)
        gains = [risk(p,sgn,0)-risk(p,sgn,1) for sgn in (1,-1)]
        assert gains == [delta-2*c,delta+2*c]
        assert sorted(gains) == [Q(-3,4),Q(5,4)]
        print("s=%+d: d=%s K=%s M=E[DR]=%s C=%s full-switch gains (+,-)=(%s,%s)"
              % (s,delta,k,m,c,*gains))
        # Boundary and both strict sides at many rational rates; check by raw loss,
        # not by using the gain formula to manufacture the test risk.
        for denominator in range(1,25):
            for numerator in range(denominator+1):
                a = Q(numerator,denominator)
                blend = [risk(p,sgn,0)-risk(p,sgn,a) for sgn in (1,-1)]
                assert blend == [a*(delta+(1-a)*vd-2*sgn*c) for sgn in (1,-1)]
                assert min(blend) == a*(4-7*a)/4
                assert (min(blend) >= 0) == (a <= Q(4,7))
                total_blends += 2
        conditional = [row for row in p if row[2:4] == (0,0)]
        assert len(conditional) == 16
        assert {risk(conditional,sgn,0)-risk(conditional,sgn,1) for sgn in SIGNS} == {Q(7,4),Q(-9,4)}
    print("Marginally identical R=Y+W vs reusing B=Y+F: E[DR]=+/-1/2 vs 0.")
    print("Exact old-prefix A=B=0: 16 rows/world, opposite signed gains 7/4 and -9/4.")
    print("%d exact blend-gain checks; maximum safe common full-information-free blend is 4/7." % total_blends)


if __name__ == '__main__':
    example()
