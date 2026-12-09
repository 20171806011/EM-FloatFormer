"""Exact finite geometry/algebra regression. Not empirical Gaussian inference."""
from fractions import Fraction as F
from itertools import product

def sign(x): return 1 if x >= 0 else -1

def turn(p):
    x,y = p
    return -y,x

def sensor(p,q):
    c,s = p
    return (c,s) if q == 0 else (s,-c)

def on_circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)

def magnitude_regression():
    points = [on_circle(F(i,16)) for i in range(17)]
    points += [(-p[0],p[1]) for p in points]
    cases = 0
    for (a,b),(a1,b1) in product(points,repeat=2):
        gap = abs(a*a-a1*a1)
        v = (b-b1)**2
        assert v <= gap <= 2*abs(a-a1)
        assert v*b*b <= gap*gap
        cases += 1
    return cases

def rolling_regression():
    quadrant = [(F(1),F(0)),(F(4,5),F(3,5)),(F(3,5),F(4,5))]
    circle = []
    for _ in range(4):
        circle.extend(quadrant)
        quadrant = [turn(p) for p in quadrant]
    n = len(circle)
    assert n == 12
    for p in circle:
        c,s=p
        assert c*c+s*s == 1
        label = sign(c)*sign(s)
        for q in range(2):
            mu,t=sensor(p,q)
            guess=(label if q == 0 else -label)*sign(mu)*abs(t)
            assert guess == t
    windows = []
    pairs = []
    for i,p in enumerate(circle):
        idxs = tuple((i+d)%n for d in (-1,0,1))
        windows.append(idxs)
        for q in range(2):
            expected,t0 = sensor(p,q)
            if not all(sensor(circle[j],q)[1]*sign(t0) >= F(3,5) for j in idxs):
                continue
            mir = tuple(((6*q)-j)%n for j in idxs)
            assert not set(idxs)&set(mir)
            assert all(sensor(circle[j],q) == (sensor(circle[k],q)[0],
                                                 -sensor(circle[k],q)[1])
                       for j,k in zip(idxs,mir))
            assert all(abs(sensor(circle[j],q)[0]-expected)<=F(3,5) for j in idxs+mir)
            pairs.append((i,q,idxs,mir))
    assert len({p[0] for p in pairs}) == n

    for bits in product((0,1),repeat=n):
        counts=[sum(bits[j] for j in w) for w in windows]
        assert all(abs(counts[i]-counts[(i+1)%n])<=1 for i in range(n))
        mixed = {i for i,c in enumerate(counts) if c in (1,2)}
        if not mixed:
            assert all(c==counts[0] for c in counts)
        chosen = next(pair for pair in pairs if pair[0] in mixed) if mixed else pairs[0]
        _,_,a,b = chosen
        assert any(any(bits[i]==m for i in a) and any(bits[i]==m for i in b)
                   for m in (0,1))
        # Independent direct conflict search over all legal local rectangles:
        assert any(set(bits[i] for i in w)&set(bits[i] for i in z)
                   for _,_,w,z in pairs)
    return len(pairs), 2**n

def fold_regression():
    # Rational sampled geometric analogues of the continuous fold intervals.
    cases = 0
    for K in (1,2,4,7):
        for power in range(1,20):
            r=F(1,2**power)
            delta=r/(16*(K+1))
            ends=[(on_circle((2*j+1)*delta),on_circle((2*j+2)*delta)) for j in range(K+1)]
            for pair in ends:
                for c,s in pair:
                    assert 1-r*r/8 <= c <= 1 and s>0
                assert pair[1][1]-pair[0][1]>=delta
            assert all(ends[j+1][0][1]-ends[j][1][1]>=delta for j in range(K))
            cases += 1
    return cases

if __name__=="__main__":
    valid,encoders=rolling_regression()
    print("Exact physical circle, own-quadrature parity, and local reflection pairs:",valid)
    print("All deterministic 1-bit banks on finite circle, matched-window obstruction:",encoders)
    print("Exact squared-magnitude perturbation tests:",magnitude_regression())
    print("Exact near-fold separated-window geometry tests:",fold_regression())
    print("No RF or Monte Carlo; finite algebra/geometry replay, not continuum risk enumeration.")
