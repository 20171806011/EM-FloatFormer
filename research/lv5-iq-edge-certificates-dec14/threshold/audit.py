"""Independent fixed-gain ambiguity audit. Standard library only. No LP solver."""
from fractions import Fraction as F
from itertools import combinations
from math import floor
if not __debug__:
    raise RuntimeError("Do not disable assertions")


def profiles(R, s):
    """Occupancies in doubled ticks (s is an integer or half-integer)."""
    t = int(s*2)
    assert t == 2*s
    return {e: tuple(max(0, min(2*e, (i+1)*2*R)-max(t, i*2*R)) for i in range(3))
            for e in range(floor(s)+1, 3*R+1)}


def costs(xs, g, h, c):
    # Maximal b_i-b_j consistent with all observed rows and calibration;
    # scaled by 2. Anchor-bound and width constraints are all captured by c.
    return {(i,j): min([2*c] + [2*h + g*(v-u) for u,v in zip(x,y,strict=True)])
            for i, x in xs.items() for j, y in xs.items()}


def joint(es, mat):
    """Generic difference constraints, negative-cycle test by elimination."""
    rows = [[mat[i,j] for j in es] for i in es]
    n = len(rows)
    for k in range(n):
        for i in range(n):
            if rows[i][k] + rows[k][i] < 0:
                return False
            for j in range(n):
                if rows[i][k] + rows[k][j] < rows[i][j]:
                    rows[i][j] = rows[i][k] + rows[k][j]
    return True


def chain(es, mat, c):
    """Maximum chain of required nonnegative pedestal drops."""
    d = {}
    for i in es:
        d[i] = max((d[j] + max(0, -mat[i,j]) for j in d), default=0)
    return max(d.values()) <= 2*c


def bits(n):
    return (n-1).bit_length()


def questions(es, actual):
    left, right, n = 0, len(es), 0
    while right-left > 1:
        mid = (left+right)//2
        if actual <= es[mid-1]:       # separate, noiseless comparison
            right = mid
        else:
            left = mid
        n += 1
    assert es[left] == actual
    return n


def predicted(g, h, c):
    return 1+min(2*((h+c)//g), (2*h+c)//g)


def attainment(R, g, h, c, xs):
    """Direct common observation. Evaluate physical rows, not the cost matrix."""
    K = predicted(g,h,c)
    u, v = (K-1)//2, K//2
    left, right = max(0,u*g-h), max(0,v*g-h)
    assert right+left <= c <= h
    # Seam at 2R. Use doubled physical levels: true center = g*x + 2*b.
    base = xs[2*R]
    reads = (g*base[0]+left-right, g*base[1]-h, g*base[2]+h)
    anchors = (left-right, left-right+2*R*g)
    support = tuple(range(2*R-u, 2*R+v+1))
    for e in support:
        b = max(0,(2*R-e)*g-h) - max(0,(e-2*R)*g-h)
        assert -right <= b <= left
        # One realization of c: width c, both doubled anchor radii c.
        assert abs(2*b-anchors[0]) <= c
        assert abs(2*b+2*R*g-anchors[1]) <= c
        assert all(abs(z-g*x-2*b) <= h for z,x in zip(reads, xs[e], strict=True))
    assert max(questions(support, e) for e in support) == bits(K)
    return support


def small():
    total = ok = nonpair = tests = extra = 0
    for R in [2,3,4]:
        g = 4
        for half in range(2*R):
            xs = profiles(R, F(half,2))
            E = tuple(xs)
            for h in range(g*R):
                for c in range(min(h,g*R-h-1)+1):
                    if R == 4 and (h,c) not in {(0,0),(2,2),(4,4),(6,6),(7,7),(9,3),(12,3)}:
                        continue
                    tests += 1
                    m = costs(xs,g,h,c)
                    pairs = {(i,j): m[i,j]+m[j,i] >= 0 for i,j in combinations(E,2)}
                    best = 0
                    for n in range(1, len(E)+1):
                        for es in combinations(E,n):
                            total += 1
                            # Two-cycles already disprove a joint solution.
                            if not all(pairs[t] for t in combinations(es,2)):
                                continue
                            raw = joint(es,m)
                            assert raw == chain(es,m,c)
                            if not raw:
                                nonpair += 1
                                continue
                            ok += 1
                            best = max(best,n)
                    assert best == predicted(g,h,c)
                    assert joint(attainment(R,g,h,c,xs),m)
                    extra += bits(2*((h+c)//g)+1) > bits(best)
    print("fixed-gain designs",tests,"subsets",total,"feasible",ok)
    print("pairwise feasible but no common observation",nonpair)
    print("designs where diameter+1 overstates minimax bits",extra)
    assert nonpair and extra


def chains_broad():
    total = feasible = bad = 0
    for R in [2,3,4]:
        for s in [0, F(1,2), F(2*R-1,2)]:
            xs = profiles(R,s)
            for h,c in [(2*R,2*R), (3*R,R), (4*R,0), (2*R+1,2*R)]:
                mat = costs(xs,4,h,c)
                for n in range(1,len(xs)+1):
                    for es in combinations(xs,n):
                        total += 1
                        expected = joint(es,mat)
                        assert expected == chain(es,mat,c)
                        feasible += expected
                        bad += not expected
    assert bad and feasible
    print("separate broad-regime chain checks",total,"feasible",feasible,"failed",bad)


def large():
    R = 128
    n = 0
    for half in range(2*R):
        xs = profiles(R,F(half,2))
        for g,h,c in [(2,1,1),(1,1,1),(4,17,6),(5,45,45),(10,87,0),
                      (3,340,42),(7,114,110),(32,0,0)]:
            assert h+c < R*g
            es = attainment(R,g,h,c,xs)
            assert len({tuple(e <= t for t in es[:-1]) for e in es}) == len(es)
            n += 1
    xs = {e:x for e,x in profiles(128,0).items() if e in [127,128,129]}
    m = costs(xs,2,1,1)
    assert all(joint(es,m) for es in combinations(xs,2))
    assert not joint(tuple(xs),m)
    assert not chain(tuple(xs),m,1)
    print("R=128 attained cardinalities, adaptive comparison trees",n)
    print("127/128/129: all three pairs feasible, triple infeasible")
    print("PASS")


if __name__ == "__main__":
    small()
    chains_broad()
    large()
