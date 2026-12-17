from fractions import Fraction as F
from itertools import combinations, product


def conj(z):
    return z[0], -z[1]


def mul(z, w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c


def power(z):
    return sum(v*v for v in z)


def phasor(a):
    return (1-a*a)/(1+a*a), 2*a/(1+a*a)


def direct_score(p,t):
    a,b = mul(phasor(p), conj(phasor(t)))
    return (power((a,b+1))-power((a,b-1)))/4


def exact_labels():
    checks = 0
    for p,t in product((F(k,24) for k in range(-12,13)), repeat=2):
        d = direct_score(p,t)
        assert power(phasor(p)) == power(phasor(t)) == 1
        assert d == (2*(p-t)*(1+p*t))/((1+p*p)*(1+t*t))
        assert (d > 0) == (p > t) and (d < 0) == (p < t)
        assert abs(d) >= F(24,25)*abs(p-t)
        checks += 1
    p = (-F(1,2), F(0), F(1,2))
    t = (-F(1,4), F(1,4))
    guard = F(1,16)
    assert all(abs(x-y)>guard for x,y in product(p,t))
    assert [direct_score(x,y) for x,y in product(p,t)] == [
        -F(36,85), -F(84,85), F(8,17), -F(8,17), F(84,85), F(36,85)]
    print("physical rational phasor pairs:", checks, "; six exact scores: -36/85 -84/85 +8/17 -8/17 +84/85 +36/85")


def chromatic(n, edges):
    for cap in range(1,n+1):
        c = [None]*n
        def extend(i):
            if i == n:
                return True
            for g in range(cap):
                if all((j,i) not in edges or c[j] != g for j in range(i)):
                    c[i] = g
                    if extend(i+1):
                        return True
            return False
        if extend(0):
            return cap
    raise AssertionError("nonempty graph")


def longest(n, edges):
    levels = [1]*n
    for j in range(n):
        levels[j] = 1 + max((levels[i] for i in range(j) if (i,j) in edges), default=0)
    return max(levels)


def menu_checks():
    checks = 0
    for n in range(1,6):
        # (end index of entire safe prefix, begin index of entire safe suffix)
        possible = [(a,b) for a in range(n) for b in range(a+1,n)]
        for subset in range(1<<len(possible)):
            edges = {(i,j) for k,(a,b) in enumerate(possible) if (subset>>k)&1
                     for i in range(a+1) for j in range(b,n)}
            assert all((i,k) in edges for i,j in edges for jj,k in edges if jj==j)
            assert longest(n,edges) == chromatic(n,edges)
            checks += 1
    path = {(0,1),(1,2)}
    assert longest(3,path)==3 and chromatic(3,path)==2
    print("complete guard-menu cases:",checks,"; hole counterexample ordered path length 3 but 2 feature values")


def cell_certifies(n, pairs, mask):
    # Each available word ranks cut r left of cut r+1, no artificial missing guards.
    # Require the same word with opposite answers at both endpoints.
    for i,j in pairs:
        if not any((mask >> (i*(n-1)+r))&1 and (mask >> (j*(n-1)+r))&1
                   for r in range(i,j)):
            return False
    return True


def direct_count(n):
    k=n.bit_length()-1
    return n*k+2*(n-(1<<k))


def min_panel_checks():
    for n in range(2,6):
        pairs = list(combinations(range(n),2))
        tested = 1 << (n*(n-1))
        m = min(mask.bit_count() for mask in range(tested) if cell_certifies(n,pairs,mask))
        assert m == direct_count(n)
        print(f"{n} frozen captures: {tested} score subsets, exact minimum {m}; full table {n*(n-1)}")


def scheduled_panel(lo,hi):
    # Adjacent gaps all have one allowed threshold word. Word is the cut
    # between cut and cut+1. Every internal node is a both-sided comparison.
    if lo==hi:
        return []
    cut=(lo+hi)//2
    return [(row,cut) for row in range(lo,hi+1)] + scheduled_panel(lo,cut) + scheduled_panel(cut+1,hi)


def schedule_checks():
    for n in range(1,97):
        panel=scheduled_panel(0,n-1)
        assert len(set(panel))==len(panel)==direct_count(n)
        assert len({r for _,r in panel})==n-1
        byrow=[{r for a,r in panel if a==i} for i in range(n)]
        assert all(any(i<=r<j for r in byrow[i]&byrow[j]) for i,j in combinations(range(n),2))
    p=scheduled_panel(0,2)
    assert len(p)==5
    print("balanced lawful comparison schedules:",96,"; m=3 requires five typed answers and two words")
    print("synthetic mathematical replay only; actual native receipt and frozen-host behavior untested")


if __name__=="__main__":
    exact_labels()
    menu_checks()
    min_panel_checks()
    schedule_checks()
