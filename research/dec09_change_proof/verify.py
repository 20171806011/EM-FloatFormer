#!/usr/bin/env python3
"""Independent exact finite-panel audit; Python standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb


def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def analytic(m, g, q):
    lo = (m-1)//2-g
    hi = m-lo
    den = C(m, q)
    plus = [C(hi, j)*C(lo, q-j) for j in range(q+1)]
    minus = plus[::-1]
    assert sum(plus) == sum(minus) == den
    risk = F(sum((2 if 2*j < q else 1 if 2*j == q else 0)*p
                 for j,p in enumerate(plus)), 2*den)
    coverage = F(sum(p for j,p in enumerate(plus) if j > lo), den)
    # Bayes check by comparing the hypergeometric masses without using cutoff.
    assert risk == F(sum(min(a,b) for a,b in zip(plus,minus)), 2*den)
    return risk, coverage


def allowed_populations(m, k):
    return tuple(sum(1<<i for i in pos) for pos in combinations(range(m), k))


def exact_adaptive_bayes(m, g, q):
    """Search every next index at every decision node, no hypergeometric input."""
    lo = (m-1)//2-g
    hi = m-lo
    above = allowed_populations(m,hi)
    below = allowed_populations(m,lo)
    assert len(above) == len(below)
    den = len(above) + len(below)

    @lru_cache(None)
    def walk(plus, minus, avail, left):
        if min(len(plus),len(minus)) == 0:
            return 0, len(plus)+len(minus)
        if left == 0:
            return min(len(plus),len(minus)), 0
        least_error = len(plus)+len(minus)
        best_coverage = 0
        for i in range(m):
            b = 1<<i
            if b & avail:
                p0 = tuple(x for x in plus if not x & b)
                p1 = tuple(x for x in plus if x & b)
                m0 = tuple(x for x in minus if not x & b)
                m1 = tuple(x for x in minus if x & b)
                e0,c0 = walk(p0,m0,avail-b,left-1)
                e1,c1 = walk(p1,m1,avail-b,left-1)
                least_error = min(least_error,e0+e1)
                best_coverage = max(best_coverage,c0+c1)
        return least_error,best_coverage

    error,covered = walk(above,below,(1<<m)-1,q)
    return F(error,den),F(covered,den)


def uniform_policy_replay(m, g, q):
    """Replay all index subsets for each admissible positive count."""
    lo = (m-1)//2-g
    hi = m-lo
    ta = list(combinations(range(m),q))
    worst_error = F(0)
    worst_coverage = F(1)
    for k in range(m+1):
        if lo < k < hi:
            continue
        is_keep = k >= hi
        err = cov = 0
        for audited in ta:
            # Chosen canonical placement; distribution is permutation-invariant.
            j = sum(i < k for i in audited)
            err += 1 if 2*j == q else 2*((2*j > q) != is_keep)
            cov += (j > lo) if is_keep else (q-j > lo)
        worst_error = max(worst_error,F(err,2*len(ta)))
        worst_coverage = min(worst_coverage,F(cov,len(ta)))
    return worst_error, worst_coverage


def main():
    gate_cases = gap_cases = cache_fixtures = adaptive_cases = replay_cases = 0
    for a, v, m in product(range(1,7), range(-12,13), range(11)):
        attainable = {a+v+2*k-m for k in range(m+1)}
        expected = 1 if a+v-m >= 0 else -1 if a+v+m < 0 else 0
        actual = 1 if min(attainable) >= 0 else -1 if max(attainable) < 0 else 0
        assert actual == expected
        gate_cases += 1
    for m in range(1,12):
        for lo,hi in combinations(range(m+1),2):
            for q in range(m+1):
                lower=set(range(max(0,q-(m-lo)),min(q,lo)+1))
                upper=set(range(max(0,q-(m-hi)),min(q,hi)+1))
                assert bool(lower & upper) == (q <= m-(hi-lo))
                gap_cases += 1
    for B in range(1,5):
        for G in range(1,4):
            sigs = set()
            for weights in product(range(2,2*B+1,2), repeat=G):
                sigs.add(tuple(a+v>=0 for a in weights for v in range(-2*B,2*B+1,2)))
            assert len(sigs)==B**G
            cache_fixtures += 1
    for m in (1,3,5,7,9,11):
        for g in range((m+1)//2):
            for q in range(m+1):
                a=analytic(m,g,q)
                assert uniform_policy_replay(m,g,q)==a
                replay_cases += 1
                if m <= 7:
                    assert exact_adaptive_bayes(m,g,q)==a
                    adaptive_cases += 1
                assert (a[0]==0)==(q>=m-2*g)
                assert (a[1]==0)==(q<=(m-1)//2-g)
                assert (a[1]==1)==(q>=m-2*g)
                if q>0 and q%2==0:
                    assert a[0] == analytic(m,g,q-1)[0]
    for m in range(1,202,2):
        m101=analytic(m,0,m-1)
        assert m101==(F(m+1,4*m), F(m-1,2*m))
    print(f"{gate_cases} exact robust receipt cases, {gap_cases} support-gap query cases, {cache_fixtures} old-cache signature families")
    print(f"{adaptive_cases} complete adaptive decision-tree optima; {replay_cases} exact all-subset worst-case replays")
    r100,c100=analytic(101,0,100)
    assert (r100,c100)==(F(51,202),F(50,101))
    print(f"m=101 no margin beyond sign, q=100: forced minimax {r100}; zero-wrong guaranteed coverage {c100}")
    print("m=101 | promised score margin | first q for any guaranteed coverage | first q for forced error <= 1/20 | q for zero error")
    for g in (0,1,5,10,20,50):
        rows=[analytic(101,g,q) for q in range(102)]
        print(f"101 | {2*g+1} | {next(q for q,(_,c) in enumerate(rows) if c>0)} | "
              f"{next(q for q,(r,_) in enumerate(rows) if r<=F(1,20))} | "
              f"{next(q for q,(r,_) in enumerate(rows) if r==0)}")
    print("all checks passed; synthetic panel only, no model or recording run")


if __name__ == "__main__":
    main()
