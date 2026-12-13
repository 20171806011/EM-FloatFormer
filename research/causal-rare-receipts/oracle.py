"""Independent exact audit: unaffected fair bit, tag resampling, and wait/exit DP."""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import json

HALF, QUARTER = F(1, 2), F(1, 4)

def physical(n, E, rho):
    # Generate the channel conditionally on the unchanged input bit.
    # Each endpoint sees the same number d of available slots.
    deg = [sum(i in e for e in E) for i in range(n)]
    d = max(1, max(deg))
    slots = list(E) + [(i,) for i in range(n) for _ in range(d-deg[i])]
    L = 2*len(slots)
    joint, informed = [], []
    for h in range(n):
        tags = [[F(0), F(0)] for _ in range(L)]
        for y in (0, 1):
            for j, slot in enumerate(slots):
                if h in slot:
                    tags[2*j + (y ^ slot.index(h))][y] += HALF*(1-rho)/d
            for r in range(L):
                tags[r][y] += HALF*rho/L
            assert sum(row[y] for row in tags) == HALF
        if rho:
            assert all(a > 0 and b > 0 for a, b in tags)
        joint.append(tags)
        informed.append(sum(a*b/(a+b) for a, b in tags if a+b))
    assert len(set(informed)) == 1
    return d, L, joint, informed[0]

def direct(n, joint, informed, mask):
    # A uniform prior lower bound for the worst individual excess.
    # When its optimizing table equalizes the group, it also attains it.
    rows = [joint[i] for i in range(n) if mask >> i & 1]
    report = []
    for tag in zip(*rows):
        m0, m1 = map(sum, zip(*tag))
        report.append(m1/(m0+m1) if m0+m1 else HALF)
    risks = [sum(a*f*f + b*(1-f)*(1-f) for (a,b), f in zip(r, report))
             - informed for r in rows]
    lower, upper = sum(risks)/len(rows), max(risks)
    assert lower >= 0
    return lower, upper

def cover(n, legal):
    # Enumerate admissible partitions, no ceil or chromatic formula used.
    @lru_cache(None)
    def dp(left):
        if left == 0:
            return 0
        first = left & -left
        return 1 + min(dp(left ^ block) for block in legal
                       if block & first and block & left == block)
    return dp((1 << n)-1)

def exact(n, m, d, L, rho, r):
    # r-regular induced subgraph on m vertices
    w, v = (1-rho)/(2*d) + rho/L, rho/L
    s = (1-rho)/(4*d*w)
    U = 2*d*w*s*s
    beta = (m-1)*v/(w+(m-1)*v)
    assert 1 <= m <= n
    return U*(F(r,d)+(1-F(r,d))*beta)

def complete_audit():
    stats, examples = Counter(), []
    for n in range(2, 9):
        E = tuple(combinations(range(n), 2))
        for rho in (F(0), F(1, 20), F(1, 3), F(3, 4)):
            d, L, raw, informed = physical(n, E, rho)
            by_size, values = {}, {}
            for mask in range(1,1 << n):
                m = mask.bit_count()
                lo, hi = direct(n, raw, informed, mask)
                assert lo == hi == exact(n, m, d, L, rho, m-1)
                by_size[m] = values[mask] = lo
                # Pure buy/stop and mixed envelope over all nonnegative c.
                # For each interval, the optimum is the lower affine branch.
                U = QUARTER-informed
                assert 0 <= lo <= U and by_size[m] == hi
                for price in {F(0), (U-lo)/2, U-lo, U, U+1}:
                    literal = min(QUARTER, price+informed+lo) - min(QUARTER, price+informed)
                    assert literal == min(lo, max(0, U-price))
                stats["equalizer_cells"] += 1
            assert by_size[1] == 0 and by_size[n] == QUARTER-informed
            assert by_size[n]/by_size[2] == (n-1)*(1-rho+4*rho/n)/(1+rho)
            for m in range(1,n+1):
                thresholds = [by_size[m]]
                if m < n:
                    assert by_size[m] < by_size[m+1]
                    thresholds.append((by_size[m]+by_size[m+1])/2)
                for eps in thresholds:
                    legal = [mask for mask, v in values.items() if v <= eps]
                    assert cover(n, legal) == (n+m-1)//m
                    stats["independent_partition_tests"] += 1
            stats["models"] += 1
            if n == 8:
                examples.append({"n":n, "rho":str(rho),
                                 "diameters":[str(by_size[j]) for j in range(1,n+1)],
                                 "ratio":str(by_size[n]/by_size[2]),
                                 "names_at_pair_tolerance":cover(n,[mask for mask, v in values.items()
                                                                  if v <= by_size[2]])})
    return {"totals":stats, "examples":examples}

def brute_color(n, E, cap):
    for k in range(1,n+1):
        for f in product(range(k),repeat=n):
            if all(f[i] != f[j] for i,j in E) and max(Counter(f).values()) <= cap:
                return k
    raise AssertionError

def graph_audit():
    stats, sample = Counter(), None
    for n in range(2,6):
        all_edges = tuple(combinations(range(n),2))
        cases = (tuple(e for j,e in enumerate(all_edges) if b >> j & 1)
                 for b in range(1 << len(all_edges))) if n <= 4 else [
                     ((0,1),(1,2),(2,3),(0,3),(3,4)), ((0,1),(1,2),(2,3),(3,4),(0,4))]
        for E in cases:
            d = max(1, max(sum(i in e for e in E) for i in range(n)))
            rho = F(1,4*d)
            d,L,raw,informed = physical(n, E, rho)
            w = (1-rho)/(2*d) + rho/L
            s = (1-rho)/(4*d*w)
            U = QUARTER-informed
            assert U == 2*d*w*s*s
            edge_floor, upper = U/d, rho*s*s
            assert upper < edge_floor
            independent, results = [], {}
            for mask in range(1,1 << n):
                members = [i for i in range(n) if mask >> i & 1]
                deg = [sum((min(i,j), max(i,j)) in E for j in members) for i in members]
                lo, hi = direct(n, raw, informed, mask)
                if len(set(deg)) == 1:
                    assert lo == hi == exact(n,len(members),d,L,rho,deg[0])
                    stats["regular_equalizers"] += 1
                if not max(deg):
                    independent.append(mask)
                    assert hi <= upper
                if len(members) == 2:
                    assert lo > 0
                    if max(deg):
                        assert lo >= edge_floor
                results[mask] = (lo, hi)
                stats["cells"] += 1
            # Reject a block by a contained two-member lower bound, accept by
            # literal common estimates; do not invoke the graph test to decide.
            for eps in (F(0), upper, (upper+edge_floor)/2):
                legal = []
                for mask, (_, hi) in results.items():
                    if hi <= eps:
                        legal.append(mask)
                    else:
                        assert any(lo > eps and m & mask == m and m.bit_count() == 2
                                   for m,(lo,_) in results.items())
                if eps:
                    assert legal == independent
                count = cover(n,legal)
                assert count == (brute_color(n,E,n) if eps else n)
                stats["partition_tests"] += 1
            alpha = max(m.bit_count() for m in independent)
            for size in range(1,alpha+1):
                threshold = max(results[m][1] for m in independent if m.bit_count() == size)
                allowed = [mask for mask, (_,hi) in results.items() if hi <= threshold]
                assert cover(n,allowed) == brute_color(n,E,size)
                stats["capacity_tests"] += 1
            if n == 5 and d == 3:
                sample = dict(edges=E, n=n, d=d, L=L, rho=str(rho),
                              sufficient_lower_endpoint=str(upper), excluded_endpoint=str(edge_floor),
                              names_at_zero=n, names_at_window=cover(n,independent))
            stats["models"] += 1
    return {"totals":stats, "nonregular":sample}

def branch(A, B, fees):
    # Unnormalized masses (A for type 1, B for type 2).
    # Half of type 1 leaves at each purchase with the correct bit exposed.
    if not fees:
        return (A+B)*QUARTER
    return min((A+B)*QUARTER, (A+B)*fees[0] + branch(A/2, B, fees[1:]))

def horizon(N, delta):
    fees = (F(1,16),)*N
    # Exact Bayes DP for the equal-prior certificate; no policy threshold formula.
    # Terminal conflict tags have opposite means, and agreement tags incur zero.
    alpha = F(1,4*N)
    a,b = HALF,HALF*(1-delta)**N
    bayes = a*b/(a+b)
    informed1 = informed2 = F(0)
    for j in reversed(range(N)):
        u,v = 1-j*alpha, (1-delta)**j
        beta = v*delta
        bayes = min((u+v)*QUARTER, branch(alpha,beta,fees)+bayes)
        informed1 = min(u*QUARTER, branch(alpha,F(0),fees)+informed1)
        informed2 = min(v*QUARTER, branch(F(0),beta,fees)+informed2)
    return (bayes-informed1-informed2)/2

def timeline():
    results = []
    for N in (16,20,24):
        delta = F(1,4*N*2**N)
        original = horizon(N,F(0))
        perturbed = horizon(N,delta)
        assert original == F(1,8)
        factor = (perturbed-original)/(N*N*delta)
        assert factor >= F(1,128)
        results.append(dict(N=N, H=2*N, delta=str(delta), old_equal_prior=str(original),
                            millionths_floor_of_scaled_lower_bound=(factor*10**6)//1))
    return results

if __name__ == "__main__":
    print(json.dumps(dict(complete=complete_audit(), graphs=graph_audit(), wait_exit=timeline()),
                     sort_keys=True, indent=2))
