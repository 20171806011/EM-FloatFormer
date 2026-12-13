"""Independent exact checks: binary physical boards vs fractional LP vertices.
No floating point or external solver is used. One integer bit per physical board.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import json

if not __debug__:
    raise RuntimeError("assertions disabled")


def bit(i):
    return 1 << i


def members(mask):
    while mask:
        p = mask & -mask
        yield p.bit_length()-1
        mask -= p


def ideal(m, w):
    return sum(bit(2*i+((w >> i) & 1)) for i in range(m))


def ceiling(a,b):
    return -(-a//b)


def solve(rows):
    """Exact elimination on an augmented square system. Reject singular bases."""
    n = len(rows)
    for j in range(n):
        pivot = next((r for r in range(j,n) if rows[r][j]), None)
        if pivot is None:
            return None
        rows[j],rows[pivot] = rows[pivot],rows[j]
        u = rows[j]
        for r in range(j+1,n):
            v = rows[r]
            if v[j]:
                rows[r] = [u[j]*b-v[j]*a for a,b in zip(u,v)]
    x = [F(0)]*n
    for i in reversed(range(n)):
        x[i] = (rows[i][-1]-sum(a*b for a,b in zip(rows[i],x)))/F(rows[i][i])
    return tuple(x)


def candidates(m):
    # A vertex in (x_1,...,x_m,z) has m+1 independent active constraints.
    # If k box coordinates are fixed, m-k+1 signed row scores are tied at z.
    pool = tuple(range(bit(m)))
    signs = [tuple(1 if w & bit(j) else -1 for j in range(m)) for w in pool]
    out = set()
    for n in range(m+1):
        for free in combinations(range(m),n):
            fixed = [j for j in range(m) if j not in free]
            for active in combinations(signs,n+1):
                eq = [tuple(a-b for a,b in zip(s,active[0])) for s in active[1:]]
                for values in product((-1,1), repeat=len(fixed)):
                    u = list(zip(fixed,values))
                    mat = [[r[j] for j in free]+[-sum(r[j]*v for j,v in u)] for r in eq]
                    sol = solve(mat)
                    if sol is None or any(abs(v)>1 for v in sol):
                        continue
                    x = [F(0)]*m
                    for j,v in u+list(zip(free,sol)):
                        x[j] = F(v)
                    out.add(tuple(x))
    return sorted(out)


def cover(n, candidates):
    # For each center, insert the sublevel sets at all radii. The downward
    # closure over masks then gives the exact minimax cost for every subset.
    table = [None]*bit(n)
    for code,costs in candidates:
        mask = 0
        for w in sorted(range(n), key=costs.__getitem__):
            mask |= bit(w)
            val = costs[w],code
            if table[mask] is None or val < table[mask]:
                table[mask] = val
    for mask in range(len(table)-1,0,-1):
        assert table[mask] is not None
        for w in members(mask):
            sub = mask ^ bit(w)
            if table[sub] is None or table[mask] < table[sub]:
                table[sub] = table[mask]
    return table


def small(m):
    n = bit(m)
    targets = [ideal(m,w) for w in range(n)]
    physical = cover(n,((q,[(q^f).bit_count() for f in targets]) for q in range(bit(2*m))))
    lp = candidates(m)
    costs = [[m-sum(v if w & bit(j) else -v for j,v in enumerate(x)) for w in range(n)]
             for x in lp]
    soft = cover(n,enumerate(costs))
    strict = 0
    gap = F(0)
    ties = 0
    false_gain = 0
    rounds = 0
    first = None
    for mask in range(1,bit(n)):
        D,q = physical[mask]
        L,i = soft[mask]
        words = list(members(mask))
        assert D == max((q^targets[w]).bit_count() for w in words)
        assert L == max(costs[i][w] for w in words)
        assert ceiling(3*D,4) <= L <= D <= m
        if L<D:
            strict += 1
            if D-L > gap:
                gap = D-L
                first = words
            if D==m:
                false_gain += 1
        for b in range(1,m+2):
            a = ceiling(D,b)
            c = ceiling(L,b)
            assert a <= ceiling(4*c,3)
            rounds += c < a
        g = sum(bit(j) for j,v in enumerate(lp[i]) if v>=0)
        first_board = targets[g]
        worst = max((first_board^targets[w]).bit_count() for w in words)
        for u in words:
            if (first_board^targets[u]).bit_count()!=worst:
                continue
            ties += 1
            second_board = first_board & targets[u]
            second, v = max(((second_board^targets[w]).bit_count(),w) for w in words)
            covered = ((g^u)|(g^v)).bit_count()
            assert worst+2*second == 4*covered
            assert 2*covered <= costs[i][u]+costs[i][v]
            assert D <= min(worst,second) and 3*min(worst,second) <= 4*covered
            assert covered <= L
    return dict(m=m, supports=bit(n)-1, physical_boards=bit(2*m), lp_candidates=len(lp),
                strict_radius_gaps=strict, max_gap=str(gap), first_largest_gap=first,
                positive_relaxed_margin_only=false_gain, all_first_worst_choices=ties,
                strict_deadline_gaps=rounds)


def family(n):
    h,m = 2*n-1,4*n-1
    heavy,full = bit(h)-1,bit(m)-1
    return [w for w in range(bit(m)) if
            (full^w).bit_count()+((full^w)&heavy).bit_count() <= 2*n]


def ball_zero(d,r):
    """Bits indexed by every d-bit board in the radius-r ball of zero."""
    a = [1]*(r+1)
    for i in range(d):
        a = [v | ((a[j-1] << bit(i)) if j else 0) for j,v in enumerate(a)]
    return a[-1]


def masks(d):
    # Independent block swaps for translating a Hamming ball by XOR.
    nbytes = bit(d-3)
    for j in range(d):
        step = bit(j)
        if step < 8:
            lo = bytes([(0x55,0x33,0x0f)[j]])*nbytes
        else:
            a = b'\xff'*(step//8) + bytes(step//8)
            lo = a * (nbytes//len(a))
        yield step,int.from_bytes(lo,"little")


def all_centers(m,words,r):
    d = 2*m
    swaps = list(masks(d))
    A = ball_zero(d,r)
    assert A.bit_count()==sum(comb(d,i) for i in range(r+1))
    intersection = bit(bit(d))-1
    prev = 0
    for w in words:
        new = ideal(m,w)
        for j in members(new^prev):
            step,lo = swaps[j]
            A = ((A&lo)<<step) | ((A>>step)&lo)
        intersection &= A
        prev = new
    return intersection


def fraction_trace(n,words,b,t):
    m,P = 4*n-1,3*t
    assert n==b*t
    # Actual two-branch coordinates. The LP route lights positive branches
    # fractionally until the full-word hint arrives, then charges all rollback.
    init = [F(0)] * (2*m)
    goal = [F(0) if j%2==0 else F(1) if j//2<2*n-1 else F(1,2) for j in range(2*m)]
    assert sum(goal)==3*n-1
    def line(x,y,i):
        return [((P-i)*p+i*q)/P for p,q in zip(x,y)]
    def delta(x,y):
        return sum(abs(p-q) for p,q in zip(x,y))
    def walk(u,v):
        a = u
        for i in range(1,P+1):
            c = line(u,v,i)
            assert all(0<=p<=1 for p in c) and delta(a,c)<=b
            a = c
        assert a==v
    walk(init,goal)
    worst = F(0)
    for w in words:
        f = ideal(m,w)
        end = [F((f>>j)&1) for j in range(2*m)]
        walk(goal,end)
        worst = max(worst,delta(goal,end))
    assert worst == 3*n
    return dict(b=b,t=t,common_ticks=P,soft_end=2*P,terminal_end=7*t,protected_end=7*t)


def exhaustive(n):
    m = 4*n-1
    words = family(n)
    assert len(words)==size(n)
    # Radius m-1 is impossible even from an arbitrary preinstalled board.
    assert not all_centers(m,words,m-1)
    # The empty board is common and protected and achieves m for every goal.
    assert all(ideal(m,w).bit_count()==m for w in words)
    trace = fraction_trace(n,words,n,1) if n>=2 else None
    if n==2:
        # Direct independent intersection check and deadlines from the empty board.
        D = 2*m
        targets = [ideal(m,w) for w in words]
        allowed = bit(D)-1
        for f in targets:
            allowed &= f
        assert not allowed
        feasible = []
        for ticks in range(3,9):
            # Before tick 4, observations are identical. The prefix can reach
            # exactly boards of size <= 6. A distinct label is received at tick 4.
            reach = ball_zero(D,6)
            remaining = 2*(ticks-3)
            ways = all_centers(m,words,remaining)
            brute = sum(bit(q) for q in range(bit(D))
                        if all((q^f).bit_count() <= remaining for f in targets))
            assert ways == brute
            feasible.append([ticks,bool(ways & reach),bool(ways & 1)])
        assert feasible == [[u,u>=7,u>=7] for u in range(3,9)]
        trace['full_reach_check']=feasible
    return dict(n=n, m=m, physical_boards=bit(2*m), goals=len(words), D=m, L=3*n,
                trace=trace)


def size(n):
    return sum(comb(2*n-1,h)*comb(2*n,l) for h in range(n+1) for l in range(2*n-2*h+1))


def dual(n):
    # Four words (with multiplicity) give an exact LP lower bound by averaging.
    # Two identical light-negative rows; two overlapping heavy-negative blocks.
    h,l = 2*n-1,2*n
    negatives = [set(range(h,h+l))]*2+[set(range(n)),set(range(n-1,h))]
    for a in negatives:
        assert sum(2 if j<h else 1 for j in a)==2*n
    total = sum(abs(4-2*sum(j in s for s in negatives)) for j in range(h+l))
    assert F(total,4)==n-1
    assert h+l-F(total,4)==3*n
    # Primal upper bound and opposition to all ternary boards by row counts.
    assert max(n+2*i+j for i in range(n+1) for j in range(2*n-2*i+1))==3*n
    for p in range(h+1):
        for q in range(l+1):
            r = max(0,ceiling(p-q,2))
            assert r<=p and 2*r+q<=2*n and 2*(r+q)>=p+q
    return (h+1)*(l+1)


def main():
    grids = [small(m) for m in range(5)]
    assert sum(s['supports'] for s in grids)==65809
    assert grids[-1]['positive_relaxed_margin_only']>0
    blocks = [exhaustive(n) for n in range(1,4)]
    tests = sum(dual(n) for n in range(1,129))
    parameters = 0
    for b in range(2,34):
        for t in range(1,65):
            n = b*t
            assert ceiling(4*n-1,b)==4*t and ceiling(3*n,b)==3*t
            assert ceiling(3*(4*n-1),4)==3*n
            parameters += 1
    print(json.dumps(dict(small=grids, families=blocks, duals=128,
        sign_count_cases=tests, timing_parameters=parameters),indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
