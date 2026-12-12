"""Independent finite diagnostics for the lower bound. Standard library only.

There is no import from the controller, seed fixture, or any other round.
The small diagnostic kernels and angular cancellations test proof steps,
not the large-T asymptotic hypotheses.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json

HALF = F(1, 2)
ZERO = (F(0), F(0))


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def mul(x, y):
    return x[0]*y[0] - x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def scale(c, x):
    return c*x[0], c*x[1]


def norm2(x):
    return x[0]**2 + x[1]**2


@lru_cache(None)
def rot(d):
    if not d:
        return F(1), F(0)
    if d < 0:
        a, b = rot(-d)
        return a, -b
    return mul(rot(d//2), mul(rot(d//2), (F(3, 5), F(4, 5)))) if d % 2 else mul(rot(d//2), rot(d//2))


def pair(T, j, z):
    (a,b), (c,d) = rot(-2*j-1), rot(-2*j-2)
    det = a*d-b*c
    assert abs(det) == F(4,5)
    x,y = scale(T, z)
    u,v = HALF+(d*x-c*y)/det, HALF+(a*y-b*x)/det
    assert 0 <= u <= 1 and 0 <= v <= 1
    assert add(scale((u-HALF)/T,(a,b)), scale((v-HALF)/T,(c,d))) == z
    return u,v


def centered_physics(T, word):
    a,b = ZERO
    for u in word:
        a,b = (3*a-4*b)/5+u-HALF, (4*a+3*b)/5
    return a/T, b/T


def local(T, word):
    return mul(rot(-len(word)), centered_physics(T, word))


def targets(T, increments):
    w = tuple(x for j,z in enumerate(increments) for x in pair(T,j,z))
    assert local(T,w) == tuple(map(sum,zip(*increments)))
    return w


def coin_row(s,u,offset=None):
    # Same physical row whenever offset is None. Only the negative
    # control supplies a time. Coins are independent tri-valued draws.
    value = u * 913571 // 1
    if offset is not None:
        value += (offset+1)**2
    a = (value + s + 1) % 3
    b = (value//5 + 2*s + 2) % 3
    return a, a, b


def enddist(s,word):
    weights = Counter({s: F(1)})
    for u in word:
        nxt = Counter()
        for start,p in weights.items():
            for m in coin_row(start,u):
                nxt[m] += p/3
        weights = nxt
    return weights


def boundary():
    T = 20
    # Distinct words and unequal stopping times. No boundary symbol is sent.
    a = F(1,16*T)
    words = [targets(T,[(a,0), (0,-a)]),
             targets(T,[(-a,a), (a,-a), (a,a)]),
             targets(T,[(a,a), (a,a), (0,a)])]
    # Enumerate every coin word over two blocks, independently of matrix sums.
    oracle = {}
    for i,x in enumerate(words):
        z = Counter({0: F(1)})
        for u in x:
            w = Counter()
            for s,p in z.items():
                for m in coin_row(s,u):
                    w[m] += p/3
            z = w
        for j,y in enumerate(words):
            for h,pr in z.items():
                for m,p in enddist(h,y).items():
                    oracle[i,j,h,m] = pr*p/9
    dets = []
    for public in (False,True):
        counts = Counter()
        for i,x in enumerate(words):
            for j,y in enumerate(words):
                w = x+y
                rows = [[coin_row(m,u,k if public else None) for m in range(3)] for k,u in enumerate(w)]
                freq = Counter()
                # A binary skeleton with multiplicity 2 for the first outcome
                # is exactly the repeated three-way law.
                for path in product((0,2),repeat=len(w)):
                    m = 0
                    for t,coin in enumerate(path):
                        m = rows[t][m][coin]
                        if t+1 == len(x):
                            h = m
                    freq[h,m] += 2**path.count(0)
                for (h,m),value in freq.items():
                    counts[i,j,h,m] = F(value,9*3**len(w))
        assert sum(counts.values()) == 1
        if not public:
            assert dict(counts) == oracle
        minors = []
        for h,m in product(range(3),repeat=2):
            for i,j in product(range(1,3),repeat=2):
                det = counts[0,0,h,m]*counts[i,j,h,m] - counts[0,j,h,m]*counts[i,0,h,m]
                if det:
                    minors.append([h,m,i,j,str(det)])
        dets.append(minors)
    assert not dets[0] and dets[1]
    return {"word_lengths": list(map(len,words)), "joint_positive_cells": len(oracle),
            "stationary_nonzero_minors": len(dets[0]), "dated_nonzero_minors": len(dets[1]),
            "dated_witness_h_m_i_j_det": dets[1][0]}


def histogram(row,shift=(0,0)):
    """Feature at unit grid support on a 3 by 3 pixel box of norm one."""
    tot = sum(row.values())
    h = Counter()
    for (x,y),w in row.items():
        for a,b in product(range(3),repeat=2):
            h[x+shift[0]+a,y+shift[1]+b] += w/(3*tot)
    return h


def norm_hist(h):
    return sum(w*w for w in h.values())


def diff_hist(h,g):
    return sum((h[k]-g[k])**2 for k in set(h)|set(g))


def energy(rows):
    return sum(sum(row.values())*norm_hist(histogram(row)) for row in rows.values())


def posterior():
    T, n = 34, 4
    unit = F(1,4096*T)
    rows = defaultdict(Counter)
    # A finite subset of the legal grid with a deliberately narrow kernel
    # so both overlaps and disjoint bumps are exercised at this small T.
    for M in product((-128,0,128),repeat=2):
        w = targets(T,[scale(unit/n,M)]*n)
        assert all((32*i*unit)**2*T < 1 for i in M)
        c = tuple(-1 if i<0 else 0 for i in M)
        for s,p in enddist(0,w).items():
            rows[s,c][M] += p/9
    start = energy(rows)
    prev = start
    losses = []
    pathcounts = []
    for j in range(n):
        nxt = defaultdict(Counter)
        edges = []
        for (p,c),old in rows.items():
            for U in product((-1,1),repeat=2):
                word = pair(T,n+j,scale(unit,U))
                for z,pr in enddist(p,word).items():
                    for x,w in old.items():
                        nxt[z,c][add(x,U)] += w*pr/4
                    edges.append((p,c,U,z,sum(old.values())*pr/4))
        assert sum(sum(row.values()) for row in nxt.values()) == 1
        cur = energy(nxt)
        newfeats = {key:histogram(row) for key,row in nxt.items()}
        oldfeats = {(p,c,u):histogram(rows[p,c],u) for p,c,u,_,_ in edges}
        cost = sum(w*diff_hist(oldfeats[p,c,u],newfeats[z,c]) for p,c,u,z,w in edges)
        assert cost == prev-cur and cost > 0
        losses.append(cost)
        pathcounts.append(len(edges))
        rows, prev = nxt,cur
    assert 0 < sum(losses) == start-prev <= 1
    return {"T":T,"n":n,"initial":str(start),"final":str(prev),
            "losses":list(map(str,losses)), "edges":pathcounts, "residual": "0"}


def twins():
    X = [2,1,3,0,-1,2,2,-2]
    Y = [0,2,-1,2,3,-2,1,2]
    rows = []
    for signs in product((-1,1),repeat=len(X)):
        row = tuple(sum(s*u for s,u in zip(signs,z)) for z in (X,Y))
        rows.append(row)
    # One answer tolerance = 6 units. Opposite sign cubes have gap H.
    good = sum(max(map(abs,h))<=12 for h in rows)
    assert 7*len(rows) < 8*good < 8*len(rows)
    for j,z in enumerate((X,Y)):
        v = sum(a*a for a in z)
        assert sum(h[j]**2 for h in rows) == len(rows)*v
        assert sum(h[j]**4 for h in rows) == len(rows)*(3*v*v-2*sum(a**4 for a in z))
    return {"signs":len(rows),"good":good,"second_moments":[sum(a*a for a in z) for z in (X,Y)]}

def collision():
    T, base, align = 786, 288, 294
    z = (F(18,T),F(0))
    z2 = scale(-1,mul(rot(align),z))
    assert norm2(scale(2,z)) * T > 1
    blocks = {}
    for index,vec in enumerate((z,z2)):
        for sign in (-1,1):
            blocks[index,sign] = targets(T,[scale(F(2*sign,base),vec)]*(base//2))
    def word(which,d,sign):
        return blocks[which,sign] + (HALF,)*(d-base)
    # Shared lengths and independent conditional signs. The second spacer
    # is not uniform. Equal net displacements are forced when d1+s2=294.
    ds1 = {288:F(1,3),290:F(2,3)}
    ds2 = {288:HALF,292:HALF}
    ls1 = {2:F(1,4),10:HALF,18:F(1,4)}
    ls2 = {2:F(1,10),4:F(2,10),6:F(3,10),10:F(4,10)}
    def signlaw(d):
        p = F(1,3) if d==288 else F(3,4)
        return {-1:p,1:1-p}
    environments = {}
    group, direct, rare, extra = F(0), F(0), F(0), F(0)
    total, pairs = F(0), 0
    large_hits = set()
    for d1,d2,s1,s2 in product(ds1,ds2,ls1,ls2):
        mass = ds1[d1]*ds2[d2]*ls1[s1]*ls2[s2]
        assert d1+d2+s1+s2 <= T
        signs = {}
        by_vector = Counter()
        for i,j in product((-1,1),repeat=2):
            signmass = signlaw(d1)[i]*signlaw(d2)[j]
            v = mul(rot(-s1),add(scale(i,z),mul(rot(-d1-s2),scale(j,z2))))
            signs[i,j] = v, signmass
            by_vector[v] += signmass
        environments[d1,d2,s1,s2] = tuple(signs.values())
        group += mass*sum(p*p for p in by_vector.values())
        for (i,j),(u,v) in product(signs,repeat=2):
            a,wa = signs[i,j]
            b,wb = signs[u,v]
            p = mass*wa*wb
            small = norm2(sub(a,b))*T**3 <= 9
            assert small == (a==b)
            same = i==u and j==v
            assert small == (same or (i==j and u==v and d1+s2==align))
            tail2 = scale(j-v,z2)
            tail1 = add(scale(i-u,z),mul(rot(-d1-s2),tail2))
            assert sub(a,b) == mul(rot(-s1),tail1)
            if not same:
                assert max(norm2(tail1),norm2(tail2))*4*T > 1
            direct += p*small
            rare += p*same
            extra += p*(small and not same)
            if small and not same:
                large_hits.add((d1,s2))
            total += p
            pairs += 1
    assert total == 1 and direct == group == rare+extra and extra > 0
    # Independent scalar simulation including real neutral inputs. No
    # reuse of the vector sum formula in the physical simulation itself.
    tests = 0
    for d1,s2 in ((288,6),(290,4),(288,2),(290,10)):
        d2,s1 = 288,10
        for i,j in product((-1,1),repeat=2):
            x = (HALF,)*s1 + word(0,d1,i) + (HALF,)*s2 + word(1,d2,j)
            x += (HALF,)*(T-len(x))
            idx = list(product((-1,1),repeat=2)).index((i,j))
            want = environments[d1,d2,s1,s2][idx][0]
            assert centered_physics(T,x) == mul(rot(T),want)
            tests += 1
    return {"T":T,"physical_scalar_runs":tests, "coupled_pairs":pairs,
            "length_locks":sorted(large_hits), "common_group_collision":str(group),
            "direct_collision":str(direct),"same_branches":str(rare),
            "cancelled_large_branches":str(extra)}


def annulus():
    # A geometric diagnostic at epsilon=sigma^3. The mesh is perturbed
    # so the band contains genuine near misses as well as exact edges.
    # This is a local packing input, without any record-horizon premise.
    sigma, eps = F(1,64), F(1,64**3)
    D = F(5,32)
    P = [(F(i,32)+eps*((3*i+j)%5-2), F(j,32)+eps*((i+7*j)%5-2))
         for i,j in product(range(15),repeat=2)]
    N = len(P)
    near = [set() for _ in P]
    errors = 0
    for i,j in product(range(N),repeat=2):
        d2 = norm2(sub(P[i],P[j]))
        if i != j:
            assert sigma**2 < d2 <= 1
        if (D-8*eps)**2 <= d2 <= (D+8*eps)**2:
            near[i].add(j)
            assert abs(d2-D**2) <= 16*eps
            errors += d2 != D**2
    edges = sum(map(len,near))
    overlaps = sum(len(a&b) for a,b in product(near, repeat=2))
    assert overlaps == sum(len(a)**2 for a in near)
    common = max(len(near[i]&near[j]) for i,j in product(range(N),repeat=2) if i != j)
    assert 0 < errors < edges and 2 <= common <= 82
    assert edges**2 <= N*overlaps <= 83*N**3
    # The exact tangent and its perturbed counterpart have a neighbor.
    assert 5 in near[0] & near[10]
    tangent = (F(0), F(1,1024))
    for center in ((-D,F(0)),(D,F(0))):
        assert D**2 < norm2(sub(tangent,center)) < (D+8*eps)**2
        assert norm2(sub((F(0),sigma),center)) > (D+8*eps)**2
    return {"sigma":str(sigma), "epsilon":str(eps), "radius":str(D),
            "vertices":N, "oriented_edges":edges, "inexact_edges":errors,
            "max_common_neighbors":common, "degree_square_sum":overlaps,
            "near_tangent":list(map(str,tangent))}


def outside_lengths():
    # Two middle values at equal length. Evaluate the inputs through
    # the scalar plant, without using a vector-sum oracle for the run.
    T, d, D = 786, 288, F(36,786)
    center = (D/2,F(0))
    mids = [targets(T,[scale(F(2*i,d),center)]*(d//2)) for i in (1,-1)]
    assert D**2*T > 1
    f = {2:F(1,10),6:F(2,10),10:F(3,10),14:F(4,10)}
    g = {2:F(3,10),10:F(1,10),14:F(2,10),18:F(4,10)}
    assert sum(f.values()) == sum(g.values()) == 1
    rotations = {}
    totals = defaultdict(set)
    weights = Counter()
    for a,c in product(f,g):
        left = targets(T,[(F(1,16*T),F(0))])+(HALF,)*(a-2)
        right = (HALF,)*(c-2)+targets(T,[(F(0),-F(1,16*T))])
        words = [(HALF,)*6+left+(HALF,)*4+B+(HALF,)*2+right for B in mids]
        assert all(len(w)==a+c+d+12 <= T for w in words)
        x,y = (local(T,w) for w in words)
        delta = sub(x,y)
        assert delta == mul(rot(-10-a),(D,F(0)))
        assert rotations.setdefault(a,delta) == delta
        assert delta not in totals[a+c]
        totals[a+c].add(delta)
        weights[a+c] += f[a]*g[c]
    for a,b in product(rotations,repeat=2):
        if a != b:
            assert norm2(sub(rotations[a],rotations[b])) * T**3 > 8
    bound = max(max(f.values()),max(g.values()))**2
    assert sum(weights.values()) == 1
    assert all(weights[s] <= bound*len(totals[s]) for s in totals)
    return {"T":T,"physical_scalar_runs":2*len(f)*len(g), "distinct_rotations":len(rotations),
            "outside_pairs":len(f)*len(g), "max_pair_mass":str(bound),
            "totals":[[s,len(totals[s]),str(weights[s])] for s in sorted(totals)]}


def paired_rows():
    # Finite test of the conditional bin law, with no large-T threshold.
    # Quadrants are defined by exact signs of the record rotation.
    T = 786
    Frows = {2*i:1+i%3 for i in range(1,129)}
    Brows = {2*i:1+i%4 for i in range(1,129)}
    Brows[258] = 25
    A, C = {2:1,8:2,10:3}, {4:2,10:3,14:4,18:5}
    outside = [(a,c,A[a]*C[c]) for a,c in product(A,C)]
    def hit(f,b,a,c):
        return b != 258 and (a,c) != (2,4) and (f+7*b+3*a+11*c+f*b+a*c) % 23 not in (0,7)
    def close(d,e):
        return norm2(sub(rot(abs(d-e)),rot(0))) <= F(32,T)**2
    def select(rows, good, table, tests):
        bins = defaultdict(list)
        masks = {}
        byweight = Counter()
        for i,test in enumerate(tests):
            byweight[test[-1]] += 1 << i
        def score(mask):
            return sum(w*(m&mask).bit_count() for w,m in byweight.items())
        W, Z = sum(rows.values()), sum(v[-1] for v in tests)
        for d in rows:
            u,v = rot(d)
            bins[u>=0,v>=0].append(d)
            masks[d] = sum(1<<i for i,t in enumerate(tests) if table(d,*t[:-1]))
        assert sum(map(len,bins.values())) == len(rows)
        single = F(sum(w*score(masks[d]) for d,w in rows.items()),W*Z)
        pair, bad, norm, cap = F(0), F(0), F(0), F(0)
        candidates = []
        for members in bins.values():
            mass = sum(rows[d] for d in members)
            for d in members:
                if good(d):
                    cap = max(cap,F(sum(rows[e] for e in rows if good(e) and close(d,e)),W))
                for e in members:
                    wt = F(rows[d]*rows[e],W*mass)
                    both = F(score(masks[d]&masks[e]),Z)
                    pair += wt*both
                    norm += wt
                    if good(d) and good(e):
                        if close(d,e):
                            bad += wt
                        else:
                            candidates.append((both,d,e))
        assert norm == 1 and pair >= single**2
        assert bad <= len(bins)*cap < single**2/2
        both,d,e = max(candidates)
        assert both >= single**2/2
        assert F(32,T)**2 < norm2(sub(rot(d),rot(e))) < 2
        return (d,e), {"rows":len(rows), "tests":len(tests),
            "bins":len(bins), "single":str(single), "same_bin_joint":str(pair),
            "near_mass":str(bad), "bin_cap":str(len(bins)*cap),
            "selected":[d,e], "selected_joint":str(both)}
    tests = [(b,a,c,w*Brows[b]) for b in Brows for a,c,w in outside]
    (r,s), first = select(Frows,lambda d:True,hit,tests)
    def two(b,a,c):
        return hit(r,b,a,c) and hit(s,b,a,c)
    (x,y), second = select(Brows,lambda d:d!=258,two,outside)
    assert first["selected_joint"] == second["single"]
    numer = sum(w for a,c,w in outside if
                all(hit(f,b,a,c) for f,b in product((r,s),(x,y))))
    joint = F(numer,sum(t[-1] for t in outside))
    assert joint == F(second["selected_joint"]) >= F(first["single"])**4/8
    return {"T":T,"earlier":first,"middle":second,"four_common":str(joint)}


def delay_switch():
    # Two copies of the scalar plant with A and C chosen to cancel at
    # exactly one middle delay. The switched gap is below sigma in both
    # cases. Only the small right difference can pass the second test.
    T,d,b0,b1 = 786,288,6,40
    chord2 = norm2(sub(rot(b1),rot(b0)))
    assert F(32,T)**2 < chord2 < F(1,8)**2
    cases = []
    for shrink in (F(1), F(1,200)):
        left = (shrink*F(18,T), F(0))
        right = scale(-1, mul(rot(d+b0),left))
        A, C = {}, {}
        for sign in (1,-1):
            A[sign] = targets(T,[scale(F(sign*2,d),left)]*(d//2))
            C[sign] = targets(T,[scale(F(sign*2,d),right)]*(d//2))
        got = []
        for b in (b0,b1):
            results = []
            for sign in (1,-1):
                raw = (HALF,)*4 + A[sign] + (HALF,)*b + C[sign]
                results.append(centered_physics(T,raw+(HALF,)*(T-len(raw))))
            got.append(sub(*results))
        assert got[0] == ZERO
        large2, shifted2 = norm2(scale(2,right)), norm2(got[1])
        assert shifted2 == chord2*large2
        assert 16*T*shifted2 < 1
        if shrink == 1:
            assert T*large2 > 1
            assert max(x*x for x in got[1])*T**3 > 4
        else:
            assert T*large2 < 1 and shifted2*T**3 < 1
        cases.append({"scale":str(shrink),"initial_gap_is_zero":True,
                      "switched_gap_sq_in_epsilon_sq_floor":int(shifted2*T**3),
                      "within_sigma_over_four":True,
                      "incompatible_if_both_successful":shrink==1})
    return {"T":T,"physical_scalar_runs":8, "middle_lengths":[b0,b1], "cases":cases}


def grids():
    count = 0
    for den in range(1,10):
        for i in range(-4*den,4*den+1):
            for j in range(i-den,i+den+1):
                x,y = F(i,den),F(j,den)
                def center(v,t):
                    return t+2*((v-t)//2)+1
                assert all(abs(center(v,t)-v)<=1 for t in (0,1) for v in (x,y))
                assert any(center(x,t)==center(y,t) for t in (0,1))
                count += 1
    return count


if __name__ == "__main__":
    assert __debug__
    report = {"row_pairs":paired_rows(), "delay_switch":delay_switch(),
              "stationary_product":boundary(),"posterior_energy":posterior(),
              "paired_suffix":collision(), "thin_annulus":annulus(),
              "outside_lengths":outside_lengths(),"twins":twins(),"receipt_pairs":grids()}
    print(json.dumps(report,indent=2,sort_keys=True))
