"""Exact common reconstruction for binary old records.

sweep() orders observable codes and solves finite endpoint inequalities.
probe_basis() works from hidden physical experiments and real debit tables.
Only the regression tests need the generic linear program.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from hashlib import sha256
import json
import random


def check_inputs(k, costs, F):
    assert len(F) == 2 and F[0] and len(F[0]) == len(F[1])
    assert len(k) == len(costs) > 0 and k[0]
    assert all(sum(row) == 1 and all(type(u) in (Q, int) and u >= 0 for u in row) for row in F)
    dim = len(costs[0][0][0])
    for entry, rates in zip(k, costs):
        assert len(entry) == len(rates) == len(k[0]) and sum(map(sum, entry)) == 1
        for row, bills in zip(entry, rates):
            assert len(row) == len(bills) == 2
            for mass, fee in zip(row, bills):
                assert type(mass) in (Q, int) and mass >= 0
                assert len(fee) == dim and all(type(v) is int and v >= 0 for v in fee)
                assert mass or not any(fee)


def slope_rows(k):
    """One signed line for each possible threshold of mark odds, plus the empty cut."""
    forms = []
    for entry in k:
        ordered = sorted((row for row in entry if sum(row)), key=lambda ab: Q(ab[1], sum(ab)))
        a, b = -sum(p for p, _ in entry), sum(q for _, q in entry)
        forms.append((a, b))
        for i, (p, q) in enumerate(ordered):
            a, b = a+2*p, b-2*q
            # Repeated odds give the same line after their entire block.
            if i+1 == len(ordered) or q*ordered[i+1][0] != p*ordered[i+1][1]:
                forms.append((a, b))
    return tuple(dict.fromkeys(forms))


def segment_value(r, s):
    """Simultaneous affine inequalities along t in [0,1]."""
    lower = [(x, x-y) for x, y in zip(r, s) if x > y]
    upper = [(x, y-x) for x, y in zip(r, s) if x < y]
    e = max(min(x,y) for x,y in zip(r, s))
    for x, a in lower:
        for y, b in upper:
            e = max(e, Q(x*b+y*a, a+b))
    t = max([Q(0)] + [Q(x-e, a) for x, a in lower])
    assert 0 <= t <= 1 and max((1-t)*x+t*y for x,y in zip(r, s)) == e
    return e, t


def sweep(k, costs, F):
    """The writer F is fixed. Hard support is checked at every hidden entry."""
    check_inputs(k, costs, F)
    a, b = F
    m = len(a)
    cross = [all(not entry[x][r] or
                 (entry[x][1-r] and all(u <= v for u,v in zip(fee[x][r],fee[x][1-r])))
                 for entry, fee in zip(k, costs) for x in range(len(entry))) for r in (0, 1)]
    lo = tuple(Q(b[j] > 0 and not cross[1]) for j in range(m))
    hi = tuple(Q(a[j] == 0 or cross[0]) for j in range(m))
    if any(x > y for x,y in zip(lo,hi)):
        return {"value":None, "empty":next(j for j in range(m) if lo[j] > hi[j])}

    order = sorted(range(m), key=lambda j: Q(a[j], a[j]+b[j]) if a[j]+b[j] else Q(0))
    forms = slope_rows(k)

    def assess(u, v):
        return tuple(x*u+y*v for x,y in forms)

    def left(p):
        return sum(x*t for x,t in zip(a,p)), sum(x*(1-t) for x,t in zip(b,p))

    u0, v0 = left(lo)
    l0 = assess(u0, v0)
    pure = tuple(hi[j] if not a[j] else lo[j] for j in range(m))
    best = min((max(l0), -2, Q(0)), (max(assess(*left(pure))), -1, Q(0)))
    bounds = [max(l0), max(assess(*left(pure)))]
    for at, j in enumerate(order):
        u0 += (hi[j]-lo[j])*a[j]
        v0 -= (hi[j]-lo[j])*b[j]
        l1 = assess(u0, v0)
        e, t = segment_value(l0, l1)
        bounds.append(e)
        best = min(best, (e, at, t))
        l0 = l1
    e, at, t = best
    if at == -1:
        p = list(pure)
    else:
        p = list(lo)
        if at >= 0:
            for j in order[:at]:
                p[j] = hi[j]
            j = order[at]
            p[j] += t*(hi[j]-lo[j])
    u, v = left(p)
    tv = [sum(abs(x*u-y*v) for x,y in entry) for entry in k]
    assert e == max(tv) == min(bounds)
    assert sum(0 < x < 1 for x in p) <= 1
    assert all(l <= x <= h for l,x,h in zip(lo,p,hi))
    return {"value":e, "decoder":[(1-x,x) for x in p], "errors":[u,v], "tv":tv,
            "bounds":bounds, "order":order, "line_count":len(forms)}


def allowed_services(k, costs, enc):
    """Reconstruct the permissions from actual total bills and the support guard."""
    cap = [max(fee[d] for rates in costs for pair in rates for fee in pair)
           for d in range(len(costs[0][0][0]))]
    ans = []
    for m in range(len(enc[0])):
        active = [(i,x,r) for i in range(len(k)) for x in range(len(k[i])) for r in (0,1)
                  if k[i][x][r]*enc[r][m]]
        legal = []
        for s in (0,1):
            if all(k[i][x][s] and all(costs[i][x][r][d]+B-costs[i][x][s][d] <= B
                  for d,B in enumerate(cap)) for i,x,r in active):
                legal.append(s)
        ans.append(legal)
    return ans


def physical_tables(k, enc, eta, gap):
    """For every hidden task, physically evaluate both probes and all binary reports.
    The identity report is verified optimal for each probe in every task, so one
    common report still attains the linear combination for every secret mixture.
    """
    report = tuple(product(range(2), repeat=2))
    truth_loss = {}
    for bad in (False, True):
        noise = eta + gap*bad
        truth_loss[bad] = [sum(((noise if y != t else 1-noise)/2)*int(decode[y] != t)
                                  for t,y in product(range(2),repeat=2)) for decode in report]
    assert report[1] == (0,1)
    tables = {}
    for i, law in enumerate(k):
        for pivot in [-1, *range(len(law))]:
            # Flag is one if its posterior odds do not exceed the pivot.
            flag = []
            for left, right in law:
                if pivot == -1:
                    flag.append(0)
                elif not sum(law[pivot]):
                    flag.append(int(not right))
                else:
                    flag.append(int(right*sum(law[pivot]) <= law[pivot][1]*(left+right)))
            tbl = []
            for m in range(len(enc[0])):
                quality = []
                for s in (0,1):
                    mass = [sum(law[x][r]*enc[r][m] for x in range(len(law)) for r in (0,1)
                                if (s == flag[x]) == bad) for bad in (False,True)]
                    scores = [mass[0]*good + mass[1]*bad
                              for good,bad in zip(truth_loss[False],truth_loss[True])]
                    assert min(scores) == scores[1]
                    quality.append(scores[1])
                tbl.append(quality)
            tables[i,pivot] = tbl
    return tables


def probe_basis(k, costs, F, eta=Q(1,8), gap=Q(1,4)):
    check_inputs(k, costs, F)
    assert type(eta) in (int, Q) and type(gap) in (int, Q)
    eta, gap = Q(eta), Q(gap)
    assert 0 <= eta and 0 < gap and eta+gap <= Q(1,2)
    identity = ((1,0),(0,1))
    legal = [allowed_services(k, costs, enc) for enc in (identity,F)]
    if any(not row for row in legal[1]):
        return {"value":None,"empty":legal[1].index([])}
    tables = [physical_tables(k, enc, eta, gap) for enc in (identity,F)]
    small = tables[1]
    tasks = [(j,j,Q(0)) for j in small]
    for j,l in combinations(small, 2):
        roots = set()
        for (a,b),(c,d) in zip(small[j],small[l]):
            slope0, slope1 = b-a, d-c
            if slope0*slope1 < 0:
                roots.add(slope0/(slope0-slope1))
        tasks.extend((j,l,z) for z in sorted(roots))
    best, record = None, None
    for j,l,z in tasks:
        results = []
        for opts, tbl in zip(legal,tables):
            replies = [min(((1-z)*u[s]+z*v[s],s) for s in options)
                       for u,v,options in zip(tbl[j],tbl[l],opts)]
            results.append((sum(x for x,_ in replies),[s for _,s in replies]))
        e = (results[1][0]-results[0][0])/gap
        assert 0 <= e <= 1
        if best is None or e > best:
            best = e
            record = {"hidden":[j,l],"second_weight":z,
                      "full":results[0],"compressed":results[1]}
    assert len(tasks) <= (len(F[0])+2)*(len(k)*(len(k[0])+1))**2
    return {"value":best,"test_count":len(tasks),"witness":record}


def verify(k, c, F, lp):
    primal = sweep(k, c, F)
    physical = probe_basis(k, c, F)
    assert primal["value"] == lp["value"] == physical["value"]
    if lp["value"] is None:
        assert primal["empty"] == lp["empty"] == physical["empty"]
    else:
        # Verify the sparse decoder from the full three-step path law.
        d = primal["decoder"]
        for m, ok in enumerate(allowed_services(k,c,F)):
            assert sum(d[m]) == 1 and min(d[m]) >= 0
            assert all(not z or s in ok for s,z in enumerate(d[m]))
        for i, entry in enumerate(k):
            total = Q(0)
            for row in entry:
                for s in (0,1):
                    mass = sum(row[r]*F[r][m]*d[m][s] for r in (0,1) for m in range(len(d)))
                    total += abs(row[s]-mass)
            assert primal["tv"][i] == total/2
        # A matching LP dual remains valid for the new primal witness.
        import oracle
        oracle.audit_exact(k,c,F,{**lp, "decoder":d, "tv":primal["tv"]})
    return primal, physical


def skewed():
    import pricing
    k = [[[Q(3,8),Q(1,8)],[Q(1,8),Q(3,8)]]]
    costs = [[[(0,),(0,)],[(0,),(0,)]]]
    F = ((Q(1),Q(0)),(Q(1,2),Q(1,2)))
    lp = pricing.solve(k, costs, F)
    primal, probe = verify(k, costs, F, lp)
    assert primal["decoder"] == [(Q(6,7),Q(1,7)), (Q(0),Q(1))]
    assert probe["value"] == Q(1,7)
    assert probe["witness"]["second_weight"] == Q(6,7)
    assert probe["witness"]["full"][0] == Q(11,56)
    assert probe["witness"]["compressed"][0] == Q(13,56)
    def symmetric(enc):
        table = physical_tables(k, enc, Q(1,8), Q(1,4))[0,0]
        return sum(min(row) for row in table)
    full, small = symmetric(((1,0),(0,1))), symmetric(F)
    assert (small-full)*4 == Q(1,8)
    return {"old":k,"bills":costs,"F":F,"sweep":primal,"probe":probe,"lp":lp,
            "symmetric_risks":[full, small]}


def random_cases():
    import pricing
    rng = random.Random(20261212)
    trials, flags = [], {}
    counts = dict(games=0, no_service=0, zero=0, mixed_readout=0,
                  positive=0, mixture_witness=0, probes=0, segments=0)
    for idx in range(128):
        n, ell, m = rng.randint(1,3), rng.randint(1,4), rng.randint(1,5)
        kind = idx%8
        k, cost = [], []
        for i in range(n):
            z = [[rng.randint(1,9) for _ in range(2)] for _ in range(ell)]
            if kind == 5:
                for x,r in product(range(ell),range(2)):
                    if rng.randrange(3)==0:
                        z[x][r] = 0
            if kind == 6:
                for x in range(ell):
                    z[x][1] = 0
            if sum(map(sum,z))==0:
                z[0][0] = 1
            law = [[Q(y, sum(map(sum,z))) for y in row] for row in z]
            k.append(law)
            bills = []
            for x in range(ell):
                a,b = rng.randrange(3),rng.randrange(3)
                pair = [(a,b),(a,b)]
                if kind == 2:
                    pair = [(a,b),(a,b+1)]
                if kind == 3:
                    pair = [(a+1,b),(a,b)]
                if kind == 4:
                    pair = [(a+1,b),(a,b+1)]
                if kind == 7:
                    pair = [(rng.randrange(3),rng.randrange(3)) for _ in (0,1)]
                bills.append([pair[r] if law[x][r] else (0,0) for r in (0,1)])
            cost.append(bills)
        if kind == 7:
            m = max(2,m)
            F = pricing.deterministic([0,m-1],m)
        else:
            F = []
            for r in range(2):
                row = [rng.randint(0,5) for _ in range(m)]
                if not sum(row):
                    row[rng.randrange(m)] = 1
                F.append([Q(a,sum(row)) for a in row])
        lp = pricing.solve(k,cost,F)
        primal, probe = verify(k,cost,F,lp)
        counts["games"] += 1
        if primal["value"] is None:
            counts["no_service"] += 1
        else:
            counts["positive" if primal["value"] else "zero"] += 1
            counts["mixed_readout"] += int(any(0 < row[1] < 1 for row in primal["decoder"]))
            counts["mixture_witness"] += int(0 < probe["witness"]["second_weight"] < 1)
            counts["probes"] += probe["test_count"]
            counts["segments"] += len(primal["bounds"])
            if not flags and n >= 2 and ell >= 2 and any(0 < row[1] < 1 for row in primal["decoder"]):
                flags = {"old":k,"bills":cost,"F":F,"sweep":primal,"probe":probe}
        trials.append([idx,primal,probe])
    assert flags and min(counts.values()) > 0
    raw = json.dumps(trials, sort_keys=True, default=str, separators=(",",":"))
    return {"totals":counts,"mixed_example":flags,"digest":sha256(raw.encode()).hexdigest()}


def run():
    return {"skewed":skewed(),"random":random_cases()}
