"""Ordered sunk costs. Exact threshold price, interval decoder and optimal width."""
from fractions import Fraction as Q
from itertools import product, accumulate
from hashlib import sha256
import random
import pricing
import oracle


def cumulative(p):
    assert p and all(type(x) in (int,Q) and x > 0 for x in p) and sum(p) == 1
    return tuple(accumulate(p, initial=Q(0)))


def shifted(p, F):
    """Compute all threshold deficits, then one decoder serving all suffixes."""
    n, m = len(p), len(F[0])
    a = cumulative(p)
    assert len(F) == n and all(len(row) == m and sum(row) == 1 and min(row) >= 0 for row in F)
    peaks = [max((r for r in range(n) if F[r][j]), default=0) for j in range(m)]
    mass = [sum(p[r]*F[r][j] for r in range(n)) for j in range(m)]
    q = [sum(mass[j] for j in range(m) if peaks[j] == r) for r in range(n)]
    b = tuple(accumulate(q, initial=Q(0)))
    deficit = tuple(x-y for x,y in zip(a[:-1], b[:-1], strict=True))
    e = max(deficit)
    assert 0 <= min(deficit) <= e <= 1 and b[-1] == a[-1] == 1
    G = []
    for i in peaks:
        row = [Q(0) for _ in p]
        if q[i]:
            for s in range(n):
                left, right = max(b[i]+e, a[s]), min(b[i+1]+e, a[s+1])
                row[s] = max(Q(0), right-left)/q[i]
        row[i] += 1-sum(row)
        assert min(row) >= 0 and sum(row) == 1 and all(not row[s] for s in range(i))
        G.append(row)
    arrived = [sum(mass[j]*G[j][s] for j in range(m)) for s in range(n)]
    assert sum(abs(arrived[s]-p[s]) for s in range(n))/2 == e
    return {"deficit":deficit,"price":e,"label_peaks":peaks,"decoder":G,"delivered":arrived}


def greedy(weights, budget):
    """Mass units need not be normalized. Return endpoints and a matching obstruction."""
    n = len(weights)
    assert n and min(weights) > 0 and budget >= 0
    starts, ends, i = [], [], 0
    while i < n:
        starts.append(i)
        gap = 0
        while i+1 < n and gap + weights[i] <= budget:
            gap += weights[i]
            i += 1
        ends.append(i)
        i += 1
    # Check coverage and the dual obstruction independently from cumulative sums.
    pref = list(accumulate(weights, initial=0))
    assert ends[-1] == n-1 and len(ends) == len(starts)
    assert all(pref[b] - pref[a] <= budget for a,b in zip(starts, ends, strict=True))
    assert all(pref[b] - pref[a] > budget for a,b in zip(starts, starts[1:]))
    return starts, ends


def optimal(weights, width):
    """O(n log(sum weights)) with positive integer weights. Produce a lower certificate."""
    assert width > 0 and all(type(w) is int and w > 0 for w in weights)
    lo, hi = -1, sum(weights)
    while hi-lo > 1:
        trial = (lo+hi)//2
        if len(greedy(weights, trial)[1]) <= width:
            hi = trial
        else:
            lo = trial
    starts, endpoints = greedy(weights, hi)
    witness = [] if hi == 0 else greedy(weights, hi-1)[0]
    assert len(endpoints) <= width and (not hi or len(witness) > width)
    return Q(hi,sum(weights)), starts, endpoints, witness


def direct_probe(p, F, k, eta, gain):
    """Optimize each observed code by testing all supported physical outcomes, both
    sensors and every Boolean report rule. Does not use the order formula or the LP.
    """
    n = len(p)
    total = Q(0)
    for a in range(len(F[0])):
        candidates = []
        for buy, d0, d1 in product(range(2), repeat=3):
            if any(F[r][a] and r + buy*(n-k) > n-1 for r in range(n)):
                continue
            err = eta if buy else eta+gain
            price = Q(0)
            for r, target, bit in product(range(n), range(2), range(2)):
                if (d0,d1)[bit] != target:
                    price += p[r]*F[r][a]*(err if target != bit else 1-err)/2
            candidates.append(price)
        total += min(candidates)
    return total


def check(p, F, physical=True):
    n = len(p)
    info = shifted(p, F)
    original, c = [[list(p)]], [[[(i,) for i in range(n)]]]
    cert = pricing.solve(original,c,F)
    oracle.audit_exact(original,c,F,cert)
    assert cert["value"] == info["price"]
    if physical:
        for k,d in enumerate(info["deficit"]):
            eta,gain = Q(1,8), Q(1,4)
            full = direct_probe(p, pricing.deterministic(range(n)), k, eta, gain)
            risk = direct_probe(p, F, k, eta, gain)
            assert full == eta + sum(p[k:])*gain
            assert risk-full == gain*d
    return info


def conflicting_starts():
    p0, p1 = ([Q(x,20) for x in weights] for weights in ((4,1,5,10),(4,10,5,1)))
    F = pricing.deterministic([0,0,1,1])
    separate = [check(p,F) for p in (p0,p1)]
    k = [[p0],[p1]]
    c = [[[(i,) for i in range(4)]]] * 2
    cert = pricing.solve(k,c,F)
    oracle.audit_exact(k,c,F,cert)
    assert all(a["price"]==Q(1,4) for a in separate)
    assert cert["value"]==Q(63,190) > Q(1,4)
    return {"original":k,"writer":F,"costs":c,"separate":separate,"common":cert,
            "scalar_witness":oracle.service_game(k,c,F,cert)}


def exhaustive():
    """Small exact oracle. Exhaustive policies only here, never in the width solver."""
    seen, prices = 0, []
    for weights in ((2,), (2,3), (1,2,4), (4,1,5,10), (1,1,1,1)):
        n = len(weights)
        p = tuple(Q(x,sum(weights)) for x in weights)
        for m in range(1,min(2,n)+1):
            allowed = [(Q(1),)] if m==1 else [(x,1-x) for x in [Q(0),Q(1,2),Q(1)]]
            best = Q(1)
            for F in product(allowed,repeat=n):
                report = check(p,F)
                best = min(best,report["price"])
                seen += 1
            e, starts, ends, obstruction = optimal(weights,m)
            assert e == best
            prices.append((weights,m,e,starts,ends,obstruction))
    return {"checked_writers":seen,"width_certificates":prices}


def random_laws():
    gen = random.Random(731009)
    counted, positives, thresholds = 0, 0, 0
    results = []
    for _ in range(80):
        n, m = gen.randrange(2,7), gen.randrange(1,5)
        weights = [gen.randrange(1,20) for _ in range(n)]
        p = [Q(x,sum(weights)) for x in weights]
        F = []
        for _ in range(n):
            row = [gen.randrange(5) if gen.randrange(2) else 0 for _ in range(m)]
            if not sum(row):
                row[gen.randrange(m)] = 1
            F.append(tuple(Q(x,sum(row)) for x in row))
        info = check(p,F)
        counted += 1
        positives += int(info["price"]>0)
        thresholds += n
        results.append((weights,F,info["price"]))
    return {"cases":counted,"strict_price":positives,"price_queries":thresholds,
            "checksum":sha256(str(results).encode()).hexdigest()}


def fixed_examples():
    examples = []
    for weights,m in (((1,)*4,2),((1,)*7,3),((1,3,2,7,4,2),3)):
        n = len(weights)
        e, starts, ends, obstruction = optimal(weights,m)
        p = [Q(w,sum(weights)) for w in weights]
        F = pricing.deterministic([a for a,(l,u) in enumerate(zip(starts,ends,strict=True))
                                   for _ in range(l,u+1)],m)
        result = check(p,F)
        assert result["price"] == e
        examples.append({"weights":weights,"width":m,"starts":starts,"endpoints":ends,
                         "lower_witness":obstruction,"writer":F,"result":result})
    return examples


def large_case():
    # Compute memory directly from the weight vector. No controller products or dense kernel.
    n, width = 100003, 61
    weights = [(43*i*i+71*i+23)%251+1 for i in range(n)]
    e, starts, ends, obstruction = optimal(weights,width)
    tests = 0
    for count in range(1,53):
        for size in range(1,count+2):
            assert optimal([1]*count,size)[0] == Q((count-1)//size,count)
            tests += 1
    return {"uniform_checks":tests,"levels":n,"width":width,"mass":sum(weights),"error":e,
            "endpoints":ends,"obstruction":obstruction,"used":len(ends),"obstruction_size":len(obstruction),
            "certificate_checksum":sha256(str((starts,ends,obstruction)).encode()).hexdigest()}


def run():
    return {"exhaustive":exhaustive(),"random":random_laws(),"examples":fixed_examples(),
            "two_starts":conflicting_starts(),"scale":large_case()}
