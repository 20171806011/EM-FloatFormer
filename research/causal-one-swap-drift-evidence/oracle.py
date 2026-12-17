"""Exact small checks, Python standard library. Run without -O."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
import json
from math import comb, lcm

if not __debug__:
    raise RuntimeError("Do not disable assertions")

EPS = (Q(0), Q(1,8), Q(1,6), Q(1,5), Q(1,4), Q(1,3))
ACTIVE = (1,2,4)
FOUR = (0,*ACTIVE)
BASE = Q(3,4)


def backgrounds(m):
    return (0, *(1 << i for i in range(3,m)))


def incidence(mask,m):
    """Bitmask D of background states falling on the side with two task swaps."""
    count = (mask & 7).bit_count()
    if count not in (1,2):
        return None
    return sum(1 << j for j,e in enumerate(backgrounds(m))
               if bool(mask & e) == (count == 2))


@lru_cache(None)
def distributions(n):
    # Small rational certificate search. No assumption on denominators is
    # needed: a matching primal/dual certificate is mandatory.
    rows = set()
    for denom in range(1,7):
        for cuts in combinations(range(denom+n-1),n-1):
            gaps = (-1,*cuts,denom+n-1)
            rows.add(tuple(Q(y-x-1,denom) for x,y in zip(gaps,gaps[1:])))
    return sorted(rows)


@lru_cache(None)
def game(n, family):
    if not family:
        return Q(1), (), distributions(n)[0]
    def lower(v):
        return min(sum((v[i] for i in range(n) if d>>i & 1),Q(0)) for d in family)
    nu = max(distributions(n),key=lower)
    k = lower(nu)
    tight = [d for d in family if sum((nu[i] for i in range(n) if d>>i & 1),Q(0)) == k]
    for q in range(1,min(n,len(tight))+1):
        for ds in combinations(tight,q):
            for weights in distributions(q):
                if min(weights) == 0:
                    continue
                rows = tuple(zip(ds,weights))
                loads = [sum((w for d,w in rows if d>>j & 1),Q(0)) for j in range(n)]
                if max(loads) <= k:
                    assert sum(weights)==sum(nu)==1 and max(loads)==lower(nu)
                    return k,rows,nu
    raise AssertionError(("no matching certificates",n,family,k))


def bayes(m,masks,eps,worlds):
    """Literal action optimization, no split-value recurrence.
    A world = (old word, actual swap bit mask, prior weight).
    Independently maximize the final 8-setting decision at each leaf, then
    the second query on each branch, then the first query. Include repeats.
    """
    denom = lcm(*(w.denominator for _,_,w in worlds))
    weights = [int(denom*w) for _,_,w in worlds]
    assert sum(weights)==denom
    goals = [(old^e)&7 for old,e,_ in worlds]
    q,r = eps.denominator,eps.numerator
    queries = [[q*((old^e)>>i & 1) for old,e,_ in worlds] for i in range(m)]
    queries += [[q-r if mask&e else r for _,e,_ in worlds] for mask in masks]
    channels = [([q-x for x in row],row) for row in queries]
    best = 0
    for first in channels:
        total = 0
        for p in first:
            post = [(goal,a*w) for goal,a,w in zip(goals,p,weights) if a*w]
            idx = [i for i,(a,w) in enumerate(zip(p,weights)) if a*w]
            if not idx:
                continue
            arm = 0
            for _,second in channels:
                ans0,ans1 = [0]*8,[0]*8
                for i,(g,v) in zip(idx,post):
                    ans0[g] += v*(q-second[i])
                    ans1[g] += v*second[i]
                arm = max(arm,max(ans0)+max(ans1))
            total += arm
        best = max(best,total)
    return Q(best,denom*q*q), len(queries)**3


def group_score(mask,eps,old,e):
    sides = tuple([s for s in ACTIVE if bool(s&mask)==z] for z in (False,True))
    min(sides,key=len).append(0)
    assert list(map(len,sides)) == [2,2]
    answer = Q(0)
    for flip in (0,1):
        side = sides[bool(mask&e)^flip]
        tested = max(side)
        detected = bool(((old^e)&tested) ^ (old&tested))
        guessed = tested if detected else min(side)
        if (old^guessed)&7 == (old^e)&7:
            answer += eps if flip else 1-eps
    return answer


def locals_score(old,e,guess_missed):
    ans = Q(0)
    for skip in ACTIVE:
        read = 7^skip
        seen = ((old^e)&read) ^ (old&read)
        guessed = seen or (skip if guess_missed else 0)
        ans += Q(((old^guessed)&7)==((old^e)&7),3)
    return ans


def routes(m):
    states = backgrounds(m)+ACTIVE
    count = 0
    for old,e in product(range(8),states):
        s0,s1 = locals_score(old,e,False),locals_score(old,e,True)
        assert s0 == (Q(2,3) if e in ACTIVE else 1)
        assert s1 == int(e in ACTIVE)
        assert BASE*s0 + (1-BASE)*s1 == BASE
    for mask in range(1<<m):
        d = incidence(mask,m)
        if d is None:
            continue
        for j,e in enumerate(states):
            for old,eps in product(range(8),EPS):
                expected = eps if d>>j & 1 else 1-eps
                assert group_score(mask,eps,old,e) == expected
                count += 1
    return count


def check_bank(m,family):
    n = m-2
    k,pi,nu = game(n,family)
    # Enlarge the second-read/first-read menu to the largest bank with this
    # incidence family. All substitutions for the primal were checked in routes.
    masks = [s for s in range(1<<m) if incidence(s,m) in (None,*family)]
    tasks = backgrounds(m)+ACTIVE
    trees = 0
    results = {}
    for ep in EPS:
        b,h = 1-ep,1-2*ep
        val = max(BASE,(b+2*h*k)/(1+3*h*k))
        a = (1-b+h*k)/(3*b-2) if 4*b-3 > h*k else Q(1)
        worlds = [(0,e,w/(1+3*a)) for e,w in zip(tasks,(*nu,a,a,a))]
        dual,count = bayes(m,masks,ep,worlds)
        assert dual == val,(m,family,k,ep,val,dual)
        trees += count
        if val > BASE:
            mix = 1/(1+3*h*k)
            perf = []
            for j,e in enumerate(tasks):
                group = sum(w*(ep if d>>j&1 else b) for d,w in pi)
                perf.append(mix*group+(1-mix)*locals_score(0,e,False))
            assert min(perf)==val
        results[str(ep)] = str(val)
    return k,trees,results


def signatures():
    # All 2^16 physical menus at m=4, including empty and full group.
    grouped = Counter()
    m = 4
    for outside in range(m):
        t = 15^(1<<outside)
        bits = []
        for s in range(16):
            n = (s&t).bit_count()
            tag = (int(n==1) + 2*int(bool(s>>outside&1)==(n==2)))
            bits.append(1<<tag if n in (1,2) else 0)
        a = [0]
        for bit in bits:
            a += [v|bit for v in a]
        grouped.update(a)
    assert len(grouped)==16 and sum(grouped.values())==4*65536
    return dict(sorted(grouped.items()))


def bank_suite():
    out = {}
    for n in (1,2,3,4):
        m = n+2
        examples = {}
        geometry = Counter()
        trees = 0
        families = [tuple(d for d in range(1<<n) if code>>d & 1)
                    for code in range(1<<(1<<n))] if n<=3 else [(1,6,10,12)]
        for family in families:
            k,count,vals = check_bank(m,family)
            geometry[str(k)] += 1
            trees += count
            if str(k) in examples:
                assert examples[str(k)] == vals
            examples[str(k)] = vals
        if n==4:
            assert geometry=={"2/5":1}
        out[m] = dict(families=len(families),by_lambda=dict(geometry),
                      settings_by_epsilon=examples,ordered_adaptive_trees=trees,
                      group_route_cases=routes(m))
    return out


def thresholds():
    out = {}
    for m in range(3,7):
        pairs = list(combinations(range(m),2))
        triples = [sum(1<<j for j,p in enumerate(pairs) if set(p)<=set(t))
                   for t in combinations(range(m),3)]
        feasible = Counter(s.bit_count() for s in range(1<<len(pairs))
                           if all(s&t for t in triples))
        assert min(feasible)==comb(m,2)-m*m//4
        out[m] = dict(pair_banks=1<<len(pairs),minimum=min(feasible),
                      minimizers=feasible[min(feasible)])
    return out


def decoder_tables():
    histogram = Counter()
    for table in product(range(8),repeat=4):
        centers = [x for x in range(8) if all(x^i in table for i in FOUR)]
        histogram[len(centers)] += 1
    assert histogram == {0:3904,1:192}
    return dict(histogram)


def old_read_check():
    # Optional appendix only. Exact Bayesian envelopes under two priors,
    # including nuisance old bits. Then check the hypergeometric mixture.
    inner=outer=0
    m7={}
    for ep in EPS:
        b = max(BASE,1-ep)
        for bg in (1-b,Q(0)):
            for j in range(4):
                worlds = [(old,e,(bg if not e else (1-bg)/3)/(1<<j))
                          for old,e in product(range(1<<j),FOUR)]
                got,_ = bayes(3,range(8),ep,worlds)
                assert got == (1-bg if j==0 else (Q(1,2) if j==3 else bg+(1-bg)*Q(2,3)))
                inner+=1
        for m in range(3,11):
            for d in range(m+1):
                p = [Q(comb(d,3-j)*comb(m-d,j),comb(m,3)) for j in range(4)]
                z,o,t,u = p
                v = o+t
                beta = z + Q(2,3)*v + u/2 - (1-b)*max(0,z-v/3)
                x = min(z,v/3)
                active = x+(z-x)*b+Q(2,3)*v+u/2
                back = (z-x)*b+v+u/2
                assert min(active,back)==beta==min(z*b+v*(1-b/3)+u/2,z+Q(2,3)*v+u/2)
                outer+=1
                if ep==Q(1,8) and m==7:
                    m7[d] = str(beta)
    return dict(dual_dp_checks=inner,mixture_checks=outer,m7_eps_one_eighth=m7)


def main():
    ret = dict(eps=[str(e) for e in EPS],banks=bank_suite(),
               four_port_signatures=signatures(),minimum_banks=thresholds(),
               center_multiplicity=decoder_tables(),appendix=old_read_check())
    print(json.dumps(ret,sort_keys=True,indent=2))

if __name__ == "__main__":
    main()
