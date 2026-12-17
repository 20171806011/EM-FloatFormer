#!/usr/bin/env python3
"""Exact finite audit of the query-mass, thinning, and scale reductions."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from math import ceil
from random import Random


def law_pairs(q):
    # Testing attained endpoint spans suffices for all real intervals.
    q=sorted(q)
    for i,l in enumerate(q):
        for j in range(i,len(q)):
            yield q[j]-l,F(j-i+1,len(q))


def key(a, dep):
    parts=2**dep
    return min(parts-1,(a*parts).__floor__())


def screening(query, actions, bad, levels):
    n=len(query)
    assert len(actions)==n
    count = [Counter(key(a,k) for a in actions) for k in range(levels)]
    damaged = [Counter(key(actions[i],k) for i in bad) for k in range(levels)]
    seen_sparse = set()
    seen_ancestor = set()
    for i,a in enumerate(actions):
        for k in range(levels):
            b=key(a,k)
            if F(count[k][b],n)<F(1,8*2**k):
                seen_sparse.add(i)
            if 4*damaged[k][b]>count[k][b]:
                seen_ancestor.add(i)
    keep = set(range(n)) - seen_sparse - seen_ancestor - bad
    assert F(len(seen_sparse),n)<=F(1,8)
    assert len(seen_ancestor)<=4*len(bad)
    assert F(len(keep),n)>=1-F(1,8)-F(5*len(bad),n)
    return keep,count


def main():
    rng=Random(9931)
    query_laws=screen_sets=ancestor_checks=0
    for P in (16,32,128,257):
        # Irregular inputs: one possible offset per bin, and up to 3/4
        # bins can be empty. No assumption about uniform query spacing.
        for kind in range(5):
            ids=[j for j in range(P) if kind==0 or j%4<=kind%4]
            q=sorted(F(j,P)+F(rng.randint(1,99),100*P) for j in ids)
            assert 4*len(q)>=P
            D,delta=F(4),F(8,P)
            assert all(mass<=D*w+delta for w,mass in law_pairs(q))
            query_laws+=1
            for ac in range(4):
                a=[(x if ac==0 else F(1,4) if ac==1 else
                    (F(i%7,7)+x)/2 if ac==2 else
                    F(rng.randrange(1025),1024)) for i,x in enumerate(q)]
                for divisor in (17,47,101,263):
                    lbad={i for i in range(len(q)) if (i+1)%divisor==0}
                    rbad={i for i in range(len(q)) if (i+3)%divisor==0}
                    ls,counts=screening(q,a,lbad,12)
                    rs,_=screening(q,a,rbad,12)
                    screen_sets+=2
                    for k in range(12):
                        h=F(1,2**k)
                        keys=[key(a_i,k) for a_i in a]
                        common=defaultdict(list)
                        for j in range(len(q)):
                            if j not in lbad and j not in rbad:
                                common[keys[j]].append(q[j])
                        for b in {keys[i] for i in ls&rs}:
                            group=common[b]
                            mass=F(len(group),len(q))
                            assert mass>=F(counts[k][b],2*len(q))>=h/16
                            if h>=32*delta:
                                assert D*(max(group)-min(group))>=h/32
                            ancestor_checks+=1


    random_fail_checks = brute = 0
    for P in range(4,101):
        # Count every ordered outcome by its number of occupied bins.
        w=[1]+[0]*P
        for _ in range(P):
            w=[k*w[k]+(P-k+1)*w[k-1] if k else 0 for k in range(P+1)]
        assert sum(w)==P**P
        fail=sum(w[k] for k in range(P+1) if 4*k<P)
        assert fail*2**P<=P**P
        random_fail_checks+=1
        if P<=6:
            direct=Counter(len(set(sample)) for sample in product(range(P),repeat=P))
            assert all(direct[k]==v for k,v in enumerate(w))
            brute+=P**P

    shifts=ceil_checks=0
    for u,d in product(range(-20,21),range(-20,21)):
        assert -u*u+4*d*u-2*d*d==-(u-2*d)**2+2*d*d
        shifts+=1
    for n in range(1,100):
        for d in range(n,101):
            P=ceil(F(d,n))
            assert d<=n*P<=2*d and P==(d+n-1)//n
            ceil_checks+=1

    print(f"{query_laws} exact empirical interval laws; {screen_sets} separate state screenings; {ancestor_checks} common-ancestor checks")
    print(f"{random_fail_checks} exact random occupancy tails, including direct {brute} draws for small bins")
    print(f"{shifts} likelihood polynomials; {ceil_checks} exact included-grid denominator cases")
    print("all deterministic audits passed; no RF, inference or simulated Gaussian needed")


if __name__ == "__main__":
    main()
