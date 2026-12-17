#!/usr/bin/env python3
"""Exact arithmetic; no fitted quantities, model, samples, or external deps."""
import itertools
import json
import math
from fractions import Fraction as F
from collections import Counter


def rank_tail(scores, i, eligible):
    return {j for j in eligible if scores[j] >= scores[i]}


def weighted_envelope(scores, i, a, u, w):
    t = {j for j in u if scores[j] >= scores[i]}
    num = sum(w[j] for j in t)
    return F(num, num + sum(w[j] for j in a-t))


def iidPair(accept,n=3):
    v=[(i,j) for i,j in itertools.product(range(n),repeat=2) if accept(i,j)]
    return F(sum(i>j for i,j in v),len(v)) if v else None


def enumerate_envelope():
    checked=0
    for n in range(1,5):
        universe=set(range(n))
        for s in itertools.product(range(3),repeat=n):
            for kind in itertools.product(range(3),repeat=n): # certain / unknown / excluded
                a={j for j,k in enumerate(kind) if k==0}
                u={j for j,k in enumerate(kind) if k!=2}
                maybe=sorted(u-a)
                ps=[a|{j for j,m in zip(maybe,x) if m}
                    for x in itertools.product((False,True),repeat=len(maybe))]
                for i in a:
                    for w in ([1]*n,list(range(1,n+1))):
                        val=max(F(sum(w[j] for j in rank_tail(s,i,e)),sum(w[j] for j in e)) for e in ps)
                        assert val==weighted_envelope(s,i,a,u,w)
                        checked+=1
    return checked


def enumerate_superuniform():
    checked=0
    for n in range(1,7):
        for s in itertools.product(range(3),repeat=n):
            for flags in range(1,1<<n):
                elig={j for j in range(n) if flags>>j&1}
                tails={j:len(rank_tail(s,j,elig)) for j in elig}
                for k in range(len(elig)+1):
                    assert sum(v<=k for v in tails.values()) <= k
                    checked+=1
    return checked


def enumerate_orbits():
    checked=0
    for n in range(2,5):
        bag=tuple(range(n))
        perms=list(itertools.permutations(bag))
        for e in range(1,1<<n):
            accepted=[z for z in perms if e>>z[0]&1]
            w=Counter(z[0] for z in accepted)
            elig={j for j in bag if e>>j&1}
            assert set(w)==elig and len(set(w.values()))==1
            pv=[F(len(rank_tail(bag,z[0],elig)),len(elig)) for z in accepted]
            for t in range(len(elig)+1):
                alpha=F(t,len(elig))
                assert F(sum(x<=alpha for x in pv),len(pv))<=alpha
                checked+=1
    return checked


def main():
    base=iidPair(lambda *_:True)
    high=iidPair(lambda i,j:i==2)
    lo=iidPair(lambda i,j:i==0)
    assert (base,high,lo)==(F(1,3),F(2,3),F(0))
    assert all(iidPair(lambda i,j:flags>>i&1,2)<=F(1,2) for flags in range(1,4))
    assert iidPair(lambda i,j:i>j)==1
    # Uniform Z3 base, group product tuples. Exact preselection orbit argument.
    for copies in (1,2,3,4):
        v=[(g, *((g+h)%3 for h in v)) for g in range(3)
           for v in itertools.product(range(3),repeat=copies-1)]
        assert len(v)==len(set(v))==3**copies
    # Nonuniform original-label distribution retained under known weights.
    assert weighted_envelope([0,1,2,3,4],4,{0,1,2,4},set(range(5)),[1]*5)==F(1,4)
    assert weighted_envelope([0,1,2,3,4],4,{4},set(range(5)),[1]*5)==F(1)
    print(json.dumps(dict(
        Z3_original_only=dict(unselected=str(base),accept_high=str(high),accept_low=str(lo),conditional_inflation_vs_nominal='4/3'),
        exact_partial_eligibility_tests=enumerate_envelope(),
        exact_tie_rank_checks=enumerate_superuniform(),
        uniformly_labeled_orbit_checks=enumerate_orbits(),
        group_tuple_bijection='Z3, 1 to 4 copies',
        scope='finite counting/symbolic only; not an empirical RF or cross-mother validation'
    ),indent=2,sort_keys=True))

if __name__=='__main__':main()
