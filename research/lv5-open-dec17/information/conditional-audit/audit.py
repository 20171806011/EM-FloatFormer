#!/usr/bin/env python3
import itertools as it
import json
from collections import Counter
from fractions import Fraction as F

def poly(x,a,b,i):
    return (x+a*i+b*i*i)%5

def interpolate_at_zero(points, y):
    return sum(y[j] * __import__('functools').reduce(
        lambda p,l: p * (-points[l]) * pow((points[j]-points[l])%5,-1,5) % 5,
        (l for l in range(3) if l!=j), 1) for j in range(3)) % 5

def sensor():
    pair_checks=triple_history_checks=0
    for x in range(5):
        for pair in it.combinations(range(1,5),2):
            c=Counter(tuple(poly(x,a,b,i) for i in pair) for a,b in it.product(range(5),repeat=2))
            assert c==Counter({p:1 for p in it.product(range(5),repeat=2)})
            pair_checks+=1
        for positions in it.combinations(range(1,5),3):
            ticket=lambda a,b:tuple(poly(x,a,b,i) for i in positions)
            c=Counter(ticket(a,b) for a,b in it.product(range(5),repeat=2))
            for y in it.product(range(5),repeat=3):
                assert c[y] == int(interpolate_at_zero(positions,y)==x)
                triple_history_checks+=1
    return pair_checks,triple_history_checks

def mixture(L,n,p,lam):
    q=p+(1-p)*lam
    total=F(0)
    mr=F(0)
    for captures in it.product(list(it.product(range(L),(0,1))),repeat=n):
        w=F(1)
        ratios=[F(1)]*L
        for c,z in captures:
            w*=(p if z else 1-p)/L
            ratios[c]*=(q/p if z else (1-q)/(1-p))
        r=sum(ratios)/L
        total+=w*(r-1)**2
        mr+=w*r
    assert mr==1
    assert total==((1+(1-p)*lam**2/(p*L))**n-1)/L
    return str(total)

if __name__=="__main__":
    a,b=sensor()
    print(json.dumps({"scalar_pair_views_exactly_null":a,
        "scalar_triple_likelihood_truth_checks":b,
        "reduced_exact_chi_square":{"L=3,n=4,p=1/5,lambda=1/4":mixture(3,4,F(1,5),F(1,4)),
            "L=2,n=3,p=1/625,lambda=1/20":mixture(2,3,F(1,625),F(1,20)),
            "L=1,n=5,p=1/2,lambda=1/2":mixture(1,5,F(1,2),F(1,2))},
        "vector_hit_rate_null":"1/625","vector_hit_rate_pure_leak":"1",
        "auxiliary_only_two_read_test_power_above_type_I":0},indent=2))
