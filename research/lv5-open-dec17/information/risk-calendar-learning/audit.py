#!/usr/bin/env python3
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb
from json import dumps

def subsets(n):
    return [s for k in range(n+1) for s in combinations(range(n),k)]

def cost(L,r,D):
    if not D:return 0
    return sum(min(r,b-a) for a,b in zip(D,D[1:]+(L+D[0],)))

def bound_bec(L,r,W,b,p):
    k=0 if W<r else (W-r+1 if W<L else L)
    return sum(F(comb(b,n))*p**(b-n)*(1-p)**n*min(F(1),F(k*(2**n),L))
               for n in range(b+1))

def bound_bsc(L,W,b,p):
    rem=F(min(W,L),L)
    s=F(0)
    for j in range(b+1):
        q=F(comb(b,j),2**b)
        v=min(q,rem)
        s+=v/q*comb(b,j)*p**j*(1-p)**(b-j)
        rem-=v
    return s

def exhaustive(L,r,W,b,p,channel):
    good_lists=[D for D in subsets(L) if cost(L,r,D)<=W]
    queries=list(subsets(L))
    @lru_cache(None)
    def f(w,n):
        if n==0:
            return max(sum((w[i] for i in D),F(0)) for D in good_lists)
        best=F(0)
        for q in queries:
            if channel=="BEC":
                left=tuple((1-p)*w[i] if i not in q else F(0) for i in range(L))
                right=tuple((1-p)*w[i] if i in q else F(0) for i in range(L))
                er=tuple(p*x for x in w)
                z=f(left,n-1)+f(right,n-1)+f(er,n-1)
            else:
                left=tuple((1-p if i not in q else p)*w[i] for i in range(L))
                right=tuple((1-p if i in q else p)*w[i] for i in range(L))
                z=f(left,n-1)+f(right,n-1)
            best=max(best,z)
        return best
    return f((F(1,L),)*L,b)

if __name__=="__main__":
    bec=bsc=0
    for r in range(1,5):
        for W in range(5):
            for b in range(3):
                p=F(1,3)
                assert exhaustive(4,r,W,b,p,"BEC")==bound_bec(4,r,W,b,p)
                bec+=1
    for W in range(5):
        for p in [F(1,10),F(1,3),F(1,2)]:
            for b in range(3):
                assert exhaustive(4,1,W,b,p,"BSC")==bound_bsc(4,W,b,p)
                bsc+=1
    ex=bound_bsc(16,3,3,F(1,10))
    assert ex==F(1539,2000)
    assert bound_bec(8,1,2,3,F(1,3))==F(31,36)
    print(dumps({"bec_adaptive_exact_matches":bec,"bsc_adaptive_exact_matches":bsc,
        "BSC_L16_b3_W3_p1_10_exact_success":str(ex),
        "BEC_L8_b3_W2_p1_3_exact_success":str(bound_bec(8,1,2,3,F(1,3)))},indent=2))
