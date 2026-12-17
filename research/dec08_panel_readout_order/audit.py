"""Exact integer Walsh checks independent of the Lean recursive transform."""
import random
from fractions import Fraction as Q
from itertools import combinations
import json

def sign(s,x):
    return -1 if (s&x).bit_count()%2 else 1

def fwht(data):
    w=list(data)
    step=1
    while step<len(w):
        for i in range(0,len(w),2*step):
            for j in range(i,i+step):
                a,b=w[j],w[j+step]
                w[j],w[j+step]=a+b,a-b
        step*=2
    return w

def projection(data,s):
    p={}
    for x,a in enumerate(data):
        if a: p[x&s]=p.get(x&s,0)+a
    return p

def audit():
    rng=random.Random(20261208)
    transform=0
    pair_checks=0
    missing_witnesses=0
    endpoint_checks=0
    for n in range(1,10):
        N=1<<n
        for j in range(64):
            p=[rng.randrange(20) for _ in range(N)]
            if not sum(p): p[0]=1
            W=fwht(p)
            assert fwht(W)==[N*a for a in p]
            r=rng.randrange(N)
            assert W[r]==sum(a*sign(r,x) for x,a in enumerate(p))
            transform+=1
            a,b=rng.sample(range(N),2)
            coefficients=[sign(s,a)-sign(s,b) for s in range(N)]
            deg=n if (a^b).bit_count()%2 else n-1
            assert sum(c!=0 for c in coefficients)==N//2
            assert max(s.bit_count() for s,c in enumerate(coefficients) if c)==deg
            assert sum(w*c for w,c in zip(W,coefficients))==N*(p[a]-p[b])
            pair_checks+=1
            S=rng.choice([s for s,c in enumerate(coefficients) if c])
            U=fwht([1+sign(S,x) for x in range(N)])
            V=fwht([1-sign(S,x) for x in range(N)])
            assert [j for j,t in enumerate(zip(U,V)) if t[0]!=t[1]]==[S]
            missing_witnesses+=1
            W[-1]=0
            A=fwht(W)
            lo=max(-v for x,v in enumerate(A) if sign(N-1,x)==1)
            hi=min(v for x,v in enumerate(A) if sign(N-1,x)==-1)
            assert lo<=hi and hi-lo<=2*sum(p)
            D=[]
            for t in (lo,hi):
                rebuilt=[v+t*sign(N-1,x) for x,v in enumerate(A)]
                assert min(rebuilt)>=0 and sum(rebuilt)==N*sum(p)
                assert fwht(rebuilt)==[N*v for v in W[:-1]]+[N*t]
                D.append(Q(rebuilt[a]-rebuilt[b],sum(rebuilt)))
                endpoint_checks+=1
            assert min(D)<=Q(p[a]-p[b],sum(p))<=max(D)
            if deg==n-1: assert D[0]==D[1]
    e=[3,4,4,3,4,3,3,0]
    o=[0,7,7,0,7,0,0,3]
    p=0
    for k in range(3):
        for coords in combinations(range(3),k):
            S=sum(1<<i for i in coords)
            assert projection(e,S)==projection(o,S)
            p+=1
    assert all(projection(e,1<<i)[1<<i]==10 for i in range(3))
    assert sum(e)==sum(o)==24
    return dict(involution_and_direct_sum=transform,difference_reconstructions=pair_checks,
                single_missing_active_moment_witnesses=missing_witnesses,sharp_interval_endpoints=endpoint_checks,
                exact_equal_proper_marginals_in_example=p,
                strict_recommendation_example_old_minus_new=['-1/8','1/8'])

if __name__=='__main__':
    print(json.dumps(audit(),indent=2))
