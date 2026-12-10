#!/usr/bin/env python3
"""Independent exact arithmetic checks for Fourier rank and finite tolerance covers."""
from fractions import Fraction as F
from itertools import combinations,product
import json

Z=(F(0),F(0))
ONE=(F(1),F(0))


def div(a,b):
    d=b[0]*b[0]+b[1]*b[1]
    assert d
    return ((a[0]*b[0]+a[1]*b[1])/d,(a[1]*b[0]-a[0]*b[1])/d)


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))


def mul(a,b):
    a,b,c,d=*a,*b
    return (a*c-b*d,a*d+b*c)


def pow_(z,k):
    r=ONE
    for _ in range(k):
        r=mul(r,z)
    return r


def rank(A):
    if not A:
        return 0
    A=list(map(list,A)); p=0
    for j in range(len(A[0])):
        w=next((i for i in range(p,len(A)) if A[i][j]!=Z),None)
        if w is None:
            continue
        A[p],A[w]=A[w],A[p]
        for i in range(p+1,len(A)):
            s=div(A[i][j],A[p][j])
            A[i]=[sub(u,mul(s,v)) for u,v in zip(A[i],A[p],strict=True)]
        p+=1
        if p==len(A):
            break
    return p


def tangent(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


def solve_interval_cover(values,w):
    """Independent exact subset-cover recursion, no earliest-point assumption."""
    n=len(values)
    choices=[]
    for m in range(1,1<<n):
        s=[p for i,p in enumerate(values) if (m>>i)&1]
        if max(s)-min(s)<=w:
            choices.append(m)
    dp=[0]+[n]*(2**n-1)
    for m in range(1,2**n):
        dp[m]=min(1+dp[m^c] for c in choices if m&c==c)
    return dp[-1]


def check():
    from replay import cover, calc, decode, MENU, gain
    ph=[tangent(F(j,5)) for j in (-8,-5,-2,-1,1,2,5,8)]
    assert len(set(ph))==8 and all(a*a+b*b==1 for a,b in ph) and ONE not in ph
    nr=0
    for n in range(2,10):
        for k in range(6):
            for zs in combinations(ph,k):
                rows=[[mul(mul(z,sub(z,ONE)),pow_(z,j)) for j in range(n-2)] for z in zs]
                assert rank(rows)==min(n-2,k)
                nr+=1
    ng=0
    for t in range(1,8):
        for v in combinations(range(-3,4),t):
            for w in [0,1,2,3,5]:
                assert cover(v,w)==solve_interval_cover(v,w)
                ng+=1
    nd=0
    for row in product(range(-2,3),repeat=3):
        for z in MENU.values():
            res,rev,d=calc(row,z)
            assert res==decode(row[0],sum(row),row[1],z)
            assert d==3*z[2]**2 and rev==(sum(row)*z[2]**2,0)
            # Compare a genuinely different block with the same two atom fields.
            twin=(row[0],row[1]+1,row[2]-1)
            res2,rev2,_=calc(twin,z)
            assert rev2==rev
            assert F(max(abs(t-s) for s,t in zip(res,res2,strict=True)),d)==gain(z)
            nd+=1
    a,b=(1,1,-1),(1,-1,1)
    ya,ra,d=calc(a,(0,1,1))
    yb,rb,_=calc(b,(0,1,1))
    assert (ya,ra,yb,rb,d)==((2,1),(1,0),(0,-1),(1,0),3)
    assert F(sum(y*y for y in ya),d*d)==F(5,9)
    assert F(sum(y*y for y in yb),d*d)==F(1,9)
    print(json.dumps({'complex_exact_rank_checks':nr,'integer_subset_cover_checks':ng,
                      'atomic_pair_transform_checks':nd,'power_counterexample':True},indent=2,sort_keys=True))


if __name__=='__main__':
    check()
