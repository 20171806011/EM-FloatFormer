#!/usr/bin/env python3
"""Direct radius-2 convolution. This path does not need the Walsh norm formula."""
from fractions import Fraction as F
from itertools import product
from math import comb

def kernel(n,h):
    return {(0,0):h,(1,0):h,(0,1):h,(2,0):3,(1,1):1,(0,2):-1}
def shape(z):return (sum(x in (1,2)for x in z),z.count(3))

def overlap(n,h,u,v):
    # The two roots differ in u slots by 1 and v slots by 3.
    # Enumerate center displacements inside these slots and integrate out
    # untouched slots using exact symbol multiplicities.
    K=kernel(n,h)
    d=[1]*u+[3]*v
    count=0
    left=n-u-v
    for t in product(range(4),repeat=u+v):
        p,q=shape(t)
        a,b=shape(tuple(x^y for x,y in zip(t,d)))
        for i in range(min(2,left)+1):
            for j in range(min(2-i,left-i)+1):
                mult=comb(left,i)*comb(left-i,j)*2**i
                count+=mult*K.get((p+i,q+j),0)*K.get((a+i,b+j),0)
    return count
def coefs(n,h):
    return {(u,k-u):overlap(n,h,u,k-u)for k in range(min(n,4)+1)for u in range(k+1)}
def total(n,h):
    return h*(1+3*n)+15*comb(n,2)

def small():
    for n in [3,4]:
        for h in [190,2,0]:
            K=kernel(n,h)
            words=list(product(range(4),repeat=n))
            assert total(n,h)==sum(K.get(shape(w),0)for w in words)
            vals=coefs(n,h)
            for k in set(map(shape,words)):
                u,v=k
                d=[1]*u+[3]*v+[0]*(n-u-v)
                assert vals[k]==sum(K.get(shape(x),0)*K.get(shape(tuple(a^b for a,b in zip(d,x))),0) for x in words)
        # Mean inverse density over mixtures bracketed by an integer secant.
        # Every possible nonempty size m, all integer endpoint bounds.
        for m in range(1,4**n+1):
            rho=F(m,4**n)
            low=(4**n)//m
            high=low+1
            assert F(1,rho)<=low+high-low*high*rho
    print('PASS small direct and combinatorial convolution, n = 3,4; inverse-density secant.')
if __name__=='__main__':small()
