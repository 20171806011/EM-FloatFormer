#!/usr/bin/env python3
"""Exact three-point test for the pinned two-point relaxation. No fitting."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
from hashlib import sha256
import sys
if not __debug__:raise RuntimeError('Assertions required')
source=Path(__file__).with_name('source.tsv')
assert sha256(source.read_bytes()).hexdigest()=='ace7acdaed9e72c87cf2382bc9f2502bbda37abcda74585a69b1197aa9399257'
p={}
for row in source.read_text().splitlines()[1:]:
    i,j,w=row.split()
    p[int(i),int(j)]=F(w)
n,h,r=192,190,44
rho=p[0,0]
assert len(p)==10 and rho==F(1,2048) and sum(p.values())==1 and min(p.values())>0
def lam(i,j,u,v):
    # Direct coefficient extraction for low shells of (1+2x+y)^(n-i-j)
    # (1-y)^i (1-2x+y)^j.
    return (2**u*sum((-1)**a*comb(j,a)*comb(n-i-j,u-a)for a in range(u+1))*
              sum((-1)**a*comb(i,a)*comb(n-i-u,v-a)for a in range(v+1)))
def A(u,v):
    return sum(w*lam(i,j,u,v)for (i,j),w in p.items())
assert all(A(k,t-k)==0 for t in [1,2]for k in range(t+1))
assert A(2,1)==A(3,0)==A(1,3)==0
A12,A03=A(1,2),A(0,3)
assert A12==F(14211327101536104,8548237707529)
def test(h,r):
    lhs=F(0)
    for (i,j),w in p.items():
        b=2*(n-i-2*j);c=n-2*i
        u=(b*b-2*n-2*c)//2
        v=b*c-b
        z=(c*c-n)//2
        specs=[(1,0),(0,1),(2,0),(1,1),(0,2)]
        assert [b,c,u,v,z]==[lam(i,j,*g)for g in specs]
        P=3*u+v-z
        R=(1/rho if (i,j)==(0,0) else 0)-1-b-c
        lhs+=w*(P-h*R)**2
    rhs=2*r*(2*A12+3*A03)-n*r*r-4*2*A12
    return lhs,rhs
if __name__=='__main__':
    lhs,rhs=test(h,r)
    assert rhs-lhs==F(1197764101961302607,8548237707529)
    assert test(0,r)[0]>rhs>lhs
    for k,x in [('A12',A12),('A03',A03),('left',lhs),('right',rhs),('gap right-left',rhs-lhs)]:
        print(k,x,float(x))
    print('control h=0',*(float(z)for z in test(0,r)))
