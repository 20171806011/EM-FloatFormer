#!/usr/bin/env python3
"""Exhaustive H-independent (distance 2 forbidden, distance 1 allowed) tests."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import sys
if not __debug__:raise RuntimeError('Assertions required')
tiny=run_path(str(Path(__file__).with_name('small.py')))
shell,word=tiny['shell'],tiny['word']
def all_independent(n,slice4=None):
    a=range(4**n) if slice4 is None else slice4
    compatible={x:sum(1<<y for y in a if y>x and sum(shell(x^y,n))!=2)for x in a}
    def rec(s,t):
        while t:
            u=t&-t
            x=u.bit_length()-1
            t-=u
            yield s|u
            yield from rec(s|u,t&compatible[x])
    return rec(0,sum(1<<x for x in a))
def checker(n,sets):
    N=4**n
    tab=[shell(k,n) for k in range(N)]
    layers=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(1,2),(0,3),(2,1),(1,3)]
    masks=[[sum(1<<y for y in range(N)if tab[x^y]==s)for s in layers] for x in range(N)]
    eig=[]
    for k,(i,j) in enumerate(tab):
        b=2*(n-i-2*j);c=n-2*i
        signs=sum(1<<y for y in range(N)if (y&k).bit_count()%2)
        eig.append((3*((b*b-2*n-2*c)//2)+b*c-b-(c*c-n)//2,1+b+c,signs))
    cases=Counter()
    with_one=with_13=with_21=0
    totals=[0,0,0]
    for S in sets:
        m=S.bit_count()
        cases[m]+=1
        v=w=u=d=J=0
        AA=[0]*10
        lhs0=lhs1=0
        for t,mm in enumerate(masks):
            f,X,Y,U,V,W=[(S&mask).bit_count() for mask in mm[:6]]
            if f:
                for t1,mask in enumerate(mm):AA[t1]+=(S&mask).bit_count()
            assert Y<=1
            if Y:
                v+=V;w+=W;u+=U;d+=f+X;J+=V*W
            P=3*U+V-W;R=1-f-X-Y
            lhs0+=(P-190*R)**2
            lhs1+=(P-2*R)**2
        a00,a10,a01,a20,a11,a02,a12,a03,a21,a13=AA
        assert (a00,a20,a11,a02)==(m,0,0,0)
        assert v==2*a12+(n-1)*a10 and w==3*a03+(n-1)*a01
        assert u==a21 and d==a01+a10
        assert J<=v+3*a13
        with_one+=(a10+a01>0);with_13+=(a13>0);with_21+=(a21>0)
        totals[0]+=J;totals[1]+=v;totals[2]+=3*a13
        p1=p2=0
        for k,(a,b,mask)in enumerate(eig):
            z=m-2*(mask&S).bit_count()
            res=b*z-N*(k==0)
            p1+=(a*z+190*res)**2
            p2+=(a*z+2*res)**2
        for lhs,out,h,r in [(lhs0,p1,190,44),(lhs1,p2,2,1)]:
            assert lhs*N==out
            assert 4*J>=2*r*(v+w-3*u-h*d)-m*n*r*r-lhs
    print('n',n,'all nonempty H-independent by size',dict(sorted(cases.items())),'total',sum(cases.values()))
    print('with distance 1, A13>0, A21>0:',with_one,with_13,with_21,'raw J numerator sum',totals[0])
    assert with_one
    return cases

def sharp():
    # A single ordered pair y,z can have three different centers. All words
    # below are five-symbol words inside a 4-slot footprint plus one extra slot.
    z=0
    y=word((1,3,3,3,0))
    a=word((0,3,0,0,0))
    b=word((0,0,3,3,3))
    S=[z,y,a,b]
    assert all(sum(shell(x^w,5))!=2 for x,w in combinations(S,2))
    ts=[t for t in range(4**5) if shell(t^y,5)==(1,1) and shell(t^z,5)==(0,2)
        and any(shell(x^t,5)==(0,1)for x in S)]
    assert len(ts)==3
    print('ordered A13 pair has 3 eligible centers:',ts,'for (y,z)=',(y,z),'in',S)
if __name__=='__main__':
    sharp()
    cases=checker(3,all_independent(3))
    assert cases[1]==64 and cases[2]==64*(63-27)//2
    small4=[0,63,211,227,244,248,220,236,124,188,252,241,85,149,213,101]
    test4=checker(4,all_independent(4,small4))
    # Independent subset count via all bit masks on the four-slot slice.
    incompatible=[(1<<i)|(1<<j)for i,j in combinations(range(16),2)
                  if sum(shell(small4[i]^small4[j],4))==2]
    check=Counter(b.bit_count() for b in range(1,65536) if not any(b&w==w for w in incompatible))
    assert test4==check
    alt=small4[:8]+[x^253 for x in small4[:8]]
    assert len(set(alt))==16
    print('Additional length-4 slice with A13 pairs:',alt)
    cases=checker(4,all_independent(4,alt))
    incompatible=[(1<<i)|(1<<j)for i,j in combinations(range(16),2)
                  if sum(shell(alt[i]^alt[j],4))==2]
    assert cases==Counter(b.bit_count() for b in range(1,65536) if not any(b&w==w for w in incompatible))
    print('PASS robust three-point test')
