#!/usr/bin/env python3
"""Independent upper bounds for arbitrary binary gates using their matched inputs.
Run with 'python3 -B paired.py'. Python 3.10+, no third-party verification code.
The all-D2 cyclic case invokes the separately established INCIDENCE theorem.
"""
from itertools import product
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
from paired_paths import (q,r,p,D,E,B,F,bit,bit2,bits,fval,kernel,ceil,
                           templates,cross,closed,long_paths)

assert __debug__
KERNEL=lru_cache(None)(kernel)
G=F+(0,5,10,15)
assert set(G)==set(range(16))-{3,12}
LIM=Q(365,1000)
CAP=Q(175,10000)
PRICE=Q(404,1000)
SCALE=10**12
CASES=((2,0),(2,1),(4,0),(4,1),(4,2),(4,3))
def check_local():
    q0=Q(452635694306432,10**15)
    r0=Q(283617917258245,10**15)
    q1=Q(q,D);r1=Q(r,D);p0=Q(p,D)
    p1=1+q1*q1+2*q1*r1*r1
    assert 0<r0<r1<q0<q1<1 and q1>Q(452635694308432,10**15)
    assert r1>Q(283617917258445,10**15) and p0<1+q0*q0+2*q0*r0*r0
    assert 1>2*q1*(1-r0) and q0*(1+r0)>2*r1
    assert q1*(1-r0*r0)/p0<LIM
    # For D1, M=max_b sum_y K and A=sum_y max_b K - M.
    # Changing the controlling bit changes at most one mismatch.
    # Bound the weighted conditional mean at both endpoints of the tilt interval.
    m1=m2=0
    for f,g,a in product(F,G,bit):
        M=[];A=[]
        for x in bit:
            def lower(y,b):
                j=(x^fval(f,y,a))+(y^fval(g,x,b))
                return q0**(x+y)*r0**j/p1
            low=max(sum(lower(y,b) for y in bit) for b in bit)
            both=sum(max(Q(KERNEL(f,g,x,y,a,b),B) for b in bit) for y in bit)
            M.append(low);A.append(both-low)
            m1=max(m1,A[-1]/M[-1])
        m2=max(m2,*((A[0]+t*A[1])/(M[0]+t*M[1]) for t in (r0,1/r0)))
    assert m1<Q(382,1000) and m2<Q(347,1000)
    assert Q(382*347,10**6)<LIM**2
    print('D0 activation < .365, D1 pointwise < .382, tilted mean < .347')
    d=2/(1+LIM)
    eta=(d**5-1)/5
    rate=eta*(1+LIM)**2*CAP
    # exp(rate*sigma) <= 1/(1-rate*sigma).
    assert rate*CAP<1 and LIM+rate+PRICE*rate*CAP<PRICE
    print('matching cost covered at activity .365, cap .0175, price .404')

def canonical(f):return (8,6) if f==2 else (4,6)
def flip(g):return (g>>2)+((g&3)<<2)
def admissible(f):return tuple(t for g in canonical(f) for t in (g,flip(g)))
def records(f,n,g,h):
    # n ordinary D2 cells. Retained X_1..X_(n+1), Y_0..Y_n.
    # The outputs of the two omitted cells are u=X_0, v=Y_(n+1).
    for X in bits(n+1):
        for Y in bits(n+1):
            z=1
            for i in range(n):
                z*=KERNEL(f,f,X[i],Y[i+1],Y[i],X[i+1])
            A=[KERNEL(f,g,Y[0],u,X[0],a) for a,u in bit2]
            C=[KERNEL(f,h,X[-1],v,Y[-1],b) for b,v in bit2]
            W=[z*A[2*a+u]*C[2*b+v] for a,b,u,v in bits(4)]
            yield X,Y,W
def mass_test(f,n,g,h):
    return sum(max(sum(W[j:j+4]) for j in (0,4,8,12)) for X,Y,W in records(f,n,g,h))
def raw(f,n,g,h,i,j):
    # An address indexed -1 is external, 0 points at the other omitted bit,
    # 1,...,n points at an internal D2 bit. If only one input is external
    # the same dummy variable t can occupy both external slots.
    s=extra=0
    for X,Y,W in records(f,n,g,h):
        rows=[]
        for t in bit:
            row=[]
            for u,v in bit2:
                a=t if i<0 else v if i==0 else Y[i]
                b=t if j<0 else u if j==0 else X[j-1]
                row.append(W[8*a+4*b+2*u+v])
            rows.append(row)
        mass=max(map(sum,rows))
        extra+=sum(map(max,zip(*rows)))-mass
        s+=mass
    return s,extra
def internals():
    hi0=hi1=act=zero=one=0
    for f,n in CASES:
        div=B**(n+2)
        allowed=admissible(f)
        for g,h in product(G,repeat=2):
            total=mass_test(f,n,g,h)
            if total<div:continue
            assert g in allowed and h in allowed,(f,n,g,h)
            for i,j in product(range(-1,n+1),repeat=2):
                if (i,j) in ((0,0),(-1,-1)):continue
                s,A=raw(f,n,g,h,i,j)
                assert s<div and A<=LIM*s,(f,n,g,h,i,j)
                if i==-1 or j==-1:
                    one+=1;hi1=max(hi1,ceil(E*s,div));act=max(act,ceil(E*A,s))
                else:
                    zero+=1;hi0=max(hi0,ceil(E*s,div))
    print('internal addresses, zero/one external',zero,one,
          'masses, activation /',E,hi0,hi1,act,flush=True)

def strategies():
    # position = -1 denotes no switch. Otherwise the specified input is fixed
    # to t, and its own output is drawn as a constant. No new dependency edges.
    for w in bits(4):yield (-1,-1,w)
    for j,t,v0,v1,u in bits(5):
        yield (j,t,(u,u,v0,v1) if j==0 else (v0,v1,u,u))
STRATS=tuple(strategies())
def accepts(row,s):
    a,b,u,v=row
    j,t,w=s
    return (j<0 or (a,b)[j]==t) and w[a]==u and w[2+b]==v
COVERS=tuple(tuple(i for i,s in enumerate(STRATS) if accepts(row,s)) for row in bits(4))
def switch_cases():
    for f,n in CASES:
        for g,h in product(canonical(f),repeat=2):yield f,n,g,h
def switches():
    hi=cap=0
    with Path(__file__).with_name('paired.tbl').open() as fp:
        for f,n,g,h in switch_cases():
            assert tuple(map(int,fp.readline().split()))==(f,n,g,h)
            sums=[0]*48;div=B**(n+2)
            for X,Y,W in records(f,n,g,h):
                v=list(map(int,fp.readline().split()))
                assert len(v)==48 and min(v)>=0
                for a,idx in zip(W,COVERS):
                    assert sum(v[i] for i in idx)*div>=SCALE*a,(f,n,g,h,X,Y)
                sums=[x+y for x,y in zip(sums,v)]
            off=0;sw=[[0,0],[0,0]];act=[0,0,0]
            for m,(j,t,w) in zip(sums,STRATS):
                if j>=0:
                    sw[j][t]+=m
                else:
                    off+=m
                    a=w[0]^w[1];b=w[2]^w[3]
                    act=[u+m*z for u,z in zip(act,(a,b,a*b))]
            assert all(u==v for u,v in sw)
            on=sum(u for u,v in sw)
            assert off>0 and on<=CAP*(off+on)
            assert max(act[:2])<=LIM*off and act[2]<=LIM**2*off
            assert off+(1+PRICE)*on<SCALE
            hi=max(hi,off+(1+PRICE)*on);cap=max(cap,Q(on,off+on))
        assert not fp.read().strip()
    print('switch cases',len(tuple(switch_cases())),
          'cap and final upper /',E,ceil(E*cap.numerator,cap.denominator),
          ceil(E*hi.numerator,SCALE*hi.denominator))
if __name__=='__main__':
    check_local()
    bad=templates()
    cross(bad)
    closed(bad)
    long_paths()
    internals()
    switches()
    print('Paired binary certificate verified. All-D2 cycles use INCIDENCE.')

