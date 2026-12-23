#!/usr/bin/env python3
"""Paired binary gates, integer verification for the retained path argument.
Run from any directory with Python 3.10+ and ../search/incidence.py present.
The separate incidence cyclic certificate is required for all-D2 cycles.
"""
from functools import lru_cache
from itertools import product,permutations
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'search'))
from incidence import (q,r,p,D,L,E,H,J,C,I,gamma,den,bit,F,T,V,ceil,
                       row,mul,inner,lift,envelope,matrices)
assert __debug__ and E==10**10
B=D**3*p
bit2=tuple(product(bit,repeat=2))
def bits(n):return tuple(product(bit,repeat=n))
def fval(f,y,a):return (f>>(2*a+y))&1
def weight(z,j):return q**z*r**j*D**(4-z-j)
def kernel(f,g,x,y,a,b):
    return weight(x+y,(x^fval(f,y,a))+(y^fval(g,x,b)))
# Universal endpoint columns. h is a unary function identified by its 2-bit table.
U=tuple(tuple(max(sum(weight(x+y,(x^(h>>y&1))+(y^z)) for y in bit)
                  for z in bit) for x in bit) for h in range(4))
def cols(f):return tuple(U[(f>>(2*a))&3] for a in bit)
def rows(f):return tuple(zip(*cols(f)))
def price(j):return (D,r)[j]

def frontier(vs):
    best=-1
    out=[]
    for a,b in sorted(vs,reverse=True):
        if b>best:out.append((a,b));best=b
    return out

# Exact path rows. A table entry has denominator B^(len(w)+2).
# The initial choice e indexes the D1-Y control. All remaining choices are
# the predicted bits for the D2-Y variables in order.
@lru_cache(None)
def step(f,x,z):
    return tuple(weight(x+v,(x^fval(f,v,u))+(v^z)) for u,v in bit2)
def direct(f,w,g):
    result=[]
    for X in bits(len(w)+1):
        a=cols(g)
        for x,h in zip(X,w):
            a=tuple(row(v,step(h,x,z)) for v in a for z in bit)
        result.append(tuple(inner(v,rows(f)[X[-1]]) for v in a))
    return result
def short(w):
    # Here the initial endpoint column is even allowed to be any of the four U.
    a=[[v for v in U]]
    for h in w:
        a=[frontier(row(v,step(h,x,z)) for v in vs for z in bit) for vs in a for x in bit]
    return {f:sum(max(inner(v,b) for v in vs) for vs in a for b in rows(f)) for f in F}

# Long path certificate. The first ordinary letter has no backward factor
# on its incoming bit. All subsequent letters use incidence.matrix.
def left(w):
    f=w[0]
    start=[]
    for x in bit:
        A=tuple(weight(x+v,x^fval(f,v,u)) for u,v in bit2)
        start.append(tuple(row(row(c,A),C) for c in U))
    div=B**2*H*den**(len(w)-1)
    total=[0]*4
    for vs in start:
        for mats in matrices(w[1:]):
            a,b=zip(*(envelope(v,mats) for v in vs))
            res=lift((max(a),max(b)),div)
            for j,v in enumerate(res):total[j]+=v
    return tuple(total)
def end(f):
    cols=[]
    for vals in rows(f):
        a=[]
        for z in bit:
            raw=tuple(H*price(v^z)*vals[v] for v in bit)
            col=row(raw,I)
            assert min(col)>0
            a.append(col)
        cols.append(a)
    return cols
END=tuple(end(f) for f in F)
def right(w):
    div=L*den**len(w)*D*B*gamma
    out=[]
    for v in V:
        paths=[frontier(row(v,M) for M in mats) for mats in matrices(w)]
        top=max(sum(max(inner(a,b) for a in path for b in cols)
                    for path in paths for cols in terms) for terms in END)
        out.append(ceil(E*top,div))
    return tuple(out)
def middle(w):
    div=L*den**len(w)
    return tuple(tuple(map(sum,zip(*(lift(envelope(v,mats),div) for mats in matrices(w))))) for v in V)
def dp(A,v):return tuple(sum(x*y for x,y in zip(rowi,v)) for rowi in A)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sup(vs):return tuple(map(max,zip(*vs)))
def long_paths():
    R={n:{w:right(w) for w in product(F,repeat=n)} for n in (2,3)}
    L2={w:left(w) for w in product(F,repeat=2)}
    print('right envelopes /',E,sup(R[2].values()),sup(R[3].values()),flush=True)
    for k in (4,5):
        exceptions=[]
        for a,v in L2.items():
            for w,u in R[k-2].items():
                if dot(v,u)>=E**2:exceptions.append(a+w)
        assert exceptions==[(4,)*k]
        for w in exceptions:
            val=max(short(w).values())
            assert val<B**(k+2)
            print('length',k,'direct residual',w,ceil(E*val,B**(k+2)),'/',E)
    # L3, m=0,1,2 extra letters, any number of 3-blocks and R3.
    T3=[middle(w) for w in product(F,repeat=3)]
    c=max(sum(rowi) for A in T3 for rowi in A)
    assert c<E
    R0=sup(R[3].values())
    def push(v):return tuple(ceil(t,E) for t in sup(dp(A,v) for A in T3))
    R1=push(R0);R2=push(R1)
    lim=(R0,R1,(max(R2),)*4)
    print('triple row bound',c,'successive right bounds',lim,flush=True)
    top=max(map(max,lim))
    L3={w:left(w) for w in product(F,repeat=3)}
    for m in (0,1,2):
        pieces={w:tuple(map(sum,middle(w))) for w in product(F,repeat=m)} if m else {():(E,)*4}
        count=hi=0
        for a,v in L3.items():
            for b,t in pieces.items():
                if b and dot(v,t)*top<E**3:continue
                count+=1
                r0=left(a+b) if b else v
                u=max(dot(r0,vv) for vv in lim)
                assert u<E**2,(a,b,u)
                hi=max(hi,u)
        print('length residue',m,'direct prefixes',count,'final maximum /',E,ceil(hi,E),flush=True)

def templates():
    bad=[]
    for n in range(4):
        div=B**(n+2)
        need=[]
        for w in product(F,repeat=n):
            for f,val in short(w).items():
                if val>=div:need.append((f,w))
        assert need==([(2,(2,)*n),(4,(4,)*n)] if n<2 else [(4,(4,)*n)])
        for f,w in need:
            for g in F:
                A=direct(f,w,g)
                z=sum(map(max,A))
                if z>=div:
                    assert f==2 and g in (2,8) or f==4 and g in (1,4)
                    bad.append((f,n,g,A))
    assert len(bad)==12
    print('short-path templates',[(f,n,g) for f,n,g,A in bad],flush=True)
    return bad

def cross(bad):
    # Keep one selected external response bit, relax the remaining responses.
    tables=[]
    for f,n,g,A in bad:
        S=bits(n+1)
        div=B**(n+2)
        for j in range(n+1):
            W=[tuple(max(v for t,v in zip(S,rowi) if t[j]==e) for e in bit) for rowi in A]
            for h in (range(16) if j else (0,)):
                for k in range(n+1):
                    T0=[]
                    for a,b in bit2:
                        z=sum(rowi[fval(h,x[j-1],b) if j else b] for x,rowi in zip(S,W) if x[k]==a)
                        T0.append(ceil(E*z,div))
                    tables.append(T0)
    assert len(tables)==730
    s=max(max(a+c,b+d) for a,b,c,d in tables)
    det=max(abs(a*d-b*c) for a,b,c,d in tables)
    pair=max(a*u+b*w+c*v+d*z for a,b,c,d in tables for u,v,w,z in tables)
    assert s<E and det<s*s and pair<E**2
    assert s**6+det**3<E**3*s**3
    print('cross controls',len(tables),'column, determinant, max pair /',E,
          s,ceil(det,E),ceil(pair,E),flush=True)
def closed(bad):
    # All (n+1)! bijections between Y controls and X labels, excluding mates.
    kept=[]
    count=0
    for f,n,g,A in bad:
        S=bits(n+1);div=B**(n+2)
        for pi in permutations(range(n+1)):
            if any(pi[j]==j-1 for j in range(1,n+1)):continue
            for hs in product(F,repeat=n):
                count+=1
                z=0
                for x,rowi in zip(S,A):
                    t=x[pi[0]]
                    for j,h in enumerate(hs,1):t=2*t+fval(h,x[j-1],x[pi[j]])
                    z+=rowi[t]
                if z>=div:
                    assert f==g and hs==(f,)*n and pi==tuple(range(n+1))
                    kept.append((f,n))
    assert sorted(kept)==[(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]
    print('internal orientations',count,'pending two omitted ends',kept,flush=True)
if __name__=='__main__':
    bad=templates()
    cross(bad)
    closed(bad)
    long_paths()

