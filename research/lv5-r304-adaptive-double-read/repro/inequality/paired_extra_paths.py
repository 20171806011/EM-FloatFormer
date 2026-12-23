#!/usr/bin/env python3
"""Arbitrary unary addresses in the paired theorem. Integer path and bridge checks.
See paired_extra.md. Python 3.10+, no external packages.
"""
from paired_paths import (q,r,p,D,E,B,F,bit,bit2,bits,fval,kernel,ceil,C,I,
    gamma,H,L,V,den,price,weight,row,inner,frontier,step,cols,rows,end,
    matrices,envelope,lift,middle,right,left,dot,dp,sup,templates)
from incidence import h as root
from itertools import product,permutations
from functools import lru_cache
from fractions import Fraction as Q
assert __debug__
SINGLE=(3,12)
FULL=F+SINGLE
T0=Q(100415,100000)
T1=Q(99584,100000)
T2=Q(99170,100000)
assert T0*T1<1 and T0**2*T2<1
def single(f,x,a):
    assert f in SINGLE
    return ceil(B*(q if x else D)*price(x^fval(f,0,a)),D*root)
def columns(f):
    if f in SINGLE:return tuple(tuple(single(f,x,a) for x in bit)for a in bit)
    return cols(f)
def rowlist(f):return tuple(zip(*columns(f)))

# Signature A->S, S->A, or S->S, with S a one-bit endpoint
# and A an ordinary D1 terminal from paired_paths.py.
def explicit(f,w,g):
    result=[]
    rows0=rowlist(f)
    for X in bits(len(w)+1):
        a=columns(g)
        for x,h in zip(X,w):
            a=tuple(row(v,step(h,x,z)) for v in a for z in bit)
        result.append(tuple(inner(v,rows0[X[-1]]) for v in a))
    return result
def freerow(f,w):
    # Free start at a one-bit Y with a chosen prediction; return max over
    # choices per row and the totals at the two fixed choices respectively.
    states=[[[u] for u in columns(12)]]
    for h in w:
        states=[[frontier(row(v,step(h,x,z)) for v in vs for z in bit)
                 for vs in pair] for pair in states for x in bit]
    vals=[tuple(max(inner(a,b) for a in vs) for vs in pair)
          for pair in states for b in rowlist(f)]
    return sum(map(max,vals)),tuple(map(sum,zip(*vals)))
def freeend(w,g,f):
    a=[list(columns(g))]
    for h in w:
        a=[frontier(row(v,step(h,x,z)) for v in vs for z in bit) for vs in a for x in bit]
    return tuple(sum(max(inner(v,b) for v in vs) for vs in a) for b in rowlist(f))

def leftS(w):
    start=[]
    for x in bit:
        A=tuple(weight(x+v,x^fval(w[0],v,u)) for u,v in bit2)
        start.append(tuple(row(row(c,A),C) for c in columns(12)))
    div=B**2*H*den**(len(w)-1)
    total=[0]*4
    for vs in start:
        for mats in matrices(w[1:]):
            a,b=zip(*(envelope(v,mats) for v in vs))
            res=lift((max(a),max(b)),div)
            for j,v in enumerate(res):total[j]+=v
    return tuple(total)
def endS(f):
    cols=[]
    for vals in rowlist(f):
        a=[]
        for z in bit:
            raw=tuple(H*price(v^z)*vals[v] for v in bit)
            col=row(raw,I)
            assert min(col)>0
            a.append(col)
        cols.append(a)
    return cols
END=tuple(endS(f) for f in SINGLE)
def rightS(w):
    div=L*den**len(w)*D*B*gamma
    out=[]
    for v in V:
        paths=[frontier(row(v,M) for M in mats) for mats in matrices(w)]
        top=max(sum(max(inner(a,b) for a in path for b in cols)
                    for path in paths for cols in terms) for terms in END)
        out.append(ceil(E*top,div))
    return tuple(out)
def longall():
    Ls={i:{k:{w:fn(w) for w in product(F,repeat=k)}for k in (2,3)}
        for i,fn in enumerate([left,leftS])}
    Rs={i:{k:{w:fn(w) for w in product(F,repeat=k)}for k in (2,3)}
        for i,fn in enumerate([right,rightS])}
    T3=[middle(w) for w in product(F,repeat=3)]
    assert max(sum(rowi) for A in T3 for rowi in A)<E
    def push(v):return tuple(ceil(t,E) for t in sup(dp(A,v) for A in T3))
    for i,j in ((0,1),(1,0),(1,1)):
        target=T2 if i and j else T1
        num,div=target.numerator,target.denominator
        direct=0
        for k in (4,5):
            for w1,v in Ls[i][2].items():
                for w2,z in Rs[j][k-2].items():
                    if div*dot(v,z)<num*E**2:continue
                    direct+=1;w=w1+w2
                    for g,f in product(SINGLE if i else F,SINGLE if j else F):
                        val=sum(freeend(w,g,f))
                        assert div*val<num*B**(k+2),(i,j,f,w,g)
        R0=sup(Rs[j][3].values())
        R1=push(R0);R2=push(R1)
        lim=(R0,R1,(max(R2),)*4)
        top=max(map(max,lim));prefixes=hi=0
        for m in (0,1,2):
            pieces={w:tuple(map(sum,middle(w))) for w in product(F,repeat=m)} if m else {():(E,)*4}
            for a,v in Ls[i][3].items():
                for b,t in pieces.items():
                    if b and div*dot(v,t)*top<num*E**3:continue
                    prefixes+=1
                    r0=(leftS if i else left)(a+b) if b else v
                    u=max(dot(r0,vv)for vv in lim)
                    assert div*u<num*E**2,(i,j,a,b,u)
                    hi=max(hi,u)
        print('long terminal classes',i,j,'direct 4..5',direct,
              'detailed prefixes',prefixes,'max over',E,ceil(hi,E),flush=True)

def near_words():
    # Keep only short pieces exceeding T2. Each interior member is between
    # single endpoints and, by INCIDENCE, has exact mass <=1.
    pending=[]
    lefts=[];rights=[]
    for k in range(4):
        div=B**(k+2)
        for w in product(F,repeat=k):
            for g in FULL:
                u,v=freeend(w,g,3)
                assert u+v<T2*div
                u,v=freeend(w,g,12)
                assert u+v<T0*div
                if u+v>T2*div:
                    lefts.append((g,w,Q(max(u,v),div),Q(min(u,v),div)))
                if g in F and u+v>=div:pending.append((12,w,g))
            for f in FULL:
                z,(a,b)=freerow(f,w)
                assert z<T0*div
                if z>T2*div:
                    rights.append((f,w,Q(z,div),Q(max(a,b),div),Q(min(a,b),div)))
                if f in F and z>=div:pending.extend([(f,w,3),(f,w,12)])
    return lefts,rights,pending
def bridge_cases(bad):
    lefts,rights,pending=near_words()
    print('near pieces and new bare paths',len(lefts),len(rights),len(pending),flush=True)
    assert len(pending)==8
    first=[];extra=[];maxxor=maxlast=0
    for (g,v,a,b),(f,w,s,h,l) in product(lefts,rights):
        # a,b are sorted masses at the left X endpoint. s is the right
        # relaxed mass and h,l are its masses with a prescribed start bit.
        link=a*s+b*h
        maxxor=max(maxxor,(a*h+b*l)*T0**2)
        assert (a*h+b*l)*T0**2<Q(95,100)
        if link>=1:extra.append((f,v+(12,)+w,g))
        if f in SINGLE and link>=T1:first.append((g,v,f,w,a+b))
        if g in SINGLE:maxlast=max(maxlast,link)
    assert len(extra)==6
    assert first and all(g in (1,4) and v==() and f==12 and w==(8,) for g,v,f,w,_ in first)
    assert maxlast<Q(998,1000)
    t0=next(s for f,w,s,h,l in rights if f==12 and w==(8,))
    assert t0<Q(995,1000) and t0*T0*maxlast<1
    # For precisely two cuts the adjacent left and right pieces share
    # the middle segment. Use one of the two bridges, never both at once.
    a,b=next((a,b)for g,v,a,b in lefts if g==12 and v==(8,))
    assert max((a*s+b*h)*T0 for f,w,s,h,l in rights)<1
    print('external XOR max, last link max /',E,
          ceil(maxxor.numerator*E,maxxor.denominator),
          ceil(maxlast.numerator*E,maxlast.denominator))
    for f,w,g in pending+extra:
        bad.append((f,w,g,explicit(f,w,g)))
    assert len(bad)==26
    return bad

def reverse_choices(w):return [F if f in SINGLE else FULL for f in w]
def mix_cross(bad):
    ts=[]
    assert Q(45263,100000)*Q(28361,100000)**2>Q(35,965)
    assert Q(45264,100000)/Q(28361,100000)**2<Q(965,35)
    for f,w,g,A in bad:
        n=len(w);div=B**(n+2)
        S=bits(n+1)
        assert sum(map(max,A))<Q(101,100)*div
        for j,choices in enumerate([(0,)]+reverse_choices(w)):
            W=[tuple(max(v for t,v in zip(S,rowi) if t[j]==e) for e in bit) for rowi in A]
            for h in choices:
                for k in range(n+1):
                    T0=[]
                    for a,b in bit2:
                        mass=sum(rowi[fval(h,x[j-1],b) if j else b] for x,rowi in zip(S,W) if x[k]==a)
                        T0.append(ceil(E*mass,div))
                    ts.append(T0)
    def scale(m):
        return max(ceil((1000-m)*max(a+c,b+d)+m*min(a+c,b+d),1000) for a,b,c,d in ts)
    assert len(ts)==888
    assert all(20*min(x,y)>=x+y>0 for a,b,c,d in ts for x,y in ((a,c),(b,d)))
    short=scale(35);s=scale(50)
    det=max(abs(a*d-b*c) for a,b,c,d in ts)
    pair=max(a*u+b*w+c*v+d*z for a,b,c,d in ts for u,v,w,z in ts)
    assert short<E and det<s*s and s<E and pair<E**2
    assert s**6+det**3<E**3*s**3
    assert Q(101,100)*Q(95,100)<1
    print('cross controls',len(ts),'wide, narrow, determinant, max pair /',E,
          short,s,ceil(det,E),ceil(pair,E),flush=True)
def basic(f,n):return (f,(f,)*n,f,(f,)*n)
BASE=tuple(basic(f,n)for f,lim in [(2,2),(4,4)]for n in range(lim))
SPECIAL=BASE+((4,(4,),4,(12,)),(4,(12,),4,(4,)))+tuple(
    (f,(4,)*n,g,(4,)*n)for f,g in [(4,12),(12,4)]for n in range(2))
def mixed_closed(bad):
    kept=[];count=0
    for f,w,g,A in bad:
        n=len(w);div=B**(n+2);S=bits(n+1)
        for pi in permutations(range(n+1)):
            if any(pi[j]==j-1 for j in range(1,n+1)):continue
            for hs in product(*reverse_choices(w)):
                count+=1;z=0
                for x,rowi in zip(S,A):
                    t=x[pi[0]]
                    for j,h in enumerate(hs,1):t=2*t+fval(h,x[j-1],x[pi[j]])
                    z+=rowi[t]
                if z>=div:
                    assert pi==tuple(range(n+1))
                    kept.append((f,w,g,hs))
    assert sorted(kept)==sorted(SPECIAL),kept
    print('internal orientations',count,'pending',len(kept),flush=True)
def check():
    bad=bridge_cases([(f,(f,)*n,g,A)for f,n,g,A in templates()])
    mix_cross(bad)
    mixed_closed(bad)
    longall()
if __name__=='__main__':check()

