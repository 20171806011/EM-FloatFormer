#!/usr/bin/env python3
"""One-sided forest contraction, R304. Run 'python3 -B forest.py'.
Verification uses only arbitrary precision integers and the standard library.
"""
import json
from functools import lru_cache
from itertools import product, combinations_with_replacement
from math import prod
from pathlib import Path

D=10**12
q,r,h=452635694309,283617917259,1130353178578
q0,r0,d0=452635694306432,283617917258245,10**15
assert q*1000>=452635694308432 and r*1000>=283617917258445
assert h*h*d0**3<D*D*(d0**3+q0*q0*d0+2*q0*r0*r0)
assert D*D+q*r<D*h
E=10**12
H,J=2500,201
assert 0<J*D*D<H*r*r and 0<J<H
det=H*H-J*J
L=1000
ts=[100,150,170,180,200,250,300,335,340,350,400,450,500,550,590,595,
    600,650,660,700,750,800]
V=[(L-t,t) for t in ts]
n=len(V)
raw=[((a*H-b*J)*H,(b*H-a*J)*H) for a,b in V]
den0=L*det
assert all(min(row)>0 for row in raw)
bit=(0,1)
F=(1,2,4,6,7,8,9,11,13,14)
assert set(F)==set(range(16))-{0,3,5,10,12,15}
# A rule has type (number of variable children, truth mask).
# y is the low bit of each truth mask index.
def mux(j,s,t):
    def truth(u,v,y):
        a,b,c=((y,u,v),(u,y,v),(u,v,y))[j]
        return (b^s) if not a else (c^t)
    return sum(truth(u,v,y)<<(4*u+2*v+y) for u,v,y in product(bit,repeat=3))

def cases():
    for nleaf in range(3):
        for fs in combinations_with_replacement((1,2),nleaf):
            yield tuple((0,f) for f in fs)
    for f in F:
        yield ((1,f),)
        for a in (1,2):
            yield ((1,f),(0,a))
    for f,g in combinations_with_replacement(F,2):
        yield ((1,f),(1,g))
    if ADAPTIVE:
        for j,s,t in product(range(3),bit,bit):
            yield ((2,mux(j,s,t)),)
            for a in (1,2):
                yield ((2,mux(j,s,t)),(0,a))

def area(a,b): return a[0]*b[1]-a[1]*b[0]
def ceil(a,b): return (a+b-1)//b

def lift(row,den):
    for k,(a,b) in enumerate(zip(V,V[1:])):
        x=area(row,b)
        y=area(a,row)
        if min(x,y)>=0:
            g=den*area(a,b)
            assert g>0
            return k,ceil(E*L*x,g),ceil(E*L*y,g)
    raise ValueError(("uncovered ray",row,den))

@lru_cache(None)
def branch(k,f,ids,x):
    assert len(ids)==k
    A=[]
    for gs in product(bit,repeat=k):
        z=[0,0]
        for us in product(bit,repeat=k):
            m=prod(raw[i][u] for i,u in zip(ids,us))
            c=sum(g^u for g,u in zip(gs,us))
            i=sum(u<<(k-l) for l,u in enumerate(us))
            for y in bit:
                d=c+(x^((f>>(i+y))&1))
                z[y]+=m*q**x*r**d*D**(k+2-x-d)
        A.append(tuple(z))
    return A

def combine(fs,ids):
    # Output a sparse row of lift weights, summed over the local x bits.
    k=sum(l for l,f in fs)
    den=den0**k * D**(k+len(fs)) * h**(1+len(fs)) * H
    w=[0]*n
    for xs in product(bit,repeat=len(fs)):
        ls=[]
        i=0
        for (l,f),x in zip(fs,xs):
            ls.append(branch(l,f,ids[i:i+l],x))
            i+=l
        assert i==k==len(ids)
        a=b=0
        for bs in product(*ls):
            A=D*prod(v[0] for v in bs)
            B=q*prod(v[1] for v in bs)
            a=max(a,H*A+J*B)
            b=max(b,J*A+H*B)
        j,u,v=lift((a,b),den)
        w[j]+=u
        w[j+1]+=v
    return tuple((i,a) for i,a in enumerate(w) if a)

def array(fs):
    k=sum(t for t,f in fs)
    return [combine(fs,ids) for ids in product(range(n),repeat=k)]

def terminal(f):
    # Pointwise cost at every ray, rounded upward at scale E.
    if not f:
        return [ceil(E*max(D*a+r*b,r*a+D*b),D*den0) for a,b in raw]
    rows=[]
    for i in range(n):
        num=0
        for x in bit:
            num+=max(sum(raw[i][u]*q**x*r**e*D**(3-x-e) for u in bit
                         for e in ((u^g)+(x^((f>>u)&1)),)) for g in bit)
        rows.append(ceil(E*num,den0*D*D*h))
    return rows

def stars():
    # Equality for a single copy is handled symbolically by P.
    for k in range(4):
        for fs in combinations_with_replacement((1,2),k):
            if fs==(2,): continue
            num=0
            for xs in product(bit,repeat=k):
                def val(u,g):
                    e=(u^g)+sum(x^((f>>u)&1) for x,f in zip(xs,fs))
                    a=u+sum(xs)
                    return q**a*r**e*D**(2*k+2-a-e)
                num+=max(sum(val(u,g) for u in bit) for g in bit)
            assert num<(h*D)**(k+1)

ADAPTIVE=True

maxmass=E-3*10**6
endcap=E+2*10**6
assert maxmass*endcap<E*E
def verify(path):
    stars()
    cert=json.loads(Path(path).read_text())
    U=cert["U"]
    assert U and all(len(v)==n and all(type(t)==int and t>0 for t in v) for v in U)
    m=len(U)
    for f in range(3):
        src=terminal(f)
        assert any(all(a*E<=endcap*b for a,b in zip(src,v)) for v in U)
    print("R304 forest certificate","rays",n,"potentials",m,"adaptive",ADAPTIVE)
    print("star checks passed, terminal cap",endcap,"/",E)
    witnesses=cert["weights"]
    cursor=0
    totals=[0,0,0]
    peak=[0,0,0]
    ct=0
    for fs in cases():
        k=sum(a for a,f in fs)
        vecs=array(fs)
        assert len(vecs)==n**k
        totals[k]+=1
        for v in U:
            goal=[sum(v[j]*t for j,t in row) for row in vecs]
            if not k:
                peak[k]=max(peak[k],ceil(goal[0],E))
                assert goal[0]<=E*E
                continue
            witness=witnesses[cursor]
            cursor+=1
            assert all(type(i)==int and 0<=i<m**k and type(a)==int and a>0
                       for i,a in witness)
            total=sum(a for i,a in witness)
            assert total<=maxmass
            peak[k]=max(peak[k],total)
            if k==1:
                for i in range(n):
                    assert goal[i]<=sum(a*U[l][i] for l,a in witness)
            else:
                assert k==2
                parts=[(a,U[l//m],U[l%m]) for l,a in witness]
                for i in range(n):
                    left=[(a*u[i],w) for a,u,w in parts]
                    for j in range(n):
                        assert E*goal[n*i+j]<=sum(a*w[j] for a,w in left)
            ct+=len(goal)
    assert cursor==len(witnesses)
    print("local operation counts",totals)
    print("upper bounds in units 1/",E,peak)
    print("witnesses",cursor,"pointwise checks",ct)
    print("PASS")
if __name__=="__main__":
    verify(Path(__file__).with_name("forest.json"))

