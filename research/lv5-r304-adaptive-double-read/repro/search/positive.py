#!/usr/bin/env python3
"""All positive ANDs of arity <= 2. Rational checks only, standard Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from activation import ql,qh,rl,rh,Bmin,Bmax,Pmin

Q,R=qh,rh
B=Bmax
Pmax=1+Q**2+2*Q*R**2
H=F('1.1303531785')
assert H**2<Pmin
p=Q*(1-R)/B
v=Q*R/B
c2=F('.18')
c3=F('.196')
c4=c2
b3=F('.9952')
b4=F('.9996')
theta=F('.024')
d2=F('.073')
d4=F('.09')
k0=F('.000065')
k1=F('.000067')
assert p+v<F(1,2)
assert 0<c2==c4<c3<p
bits=tuple(product(range(2),repeat=2))
states=tuple(product(range(3),repeat=2)) # 0,1 constant. 2 active copy.
def vector(mat):
    return {(i,j):mat[i][j] for i,j in states}
def evaluate(s,a):
    return s if s<2 else a
def value(mu,x,y,a,b):
    return sum(t for (i,j),t in mu.items() if (evaluate(i,a),evaluate(j,b))==(x,y))
def proper_upper_sets():
    for mask in range(1,2**9):
        A={s for j,s in enumerate(states) if (mask>>j)&1}
        if (0,0) in A: continue
        if all((k,l) in A for i,j in A for k,l in states if i<=k and j<=l):
            yield A
upsets=list(proper_upper_sets())
assert len(upsets)==18

def proxy(mu,budget,c):
    """mu overbounds each state, budget lower-bounds the normalization.
       Padding with all-zero does not enter proper upper sets."""
    w=[F(1,2),F(1,2)-c,c]
    assert all(x>=0 for x in mu.values())
    for A in upsets:
        assert sum(mu[s] for s in A)<=budget*sum(w[i]*w[j] for i,j in A)

def pairs():
    delta=Q*R*(1-rl)/Pmin
    e=1-Bmin**2/Pmax
    zero=1/Pmin
    mu=vector([[zero,Q*R**2/Pmin,0],
               [Q*R**2/Pmin,Q**2*R**2/Pmin+e,delta],
               [0,delta,0]])
    assert (1-Bmax**2/Pmin)*theta/Pmax>k0
    assert e*zero*theta<k1
    proxy(mu,1-theta*zero,c2)
    assert delta<F('.072') and delta/(1-k1)<d2
    print('pair activation <=',float(delta),'loss in',float(k0),float(k1))

def three():
    central1=vector([[170356,32365,170139],[32365,100367,81748],[170139,81748,378246]])
    mu={k:F(t,10**7) for k,t in central1.items()}
    def K(x,y,z,a,b):
        return Q**(x+y+z)*R**((x^(y*a))+(y^(x*z))+(z^(y*b)))/H**3
    for a,b in bits:
        for x,z in bits:
            assert value(mu,x,z,a,b)>=K(x,1,z,a,b)
    for x,z in bits:
        mu[x,z]+=K(x,0,z,0,0)
    assert sum(mu.values())<=b3
    proxy(mu,b3,c3)
    print('three-path total <=',float(sum(mu.values())),'double activity <=',float(mu[2,2]/b3))

def matmul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def long_paths_and_cycles():
    def end(u,v):
        if not u:return [1,Q*R**(1+v),0]
        if not v:return [R-R*Q*(1-R),Q*R**2,R*Q*(1-R)]
        return [R**2,Q-R*(1-R),R*(1-R)]
    for u,v in bits:
        weights=end(u,v)
        assert min(weights)>=0
        for x,a in bits:
            s=weights[x]+weights[2]*(x==a)
            assert s>=Q**x*R**((x^(u*a))+(u^(x*v)))
    T=[[Q**w*R**(v^(u*w))*(v==d)/H for d,w in bits] for u,v in bits]
    A=[[Q**(u+v)*end(u,v)[i]/H**4 for u,v in bits] for i in range(3)]
    Z=[end(v,u) for u,v in bits]
    M=[[int(x==y) for y in bits] for x in bits]
    total=single=double=cycle=F(0)
    for j in range(8):
        mu=vector(matmul(matmul(A,M),Z))
        assert sum(mu.values())<F('.999510')<b4
        proxy(mu,b4,c4)
        assert all(mu[x,y]==mu[y,x] for x,y in states)
        a=sum(mu[2,y] for y in range(3))/b4
        d=mu[2,2]/b4
        assert a<F('.04004') and d<F('.00519')
        assert 2*F('.04004')<d4 and F('.00519')<d4**2
        total=max(total,sum(mu.values()))
        single=max(single,a)
        double=max(double,d)
        if j in (6,7):
            trace=sum(M[i][i] for i in range(4))
            assert trace<F('.973538')<1
            cycle=max(cycle,trace)
        old,M=M,matmul(M,T)
    assert all(M[i][j]<old[i][j] for i in range(4) for j in range(4))
    print('path length >=4 total <=',float(total),'single/double activity <=',float(single),float(double))
    print('reciprocal cycles length >=6 total <=',float(cycle),'T^8 < T^7 entrywise')

def root_charges():
    a=p**4/4
    assert p*c2**3<a and p**2*c3**2/2<a and p**3*c3/3<a
    assert B*(1+a)<F('.999953')*H
    assert b3*(1+p*c3**3)**2<F('.999512')
    assert b4*(1+d4**4)**2<F('.999732')
    assert (1-k0)**4*(1+d2**4)**7<F('.999939')
    print('free roots, three-path roots, longer paths, pair-only cycles:',
          *(float(x) for x in (B*(1+a)/H,b3*(1+p*c3**3)**2,b4*(1+d4**4)**2,
                            (1-k0)**4*(1+d2**4)**7)))

if __name__=='__main__':
    pairs()
    three()
    long_paths_and_cycles()
    root_charges()
    print('PASS. Exact rational comparisons,',len(upsets),'nontrivial upper sets.')
