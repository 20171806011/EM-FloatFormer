#!/usr/bin/env python3
"""Independent exact checks; standard library only."""
from fractions import Fraction as F
from itertools import product

def qmul(x,y):
    a,b=x; c,d=y
    return (a*c+2*b*d,a*d+b*c)
def qpow(x,n):
    v=(1,0)
    for _ in range(n): v=qmul(v,x)
    return v
def moments(endpoints,n):
    v=[qpow(x,n+1) for x in endpoints]
    return tuple(sum((-1)**i*(v[i+1][j]-v[i][j]) for i in range(len(v)-1))
                 for j in (0,1))
ends=[(0,0),(2,-1),(2,0),(2,1),(4,0)]
assert [moments(ends,i) for i in range(4)]==[(0,0)]*3+[(-16,0)]

def equal(n,degree):
    rows=[[((i+1)**k-i**k) for i in range(n)] for k in range(1,degree+2)]
    return [m for m in product((1,-1),repeat=n) if
            all(sum(a*b for a,b in zip(m,row))==0 for row in rows)]
assert all(equal(n,2)==[] for n in range(1,8))
equal8=(1,-1,-1,1,-1,1,1,-1)
assert equal(8,2)==[equal8,tuple(-x for x in equal8)]
def coeff(w): return [-w[0],*[a-b for a,b in zip(w,w[1:])],w[-1]]
for k,w in enumerate([(1,-1,-1,1),(1,-1,1,-1),equal8],3):
    c=coeff(w)
    extreme=max(abs(sum(a*b for a,b in zip(c,e))) for e in product((-1,1),repeat=len(c)))
    assert extreme=={3:6,4:8,5:12}[k]
    print('meter weights',c,'half-quantum worst case',extreme)

# Symmetric rational perturbations independently confirm the exact
# affine-moment leakage formula, prior to bounding the irrational offset.
n=0
for a,delta,L,T in product(range(1,8),range(-3,4),range(1,8),range(20,24)):
    if not (0<a+delta<T/2): continue
    m=lambda x:F(T*T,4)-2*x*(T-x)
    assert L*(m(a+delta)-m(a))==L*((4*a-2*T)*delta+2*delta**2)
    assert abs(L*(m(a+delta)-m(a)))<=2*L*((T-2*a)*abs(delta)+delta**2)
    n+=1
print('symmetric boundary tests',n)
q=F(36); T=1200
assert F('0.0034')*F(30*T,2)==F('61.2')
print('twenty-minute example: signal',F('61.2'),'J; ceilings',
      [3*q,4*q,6*q],'J; cubic bound crossover',3072*q/T**4,'W/s^3')
