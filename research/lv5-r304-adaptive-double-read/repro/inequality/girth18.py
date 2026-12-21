"""Exact scalar checks for girth18.md. Standard library only."""
from fractions import Fraction as Q
assert __debug__
q0,q1=(Q(452635694307432+i,10**15) for i in (-1000,1000))
r0,r1=(Q(283617917258345+i,10**15) for i in (-100,100))
x=Q(74323,10**5)
p_hi=q1*(1-r0)/(1+q0*r0)
assert 0 < (3*p_hi)**2 < x < 1
Plo=1+q0*q0+2*q0*r0*r0
Bhi=1+q1*r1
assert Bhi**2 < Plo*(1-Q(174,100000))**2
a={0:Q(1),1:-Q(1,3),8:Q(1,3),9:Q(-1)}
def L(z):
    return sum(v*z**i for i,v in a.items())
def b(k):
    return sum(v*w*x**abs(k+i-j) for i,v in a.items() for j,w in a.items())
assert x**9*L(1/x)==-L(x)<0
u=b(0)
alpha=abs(b(1))/u
assert u>0 and 0<alpha<1
cost2=(x**9*u/(108*L(x)**2))**2/(1-alpha**2)
assert Q(17050,10**7)**2 < cost2 < Q(17051,10**7)**2
print('girth >= 18, cost/N < 0.0017051 < 0.00174 < log(sqrt(P)/B)')
