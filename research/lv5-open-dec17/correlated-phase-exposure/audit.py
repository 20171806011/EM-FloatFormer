from fractions import Fraction as F
from itertools import product
from math import factorial
import json

def exact_gamma(n,rho):
    G=[[F(0) for j in range(n)] for i in range(n)]
    for inc in product([-1,1],repeat=n-1):
        p=F(1); phases=[1]
        for x in inc:
            p*=(1+x*rho)/2;phases.append(x*phases[-1])
        for i,j in product(range(n),repeat=2):
            G[i][j]+=p*phases[i]*phases[j]
    return G

def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def add(*xs):return (sum(x[0] for x in xs),sum(x[1] for x in xs))
def scale(x,t):return (x[0]*t,x[1]*t)
def conj(x):return(x[0],-x[1])
def rnd(z,q):return tuple(q*round(c/q) for c in z)

rows=[]
for n in [2,3,5,8]:
    rho=F(2,3)
    G=exact_gamma(n,rho)
    assert all(G[i][j]==rho**abs(i-j) for i,j in product(range(n),repeat=2))
    av=[F(i+1,128)**2 for i in range(n)]; bv=[F(i+2,128)**2 for i in range(n)]
    Q=sum(av[i]*bv[j]*G[i][j]**2 for i,j in product(range(n),repeat=2))
    cov_gap=sum(2*4*av[i]*bv[j]*G[i][j]**2 for i,j in product(range(n),repeat=2))
    assert cov_gap==8*Q
    u=[(F(i+1,9),F(-1,7)) for i in range(n)]
    v=[(F(-1,5),F(2*i+1,13)) for i in range(n)]
    dense=add(*(scale(mul(conj(u[i]),v[j]),G[i][j]) for i,j in product(range(n),repeat=2)))
    X=Y=J=(F(0),F(0))
    Xq=Yq=Jq=(F(0),F(0)); q=F(1,8192)
    for f in range(n):
        J=add(J,mul(conj(u[f]),v[f]),mul(conj(X),v[f]),mul(conj(u[f]),Y))
        Jq=rnd(add(Jq,mul(conj(u[f]),v[f]),mul(conj(Xq),v[f]),mul(conj(u[f]),Yq)),q)
        X=scale(add(X,u[f]),rho);Y=scale(add(Y,v[f]),rho)
        Xq=rnd(scale(add(Xq,u[f]),rho),q);Yq=rnd(scale(add(Yq,v[f]),rho),q)
    assert J==dense
    # All incoming magnitudes <2; L1 error bounds dominate Euclidean rounding.
    Gspan=sum(rho**j for j in range(n)); bound=n*(4*Gspan*q+q)
    actual=sum(abs(x-y) for x,y in zip(Jq,J))
    assert actual<=bound
    rows.append(dict(n=n,Q=str(Q),streaming_exact=True,rounding_l1=str(actual),
                     rounding_envelope=str(bound)))
# Phase-difference populations, only checking first/second moments.
sign=[(1,0),(-1,0)]
quarter=sign+[(0,1),(0,-1)]
assert add(*sign)==add(*quarter)==(0,0)
assert add(*(mul(x,x) for x in sign))==(2,0)
assert add(*(mul(x,x) for x in quarter))==(0,0)
def i0_sqrt_square(x):
    return sum(x**j/F(4**j*factorial(j)**2) for j in range(10))
quart=[]
for a in [F(1,8),F(1,32),F(1,128)]:
    # Equal endpoint exposures; angle gap pi/2, cos(gap)=0.
    gap=i0_sqrt_square((2*a)**2)+i0_sqrt_square(0)-2*i0_sqrt_square(2*a*a)
    ratio=gap/(a**4/8)
    assert 1<=ratio<F(101,100)
    quart.append(dict(a=str(a),ratio_series_to_leading=float(ratio)))
print(json.dumps(dict(exact_correlation_and_streaming=rows,
       equal_first_distinct_second_moment=True,quartic_carrier_gap=quart),indent=2))
