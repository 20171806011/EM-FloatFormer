from fractions import Fraction as F
from itertools import product
if not __debug__:raise RuntimeError("assertions required")
Q,q=map(F,(".452635694306432",".452635694308432"))
R,r=map(F,(".283617917258245",".283617917258445"))
c,C=map(F,("1.1303531785","1.1303531790"))
assert c*c<1+Q**2+2*Q*R**2<1+q*q+2*q*r*r<C*C
def U(x,g):return q**x*r**(x^g)/c
def V(x,g):return Q**x*R**(x^g)/C

from functools import lru_cache
S=10**9
fee=F("1.0075"); p=F(".012"); extra=F(".0195"); attach=F("1.014")
K=F("1.286")
assert (1+q)/c<K
def H(x):return 3*x*x/(2*(1-3*x))
assert 12*p<1 and 1/(1-H(p))<=1+extra*p
for d in range(1,7):
    m=min(4,K**d)
    assert fee**d<m
    assert ((1-p)*fee**d+p*m)/(1-H(p*m))<attach**d
assert K**6>4
def bit(m,j):return m>>j&1
@lru_cache(None)
def gates(n):
    x=[sum(bit(i,j)<<i for i in range(1<<n))for j in range(n)]
    M=(1<<(1<<n))-1
    L=[0,M]+x+[M^z for z in x]
    return set(L)|{(t&u)|((M^t)&v)for t,u,v in product(x,L,L)}
s=F(".27");Af=F("1.12")
for d in range(1,7):
    z=min(4,K**d)
    assert fee**d<z
    assert ((1-s)*fee**d+s*z)/(1-H(p*z))<Af**d
assert K**6>4
def high(m,L=(0,1,15),M=(14,15,15),A=(),B=()):
    S=10**6
    x0=sum(F(v,S)for v,j in A)
    x1=sum(F(v,S)for v,b,l,r in B)
    for v,b,l,r in B:
        assert all(len(set(t))<=2 and len(t)==3 and min(t)>=0 and max(t)<4 for t in (l,r))
    N=E=x1
    for b in range(2):
        def term(a,j,k):
            x,w=j&1,j>>1
            def val(h):
                return U(b,x)*sum(U(t,h)*U(x,b*(1-t))*U(w,bit(m,t+2*a))for t in (0,1))
            y=max(val(bit(T[k],j))for T in (L,M))
            y-=sum(F(v,S)*V(b,int(k==1))for v,i in A if j==i)
            y-=sum(F(v,S)for v,d,l,r in B if b==d and j==(l,r)[a][k])
            return max(0,y)
        J=[[max(term(a,j,k)for k in range(3))for j in range(4)]for a in range(2)]
        Z=max(map(sum,J))
        N+=Z
        E+=sum(map(max,zip(*J)))-Z
    cost=N+extra*x1+Af*x0
    print(m,L,float(x1/N),float(E/N),float(cost))
    assert x1<=p*N and E<=s*N and cost<F(".99836")
for m in (5,6,7,9,10,11,13,14):high(m)
high(4,A=[(33192,0)],B=[(9522,1,(1,1,0),(3,3,2))])
high(2,(0,0,0),(14,14,14))
high(2,(1,1,1),(15,15,15))
high(2,(0,5,15),(10,15,15),[(30093,0)],[(1418,0,(0,2,2),(2,1,1)),(1418,0,(0,2,2),(1,3,1)),(8633,1,(0,2,2),(3,3,0))])
high(2,(0,3,15),(12,15,15),B=[(7004,1,(1,3,1),(1,0,0))])
high(2,(12,5,12),(12,5,12),[(44508,0),(1929,3)],[(3247,1,(0,3,0),(0,3,0)),(2518,1,(0,3,0),(3,3,1))])
high(2,(10,3,10),(10,3,10))
