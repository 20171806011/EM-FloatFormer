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
def closed(m,n=None):
    ans=0
    pair=n is not None
    for j,b in product(range(8<<pair),range(4)):
        x,y,w,v=[bit(j,i)for i in range(4)]
        d,z=b&1,b>>1
        def val(g):
            s=0
            for t,u,a in product(range(2),range(2),range(2 if pair else 1)):
                H=U(x,d*(1-t))*U(y,z*(1-u))*U(t,g&1)*U(u,g>>1&1)
                if pair:H*=U(a,g>>2)*U(w,bit(m,t+2*a))*U(v,bit(n,u+2*a))
                else:H*=U(w,bit(m,t+2*u))
                s+=H
            return s
        ans+=U(d,x)*U(z,y)*max(val(g)for g in range(4<<pair))
    return ans
masks=(2,4,8,6)
assert max(closed(m)for m in masks if m!=8)<F('.99873')
assert max(closed(m,n)for m,n in product(masks,repeat=2))<F('.99885')
def shared8():
    A=F('.020272');B=F('.005816');N=B
    for j,b in product(range(8),range(4)):
        x,y,w=[bit(j,i)for i in range(3)]
        d,z=b&1,b>>1
        def value(k,g):
            h=g&1
            if j==0 and h!=(k!=0) or k==2 and h==0:return 0
            s=sum(U(x,d*(1-t))*U(y,z*(1-u))*U(t,h)*U(u,g>>1)*U(w,t*u)
                for t,u in product((0,1),repeat=2))
            return U(d,x)*U(z,y)*s
        def rem(k):
            return max(value(k,g)for g in range(4))-(A*V(d,int(k==1)) if j==z==0 else 0)-(B if b==1 and j==(0 if k==2 else 5) else 0)
        N+=max(0,*[rem(k)for k in range(3)])
    cost=A*attach+N+extra*B
    print('common AND',float(B/N),float(cost))
    assert B<=p*N and cost<F('.99723')
shared8()

def same(m):
    A,B=(F('.033192'),F('.009522')) if m in (0,2) else (0,0)
    N=B
    for b,j in product(range(2),range(4)):
        x,w=j&1,j>>1
        def term(k):
            def val(h):
                if j==0 and h!=(k!=0) or k==2 and h==0:return 0
                return U(b,x)*sum(U(t,h)*U(x,b*(1-t))*U(w,bit(m,t+2*b))for t in range(2))
            return max(map(val,(0,1)))-(A*V(b,int(k==1)) if j==0 else 0)-(B if b and j==(0 if k==2 else 1) else 0)
        N+=max(0,*map(term,range(3)))
    assert B<=p*N
    return attach*A+N+extra*B
print('t,b user',float(max(map(same,range(16)))))
assert max(map(same,range(16)))<F('.99822')
