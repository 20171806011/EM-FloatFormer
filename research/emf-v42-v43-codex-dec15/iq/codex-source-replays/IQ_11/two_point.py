#!/usr/bin/env python3
"""Exact two-point relaxation witness. Does NOT construct a code or a policy."""
import sys
if not __debug__:
    raise RuntimeError('Leave assertions enabled')
from math import comb
from fractions import Fraction as F
from math import factorial
N=192
freq=[(0,0),(2,116),(6,113),(92,51),(96,48),(98,46),(118,74),(120,72),(142,0),(142,1)]
def ev(i,j,u,v):
    # (1+2x+y)^(192-i-j)(1-y)^i(1-2x+y)^j
    return 2**u*sum((-1)**k*comb(j,k)*comb(N-i-j,u-k)
        for k in range(u+1))*sum((-1)**k*comb(i,k)*comb(N-i-u,v-k) for k in range(v+1))
def row(u,v):
    return [ev(i,j,u,v) if i+u<=N else 0 for i,j in freq]
def solve(A,y):
    n=len(A);P=[list(map(F,r))+[b]for r,b in zip(A,y)]
    for i in range(n):
        k=next(j for j in range(i,n) if P[j][i])
        P[k],P[i]=P[i],P[k]
        P[i]=[z/P[i][i]for z in P[i]]
        for m in range(n):
            if m!=i:P[m]=[a-P[m][i]*b for a,b in zip(P[m],P[i])]
    return [p[-1]for p in P]
z=(1,3)
p=solve([[1]+[0]*9]+[row(u,v)for u,v in [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(2,1),(3,0),z]],[F(1,2048),1]+[0]*8)
def kraw(n,x):
    a,b=1,n-2*x
    yield a
    for k in range(1,n+1):
        yield b
        t=(n-2*x)*b-(n-k+1)*a
        assert t%(k+1)==0
        a,b=b,t//(k+1)
from math import lcm
base=lcm(*(a.denominator for a in p))
L=[[0]*(N+1-u) for u in range(N+1)]
for r,(i,j) in zip(p,freq):
    assert r*2048<=comb(N,i)*comb(N-i,j)*(1<<i)
    for u,z in enumerate(kraw(N-i,j)):
       t=(int(r*base)*z)<<u
       for v,y in enumerate(kraw(N-u,i)):
           L[u][v]+=t*y

assert p[0]==F(1,2048) and all(y>0 for y in p) and sum(p)==1
assert sum(sum(r)for r in L)==base*4**192//2048
nn=0
for u,r in enumerate(L):
    for v,a in enumerate(r):
        capacity=comb(N,u)*comb(N-u,v)*2**u
        assert 0<=a<=base*capacity
        assert a==L[u][N-u-v]
        if u+v in (1,2):assert a==0
        if u+v<=6:
            assert F(a,base)==sum(w*z for w,z in zip(p,row(u,v)))
        nn+=1
assert nn==18721
# For minimum distance >=3, a distance-three center is counted once
# for each altered single-bit symbol. No other center contributes.
total=F(L[1][2]+2*L[2][1]+3*L[3][0],base)
spec=F(0)
for (i,j),weight in zip(freq,p):
    a=3*N-4*(i+j)
    b=2*(N-i-2*j)
    spec+=weight*b*((a*a-2*a-3*N)//2)
assert total==spec==F(14211327101536104,8548237707529)
assert 1662<total<1663 and total/384<5
# h(5) <= Q(4.30)+5 Q(4.64), since sqrt(80)>8.94.
# Mills bound Q(x)<0.4 exp(-x^2/2)/x; lower bound exp by its positive partial sum.
def q_upper(x):
    z=x*x/2
    return F(2,5)/x/sum(z**j/factorial(j)for j in range(50))
assert F(894,100)**2<80
h5=q_upper(F(43,10))+5*q_upper(F(464,100))
assert h5<F(2,10**5)
if sys.argv[1:]==['--masses']:
    print('single_character_slots\tdouble_character_slots\tWalsh_mass')
    for (i,j),w in zip(freq,p):print(i,j,w,sep='\t')
else:
    assert len(sys.argv)==1
    print('Relaxation: all',nn,'distance classes pass; zeros:',sum(x==0 for r in L for x in r))
    print('Total single-bit edge weight:',total,'/ 384 < 5 per bit')
    print('384 h(5) < 0.00768. This is only a barrier for the two-point first-moment method.')
