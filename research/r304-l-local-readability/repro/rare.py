"""Section 9.6. Stopped likelihood scores under a biased reference.
Exact tests include an optimized adaptive finite-depth test and all edges
visited in the first variation. This is not an enumeration for general k.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

n=5
a=F(1,5);b=F(1,16)
states=list(product((0,1),repeat=n))
centers=[states[j] for j in (0,4,9,14,18,23,25,30)]
mass={y:F(j+1,36) for j,y in enumerate(centers)}
def chan(x,y):return 1-b if x==y else b
P={x:prod(a if t else 1-a for t in x) for x in states}
Q={(y,x):mass[y]*prod(chan(i,j) for i,j in zip(x,y)) for x in states for y in centers}
R={x:sum(Q[y,x] for y in centers) for x in states}
@cache
def ext(t):
    return [x for x in states if all(v==2 or v==z for v,z in zip(t,x))]
@cache
def ref(t):return sum(P[x] for x in ext(t))
@cache
def alt(t):return sum(R[x] for x in ext(t))
def mod(x,j,d):return x[:j]+(d,)+x[j+1:]
def optimize(tau,k):
    @cache
    def dp(t,d):
        r=alt(t)-tau*ref(t);best=(max(0,r),-1 if r>0 else -2)
        if d:
            for j in range(n):
                if t[j]!=2:continue
                u=sum(dp(mod(t,j,z),d-1)[0] for z in (0,1))
                if u>best[0]:best=(u,j)
        return best
    def run(x):
        t=(2,)*n;work={};m=F(0);active=True
        for d in range(k,-1,-1):
            val,j=dp(t,d)
            if j<0:
                if j==-1:assert alt(t)>tau*ref(t)
                return int(j==-1),work,m
            if alt(t)>=tau*ref(t):active=False
            z=alt(mod(t,j,1))/alt(t)
            coeff=(z-a)/(a*(1-a)) if active else F(0)
            work[j]=coeff
            m+=coeff*(x[j]-a)
            t=mod(t,j,x[j])
    w={x:run(x) for x in states}
    opt=dp((2,)*n,k)[0]
    assert opt==sum((R[x]-tau*P[x])*w[x][0] for x in states)
    un=F(0);sm=F(0);E0=E1=F(0);edges=0
    for x in states:
        g,work,m=w[x];sm+=P[x]*m*g
        for j,d in work.items():
            xp=mod(x,j,1-x[j]);gp,wp,_=w[xp]
            assert j in wp and wp[j]==d
            if not d:continue
            good=int(d>0);pos=d*(good-a)
            E0+=P[x]*max(0,d*(x[j]-a))*(g-gp)
            E1+=R[x]*max(0,d*(x[j]-a))*(g-gp)
            for y in centers:
                p=chan(good,y[j])
                score=pos if x[j]==good else -pos*p/(1-p)
                un+=Q[y,x]*g*score
            edges+=1
    assert E0==sm and E1==un and un>=tau*sm
    return edges,opt,un-tau*sm
def main():
    counts=nr=0
    for k in range(1,n+1):
        for t in (3,5,8,13,21):
            edges,value,margin=optimize(F(t),k)
            counts+=edges;nr+=int(value>0)
    print('25 finite tests, positive optimal values',nr,'edge checks',counts)
    assert nr>10
    print('stopped scores, path optimality and biased edge comparison: PASS')
    print('PASS')
if __name__=='__main__':main()
