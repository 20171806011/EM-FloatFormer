"""Rational independent test of the universal embedding, Equations (49)-(51).
The exercise below uses nearby exact rational channel parameters; it checks
the construction and dynamic program, not the entropy-root intervals.
"""
from itertools import product
from functools import lru_cache
from fractions import Fraction as F
from math import prod
from certify import a as aa, b as bb, theta as yy

def risk(P):
    n=len(next(iter(P)))
    @lru_cache(None)
    def opt(rows,free,budget):
        best=min(sum(P[x][t] for x in rows) for t in range(2))
        if budget:
            for j in free:
                new=tuple(i for i in free if i!=j)
                cost=sum(opt(tuple(x for x in rows if x[j]==v),new,budget-1)
                         for v in range(2))
                best=min(best,cost)
        return best
    return [opt(tuple(P),tuple(range(n)),k) for k in range(n+1)]

def run():
    assert yy.l>0 and yy.u<F(1,2)<(yy*(1-bb)/aa).l
    m=5
    p2,p3=F(1,4),F(1,16)
    theta=F(1,8);b=F(1,16);c=1-2*b;a=b+c*theta
    p1=theta*(1-b)/a
    lam=(F(1,2)-theta)/(p1-theta)
    assert 0<lam<1
    rows=list(product(range(2),repeat=m))
    def sign(p,s,t):return p if s!=t else 1-p
    def mass(p,x):return p**sum(x)*(1-p)**(len(x)-sum(x))
    def channel(p,x,y):
        return prod(sign(p,l,r) for l,r in zip(x,y))
    # Given the fair label, each group is uniform conditional on its parity.
    P={x:tuple(F(1,16)*sign(p2,sum(x[:2])%2,t)*sign(p3,sum(x[2:])%2,t)
                    for t in (0,1)) for x in rows}
    assert all(sum(P[x][t] for x in rows)==F(1,2) for t in (0,1))
    signed={x:P[x][1]-P[x][0] for x in rows}
    phi={x:signed[x]/mass(a,x) for x in rows}
    # Inverse of a single-coordinate BSC maps delta to theta_mass * h.
    h={y:sum(signed[x]*channel(-b/c,x,y) for x in rows)/mass(theta,y)
       for y in rows}
    assert sum(h[y]*mass(theta,y) for y in rows)==0
    for x in rows:
        assert sum(mass(theta,y)*channel(b,x,y)*h[y] for y in rows)==signed[x]
    delta=theta*(1-lam)/(4*max(map(abs,h.values())))
    longrows=list(product(range(2),repeat=m+1))
    z={y:theta+lam*(y[0]-theta)+delta*h[y[1:]] for y in longrows}
    assert all(0<p<1 for p in z.values())
    assert sum(mass(theta,y)*z[y] for y in longrows)==theta
    actual={}
    for v in longrows:
        joint=sum(mass(theta,y)*channel(b,v,y)*(b+c*z[y]) for y in longrows)
        actual[v]=mass(a,v)-joint,joint
        cond=joint/mass(a,v)
        if v[0]:
            assert cond==F(1,2)+c*delta*phi[v[1:]]
        else:assert cond<F(1,2)
    for x in rows:
        assert sum(actual[(v,)+x][1] for v in range(2))<mass(a,x)/2
    e=risk(P)
    D=risk(actual)
    assert e[:2]==[F(1,2)]*2 and e[2]==p2 and e[3:]==[p3]*3
    assert D==[a]+[a+a*c*delta*(2*t-1) for t in e]
    print('rational auxiliary check: theta',theta,'b',b,'a',a,'delta',delta)
    print('finite-task Bayes risks',*[str(x) for x in e])
    print('embedded target risks',*[str(x) for x in D])
    print('all posterior and risk identities: PASS')
if __name__=='__main__':run()
