from fractions import Fraction as F
from math import gcd,pi,sqrt,sin
from functools import reduce
from cmath import exp
import json

def z(t):return exp(2j*pi*t)
def distance(t,K):
    W=len(K)
    return sqrt(max(0,2*W-2*abs(sum(z(k*t) for k in K))))
def exact_alias(K,t):
    return all(((k-K[0])*t).denominator==1 for k in K)
alias=[]
for K in [(0,6,10),(2,8,14),(0,11,13),(1,6,10)]:
    g=reduce(gcd,(k-K[0] for k in K))
    on_grid=[F(i,120) for i in range(120) if exact_alias(K,F(i,120))]
    assert on_grid==[F(j,g) for j in range(g)]
    alias.append(dict(K=K,g=g,aliases=list(map(str,on_grid))))

near=[]
for q in [3,5,9,25,101]:
    K=(0,q,q+2); d=F(q-1,2*q)
    assert (q*d).denominator==1 and (q+2)*d%1==1-F(1,q)
    assert not exact_alias(K,d) and gcd(q,q+2)==1 and d>=F(1,3)
    w=distance(float(d),K);w1=distance(float(d),(0,1,q,q+2))
    assert 1/(sqrt(3)*(q+2))<=w<=2*sin(pi/q)+1e-12 and w1>=.5
    # Construct identical full midpoint y using known optimal scalar rotation.
    u=[1+0j]*3;v=[z(k*float(d)) for k in K]
    ph=sum(v).conjugate()/abs(sum(v)); v=[ph*x for x in v]
    y=[(a+b)/2 for a,b in zip(u,v)]
    err=lambda a,b:sqrt(sum(abs(x-y)**2 for x,y in zip(a,b)))
    assert abs(err(y,u)-w/2)<1e-12 and abs(err(y,v)-w/2)<1e-12
    near.append(dict(q=q,delay=str(d),distance=w,distance_with_bin1=w1))

def circ(t):return (t+.5)%1-.5
def envelope(y,nu,N):
    L=2*pi;h=1/N
    yn=sum(abs(v)**2 for v in y)
    def res(t):
        return sqrt(max(0,yn+2-2*abs(y[0].conjugate()+y[1].conjugate()*z(t))))
    good=[i/N for i in range(N) if res(i/N)<=nu+L*h/2+1e-12]
    assert good
    rr=[circ(x-good[0]) for x in good]
    lo=min(rr)-h/2;hi=max(rr)+h/2
    assert hi-lo<.08
    return ((good[0]+(lo+hi)/2)%1,(hi-lo)/2)
rows=[]
for t,phi,w0,w1 in [(0.99971,.26,.003+.002j,-.004j),
                     (0.31837,.37,.003j,.003+.005j),
                     (0.00029,.81,.002-.004j,-.004+.004j)]:
    nu=.01;N=1000
    assert sqrt(abs(w0)**2+abs(w1)**2)<=nu
    ph=z(phi); y=[ph+w0,ph*z(t)+w1]
    m,r=envelope(y,nu,N)
    assert abs(circ(m-t))<=r+1e-12
    rows.append(dict(t=t,center=m,radius=r,error=abs(circ(m-t))))
s0,g0=F(3,5),F(1,2);s1,g1=F(3,10),F(1)
assert s0*g0==s1*g1==F(3,10)
assert s1 < F(9,20)-F(1,10) < F(9,20)+F(1,10)<s0
print(json.dumps(dict(exact_aliases=alias,near_alias=near,
   numeric_finite_grid=rows,gain_collision="3/10"),indent=2))
