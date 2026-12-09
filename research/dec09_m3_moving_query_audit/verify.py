"""Exact replay of curvature/guard scales and the perturbed local code.
Uses one physical source anchor of a signed quadratic, not a Gaussian run.
"""
from fractions import Fraction as Q
from itertools import product
from math import floor

def cyclic_gap(x,y,T):
    d=(x-y)%T
    return min(d,T-d)

def fixture(K, lam, sign, tau_multiplier, states):
    B=Q(1,2**32*K*K)
    sigma=B/16
    r=sigma*sigma
    t=tau_multiplier*sigma
    d=Q(1,100*K)
    Delta=256*B/d
    H=4*K*Delta
    T=16*H
    f=r/64
    b=B/16
    g=Delta*(1-t)
    k1=Delta*(d-t)
    assert d>2*t and 0<H<1
    assert 4*lam*H*H<=Delta/128
    assert H**-2*K*(Delta/r)**2==1/(16*K*r*r)
    c1=[(Delta*(w+d*p),(w,p)) for w,p in product(range(K),repeat=2)]
    c2=[(Delta*((1-d)*w+d*(1-t)*m),(w,m))
        for w,m in product(range(K),range(1-K,K))]
    c3=[(-Delta*(1-t)*l,l) for l in range(K)]
    cases=0
    for s,v,z in states(H,T,Delta):
        D=2
        u=2*s+sign*lam*s*s
        assert floor(u/H)==0
        zA=H*floor(z/H)
        Z=z-zA
        V=(D*v)%T
        X,Y=u-Z,V-Z
        I,J=floor(X/g),floor(Y/k1)
        l,p=I%K,J%K
        P=floor(Z/Delta-t*p)
        w=P%K
        x0=g*K*(I//K)+f*floor((X-g*I)/f)
        y0=k1*K*(J//K)+b*floor((Y-k1*J)/b)
        z0=Delta*K*(P//K)+f*floor((Z-Delta*(P+t*p))/f)
        u0,v0=x0+z0,y0+z0
        for q,a,book in zip([0,t,1],[0,d,1],[c1,c2,c3]):
            for noise in [-B,-B/2,Q(0),B/2,B]:
                yp=v-a*s+noise
                loc=(D*yp+a*u0-v0)%T
                _,digits=min(book,key=lambda pair:cyclic_gap(loc,pair[0],T))
                if q==0:
                    assert digits==(w,p)
                    guess=Delta*(w+t*p)
                elif q==t:
                    assert digits==(w,p-l)
                    guess=Delta*(1-t)*(w+t*(p-l))
                else:
                    assert digits==l
                    guess=-Delta*(1-t)*l
                answer=zA+z0-q*u0+guess
                assert abs(answer-(z-q*u))<=f
                cases+=1
    return cases

def states(H,T,Delta):
    return product([0,H/16,5*H/32,13*H/32],
                   [0,T/4,(3*T+Delta)/2,Q(1,3),Q(2,3)],
                   [0,H/3,H,Q(1,4),1])

def main():
    cases=0
    for K,lam,sign,tm in product([2,3,5,9],[Q(0),Q(1,8),Q(1)],
                                  [-1,1],[Q(1,2),Q(1),Q(2)]):
        cases+=fixture(K,lam,sign,tm,states)
    areas=0
    for a,b,c,x,dx,dy in product([Q(-3,4),0,Q(1,5),1],[1,2],[0,1],
                                   [-1,0,Q(1,3)],[0,Q(1,8),1],[0,Q(1,6),1]):
        f=lambda y:a*y*y+b*y+c
        assert f(x+dx+dy)-f(x+dx)-f(x+dy)+f(x)==2*a*dx*dy
        areas+=1
    density=0
    for I,J in product(range(1,15),repeat=2):
        for E in range(1,I*J+1):
            for n in [E,E+1,2*E]:
                assert 4*E**2<=n*(I+J)**2
                density+=1
    powers=0
    for num,den in product(range(18),range(1,18)):
        a=Q(num,den)
        beta=1-min(Q(1,2),(1+a)/3)/4
        assert beta==max(Q(7,8),(11-a)/12)
        assert (beta==Q(7,8))==(a>=Q(1,2))
        powers+=1
    print("perturbed signed quadratic code: exact noise-guarded reads",cases)
    print("signed mixed differences",areas,"simple graph density checks",density,"crossover rational powers",powers)
    print("source-specific finite arithmetic only; no fitted exponent or Gaussian/receiver experiment")

if __name__=="__main__": main()
