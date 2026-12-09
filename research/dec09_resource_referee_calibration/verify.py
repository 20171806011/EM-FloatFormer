"""Exact finite tables for one-read resource trials with fallible reference labels."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from random import Random

SIGNS=(-1,1)


def law(rho, mu, r2=None, copy=False):
    # Y fair in this witness. Conditional on Y, choose trial arm answer and
    # reference(s). The main formulas do not require a fair truth or symmetric arm.
    data=defaultdict(Q)
    for y,a,j,k in product(SIGNS,repeat=4):
        p=(1+a*y*mu)*(1+j*y*rho)/8
        if r2 is None:
            data[(y,a,j)]+=p/2
        else:
            p*= (1+k*(j if copy else y)*r2)/2
            data[(y,a,j,k)]+=p
    assert sum(data.values())==1
    return data


def project(data,ids):
    d=defaultdict(Q)
    for x,p in data.items():
        d[tuple(x[i] for i in ids)]+=p
    return dict(d)


def mom(data,i,j):
    return sum(p*x[i]*x[j] for x,p in data.items())


def resource_world(w,h,arm):
    rho=Q(1,2) if w==h else Q(3,4)
    informative=(h!=arm)
    mu=Q(1,4)/rho if informative else Q(0)
    return rho,mu


def latent_reconstruct(pairs,rho):
    ex=sum(v*a for (a,j),v in pairs.items())
    n=sum(v*j for (a,j),v in pairs.items())
    s=sum(v*a*j for (a,j),v in pairs.items())
    latent={(a,y):(1+a*ex+y*(n+a*s)/rho)/4 for a,y in product(SIGNS,repeat=2)}
    lb=max((abs(n+a*s)/(1+a*ex) for a in SIGNS if 1+a*ex),default=Q(0))
    return latent,lb


def fixtures():
    for h, arm in product((0,1),repeat=2):
        a,b=[law(*resource_world(w,h,arm)) for w in range(2)]
        refpairs=project(a,(1,2))
        assert refpairs==project(b,(1,2)) and min(refpairs.values())>0
        for w in range(2):
            rho,mu=resource_world(w,h,arm)
            lp,_=latent_reconstruct(refpairs,rho)
            assert lp==project([a,b][w],(1,0))
            t=law(rho,mu,r2=Q(2,3))
            u1,u2,v=mom(t,1,2),mom(t,1,3),mom(t,2,3)
            if u1:
                assert v*u1/u2==rho*rho
        # Additional A/J2 pair alone has the same law: unknown scales rescale together.
        p1,p2=[law(rho,mu,r2=rho/2) for rho,mu in
               [resource_world(w,h,arm) for w in range(2)]]
        assert project(p1,(1,3))==project(p2,(1,3))
        # Additional simultaneous J1/J2 pair alone has the same law: product fixed.
        q1,q2=[law(rho,mu,r2=Q(3,8)/rho) for rho,mu in
               [resource_world(w,h,arm) for w in range(2)]]
        assert project(q1,(2,3))==project(q2,(2,3))
        # Nonidentical but conditionally dependent J2 copies an imperfect J1.
        c1,c2=[law(rho,mu,r2=Q(1,2),copy=True) for rho,mu in
               [resource_world(w,h,arm) for w in range(2)]]
        assert project(c1,(1,2,3))==project(c2,(1,2,3))
        if mom(c1,1,2):
            assert mom(c1,2,3)*mom(c1,1,2)/mom(c1,1,3)==1
    gains=[]
    for w in range(2):
        gains.append(sum(resource_world(w,h,1)[1]-resource_world(w,h,0)[1]
                         for h in range(2))/4)
    assert gains==[Q(1,24),-Q(1,24)]
    print("Complete one-judge laws match with full support; true gains +1/24 vs -1/24; "
          "only D/J2 or only J1/J2 additional pairs remain ambiguous")
    print("A noisy dependent copy leaves all three visible variables identical yet falsely gives rho1=1")
    y=Q(1,3)
    pplus=y*Q(9,10)+(1-y)*Q(4,10)
    assert y<Q(1,2)<pplus and pplus==Q(17,30)
    print("Above-chance asymmetric referee: true constant-plus accuracy 1/3, proxy agreement 17/30")


def latent_interval_trials():
    rng=Random(20261209)
    cases=0
    for _ in range(128):
        py=Q(rng.randrange(1,10),10)
        pa={1:Q(rng.randrange(1,10),10),-1:Q(rng.randrange(1,10),10)}
        rho=Q(rng.randrange(1,10),10)
        pairs=defaultdict(Q)
        for a,j,y in product(SIGNS,repeat=3):
            pairs[a,j]+=(py if y>0 else 1-py)*(pa[y] if a>0 else 1-pa[y])*(1+j*y*rho)/2
        for k in range(1,41):
            r=Q(k,40)
            latent,lb=latent_reconstruct(pairs,r)
            assert (min(latent.values())>=0)==(r>=lb)
            rep={(a,j):sum(latent[a,y]*(1+j*y*r)/2 for y in SIGNS) for a,j in pairs}
            assert rep==pairs
            if r>=lb:
                assert sum(latent.values())==1
            cases+=1
    print(f"Complete non-fair latent table reconstruction: {cases:,} exact candidate-scale checks")


def margin_oracle():
    p=[(lo,hi) for lo in range(-6,7) for hi in range(lo,7)]
    cases=0
    for (ls,us),(lu,uu),g in product(p,p,range(1,6)):
        if ls+lu>-g or us+uu<g:
            continue
        witness=any(s+lu<=-g and s+uu>=g for s in range(ls,us+1))
        assert witness==(uu-lu>=2*g)
        cases+=1
    print(f"Fixed subset calibration criterion: {cases:,} exact interval/width cases including ties")


if __name__=="__main__":
    fixtures()
    latent_interval_trials()
    margin_oracle()
