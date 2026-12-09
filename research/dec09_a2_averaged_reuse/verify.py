#!/usr/bin/env python3
"""Independent exact audit of action matching and averaged retention."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from random import Random


@lru_cache(None)
def exhaustive_match(actions,b):
    if len(actions)<2:
        return 0
    best=exhaustive_match(actions[1:],b)
    for i in range(1,len(actions)):
        if actions[i]-actions[0]<=b:
            best=max(best,1+exhaustive_match(actions[1:i]+actions[i+1:],b))
    return best


def greedy_match(actions,b):
    order=sorted((a,i) for i,a in enumerate(actions))
    pi={}
    i=0
    while i+1<len(order):
        if order[i+1][0]-order[i][0]<=b:
            j,k=order[i][1],order[i+1][1]
            pi[j]=k
            pi[k]=j
            i+=2
        else:
            i+=1
    return pi


def exact_retention(trials):
    # tuples (state mass, matching, conditional risks normalized by r^2)
    n=len(trials[0][2])
    gamma=sum(weight*F(len(pi),n) for weight,pi,_ in trials)
    assert sum(t[0] for t in trials)==1 and gamma>0
    assert sum(w*sum(r)/n for w,_,r in trials)==1
    bad_mass=primary_lost=partner_lost=global_lost=F(0)
    tkeep=[F(0)]*n
    for w,pi,risks in trials:
        bad={i for i,x in enumerate(risks) if x>32/gamma}
        bad_mass+=w*F(len(bad),n)
        primary_lost+=w*F(sum(i in bad for i in pi),n)
        partner_lost+=w*F(sum(pi[i] in bad for i in pi),n)
        if 4*len(bad)>n:
            global_lost+=w
        else:
            for i,j in pi.items():
                if i not in bad and j not in bad:
                    tkeep[i]+=w
    assert primary_lost<=bad_mass and partner_lost<=bad_mass<=gamma/32
    assert global_lost<=4*bad_mass
    assert sum(tkeep)/n>=13*gamma/16
    assert max(tkeep)>3*gamma/4
    return gamma


def main():
    greedy_checks=grid_checks=mean_checks=0
    for n in range(1,8):
        for a in combinations_with_replacement(range(7), n):
            occ=Counter(a)
            assert sum(2*(x//2) for x in occ.values())>=n-len(occ)
            for B in range(5):
                exact=exhaustive_match(a,B)
                pi=greedy_match(a,B)
                assert len(pi)==2*exact
                assert all(i!=j and pi[j]==i and abs(a[i]-a[j])<=B for i,j in pi.items())
                greedy_checks+=1
    for P in range(2,11):
        for k in range((P+2)//2,P+2):
            for I in combinations(range(P+1),k):
                assert F(I[-1]-I[0],P)>=F(1,4)
                grid_checks+=1
    for s1,s2,v1,v2,a,b in product(range(-2,3),repeat=6):
        direct=(v2-b*s2)-(v1-b*s1)
        shifted=(v2-a*s2)-(v1-a*s1)+(a-b)*(s2-s1)
        assert direct==shifted
        mean_checks+=1
    for z,u,t,p in product(range(-8,9),range(-8,9),range(7),range(7)):
        assert (z-t*u)-(z-p*u)==(p-t)*u

    rng=Random(35181)
    retention_panels=0
    for group in range(1,65):
        n=65
        base=[]
        for s in range(12):
            m=(s*7+group)%5
            actions=[((i//(2 if m==0 else 1))*(m+1))%81 for i in range(n)]
            pi=greedy_match(actions, group%6)
            # Allow massive losses at just one endpoint or key; keep only
            # the average risk fixed, not all query-wise risks.
            risks=[F(rng.randrange(1,30)+3000*(i==(m+s)%n)) for i in range(n)]
            base.append((F(s+1,78),pi,risks))
        mean=sum(w*sum(r)/n for w,_,r in base)
        normalized=[(w,pi,[x/mean for x in r]) for w,pi,r in base]
        exact_retention(normalized)
        retention_panels+=1

    assert F(1)-4*F(1,8)-F(1,2)/4==F(3,8)
    assert 1-F(15,16)==F(1,16)
    leading_floor_checks=0
    for j in range(1,16):
        k=F(j,64)
        b2=1-4*k
        assert 1-4*k-b2/4==F(3,4)*(1-4*k)>0
        assert F(7,8)+k/2<1
        leading_floor_checks+=1
    print(f"{greedy_checks} exact finite matching optima, including odd-bin deficits")
    print(f"{grid_checks} common-good grid separations; {mean_checks} exact shear identities")
    print(f"{retention_panels} rational average-risk panels with pre-state matchings")
    print(f"{leading_floor_checks} intermediate exponents and κ=1/8 threshold arithmetic")
    print("all checks passed; no model, sensor data or numerical Gaussian fit")


if __name__ == "__main__":
    main()
