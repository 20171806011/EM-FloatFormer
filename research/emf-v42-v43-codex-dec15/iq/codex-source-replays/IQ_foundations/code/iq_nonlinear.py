#!/usr/bin/env python3
"""
Seven fixed bits cannot meet both 1% errors with three fresh captures.
The proof, including the change of Gaussian measure and all quantifiers,
is in PROOFS.zh.md section 1.10. This script certifies the finite arithmetic.
All inequalities in certificate() use integers or exact rational numbers.
"""
from fractions import Fraction as F
from math import comb
import json
from iq_bound import S,CL,exp100
from iq_frontier import D,Qlo,show

def certificate():
    n,M,t=384,128,21
    c=F(89,40000)  # .002225
    lam=F(21,40)
    rho=F(1,80)
    r0=F(199,200); L0=F(59,100)
    # mu=sqrt(12), h=log(21)/(2mu), c0=E min(1,21 * L_i).
    lo,hi=F(3464,1000),F(34642,10000)
    assert lo*lo<12<hi*hi and exp100(304)[1]<t*S<exp100(305)[0]
    assert hi-F(304,100)/(2*hi)<F(3026,1000)
    assert hi+F(305,100)/(2*lo)<F(3905,1000)
    # On each small interval use an explicit lower bound on the density.
    assert CL*1000>398*S
    assert F(303,100)**2/2<F(460,100) and F(391,100)**2/2<F(765,100)
    near=Qlo(303)+F(4,1000)*F(398,1000)*F(exp100(-460)[0],S)
    far=Qlo(391)+F(5,1000)*F(398,1000)*F(exp100(-765)[0],S)
    assert near+t*far>c
    # Global mean tangent at r0,L0 for g (r^2 + m rL + lambda L^2).
    g=F(D+288,M)
    R=n*c
    m=1-lam*R
    assert 4*lam>m*m
    z0=g*(r0*r0+m*r0*L0+lam*L0*L0)
    P=g*(2*r0+m*L0)
    Q=g*(m*r0+2*lam*L0)
    d=c*c*(1+F(1,t))/2
    assert P>0 and Q>0
    # Exact spectral residual after completing the square in each
    # non-global-mean component, including label- and seed-only modes.
    def penalty(a,b):
        return c*((1-rho)*a+rho*b)+d*a*a
    low=None
    count=0
    for w in range(193):
        a=576-4*w
        k=a*(a-2)//2
        assert k>=0
        for j in range(w,2*w+1):
            b=384-2*j
            Z=k*(1-(1-lam*c*b)**2/(4*lam))-Q*penalty(a,b)
            if low is None or Z<low[0]:low=Z,w,j,a,b
            count+=1
    assert count==18721 and low[0]>-16
    # The mean f coefficient is r^2/M <= 1/M, all other components
    # have total squared norm at most s. Favour the putative strategy.
    U=(P+Q*R)/2
    C0=U-z0-Q*(t+comb(n,2)*c*c/t+penalty(576,n)/M)
    Cs=U+Q*t-288-16
    Cv=Q*t/2-U
    assert Cs>0 and Cv>0
    # s=1-miss, V=E(1-sqrt(q))^2>=0.
    # D*FA >= C0 + Cs*s + Cv*V.
    final=C0+Cs*F(99,100)
    assert final>1656>F(D,100)
    return dict(scope='R3, at most 128 labels, arbitrary measurable old encoder and reference test, shared independent tape allowed',
                c=str(c),unscaled_overlap_lower=show(near+t*far),
                t=t,lam=str(lam),rho=str(rho),r0=str(r0),L0=str(L0),P=str(P),Q=str(Q),
                spectral_pairs=count,minimum_residual=str(low[0]),
                minimum_location_w_j_a_b=low[1:],residual_floor=-16,
                C0=str(C0),Cs=str(Cs),Cv=str(Cv),
                lower_D_times_FA_if_miss_le_one_percent=show(final),
                lower_FA_if_miss_le_one_percent=show(final/D),
                maximum_D_times_FA_under_target=str(F(D,100)))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(certificate(),ensure_ascii=False,sort_keys=True,indent=2))
