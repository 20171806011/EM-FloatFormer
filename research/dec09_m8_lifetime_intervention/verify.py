"""Full-law replay for matched time x relative-polarity reference controls."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

SIGNS=(-1,1)
K=Q(1,2)
THRESHOLD=Q(7,25)

def law(u,v,rho,arm,shared=False,select=None):
    """Enumerate actual P(cache, coin, read1, read2), not moment predictions."""
    cross=(1-u-v)/2
    modes=[((0,0),u),((0,1),cross),((1,0),cross),((1,1),v)]
    out=defaultdict(Q)
    noise=[(k,(1+k*K)/2) for k in SIGNS]
    if shared:
        noise_pairs=[((e,e),p) for e,p in noise]
    else:
        noise_pairs=[((a,b),p*q) for (a,p),(b,q) in product(noise,repeat=2)]
    for ((L1,L2),pm),C,J,B,T,((e1,e2),pe) in product(
            modes,SIGNS,SIGNS,SIGNS,SIGNS,noise_pairs):
        effective_rho=rho if select is None else select[L1,L2]
        pt=(1+effective_rho*T)/2
        X=C*T
        Y1=(J*X*e1 if L1 else B)
        Y2=(arm*J*X*e2 if L2 else B)
        out[C,J,Y1,Y2]+=pm*pt*pe/8
    assert sum(out.values())==1
    return dict(out)

def summary(D,arm):
    M=sum(p*y*z for (c,j,y,z),p in D.items())
    A1=sum(p*c*j*y for (c,j,y,z),p in D.items())/K
    A2=sum(p*c*arm*j*z for (c,j,y,z),p in D.items())/K
    return M,A1,A2

def pair():
    eqA=(Q(3,8),Q(1,8),Q(1,2))
    eqB=(Q(1,8),Q(3,8),Q(3,10))
    # For shared errors a=b=1, common (but not opposed) gives the full-law alias.
    assert law(*eqA,1,shared=True)==law(*eqB,1,shared=True)
    assert law(*eqA,-1,shared=True)!=law(*eqB,-1,shared=True)
    # For independent errors with b=1/4, either single arm can fail.
    indP0=(Q(9,20),Q(1,5),Q(1,2))
    indP1=(Q(7,20),Q(3,5),Q(3,10))
    indM0=(Q(1,20),Q(1,5),Q(1,2))
    indM1=(Q(3,20),Q(3,5),Q(23,58))
    assert law(*indP0,1)==law(*indP1,1)
    assert law(*indP0,-1)!=law(*indP1,-1)
    assert law(*indM0,-1)==law(*indM1,-1)
    assert law(*indM0,1)!=law(*indM1,1)
    first_age=(Q(1,4),Q(1,4),Q(3,4))
    assert (1-first_age[-1])/2<THRESHOLD
    for i,j in [(eqA,eqB),(indP0,indP1),(indM0,indM1)]:
        left,right=(1-i[-1])/2,(1-j[-1])/2
        assert left<THRESHOLD<right
    # Missing-not-at-random: all target variation is in an unseen lineage.
    sel0=dict(((j,k),1) for j,k in product([0,1],repeat=2))
    sel1=sel0|{(0,0):-1}
    args=(Q(1,2),Q(1,2),Q(0))
    for s in SIGNS:
        assert law(*args,s,select=sel0)==law(*args,s,select=sel1)
    assert 0<THRESHOLD<Q(1,2)

def crossed():
    checks=0
    for i,j,rr,shared in product(range(9),range(9),range(-6,7,2),[False,True]):
        if i+j>8: continue
        u,v,rho=Q(i,8),Q(j,8),Q(rr,6)
        ap=summary(law(u,v,rho,1,shared),1)
        am=summary(law(u,v,rho,-1,shared),-1)
        b=Q(1) if shared else K*K
        assert ap[0]==u+b*v and am[0]==u-b*v
        uh=(ap[0]+am[0])/2
        vh=(ap[0]-am[0])/(2*b)
        true_n=1-u+v
        assert (uh,vh)==(u,v)
        assert sum(ap[1:])==sum(am[1:])==true_n*rho
        if shared:
            assert 1-am[0]==true_n
        if true_n:
            assert sum(am[1:])/(1-uh+vh)==rho
        else:
            assert sum(am[1:])==0
        checks+=1
    return checks

if __name__=="__main__":
    pair()
    print("crossed complete-law parameter checks",crossed(),"at four relative-phase settings")
    print("shared-error/common alias: late loss 1/4 vs 7/20, opposed breaks")
    print("private-error/single-arm aliases: common 1/4 vs 7/20; opposed 1/4 vs 35/116")
    print("non-exogenous stratum: both arms full-law alias at losses 0 and 1/2")
    print("known 2-age panel fixture; no real data, digital provenance, or earned lifetime estimate")
