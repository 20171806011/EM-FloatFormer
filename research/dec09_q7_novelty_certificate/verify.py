"""Exact covariance/fusion witnesses and deterministic normal ROC arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import erfc, sqrt
from statistics import NormalDist


def inner(a,b,V):
    return sum(x*y*v for x,y,v in zip(a,b,V))


def gram(vectors,d):
    return [[inner(a,b,d) for b in vectors] for a in vectors]


def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))


def sumv(a,b):
    return tuple(x+y for x,y in zip(a,b))


def physical(v,q,t,c):
    # W0=S-D/2, W1=S+D/2, witness Q=(c/q)D+U,
    # all base normals independent, and t is witness variance.
    if q==0:
        assert c==0
        w=(F(1),F(0),F(0)); z=(F(0),F(0),F(1))
        return w,w,z,(v,F(0),t)
    d=(v-q/4,q,t-c*c/q)
    assert min(d)>=0
    return ((F(1),-F(1,2),F(0)),(F(1),F(1,2),F(0)),(F(0),c/q,F(1)),d)


def prepare(v,q,t,c):
    w0,w1,z,V=physical(v,q,t,c)
    ds=diff(w1,w0); r=diff(ds,z)
    cov=inner(w0,w1,V)
    assert inner(w0,w0,V)==inner(w1,w1,V)==v
    assert inner(z,z,V)==t and inner(ds,z,V)==c
    assert cov==v-q/2 and inner(ds,ds,V)==q
    assert inner(r,r,V)==t+q-2*c
    return (w0,w1,z,ds,r,V)


def mixed_covariance(v,q,t,c,S,with_witness):
    w0,w1,z,d,r,d0=prepare(v,q,t,c)
    vectors=[w0,z,r] if with_witness else [w0,d]
    C=gram(vectors,d0)
    for i in range(2):
        for j in range(len(vectors)):
            C[i][j]/=S
        for j in range(len(vectors)):
            C[j][i]/=S
        C[i][i]+=1
    return C


def main():
    cases=0
    for s,i,j,k in product(range(1,5),range(5),range(1,9),range(-10,11)):
        v,q,t,c=F(s),F(i*s),F(j,4),F(k,4)
        if c*c>q*t:continue
        prepare(v,q,t,c)
        if 4*t<q: assert 2*c<q
        cases+=1
    masks=0
    for v in map(F,range(1,7)):
        q=2*v
        for tm in range(2,14):
            t=F(v*tm,4)
            c=q/2
            w0,w1,z,D,R,V=prepare(v,q,t,c)
            assert inner(w0,w1,V)==0
            assert inner(D,D,V)==2*v
            assert inner(R,R,V)==inner(z,z,V)==t
            # Same witness variance and same nuisance-free residual, not the
            # exact same full finite-scale raw laws at fixed physical states.
            masks+=1

    mixed=0
    for L in range(1,11):
        L=F(L)
        for q,c,use in product((F(0),F(2)),(F(0),F(1)),(False,True)):
            if q==0 and c:continue
            G=mixed_covariance(F(1),q,F(1),c,L,use)
            limit=([F(1),F(1), F(1)+q-2*c] if use else [F(1),F(1)])
            w0,_,z,d,r,V=prepare(F(1),q,F(1),c)
            basis=(w0,z,r) if use else (w0,d)
            for i,j in product(range(len(limit)),repeat=2):
                # A proper broad nuisance prior adds diagonal 1 in the
                # two normalized mean directions, never in the invariant.
                m=int(i==j and i<2)
                sc=L**((i<2)+(j<2))
                assert G[i][j]==m+inner(basis[i],basis[j],V)/sc
                diffj=G[i][j]-(limit[i] if i==j else F(0))
                assert (diffj==0 if i>=2 and j>=2 else abs(diffj)<=4/L)
            mixed+=1

    fusion=0
    for t,upper,r,scale in product((F(1,16),F(1,4),F(1)),map(F,(-1,0,1)),
                                    (F(-1),F(-1,2),F(0),F(1,2),F(1)),map(F,(1,2,3))):
        if r>upper:continue
        a=scale*(1-upper)/(t+2*scale*(1-upper))
        assert 0<=a<=F(1,2)
        loss=lambda h,r:(1-h)**2*scale+h*h*(scale+t)+2*h*(1-h)*r*scale
        wanted=scale-scale**2*(1-upper)**2/(t+2*scale*(1-upper))
        assert loss(a,r)<=loss(a,upper)==wanted
        for k in range(-4,15):
            w=F(k,10)
            assert loss(w,upper)-wanted==(t+2*scale*(1-upper))*(w-a)**2
            fusion+=1

    alpha,beta=.05,.20
    z=NormalDist().inv_cdf(1-alpha/2)
    roc=lambda ratio:erfc(z/sqrt(2*ratio))
    uncond,cond=roc(9),roc(5)  # q=2,1, witness variance .25, v0 same.
    worst=roc((sqrt(2)-.5)**2/.25)
    need_ratio=(z/NormalDist().inv_cdf((1+beta)/2))**2
    assert alpha<worst<cond<uncond<1-beta
    for q,t,c in ((2,.25,0),(2,.25,sqrt(2)/2),(2,1,1),(1,.25,0)):
        v=t+q-2*c
        assert v>=t
        if v==t:assert abs(roc(v/t)-alpha)<1e-12
        else:assert roc(v/t)>alpha

    print(f"Exact covariance Gram cases: {cases}; exact fresh-but-masked choices: {masks}.")
    print(f"Exact normalized proper-prior covariance matrices: {mixed}; exact fusion inequalities: {fusion}.")
    print(f"Analytic Gaussian powers at alpha .05 with witness SD .5 sigma: "
          f"unconditional {uncond:.6f}, conditional {cond:.6f}, arbitrary coupling {worst:.6f}.")
    print(f"For 80% power at alpha .05: required variance ratio {need_ratio:.6f}; "
          f"independent-witness SD/sigma caps {sqrt(2/(need_ratio-1)):.6f} unconditional "
          f"and {sqrt(1/(need_ratio-1)):.6f} conditional.")
    print("Analytic model only; no data collection or field evidence of lineage, witness, or receiver power.")


if __name__=="__main__":
    main()
