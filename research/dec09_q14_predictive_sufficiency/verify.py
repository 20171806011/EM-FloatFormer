"""Exact finite checks of coherent power, full-law SSL and pairing controls."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

SIGNS=(-1,1)
states=list(product((1,2),SIGNS,SIGNS))


def energy(g,u,t,phase):
    a,b=g*u,g*u*t
    r,i=phase
    return (a+r*b)**2+(i*b)**2


def coherent_eraser():
    pp=[(g*g,4*g*g,energy(g,u,t,(0,1))) for g,u,t in states]
    assert pp==[(g*g,4*g*g,2*g*g) for g,u,t in states]
    for g,u,t,w in product((1,2),SIGNS,SIGNS,SIGNS):
        assert energy(g,u,t,(w,0))==2*g*g*(1+w*t)
    zero=[]
    for code in product((0,1),repeat=len(states)):
        single=lambda targets:all(len({targets[i] for i,c in enumerate(code) if c==b})<=1
                                   for b in (0,1))
        if single(pp):
            for b in (0,1):
                tags=[t for (*_,t),c in zip(states,code) if c==b]
                assert sum(tags)==0 and len(tags)==4
            zero.append(code)
    assert len(zero)==2
    print("Literal zero error on three nonconstant power-view targets: 2/256 binary codes (the two gain labels); both erase relative phase")


def phase_laws():
    # Old coherent evidence exposes only the relative sign T in these worlds.
    def law(t,matched):
        if matched:
            return Counter((u,t*u) for u in SIGNS)
        return Counter((u,t*w) for u,w in product(SIGNS,repeat=2))
    aliased=law(-1,False)
    assert aliased==law(1,False) and len(aliased)==4
    P,Q=[law(t,True) for t in SIGNS]
    assert P!=Q
    assert all(Counter({x:sum(m for y,m in P.items() if x==y[i]) for x in SIGNS})==
               Counter({x:sum(m for y,m in Q.items() if x==y[i]) for x in SIGNS}) for i in (0,1))
    tables=0
    obs={}
    for a,b,c,d in product(range(13),repeat=4):
        if a+b+c+d!=12: continue
        signature=(a+b,a+c,a+d)
        assert signature not in obs
        obs[signature]=(a,b,c,d)
        tables+=1
    print("Held full joint law identifies relative sign only for verified simultaneous pairing; independently re-pairing gives identical four-cell table")
    print(f"Separate marginals + calibrated in-phase energy identify all {tables} integer posterior tables of mass 12")


def noisy_brier():
    tests=0
    for code in product((0,1),repeat=len(states)):
        groups=[[t for (_,_,t),c in zip(states,code) if c==b] for b in (0,1)]
        weight=[F(len(ts),len(states)) for ts in groups]
        tm=[F(sum(ts),len(ts)) if ts else F(0) for ts in groups]
        future=1-sum(w*m*m for w,m in zip(weight,tm))
        for gamma,p in product([F(-1),F(-1,2),F(0),F(1,4),F(1)],
                               [F(1),F(1,2),F(1,5)]):
            # Bayes loss of Brier vector E[||forecast - onehot||^2].
            full=1-sum(q*q for q in [(1+gamma)/2,(1-gamma)/2])
            predicted=sum(w*(1-sum(q*q for q in [(1+gamma*m)/2,(1-gamma*m)/2]))
                          for w,m in zip(weight,tm))
            assert p*(predicted-full)==p*gamma*gamma*future/2
            tests+=1
    print(f"Exact independent unlogged reference factor p*gamma^2/2: {tests:,} binary-code/control cases")


if __name__=="__main__":
    coherent_eraser()
    phase_laws()
    noisy_brier()
