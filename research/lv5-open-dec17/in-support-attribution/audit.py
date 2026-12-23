from fractions import Fraction as F
from itertools import product
from math import comb
import json

edges=list(product(range(3),range(3,6)))
def forest_cost(G):
    V=set(v for e in G for v in e)
    cost=0
    while V:
        s=next(iter(V)); C={s}
        while True:
            C2=C|{w for u,v in G for a,w in [(u,v),(v,u)] if a in C}
            if C2==C: break
            C=C2
        V-=C
        if len(C)>2:cost+=len(C)-1
    return cost

total=0; subdesigns=0; trees=0
for present in product(range(2),repeat=9):
    G=[e for e,b in zip(edges,present) if b]
    classes={}
    for bits in product(range(2),repeat=3):
        ev=tuple(bits[u] for u,v in G)
        nu=tuple(bits[v-3] for u,v in G)
        classes[ev]=classes.get(ev,0)|1
        classes[nu]=classes.get(nu,0)|2
    minimum=len(G)
    for selected in product(range(2),repeat=len(G)):
        profile={}; valid=True
        for tab,cls in classes.items():
            key=tuple(y for y,b in zip(tab,selected) if b)
            if key in profile and profile[key]!=cls:
                valid=False;break
            profile[key]=cls
        if valid:minimum=min(minimum,sum(selected))
        subdesigns+=1
    assert minimum==forest_cost(G),(G,minimum,forest_cost(G))
    trees+=minimum
    total+=1

factorial=0
for s,n in product(range(2),repeat=2):
    e=(s^n,n); c=s; y=s
    assert (e[0]^e[1])==c==y
    factorial+=1

examples=[]
for rho in [F(0),F(1,4),F(1,2),F(1)]:
    for B in range(9):
        mass=[F(1),F(0),F(0)]
        for _ in range(B):
            m0,m1,m2=mass
            mass=[m0*(1-rho),m1*(1-rho)+m0*rho,m2+m1*rho]
        target=sum(F(comb(B,k))*rho**k*(1-rho)**(B-k) for k in range(2,B+1))
        assert mass[2]==target and sum(mass)==1
        if B==6:examples.append([str(rho),str(target)])
print(json.dumps(dict(graphs=total,nonadaptive_subdesigns=subdesigns,
    spanning_tree_call_sum=trees,factorial_alias_contexts=factorial,
    budget_checks=36,B6_success=examples),indent=2))
