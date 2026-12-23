from itertools import product
from fractions import Fraction as F
from math import log,ceil
import json
p=F(1,4);q=1-p
alpha=log(float(q))/log(float(p));beta=alpha/(1-alpha)
rules=list(product(range(3),repeat=4))  # source rows 0/1, outcomes 0/1, state 2=sticky accept
S={(F(1),F(0),F(1),F(0))}
checks=0;examples=[]
for t in range(1,4):
    out=set()
    for z,rule in product(S,rules):
        row=[]
        for offset,b in [(0,p),(2,q)]:
            accum=[F(0),F(0),F(0)]
            for s in range(2):
                accum[rule[2*s]]+=z[offset+s]*(1-b)
                accum[rule[2*s+1]]+=z[offset+s]*b
            row+=accum[:2]
        w=tuple(row); assert sum(w[:2])<=sum(z[:2])
        v=1-sum(w[:2]);u=1-sum(w[2:])
        if v<=F(1,2):
            C=float(p*(1-v))**(-alpha)
            for i in range(2):
                assert float(w[i+2])<=C*float(w[i])**alpha+1e-12
            assert float(u)<=C*2**(1-alpha)*t**(1-alpha)*float(v)**alpha+1e-12
        out.add(w);checks+=1
    S=out;examples.append(len(S))

# Verify exact jump identity by explicit propagation on each phase cell.
u=[q**r for r in [3,4,6,2,5,4,3,5]]
v=[p**r for r in [3,4,6,2,5,4,3,5]]
L=len(u)
def update(z,d,r):
    return (1-r)*z+r*d
def cell_prob(j):
    z=F(0)
    for i in range(L):
        d=(i+1)%2
        z=update(z,d,u[i] if i<j else v[i])
    return z
zs=[cell_prob(j) for j in range(L+1)]
tails=[];prod=F(1)
for b in v[::-1]:
    tails.insert(0,prod);prod*=1-b
for i in range(L):
    d=(i+1)%2
    prior=F(0)
    for j in range(i):prior=update(prior,(j+1)%2,u[j])
    oppose=(1-prior) if d else prior
    signed=(2*d-1)*(u[i]-v[i])*oppose*tails[i]
    assert zs[i+1]-zs[i]==signed
assert sum(a*b for a,b in zip(v,tails))==1-prod

rows=[]
for k in [2,4,8,16,64]:
    H=2*k; miss=F(1,20);false=F(1,20*H)
    r=ceil(log((float(log(1/float(miss)))+1)/float(false))/log(float(q/p)))
    n=ceil(log(1/float(miss))/float(q**r))
    vm=1-(1-p**r)**n; um=1-(1-q**r)**n
    assert vm<=false and 1-um<=miss
    rows.append(dict(k=k,r=r,runs=n,slots=H*r*n,false_total_upper=float(H*vm),
                      true_miss=float(1-um)))
print(json.dumps(dict(exact_transition_tables_checked=checks,unique_frontiers=examples,
    exact_jumps=L,false_survival_telescopes=True,alpha=alpha,beta=beta,upper_fixtures=rows),indent=2))
