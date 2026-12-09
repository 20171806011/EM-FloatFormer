"""Exact repeat-channel/BSC test and independent coloring of small cache instances."""
from fractions import Fraction as F
from itertools import product,permutations,combinations
from math import comb

EPS=F(1,10)
IID=(F(0),F(1,4))
PERSIST=(F(1,8),F(1,6))

def tau(q,p):
    return sum((1 if 2*j>q else F(1,2) if 2*j==q else 0)*
               comb(q,j)*p**j*(1-p)**(q-j) for j in range(q+1))

def beta(q,d,p):return d+(1-2*d)*tau(q,p)

def raw_oracle(q,d,p):
    # Sum the smaller full-transcript likelihoods, not summary-majority risks.
    total=F(0)
    for obs in product((0,1),repeat=q):
        mass=[sum((d if f else 1-d)*
                   p**sum(y!=(x^f) for y in obs)*(1-p)**sum(y==(x^f) for y in obs)
                   for f in (0,1)) for x in (0,1)]
        total+=min(mass)/2
    return total

def cycles(pi):
    seen=set(); res=[]
    for v in range(len(pi)):
        if v in seen: continue
        tour=[]
        while v not in seen:
            seen.add(v);tour.append(v);v=pi[v]
        res.append(tour)
    return res

def eq_conflict(x,y,pi,hard):
    return any(((x^y)>>i)&1 and (hard>>i&1 or not ((x^y)>>j)&1)
               for i,j in enumerate(pi))

def offsets(pi,hard):
    V=[0]
    for cy in cycles(pi):
        s=sum(1<<i for i in cy)
        if not (s&hard):
            V+= [v^s for v in V]
    return V

def count_coset(s,cy):
    return len({min(v^d for d in cy) for v in s})

def partitions(n):
    cells=[]
    def rec(i):
        if i==n:
            yield tuple(tuple(s) for s in cells)
            return
        for x in cells:
            x.append(i);yield from rec(i+1);x.pop()
        cells.append([i]);yield from rec(i+1);cells.pop()
    yield from rec(0)

def audit_all_old_partitions():
    n=3; v=range(1<<n); pp=list(combinations(v,2)); j={u:k for k,u in enumerate(pp)}
    # The brute decoder path uses no presumed linear codes or cycle structure:
    # each partition is admissible exactly when no conflict sits within a cell.
    codes=sorted((len(p),sum(1<<j[x,y] for c in p for x,y in combinations(c,2)))
                 for p in partitions(1<<n))
    cases=0
    for pi in permutations(range(n)):
        for hard in range(1<<n):
            clash=sum(1<<j[x,y] for x,y in pp if eq_conflict(x,y,pi,hard))
            actual=next(c for c,s in codes if not s&clash)
            assert actual==count_coset(v,offsets(pi,hard))
            cases+=1
    print(f'Independent minimum label count: all {len(codes):,} arbitrary old partitions for each of {cases} three-mode wiring/hard-mask instances.')

def audit_correlations():
    n=4
    supports=[list(range(1<<n)),[0,15],[0,5,12,9],[0,1,3,7,15]]
    checks=0
    for pi in permutations(range(n)):
        for h in range(1<<n):
            c=offsets(pi,h)
            for s in supports:
                for x,y in combinations(s,2):
                    assert eq_conflict(x,y,pi,h)==((x^y) not in c)
                    checks+=1
    print(f'{checks:,} pair-conflict versus cycle-coset comparisons for four modes and four source supports.')

def main():
    for d,p in (IID,PERSIST,(F(1,20),F(1,5)),(F(1,2),F(0))):
        for q in range(11):
            assert beta(q,d,p)==raw_oracle(q,d,p)
    assert beta(1,*IID)==beta(1,*PERSIST)==F(1,4)
    assert next(q for q in range(11) if beta(q,*IID)<=EPS)==7
    assert PERSIST[0]>EPS
    print('44 exact full-transcript Bayes/minimax checks; both primary channels have marginal error 1/4.')
    for q in (1,5,7,10):
        print(f'q={q}: iid beta={beta(q,*IID)}, persistent beta={beta(q,*PERSIST)}')
    audit_all_old_partitions()
    audit_correlations()
    assert count_coset(range(4),offsets((1,0),0))==2
    assert count_coset(range(4),offsets((1,0),1))==4
    assert count_coset([0,3],offsets((1,0),0))==1
    print('Two crossed modes, both soft: 1 bit on independent source, 0 bits on repetition source; one hard target: 2 bits on independent source.')

if __name__=="__main__":
    main()
