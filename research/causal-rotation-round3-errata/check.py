"""Independent corrected pair-conflict oracle; only synthetic public cases."""
from itertools import product
from functools import lru_cache
import json

def build(values, scores, A, B, pair):
    n=len(values)
    allowed=[]
    for p in range(n):
        m=0
        for q in range(p):
            if all((a>=0 and abs(scores[p][a]-scores[q][a])>A)
                   or abs(values[p][j]-values[q][j])<=B
                   for j,a in enumerate(pair) if a is not None): m|=1<<q
        allowed.append(m)
    good=[0]
    for k,test in enumerate(allowed):
        good += [m|1<<k for m in good if m&test==m]
    return set(good)-{0}

def minima(values,scores,u,v,cross):
    pairs=list(product((0,1),repeat=2))
    rules=[[(-1,-1)],[cross],[(0,0),(1,1)],pairs,[(0,0)],[(1,1)]]
    solution=[]
    for rule in rules:
        good=set().union(*(build(values,scores,u,v,p) for p in rule))
        @lru_cache(None)
        def opt(m):
            if not m: return 0
            leader=m&-m
            return 1+min(opt(m^x) for x in good if x&leader and x&m==x)
        solution.append(opt((1<<len(values))-1))
    return solution

values=[(5*i+13*j,12*i) for i,j in product(range(3),repeat=2)]
scores=[(x-y,y) for x,y in values]
clock=minima(values,scores,12,8,(0,1))
tables=[(0,0),(0,1),(1,0),(1,1)]
counts=[max(map(int.bit_count,build(values,scores,12,8,p))) for p in tables]
admitted=[len(build(values,scores,12,8,p)-build(values,scores,12,4,p)) for p in tables]
assert clock==[9,3,3,3,3,6] and counts==[4,4,3,2] and admitted==[0,0,5,0]
lower=list(product((1,8,9,16),repeat=2))
high=list(product((1,8,16),repeat=2))
low_width=minima(lower,lower,7,2,(1,0))
hi_width=minima(high,high,15,2,(1,0))
weights=[1 if x in (8,9) and y in (8,9) else 2 for x,y in lower]
assert sum(weights)==28
correct=build(lower,lower,7,2,(1,0))
assert all(sum(weights[i] for i in range(16) if m>>i&1)<=4 for m in correct)
assert low_width==[9,7,5,4,6,6] and hi_width==[9]*6
print(json.dumps(dict(holdout=clock,counts=counts,new_cells=admitted,lower=low_width,
                      upper=hi_width,complement_weight=sum(weights)/4,
                      num_comp_cells=len(correct)),indent=2))
