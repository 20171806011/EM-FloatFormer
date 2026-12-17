"""Exact extremes of the bounded-increment form, incl. same-span counterexample."""
from itertools import product
from random import Random
import json

def support(w, gaps):
    assert sum(w)==0 and len(gaps)==len(w)-1
    p=0
    ans=0
    for c,d in zip(w,gaps):
        p+=c
        ans+=abs(p)*d
    return ans

def direct(w,steps):
    x=0; total=0
    for i,c in enumerate(w):
        total+=x*c
        if i<len(steps): x+=steps[i]
    return total

rng=Random(173240)
for _ in range(4096):
    n=rng.randrange(2,9)
    w=[rng.randrange(-7,8) for i in range(n-1)]
    w.append(-sum(w))
    limits=[rng.randrange(0,6) for i in range(n-1)]
    v=[direct(w,list(a)) for a in product(*[(-k,k) for k in limits])]
    bound=support(w,limits)
    assert max(v)==bound and min(v)==-bound
w=[1,-1,1,-1]
a=[2,0,0]; b=[0,3,0]; c=[0,2,0]
assert sum(a)==sum(c) and support(w,a)==2 and support(w,c)==0
assert sum(a)<sum(b) and support(w,a)>support(w,b)
print(json.dumps(dict(cases=4096,weight=w,smaller_span=[sum(a),support(w,a)],
                      larger_span=[sum(b),support(w,b)],
                      equal_span=[sum(c),support(w,c)]),sort_keys=True))
