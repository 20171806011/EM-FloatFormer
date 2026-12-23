import json
from fractions import Fraction as F
from itertools import product
from math import comb
from collections import Counter
from functools import cache
def pooled(profile):
    p=Counter();named={}
    for j in range(2*len(profile)):
        origin=profile[j//2]^(j%2)
        d=Counter()
        for u,v,no in product(range(2),repeat=3):
            truth=(u,v)[origin]
            o=(u==truth,v==truth,no==truth)
            p[o]+=1;d[o]+=1
        named[j]=[sum(n for o,n in d.items() if o[a]) for a in (0,1)]
    return p,named
p,a=pooled((0,0))
q,b=pooled((1,1))
assert p==q and a[0]==b[0][::-1] and a[0]==[8,4]
@cache
def live_dp(N,K,gaps,target):
    if target<=0:return F(1)
    if not N or not K or not gaps:return F(0)
    discard=live_dp(N-1,K,gaps,target)
    buy=live_dp(N-1,K-1,gaps-1,target-1)
    return (discard+max(discard,buy))/2
cases=0
for n,k,g,target in product(range(5),range(5),range(1,4),range(1,4)):
    got=live_dp(n,k,g,target)
    expect=sum(F(comb(n,h),2**n) for h in range(n+1) if min(g,k,h)>=target)
    assert got==expect
    cases+=1
sizes=[]
for r in range(3):
    possibilities=[(0,1)]*r+[(0,)]*(2-r)
    # Each pair has candidates (U0,D0,U1,D1); profile bit sets selected pair.
    signatures=set()
    for world in product((0,1),repeat=8):
        signatures.add(tuple(tuple((world[4*g+s],world[4*g+3-s]) for g,s in enumerate(tags))
                             for tags in product(*possibilities)))
    sizes.append(len(signatures))
assert sizes==[16,64,256]
print(json.dumps(dict(pooled_anonymous_equal=True,per_context_swap_counts=[a[0],b[0]],
                      qualification_dp_cases=cases,exact_deployment_archive_labels=sizes,
                      readiness_example=str(live_dp(4,2,2,2))),indent=2,sort_keys=True))
