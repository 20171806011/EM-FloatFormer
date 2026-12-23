from collections import Counter
from itertools import product
import json
from search import sep
W=((0,0,0,0),(0,1,2,3),(1,3,0,2),(2,4,3,4),(3,1,4,2))
def add(a,b):return tuple((u+v)%5 for u,v in zip(a,b))
def sub(a,b):return tuple((u-v)%5 for u,v in zip(a,b))
def h(a):return (a[2]-a[1])%5
def replay(node,Y,query):
    seen=[]
    while len(node)==2:
        a,branches=node
        assert a not in seen and len(seen)<3
        seen.append(a)
        node=branches[Y[a]]
    assert len(node)==1 and len(seen)<=3 and seen[0]==query and query in seen
    return node[0],len(seen)
def verify_two():
    # Target gap +2: one common target y=2 for (B,A),(B,B).
    assert {2}&{0,2}&{2,3} and {2}&{0,2}&{2,4}
    allowed={(a-b)%5 for w in ((0,1),(0,2)) for a in (0,2) for b in w}
    assert allowed==set(range(5))
    for d in (1,4):
        assert {0,1}&{d,(d+1)%5}
    return sorted(allowed)
def full_late_bound():
    # Independent check: graph from literal sets of complete outputs,
    # then exact max clique through zero by additive translation.
    O=(0,0,0,0)
    def fan(x):
      return {add(x,z) for step in (1,2) for z in product((0,step),repeat=4)}
    base=fan(O)
    W=[x for x in product(range(5),repeat=4) if base.isdisjoint(fan(x))]
    fans=list(map(fan,W))
    adj=[sum(1<<j for j,b in enumerate(fans) if a.isdisjoint(b)) for a in fans]
    def mc(S):
      best=0
      while S.bit_count()>best:
        j=(S&-S).bit_length()-1
        S^=1<<j;best=max(best,1+mc(S&adj[j]))
      return best
    val=1+mc((1<<len(W))-1)
    assert len(W)==144 and val==5
    return val
P=[sep(W,q,3,True) for q in range(4)]
assert all(P)
K=list(x for x in product(range(5),repeat=4) if h(x)==0)
representatives={h(x):x for x in W}
assert len(representatives)==5 and len(K)==125
G=Counter()
checked=0
for x in product(range(5),repeat=4):
    w=representatives[h(x)]
    a=sub(x,w)
    assert a in K and add(a,w)==x
    for s in [1,2]:
      for z in product((0,s),repeat=4):
        y=add(x,z); transformed=sub(y,a)
        for q,p in enumerate(P):
            b,cost=replay(p,transformed,q)
            assert (b+a[q])%5==x[q]
            checked+=1
            G[cost]+=1
summary=dict(full_late_alpha=full_late_bound(),helpers_gap_plus2_union=verify_two(),finite_archive_labels=len(K),
             verified_translated_calls=checked,actual_reads=dict(G),
             first_target_values=list(map(h,W)),policies=P)
print(json.dumps(summary,sort_keys=True,indent=2))
