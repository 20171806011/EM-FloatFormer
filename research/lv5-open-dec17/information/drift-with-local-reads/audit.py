from itertools import product,combinations
from collections import Counter
import json
def sets(d):
    return {y: {(a,b) for a,b in product((1,2),repeat=2)
                     if y in (0,a) and (y-d)%5 in (0,b)}
            for y in range(5)}
def sw(w):return sum(a!=b for a,b in zip(w,w[1:]))
def ext(n, I, vals):
    ans=[vals[0]]*n if vals else [1]*n
    for i,v in zip(I,vals):
      for j in range(i,n):ans[j]=v
    return ans
count=freed=0
for n in range(1,7):
  for k in range(n+1):
   for I in combinations(range(n),k):
    for vals in product((1,2),repeat=k):
      w=ext(n,I,vals)
      assert tuple(w[i] for i in I)==vals and sw(w)==sw(vals)
      count+=1
      for q in set(range(n))-set(I):
        M=sorted(I+(q,))
        assert tuple(w[i] for i in I)==vals and sw(w)<=max(0,k-1)
        freed+=1
tickets=[next(y for y,P in sets(d).items() if any(a==2 for a,b in P)) for d in range(5)]
assert sets(2)[2]=={(2,1),(2,2)}
assert all(any(a==2 for a,b in sets(d)[tickets[d]]) for d in range(5))
X=[(0,0,0,0,0,0),(2,1,2,3,1,2)]
states=[w for w in product((1,2),repeat=6) if sw(w)<=1]
assert len(states)==12
router={(1,1):2,(1,2):5,(2,1):0,(2,2):3}
outs=[set(),set()]; traces=Counter()
for idx,x in enumerate(X):
 for w in states:
  for p in product((0,1),repeat=6):
   y=[(a+b*c)%5 for a,b,c in zip(x,w,p)]
   root=(y[4],y[1])
   T=root+(y[router[root]],) if root in router else root
   outs[idx].add(T)
   traces[len(T)]+=1
assert not outs[0]&outs[1]
print(json.dumps(dict(extensions=count,free_target_insertions=freed,target_gap2=sorted(sets(2)[2]),
                       supporting_tickets_fixed_first_B=tickets,
                       helper_only_trace_sizes=list(map(len,outs)),
                       helper_only_full_histories=sum(traces.values()),reads=dict(traces)),indent=2,sort_keys=True))
