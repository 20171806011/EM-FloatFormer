import json
from itertools import product
from functools import lru_cache

def nxt(w,a,y): return tuple(v*(3 if (i==a)==y else 1) for i,v in enumerate(w))
@lru_cache(None)
def adaptive(t,w):
    if not t:return max(w)
    return max(sum(adaptive(t-1,nxt(w,a,y)) for y in (False,True)) for a in range(3))
@lru_cache(None)
def fixed(seq,w):
    if not seq:return max(w)
    return sum(fixed(seq[1:],nxt(w,seq[0],y)) for y in (False,True))
init=(1,1,1)
ar=[adaptive(t,init) for t in range(1,5)]
best=[max(fixed(seq,init) for seq in product(range(3),repeat=t)) for t in range(1,5)]
f=[fixed(tuple(i for i,n in enumerate(c) for _ in range(n)),init)
    for c in ((4,0,0),(3,1,0),(2,2,0),(2,1,1))]
assert (ar,best,f)==([6,30,126,558],[6,30,126,540],[432,540,504,540])
print(json.dumps(dict(adaptive=ar,fixed=best,partitions=f),sort_keys=True))
