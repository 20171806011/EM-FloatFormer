import itertools,json
from functools import lru_cache
P=list(itertools.permutations(range(4)))
masks=[sum(1<<i for i,p in enumerate(P) if (code >> p[j])&1)
       for j in range(4) for code in range(1,15)]
@lru_cache(None)
def good(state, budget):
    compatible=[p for i,p in enumerate(P) if state>>i&1]
    if all(len({p.index(t) for p in compatible})<=2 for t in range(4)): return True
    if not budget: return False
    for test in masks:
        yes=state&test
        no=state^yes
        if yes and no and good(yes,budget-1) and good(no,budget-1): return True
    return False
res=[good((1<<24)-1,k) for k in (2,3,4)]
assert res==[False,True,True]
# Same physical record under both layouts, distinct required named outputs.
raw=(0,1)
assert [raw[p.index(0)] for p in itertools.permutations(range(2))]==[0,1]
print(json.dumps(res))
