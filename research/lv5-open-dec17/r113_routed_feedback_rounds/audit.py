from itertools import combinations
from functools import cache
import json
def exact_r2(L):
    n=2**(L+1)-1; leaf=2**L-1
    def rem(q,vals):
        def go(i):
            fixed=(q>>i)&1
            b=(vals>>i)&1
            if i>=leaf:return ({b},0) if fixed else ({0,1},1)
            if fixed:return go(2*i+1+b)
            a,ea=go(2*i+1);c,ec=go(2*i+2)
            return a|c,ea+ec+int(any(x!=y for x in a for y in c))
        return go(0)[1]
    best=n
    for size in range(n+1):
        if size>=best:break
        for batch in combinations(range(n),size):
            q=sum(1<<j for j in batch)
            worst=0
            for u in range(1<<size):
                v=sum((u>>k&1)<<j for k,j in enumerate(batch))
                worst=max(worst,rem(q,v))
                if size+worst>=best:break
            best=min(best,size+worst)
    return best
res=[exact_r2(i) for i in (1,2,3)]
assert res==[2,4,6]
# Direct choice of a query-free root descendant for every legal one-batch mask on L=3.
L=3;n=15
def ancestors(i):
    Z=set()
    while i:
        Z.add(i);i=(i-1)//2
    Z.add(0);return Z
depth={i:(i+1).bit_length()-1 for i in range(n)}
checks=0
for qmask in range(1<<n):
    q=qmask.bit_count();h=q.bit_length()
    if h>L:continue
    marked={i for i in range(n) if qmask>>i&1}
    assert any(not any(j in marked and i in ancestors(j) for j in range(n))
               for i in range(n) if depth[i]==h)
    checks+=1
print(json.dumps(dict(two_round_exact_by_depth=res,clean_batch_mask_checks=checks),indent=2,sort_keys=True))
