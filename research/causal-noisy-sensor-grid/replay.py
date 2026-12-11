"""Constructs partitions; independent finite oracle for all n<=4."""
from functools import lru_cache
from itertools import product
import json

def construct(n,d):
    k,r=divmod(n,d)
    colors={}
    for u,v in product(range(n),repeat=2):
        if u%d<r:
            label=(0,u%d,v)
        elif v%d<r:
            label=(1,u,v%d)
        else:
            label=(2,u%d,v)
        colors.setdefault(label,[]).append((u,v))
    return colors

def oracle(n,d,allowed):
    p=list(product(range(n),repeat=2))
    size=len(p)
    good=[[] for _ in p]
    for m in range(1,1<<size):
        idx=[i for i in range(size) if (m>>i)&1]
        if not any(all(abs(p[i][a]-p[j][a])>=d
                   for k,i in enumerate(idx) for j in idx[:k]) for a in allowed):
            continue
        for i in idx: good[i].append(m)
    @lru_cache(None)
    def solve(m):
        if not m: return 0
        i=(m&-m).bit_length()-1
        return 1+min(solve(m^c) for c in good[i] if m&c==c)
    return solve((1<<size)-1)

delayed_cases=0
world_sum=0
for n in range(1,41):
    for d in range(1,n+1):
        groups=construct(n,d)
        k,r=divmod(n,d)
        assert len(groups)==n*d-r*(d-r)
        result=[]
        for label,cell in groups.items():
            a=1 if label[0]==1 else 0
            seq=sorted(p[a] for p in cell)
            assert all(y-x>=d for x,y in zip(seq,seq[1:]))
            assert len(cell)<=k+1
            if len(cell)==k+1: assert all(x%d<r for x in seq)
            result.extend(cell)
        assert len(result)==len(set(result))==n*n
        world_sum+=len(result)
        delayed_cases+=1
exact=[]
for n in range(1,5):
    for d in range(1,n+1):
        joint=oracle(n,d,(0,1))
        fixed=oracle(n,d,(0,))
        assert joint==len(construct(n,d)) and fixed==n*d
        exact.append([n,d,fixed,joint])
assert oracle(3,2,(0,1))==5
print(json.dumps(dict(constructed=delayed_cases, worlds=world_sum, exact_small=exact,
    heldouts=[(n,d,n*d,len(construct(n,d))) for n,d in ((11,6),(10,6),(18,6),(13,5),(20,11))]),
    indent=2))
