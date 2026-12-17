import json
from itertools import combinations,product
from collections import Counter
def dot(a,b): return (a&b).bit_count()&1
S=[i<<1 for i in range(16)]+[1|i<<3 for i in range(16)]
A=[];N=[]
for a in range(256):
    def fixed(sub,idx):
        matched={}
        for w in sub:
            key=tuple(w>>j&1 for j in idx)
            if key in matched and matched[key]!=dot(w,a):return False
            matched[key]=dot(w,a)
        return True
    if any(fixed(S,ij) for ij in combinations(range(8),2)):N.append(a)
    if any(all(any(fixed([w for w in S if w>>i&1==b],[j]) for j in range(8))
               for b in (0,1)) for i in range(8)):A.append(a)
assert (len(A),len(N))==(66,58) and 35 in A and 35 not in N
for w in S:assert dot(w,35)==((w>>1&1) if not w&1 else 1^(w>>5&1))
m=4;n=8
halves=[tuple(range(m)),tuple(range(m,n))]
uniform=list(combinations(range(n),m))
access={}
for label,menu,cols,k in [('halves',halves,[1,2,3,0]*2,2),('all_msets',uniform,[1]*n,1)]:
    counts=Counter(i for E in menu for i in E)
    assert all(2*counts[i]==len(menu) for i in range(n))
    piv=[cols.index(1<<j) for j in range(k)]
    cache={}
    for w in range(1<<n):
        z=sum((w>>i&1)<<j for j,i in enumerate(piv))
        cache[w]=w^sum(dot(v,z)<<i for i,v in enumerate(cols))
    calls=checks=0
    for E in menu:
        response={cols[j]:j for j in E}
        assert all(v in response for v in range(1,1<<k))
        for a in range(1<<n):
            need=0
            for j,g in enumerate(cols):
                if a>>j&1:need^=g
            for w in range(1<<n):
                off=cache[w]
                result=dot(a,off)
                if need:
                    read=response[need]
                    assert read in E
                    result^=(w^off)>>read&1
                    calls+=1
                assert result==dot(a,w)
                checks+=1
    access[label]=dict(eligibility_sets=len(menu),escrow=n-k,queries=checks,calls=calls)
assert 32-(16+1).bit_length()+1==28
print(json.dumps(dict(adaptive_fiber_size=len(S),adaptive_named=len(A),fixed_named=len(N),witness_target=35,
  availability=access,large_escrow_halves=28,large_escrow_all_sets=31),indent=2))
