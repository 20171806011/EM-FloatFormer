import json
from math import comb
from itertools import combinations_with_replacement,combinations
def covers(cols,q):
    tab={0:()}
    for z in range(1,q+1):
        for I in combinations(range(len(cols)),z):
            k=0
            for i in I:k^=cols[i]
            tab.setdefault(k,I)
    return tab
m=8
tested=0
best=0
for extra in combinations_with_replacement(range(32),3):
    got=len(covers([1,2,4,8,16]+list(extra),2))
    best=max(best,got)
    tested+=1
assert tested==5984 and best<32
def dot(a,b):return (a&b).bit_count()&1
fixtures=[]
for name,cols,q,k,ineligible in [
        ('complement5',[1,2,4,8,15],2,4,0),
        ('complement5_plus2_unreadable',[1,2,4,8,15],2,4,2),
        ('linear_exact8',[1,2,4,8,15,0,0,0],2,4,0),
        ('full_exact9',[1,2,4,8,16,3,5,6,31],2,5,0)]:
    m=len(cols);n=m+ineligible
    cols=cols+[0]*ineligible
    tab=covers(cols[:m],q)
    assert len(tab)==1<<k
    piv=[cols.index(1<<j) for j in range(k)]
    remain=[j for j in range(n) if j not in piv]
    requests=[];reads=0
    for a in range(1<<n):
        need=0
        for j,v in enumerate(cols):
            if a>>j&1:need^=v
        requests.append(tab[need])
    for w in range(1<<n):
        z=sum(((w>>j)&1)<<i for i,j in enumerate(piv))
        off=sum((((w>>j)&1)^dot(v,z))<<j for j,v in enumerate(cols) if j in remain)
        assert off ^ sum(dot(v,z)<<j for j,v in enumerate(cols))==w
        for a,seq in enumerate(requests):
            pred=dot(a,off)
            for j in seq:
                assert j<m
                pred^=(w^off)>>j&1
            assert pred==dot(a,w) and len(seq)<=q
            reads+=len(seq)
    D=sum(comb(m,j) for j in range(min(q,m)+1))
    fixtures.append(dict(test=name,n=n,eligible=m,escrow=n-k,basis_cover_lower=n-D.bit_length()+1,
                         exact_queries=2**(2*n),actual_raw_coordinate_reads=reads))
assert [x['basis_cover_lower'] for x in fixtures]==[1,3,3,4]
print(json.dumps(dict(eight_linear_systematic_checked=tested,eight_best_syndrome_coverage=best,fixtures=fixtures),indent=2))
