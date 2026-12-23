from functools import lru_cache
from itertools import combinations
from collections import Counter
import json

def rank(rows):
    B={}
    for v in rows:
        while v and v.bit_length() in B: v^=B[v.bit_length()]
        if v: B[v.bit_length()]=v
    return len(B)

@lru_cache(None)
def bound(t,b,ready):
    if t<=0: return 0
    choices=[1+bound(t-1,b,ready),bound(t-1,b,True)]
    if ready and b>0: choices.append(2*bound(t-1,b-1,True))
    return max(choices)

rows=[]
for A in range(5,11):
    d=A-3;a=d*A;m=1<<a
    spread=[]
    for j in range(d):
        block=[1<<(j*(A-1)+i) for i in range(A-1)]
        spread.extend(block+[sum(block)])
    comp=[1]*(d+1)+[1<<i for i in range(1,a-d)]
    assert len(spread)==len(comp)==a and rank(spread)==rank(comp)==a-d
    assert all(v for v in spread+comp)
    assert bound(A,d,False)==1<<(A-2) and bound(A,0,False)==A
    rows.append(dict(A=A,a=a,rank=rank(spread),spread=A,compressed=bound(A,d,False)))
    if A!=5: continue
    assert all(rank(c)==h for h in range(A) for c in combinations(spread,h))
    assert rank(comp[:2])==1
    U=[z<<1 for z in range(8)]  # θ_0=0; θ_1,θ_2 are parities, θ_3 is extra free bit.
    counts=Counter()
    for offset in range(m):
        for z in U: counts[z^offset]+=1
    assert set(counts.values())=={8}
    checks=0
    for x in U:
        for noise in range(1<<(a-d)):
            read=[((x>>i)&1)^((v&noise).bit_count()&1)
                  for i,v in enumerate(comp[:d+1])]
            sig=[read[i]^read[0] for i in range(1,d+1)]
            guesses=[z for z in U if [((z>>i)&1)^(z&1)
                                    for i in range(1,d+1)]==sig]
            assert len(guesses)==2 and x in guesses
            checks+=1
print(json.dumps(dict(families=rows,all_noise_cases_A5=checks,
    translated_incidence=len(counts)*8,spread_subsets_checked=sum(
      len(list(combinations(range(10),h))) for h in range(5))),indent=2))
