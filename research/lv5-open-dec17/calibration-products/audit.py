#!/usr/bin/env python3
from itertools import product,combinations
from math import comb
from json import dumps

def maxcell(m,k,n):
    choices=list(combinations(range(m),k))
    C=0
    for A in product(choices,repeat=n):
        z=0
        for theta in range(m):
            for x in range(1<<n):
                if all(theta in A[j] or not(x>>j&1) for j in range(n)):z+=1
        C=max(C,z)
    assert C==k*2**n+m-k
    return C,len(choices)**n

def small_cover(N,T):
    words=list(product(range(N),repeat=T))
    masks=[]
    for z in words:
        mask=sum(1<<i for i,x in enumerate(words) if all(a!=b for a,b in zip(x,z)))
        masks.append(mask)
    F=(1<<len(words))-1
    tested=0
    for O in combinations(range(len(words)),T):
        u=0
        for i in O:u|=masks[i]
        assert u!=F
        tested+=1
    u=0
    for j in range(T+1):u|=masks[words.index((j,)*T)]
    assert u==F
    return tested

def stream(m,T):
    # pair index 2*world+bit, omitting z means probe all worlds except z//2.
    N=2*m;K=T+1
    assert T<N
    at=[set() for _ in range(T+1)]
    trial=0
    for word in product(range(N),repeat=T):
        keep=set(range(K));at[0].add(tuple(sorted(keep)))
        for t,pair in enumerate(word,start=1):
            if pair in keep:keep.remove(pair)
            else:keep.remove(max(keep))
            assert len(keep)==K-t
            at[t].add(tuple(sorted(keep)))
            z=min(keep)
            for p in word[:t]:
                out=(p%2 if p//2!=z//2 else 1-z%2)
                assert out==p%2
                trial+=1
    found=list(map(len,at))
    assert found==[comb(K,t) for t in range(T+1)]
    return {"alphabet_pairs":N,"T":T,"terminal_labels":K,"states_by_time":found,
               "causal_prefix_recoveries":trial}
def independent_prefix():
    # Binary T=3 with K=4: each first-two omission profile
    # must allow at least 2 labels on every prefix to survive the last axis.
    N=4
    accepted=0; total=0
    for a,b in product(product(range(N),repeat=N),repeat=2):
        prefix=[[i for i in range(N) if a[i]!=x and b[i]!=y] for x,y in product(range(N),repeat=2)]
        total+=1
        if min(map(len,prefix))<2:continue
        assert len(set(a))==len(set(b))==N
        assert len({tuple(p) for p in prefix if len(p)==2})==comb(4,2)
        accepted+=1
    return total,accepted
if __name__=="__main__":
    fixtures={(m,k,n):maxcell(m,k,n) for m,k,n in [(2,1,1),(3,1,3),(4,2,3),(4,1,2),(5,3,3)]}
    total,passing=independent_prefix()
    print(dumps({"local_max_cell_fixtures":{str(k):v for k,v in fixtures.items()},
        "binary_T3_three_label_sets_rejected":small_cover(4,3),
        "binary_prefix_omission_profiles_tested":total,
        "prefix_profiles_with_two_label_availability":passing,
        "streaming":[stream(2,3),stream(3,5)]},indent=2))
