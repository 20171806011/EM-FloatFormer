from itertools import product
from math import comb
import json

def choose(k,d):
    return comb(k,d) if k>=d>=0 else 0

def lower(t,w):
    a=[1]
    for n in range(1,t+1):
        # A d-tick prefix must leave an r-label descendant for every choice.
        a.append(next((k for k in range(n+1,w+1)
             if all(choose(k,d)<=w*choose(k-a[n-d],d)
                    for d in range(1,n+1))), w+1))
    return a

def one_cut(T,K):
    return [(comb(K,t)+comb(K-T+t-1,t)-1)//comb(K-T+t-1,t)
            for t in range(T+1)]

def chunks(N,ds):
    widths=[{()} for _ in range(sum(ds)+1)]
    widths[0]={()}; widths[1:]=[set() for _ in widths[1:]]
    checks=0
    for xs in product(range(N),repeat=sum(ds)):
        labels=(); at=0
        for d in ds:
            S=set(range(d+1))
            for j in range(d):
                S.discard(xs[at])
                S=set(sorted(S)[:d-j])
                at+=1
                widths[at].add(labels+(tuple(sorted(S)),))
            labels+=tuple(S)
        assert len(labels)==len(ds)
        offset=0
        for a,d in zip(labels,ds):
            assert all(a!=x for x in xs[offset:offset+d])
            offset+=d
            checks+=d
    return [len(s) for s in widths],checks

g3=one_cut(3,4); g5=one_cut(5,6); g58=one_cut(5,8)
assert g3==[1,4,6,4] and g5==[1,6,15,20,15,6]
# Traverse a fixed concrete recorder, not a search inferred from the bound.
widths,checks=chunks(6,[2,3])
assert widths==[1,3,3,12,18,12]
print(json.dumps(dict(minimal_terminal=[g3,g5],T5_K8=g58,
    W8_by_horizon=lower(10,8),W12_by_horizon=lower(12,12),
    chunk_widths=widths,avoidance_checks=checks),indent=2))
