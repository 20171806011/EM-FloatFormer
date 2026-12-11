#!/usr/bin/env python3
"""Exhaustive raw-receipt replay of the finite five-window experiment (no dependencies)."""
from itertools import product, combinations
import json

P = 13
T = tuple(range(5))
E = (-1, 0, 1)
def worlds(h):
    for a, b in product(range(P), repeat=2):
        yield tuple((a + b*t + h*t*(t-1)//2) % P for t in T)
def supports(h, times, errors):
    return {tuple((w[t] + e) % P for t, e in zip(times, noise))
            for w in worlds(h) for noise in product(errors, repeat=len(times))}
def norm(t,x,y,v):
    return (v + (t-1)*x - t*y) % P
def action(z):
    return 4 if 3 <= z <= 6 else 2

def replay():
    counts=[]; witness=[]
    for skip in T:
        times=tuple(t for t in T if t != skip)
        inter = supports(0,times,E) & supports(3,times,E)
        counts.append(len(inter)); witness.append(min(inter))
    assert counts == [1014,5408,3211,5408,1014]
    base=(0,1,3)
    assert supports(0,base,E) == supports(3,base,E) == set(product(range(P),repeat=3))
    rawsets=[]; after={}
    for t in (2,4):
        S = [supports(h,base+(t,),E) for h in (0,3)]
        after[t] = sorted({norm(3,x,y,v) for x,y,v,_ in S[0] & S[1]})
        rawsets.append([set((x,y,v,t,w) for x,y,v,w in a if action(norm(3,x,y,v))==t) for a in S])
    assert after == {2:[3,4,5,6],4:[0,1,2,7,8,9,10,11,12]}
    leaves=[rawsets[0][h]|rawsets[1][h] for h in range(2)]
    assert not leaves[0] & leaves[1]
    assert len(leaves[0]|leaves[1]) == 17238
    masks=[]
    for z in range(P):
        vals = {norm(t,x,y,w) for x,y,v,t,w in leaves[0] if norm(3,x,y,v)==z}
        masks.append(sum(1<<r for r in vals))
    assert masks == [6151,4103,15,60,504,448,448,3584,3584,7680,7169,7169,6147]
    # Independent signed-radius checks; at radius 2 only a single witness is needed.
    w0 = next(worlds(0))
    w3 = tuple((11*t+3*t*(t-1)//2)%P for t in T)
    yw=(0,11,12,2,11)
    assert all((y-w[t])%P in {0,1,2,11,12} for t,y in enumerate(yw) for w in (w0,w3))
    assert not supports(0,(0,1,2),(0,)) & supports(3,(0,1,2),(0,))
    for pair in combinations(T,2):
        assert supports(0,pair,(0,)) == supports(3,pair,(0,)) == set(product(range(P),repeat=2))
    # Chronological order changes what counts as a legal next action.
    ordered_bad={}
    for t in (3,4):
        A,B=[supports(h,(0,1,2,t),E) for h in (0,3)]
        ordered_bad[t]=sorted({norm(2,x,y,v) for x,y,v,_ in A&B})
    assert ordered_bad == {3:[0,1,2,3],4:[0,1,2,3,4,12]}
    for h,a,b in product((0,3),range(P),range(P)):
        phase=lambda t:(a+b*t+h*t*(t-1)//2)%P
        assert phase(15)==phase(2)
    return dict(ordered_bad_prefix_at_012=ordered_bad, delayed_slot_2_replaced_by=15,modulus=P,slots=T,labels=[0,3],ordinary_error=E,worlds_per_label=P*P,
                fixed_four_common_raw_counts_by_omitted_slot=counts,
                lexicographically_first_common_raw_by_omitted_slot=witness,
                common_raw_prefix_count=P**3,
                bad_normalized_prefixes_by_last_slot=after,
                adaptive_leaf_counts_by_label=list(map(len,leaves)),
                adaptive_leaf_intersection=0, straight_decoder_masks=masks,
                radius_two_common_raw=yw)
if __name__=="__main__":
    print(json.dumps(replay(),sort_keys=True,indent=2))
