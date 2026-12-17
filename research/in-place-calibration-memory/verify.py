"""Exact finite alphabet tests; standard Python 3.10+, no dependencies."""
from itertools import combinations, product
import json

def rotate(a,j,n):
    j%=n
    return ((a<<j)|(a>>(n-j))) & ((1<<n)-1)

def lower_period_probes():
    # All symmetric exclusion sets and all nonempty safe groups of states.
    graphs=blocks=0
    for n in range(2,13):
        for flag in range(1,1<<(n//2)):
            D=0
            for j in range(1,n//2+1):
                if flag>>(j-1)&1: D|=1<<j | 1<<(n-j)
            def safe(B):return all(not(rotate(B,j,n)&B) for j in range(1,n) if D>>j&1)
            predicted=min(d for d in range(2,n+1) if n%d==0 and all(D>>j&1==0 for j in range(d,n,d)))
            # Least orbit size among all independent fibers; subgroup attains.
            orbs=[len({rotate(B,g,n) for g in range(n)}) for B in range(1,1<<n) if safe(B)]
            assert min(orbs)==predicted
            blocks+=len(orbs); graphs+=1
    return graphs,blocks

def horizon5(q):
    n=5; full=(1<<n)-1
    blocks=[B for B in range(1,full+1) if not B&rotate(B,1,n)]
    families=[]
    for r in range(1,q+1):
        for ids in combinations(range(len(blocks)),r):
            union=need=supply=0
            for i in ids:
                B=blocks[i]; union|=B
                need |= (1<<i) | (1<<blocks.index(rotate(B,1,n)))
                for j,C in enumerate(blocks):
                    if C|B==B: supply|=1<<j
            if union==full:families.append((need,supply))
    allids=set(range(len(families)));good=allids; viable=[len(good)]
    while good:
        suff={families[j][1] for j in good}
        nxt={i for i,(need,_) in enumerate(families) if any(need|v==v for v in suff)}
        if nxt==good: break
        good=nxt;viable.append(len(good))
    return {"width":q,"viable_cover_counts_zero_then_each_horizon":viable,
            "first_impossible_horizon":None if good else len(viable)-1}

def two5():
    rectstart=[(0,0),(0,1),(3,2),(1,0),(1,1),(4,2),(2,4),(2,3)]
    coords=list(product(range(5),repeat=2))
    def neighbors(a,b):return any((u-v)%5 in (1,4) for u,v in zip(a,b))
    def valid(s):return not any(neighbors(x,y) for x,y in combinations(s,2))
    def rect(i,j): return set(product((i,(i+2)%5),(j,(j+2)%5)))
    rects=[rect(*z) for z in rectstart]
    assert all(valid(s) for s in rects) and set.union(*rects)==set(coords)
    # Exhaust all safe nonempty fibers: each contained in a product of two
    # maximal independent pairs, so at most four members.
    count=0
    for k in range(1,5):
        for ss in combinations(coords,k):
            if not valid(ss):continue
            orb={frozenset(((x+a)%5,(y+b)%5) for x,y in ss) for a,b in coords}
            assert len(orb)==25;count+=1
    # Check fixed 8-label code on every accumulated correction and terminal
    # companion; subtract local net correction from the pair before decoding.
    tested=0
    for x in coords:
        lab=next(i for i,R in enumerate(rects) if x in R)
        for g in coords:
            for i in (0,1):
                cur=(x[i]+g[i])%5
                for j in (cur,(cur-1)%5):
                    poss={(z[i]+g[i])%5 for z in rects[lab]} & {j,(j+1)%5}
                    assert poss=={cur}; tested+=1
    return {"two_5_bin_replay_symbols":8,"two_5_bin_stream_symbols":25,
            "checked_safe_blocks":count,"terminal_replay_tests":tested,
            "box_starts":rectstart}

def main():
    g,b=lower_period_probes()
    print(json.dumps({"cyclic_conflict_graphs":g,"cyclic_safe_blocks_checked":b,
                      "five_bin_horizon_oracle":[horizon5(q) for q in (2,3,4,5)],
                      "two_registers":two5()},indent=2))
if __name__=="__main__":main()
