"""Finite verification and covering witnesses for late XOR queries."""
from itertools import product, combinations
from math import comb
import json

def vol(n,t,s):
    return sum(comb(n,j)*s**(n-j)*(4-s)**j for j in range(t+1))

def corners(n):
    return list(product(range(4),repeat=n))

def codebook(n,t,s):
    rows=corners(n)
    if s==2:
        # Shape: a left-or-right XOR of the two bits by a remembered left bit.
        # For each fixed remembered left mask, either value of right remains.
        masks=list(product(range(2),repeat=n))
        match=lambda c,x: sum(a!=(b//2) for a,b in zip(c,x))<=t
    elif s==3:
        # Each center specifies the one omitted quadrilateral corner.
        masks=rows
        match=lambda c,x:sum(a==b for a,b in zip(c,x))<=t
    else:
        raise ValueError(s)
    blocks=[sum(1<<i for i,x in enumerate(rows) if match(c,x)) for c in masks]
    assert all(b.bit_count()==vol(n,t,s) for b in blocks)
    assert all(sum((b>>i)&1 for b in blocks)==(len(blocks)*vol(n,t,s)//len(rows)) for i in range(len(rows)))
    return blocks

def run():
    reports=[]
    for n in range(1,5):
        for s in (2,3):
            for t in range(min(2,n)+1):
                blocks=codebook(n,t,s)
                full=(1<<(4**n))-1
                remaining=full;chosen=[]
                while remaining:
                    k=max(range(len(blocks)),key=lambda j:(remaining&blocks[j]).bit_count())
                    assert remaining&blocks[k]
                    remaining &= ~blocks[k]
                    chosen.append(k)
                assert 0==full & ~union(blocks,kset=chosen)
                lo=(4**n+vol(n,t,s)-1)//vol(n,t,s)
                exact=None
                if n<=3:
                    for k in range(lo,len(chosen)+1):
                        if any(union(blocks,inds)==full for inds in combinations(range(len(blocks)),k)):
                            exact=k
                            break
                    assert exact is not None
                reports.append(dict(n=n,t=t,success_corners=s,volume=vol(n,t,s),volume_lower=lo,
                    greedy_upper=len(chosen),exact_small=exact,greedy_indices=chosen))
    return reports

def union(blocks,kset):
    b=0
    for j in kset:
        b|=blocks[j]
    return b

if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
