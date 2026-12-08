from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import json

def ball(n,k):
    return sum(comb(n,j) for j in range(k+1))

def split(n,k):
    a,b=divmod(n,k)
    return [a+1]*b+[a]*(k-b)

def dp(n):
    N=1<<n
    full=(1<<N)-1
    columns=[sum(1<<x for x in range(N) if x>>i&1) for i in range(n)]
    truths=[sum(1<<x for x in range(N) if (q&x).bit_count()&1) for q in range(N)]

    @lru_cache(None)
    def fits(S,T,k):
        assert T & S == T
        if T in (0,S):
            return True
        if not k:
            return False
        for c in columns:
            a=S&c
            if a in (0,S):
                continue
            b=S^a
            if fits(a,T&a,k-1) and fits(b,T&b,k-1):
                return True
        return False

    out=[]
    for k in range(n+1):
        valid=max_size=0
        for S in range(1,full+1):
            ok=all(fits(S,S&truth,k) for truth in truths)
            if ok:
                valid += 1
                max_size=max(max_size,S.bit_count())
        assert max_size<=ball(n,k)
        out.append(dict(k=k,valid=valid,max_cell=max_size,ball=ball(n,k)))
    return dict(n=n,nonempty_cells=full,by_k=out)

def eight_columns():
    base=[1,2,4,8,16]
    hist=Counter()
    witness=None
    for add in combinations(sorted(set(range(1,32))-set(base)),3):
        cols=base+list(add)
        size=len({0,*cols}|{a^b for a,b in combinations(cols,2)})
        hist[size]+=1
        if witness is None or size>witness[0]:
            witness=(size,cols)
    assert sum(hist.values())==comb(26,3) and witness[0]==29
    return dict(histogram=dict(sorted(hist.items())),max_size=witness[0],witness=witness[1])

def hamming_blocks(n,k):
    lengths=split(n,k)
    d=[(m+1).bit_length()-1 for m in lengths]
    # Test the query-mask residual construction on *every* mask.
    for q in range(1<<n):
        pos=0
        for m,r in zip(lengths,d):
            mask=(q>>pos)&((1<<m)-1)
            lab=(1<<r)-1
            def syn(t):
                s=0
                for j in range(lab):
                    if t>>j&1:
                        s ^= j+1
                return s
            s=syn(mask)
            corrected=mask^(1<<(s-1) if s else 0)
            assert syn(corrected)==0
            pos+=m
    return dict(n=n,k=k,cache=n-sum(d),lower=n-(ball(n,k).bit_length()-1),masks=1<<n)

def one_all(n):
    k=n//2
    full=(1<<n)-1
    assert all(min(q.bit_count(),(q^full).bit_count())<=k for q in range(full+1))
    assert ball(n,k)==1<<(n-1)
    return dict(n=n,k=k,cache=1,masks=full+1)

print(json.dumps(dict(adaptive_cell_enumeration=[dp(n) for n in range(1,5)],
      linear_n8=eight_columns(),matched_blocks=[hamming_blocks(n,2) for n in (3,7,15)],
      near_half=[one_all(n) for n in range(3,18,2)]),indent=2))
