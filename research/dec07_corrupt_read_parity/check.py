"""Exact minimax game and independently audited candidate ambiguity counts."""
from functools import lru_cache
from itertools import product
import json

def game(n,e,s):
    N=1<<n
    states=range(N)
    parity=[i.bit_count()&1 for i in states]
    bits=[[(x>>i)&1 for x in states] for i in range(n)]

    @lru_cache(None)
    def win(steps, costs, marks):
        pp={parity[x] for x in states if costs[x]<=e}
        if len(pp)<=1: return True
        if steps==0: return False
        if marks and not win(steps-1,costs,marks-1): return False
        for b in bits:
            if all(win(steps-1,tuple(min(e+1,c+(p!=a)) for c,p in zip(costs,b)),marks)
                   for a in (0,1)): return True
        return False

    t=(e+1)*n+e+s
    assert not win(t-1,(0,)*N,s)
    assert win(t,(0,)*N,s)
    return dict(adaptive=t,fixed=(2*e+s+1)*n,states_checked=win.cache_info().currsize)

def ambiguity():
    count=0
    for n in range(1,6):
        for e in range(5):
            states=range(1<<n)
            for ones in product(range(e+2),repeat=n):
                zeros=[e+1-v for v in ones]
                mins=[min(a,b) for a,b in zip(ones,zeros)]
                m=sum(mins)
                if m>e: continue
                feasible=[x for x in states if sum(zeros[i] if x>>i&1 else ones[i] for i in range(n))<=e]
                actual=[i for i in range(n) if len({x>>i&1 for x in feasible})==2]
                expected=[i for i in range(n) if max(ones[i],zeros[i])+m-mins[i]<=e]
                assert actual==expected and len(actual)<=1
                if actual:
                    assert 2*mins[actual[0]]>m
                count+=1
    return count

ans={f'{n}/{e}/{s}':game(n,e,s) for n in range(1,6) for e in range(4 if n<=3 else 2) for s in range(2)}
print(json.dumps(dict(game=ans,ambiguity_count=ambiguity()),sort_keys=True,indent=2))
