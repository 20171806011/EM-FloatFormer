from functools import lru_cache
from itertools import product
import json

def solve(m, masks):
    @lru_cache(None)
    def win(S,b,e):
        if S==0: return True
        if b==0: return False
        if S.bit_count()<=b: return True
        if any(win(S^(1<<j),b-1,e) for j in range(m) if S&(1<<j)):
            return True
        # Constant helpers cannot improve information.
        for mask in masks:
            s1,s0=S&mask,S&~mask
            if s1 and s0 and win(s1,b-1,e) and win(s0,b-1,e) and (
                    e==0 or win(S,b-1,e-1)):
                return True
        return False
    return win

def g(m,b,e):
    if b==0: return 0
    return min(m,max(b,1<<max(0,b-e-1)))

rows=0; subset_checks=0; cache=0
for a in (1,2,3,4):
    m=1<<a
    masks=[sum(1<<x for x in range(m) if (x>>j)&1) for j in range(a)]
    w=solve(m,masks)
    for b in range(1,min(6,m)+1):
        for e in range(b+1):
            if m<=8:
                k=max(S.bit_count() for S in range(1<<m) if w(S,b,e))
                subset_checks+=1<<m
            else:
                # Exhibited digit subcube plus check all subsets one over bound,
                # excluding very large cases from finite enumeration.
                want=g(m,b,e)
                szs=[s for s in range(1<<m) if s.bit_count() in (want,want+1)]
                scores=[s.bit_count() for s in szs if w(s,b,e)]
                k=max(scores)
                subset_checks+=len(szs)
            assert k==g(m,b,e), (a,b,e,k)
            rows+=1
    cache+=w.cache_info().currsize

w=solve(5,[0b10000])
assert not w(31,4,0) and w(30,4,0)
retry_checks=0
for theta,helper_payloads,forbidden_attempt in product(
        range(8),product((0,1),repeat=3),range(5)):
    # forbidden_attempt=4 corresponds to no erasure on helper attempts.
    j=0; calls=0; reconstructed=0
    while j<3:
        calls+=1
        if calls==forbidden_attempt: continue
        # Marked arbitrary payload and unmarked null are distinct.
        response=(1,helper_payloads[j]) if (theta>>j)&1 else (0,0)
        reconstructed|=response[0]<<j
        j+=1
    calls+=1
    assert reconstructed==theta and calls<=5
    retry_checks+=1
print(json.dumps(dict(budget_cases=rows,subset_checks=subset_checks,
    memo_states=cache,retry_checks=retry_checks,nonbalanced_full_feasible=False,
    boundary_A4_e1=g(8,4,1),boundary_A5_e1=g(8,5,1)),indent=2))
