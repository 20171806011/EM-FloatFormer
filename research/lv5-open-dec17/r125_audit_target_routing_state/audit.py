from fractions import Fraction as F
from itertools import combinations
from math import comb
import json
from functools import cache
N,h=8,4
def H(x):return sum((F(1,j) for j in range(1,x+1)),F(0))
def exact(b):
    @cache
    def run(active,cleared,next_id):
        active=set(active);cleared=set(cleared)
        available=active-cleared
        if not available:return F(0)
        wait=F(N*N,len(available))
        acc=0
        for i in available:
            c=cleared|{i}
            if len(c)==b and next_id<N:
                repl=set(range(next_id,next_id+b))
                assert next_id+b<=N
                val=run(tuple(sorted((active-c)|repl)),(),next_id+b)
            else:
                val=run(tuple(sorted(active)),tuple(sorted(c)),next_id)
            acc+=val/len(available)
        return wait+acc
    return run(tuple(range(h)),(),h)
steps=[str(exact(b)) for b in (1,2,4)]
assert steps==[str(N*N*(F(N-h,b)*(H(h)-H(h-b))+H(h))) for b in (1,2,4)]
S={tuple(range(h))}; counts=[len(S)]
for nxt in range(h,N):
    S={tuple(sorted((set(A)-{i})|{nxt})) for A in S for i in A}
    counts.append(len(S))
assert counts==[comb(h+j-1,h-1) for j in range(N-h+1)]
def binom_msgs(h,b):
    out=[tuple(x) for x in combinations(range(h),b)]
    assert len(set(out))==comb(h,b)
    return len(out)
rest=[binom_msgs(4,b) for b in (1,2,4)]
print(json.dumps(dict(expected_roots_by_batch=steps,fifo_reachable_tables=counts,
                      synchronized_message_alphabets=rest,
                      receipt_suffix_bits_at_8_slots=[max(0,3-w) for w in range(4)]),indent=2,sort_keys=True))
