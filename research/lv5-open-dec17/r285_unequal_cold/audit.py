import json
from itertools import product
from fractions import Fraction
from functools import lru_cache

def fixture(w,c,b):
    @lru_cache(None)
    def opt(mask,s,k):
        vals=[Fraction(abs(s))]
        for i,(u,v) in enumerate(zip(w,c)):
            if mask>>i&1 and v<=k:
                nxt=mask^(1<<i)
                vals.append((opt(nxt,s+u,k-v)+opt(nxt,s-u,k-v))/2)
        return max(vals)
    def fixed(mask):
        a=[u for i,u in enumerate(w) if mask>>i&1]
        return Fraction(sum(abs(sum(u*z for u,z in zip(a,e))) for e in product((-1,1),repeat=len(a))),2**len(a))
    full=(1<<len(w))-1
    fixed_max=max(fixed(m) for m in range(full+1) if sum(v for i,v in enumerate(c) if m>>i&1)<=b)
    return [str(fixed_max),str(opt(full,0,b))]
rows=[fixture((2,2,4,3,3),(1,1,4,2,2),6),fixture((5,8,9,5,7),(1,3,4,1,2),7)]
assert rows==[["4","9/2"],["21/2","43/4"]]
print(json.dumps(rows))
