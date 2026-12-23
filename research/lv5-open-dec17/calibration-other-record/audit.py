from functools import lru_cache
from itertools import product
import json

def best(a,A,helped):
    m=1<<a
    @lru_cache(None)
    def dp(S,r):
        if not S or not r: return 0
        vals=[]
        for w in S:
            vals.append(1+dp(tuple(x for x in S if x!=w),r-1))
        if helped:
            for j in range(a):
                vals.append(sum(dp(tuple(x for x in S if (x>>j)&1==b),r-1)
                                for b in (0,1)))
        return max(vals)
    return dp(tuple(range(m)),A),dp.cache_info().currsize

def orbit(a,A,n):
    m=1<<a; h=1<<(A-1)
    words=list(product(range(2),repeat=n))
    cells=[]
    for fixed in range(m//h):
        for default in words:
            C=set()
            for theta,x in product(range(m),words):
                out=[]
                for i,b in enumerate(x):
                    # Actual hit marks from helper tests, arbitrary helper
                    # payload irrelevant. Charge every test and final query.
                    readings=[int((theta>>j)&1==1) for j in range(A-1)]
                    guess=fixed*h+sum(mark<<j for j,mark in enumerate(readings))
                    out.append(b if guess==theta else default[i])
                if tuple(out)==x: C.add((theta,x))
            cells.append(C)
    D={(theta,x):sum((theta,x) in C for C in cells)
       for theta,x in product(range(m),words)}
    assert {len(C) for C in cells}=={m+h*((1<<n)-1)}
    assert len(set(D.values()))==1 and min(D.values())>0
    return dict(size=len(cells[0]),cells=len(cells),multiplicity=min(D.values()),
                tested=len(cells)*len(D)*n)

rows=[]
for a in range(1,5):
    for A in range(1,a+2):
        no,s0=best(a,A,False)
        yes,s1=best(a,A,True)
        assert no==min(1<<a,A) and yes==1<<(A-1)
        rows.append(dict(a=a,A=A,target_only=no,cross_record=yes,dp_states=s0+s1))
z=orbit(3,3,2)
assert z['size']==20 and 8+3*(4-1)==17
print(json.dumps(dict(coverage=rows,orbit=z),indent=2))
