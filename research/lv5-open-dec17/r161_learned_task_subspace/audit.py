from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod
import json
def extend(H,v): return H|frozenset(x^v for x in H)
def span(xs):
    H=frozenset([0])
    for v in xs: H=extend(H,v)
    return H
def grank(d,k):
    return prod(2**d-2**i for i in range(k))//prod(2**k-2**i for i in range(k))
def rankprob(r,n):
    return F(0) if n<r else prod(1-F(2**i,2**n) for i in range(r))
post=0; histories=0
for d in range(2,5):
    levels=[{frozenset([0])}]
    for r in range(1,d+1):
        levels.append({extend(H,v) for H in levels[-1] for v in range(1<<d) if v not in H})
        assert len(levels[r])==grank(d,r)
    for r in range(1,d):
        for k in range(r+1):
            for H in levels[k]:
                consistent=[S for S in levels[r] if H<=S]
                assert len(consistent)==grank(d-k,r-k)
                counts=Counter(a for S in consistent for a in S)
                total=len(consistent)*2**r
                assert all(F(counts[a],total)==(F(1,2**r) if a in H else
                    (1-F(2**k,2**r))/(2**d-2**k)) for a in range(2**d))
                post+=1
        for n in range(5):
            all_samples=list(product(range(2**r),repeat=n))
            complete=sum(len(span(xs))==2**r for xs in all_samples)
            histories+=len(all_samples)
            assert F(complete,len(all_samples))==rankprob(r,n)
assert rankprob(3,5)==F(3255,4096)
first=next(n for n in range(10) if rankprob(3,n)>=F(95,100))
assert first==8
before=next(B for B in range(30) if sum(comb(B,j) for j in range(min(B,2)+1)) >= (2**8-2**2)*F(1,4))
assert before==11
eta=F(1,8)+F(7,8)*F(7,255)
assert eta==F(38,255)
print(json.dumps(dict(posterior_profiles=post,qualification_histories=histories,full_at_5=str(rankprob(3,5)),
                      first_at_95_percent=first,unresolved_lower=before,rank3_upper=2+4,
                      reset_member=str(eta),reset_error=str((1-eta)/2),two_reset_pass=str(eta**2)),indent=2))
