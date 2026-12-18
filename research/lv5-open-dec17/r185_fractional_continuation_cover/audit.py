from itertools import product,combinations
from fractions import Fraction as F
from math import log2
import json
def words(n):return list(product(range(3),repeat=n))
def covering(n,rad):
    W=words(n)
    A=[sum(1<<i for i,v in enumerate(W) if sum(x==y for x,y in zip(a,v))<=rad) for a in W]
    full=(1<<len(W))-1
    for k in range(1,len(W)+1):
        for z in combinations(range(len(W)),k):
            v=0
            for j in z:v|=A[j]
            if v==full:return k
N=[covering(i,0) for i in (1,2,3)]
assert N==[2,3,5]
c3=[(0,0,0),(1,1,0),(1,0,1),(0,1,1),(2,2,2)]
assert all(any(all(x!=y for x,y in zip(a,w)) for a in c3) for w in words(3))
c6=[(x,x,y,y,z,z) for x,y,z in words(3)]
assert all(any(all(x!=y for x,y in zip(a,w)) for a in c6) for w in words(6))
cplus=covering(3,1)
assert cplus<=3
print(json.dumps(dict(exact_cover_counts=N,three_lane_witness=c3,
 six_lane_labels=len(c6),six_lane_bits=(len(c6)-1).bit_length(),
 positive_three_lane_min_cover=cplus,asymptotic_hard_rate=round(log2(F(3,2)),12)),indent=2))
