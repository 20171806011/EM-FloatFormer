from fractions import Fraction as F
from math import log2
import json
z=(F(0),F(4,7)); a=(F(1,8),F(7,8))
assert sum(x*y for x,y in zip(z,a))==F(1,2)
zero=[2*m*(1-x) for m,x in zip(a,z)]
one=[2*m*x for m,x in zip(a,z)]
assert sum(zero)==sum(one)==1
def h(x):return -float(x)*log2(x)-float(1-x)*log2(1-x) if 0<x<1 else 0.
b=1-sum(float(v)*h(x) for v,x in zip(a,z))
direct=sum(float(v/2)*log2(v/a[i]) for row in (zero,one)
           for i,v in enumerate(row) if v)
assert abs(b-direct)<1e-12
print(json.dumps({"tag_given_low":list(map(str,zero)),"tag_given_high":list(map(str,one)),
                  "b_bits":round(b,6),"posterior_match":True},separators=(",",":")))
