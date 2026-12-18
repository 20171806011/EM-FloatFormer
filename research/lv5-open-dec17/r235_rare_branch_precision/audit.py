from fractions import Fraction as F
from itertools import combinations
import json
m=4
ps=[F(1,2**(i+3)) for i in range(1,m+1)]
tail,p=sum(ps),ps[-1]
v,w=(1-p,p,F(0)),(1-p,F(0),p)
tv=sum(abs(x-y) for x,y in zip(v,w))/2
cond=sum(abs(x-y)/p for x,y in zip(v[1:],w[1:]))/2
c=sum(any((x>>i&1)!=(y>>i&1) for i in range(m))
      for x,y in combinations(range(2**m),2))
assert tail==F(15,128) and tail/2==F(15,256)
assert tv==F(1,128) and cond==1 and c==120 and 2**3<2**m
print(json.dumps({"tail_mass":str(tail),"null_mass":str(1-tail),
                  "zero_bit_bayes_error":str(tail/2),"overall_tv":str(tv),
                  "conditional_tv":str(cond),"conflicting_input_pairs":c,
                  "minimum_deterministic_pointwise_bits":m},separators=(",",":")))
