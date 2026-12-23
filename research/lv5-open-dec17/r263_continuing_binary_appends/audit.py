from fractions import Fraction as F
from itertools import product
from math import comb
import json
words=list(product((0,1),repeat=4))
def advance(mask,s,x,y):return (mask>>(4*s+2*x+y))&1
best=F(0)
for a,b in product(range(256),repeat=2):
    sums=[0]*4
    for x,y,z,w in words:
        s=advance(b,advance(a,1,x,y),z,w)
        for i,v in enumerate((x,y,z,w)): sums[i]+=(2*s-1)*(2*v-1)
    best=max(best,F(sum(map(abs,sums)),16))
assert best<=4
moment=F(sum(abs(2*i-9)*comb(9,i) for i in range(10)),2**9)
assert moment>2
print(json.dumps({"transition_pairs":256**2,"maximum_two_pair_total_correlation":str(best),
                  "majority_signed_moment_nine":str(moment)},separators=(",",":")))
