from fractions import Fraction as F
from collections import defaultdict
from math import log2
import json
def h(p):return -p*log2(p)-(1-p)*log2(1-p) if 0<p<1 else 0.
for k in range(3,33):
    n=2**k;b=(k-2)/n
    assert min(h(1/n)-2/n,h(.25)-.5)>=b
    assert b+4*(k+1)*b*b<1
t=[(0,i) for i in range(7)]+[(1,0)]
z=defaultdict(list)
for b,j in t:z[j].append(b)
m=F(sum(b for b,j in t),len(t))
e=F(sum(len(i) for i in z.values() if len(i)==2),len(t))
assert (m,e)==(F(1,8),F(1,4))
print(json.dumps({"scalar_k_values_checked":30,"minority_probability":str(m),
                  "conditional_entropy_given_rest":str(e),"k3_proved_gap":"1/8",
                  "k3_affine_gap":round(h(1/8)+3*h(3/8)-3,6)},separators=(",",":")))
