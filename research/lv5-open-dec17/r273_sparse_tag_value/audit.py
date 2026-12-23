from fractions import Fraction as F
from math import log2,log
import json
z=F(1,2); w=F(3,4)
def a(x):return (1-x+2+1/(1-x))/4
d=(-1+1/(1-z)**2)/4
dd=F(1,2)/(1-z)**3
g=a(w)-a(z)-d*(w-z)
assert (a(z),d,dd,g)==(F(9,8),F(3,4),4,F(1,4))
h=-(.75*log2(.75)+.25*log2(.25)); s=1/(4*(1-h))
assert s>1>log(2)
print(json.dumps({"tangent_surplus_at_3_over_4":str(g),"A_second_at_prior":str(dd),
                  "scaled_weak_limit":round(log(2),6),"scaled_sparse_limit":round(s,6)},separators=(",",":")))
