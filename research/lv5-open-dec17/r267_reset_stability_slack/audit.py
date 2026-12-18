from math import comb,log2
from fractions import Fraction as F
import json
n=3;p=F(1,4)
h=-(.25*log2(.25)+.75*log2(.75))
g=[0,h,1.5,2.]
C=n*h-g[n]
weights=[F(comb(n,j))*(1-p)**j*p**(n-j) for j in range(n+1)]
slack=sum(float(weights[j])*g[j] for j in range(n+1))-float(1-p)*g[n]
lo=(p-p**n)/(n-1)
assert slack>=float(lo)*C>0
print(json.dumps({"C_majority":round(C,6),"F_majority_total_block":round(slack,6),
                  "F_majority_per_pair":round(slack/3,6),"mask_lower_multiplier":str(lo)},separators=(",",":")))
