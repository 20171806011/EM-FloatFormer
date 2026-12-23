from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
out={}; margins=[]
g=F(1,4)
for aligned in (True,False):
    df,dy,fm,tot,losses=[Counter() for _ in range(5)]
    for d,z in product((0,1),range(4)):
        y=d^(z==0)
        f=d if aligned else 1-d
        df[d,f]+=1; dy[d,y]+=1; fm[f]+=1; tot[y]+=1; losses[y]+=d*f
    cond=[F(losses[y],2*tot[y]) for y in (0,1)]
    avg=F(sum(losses.values()),16)
    good=lambda x,cap:max(F(0),g-x) if x<=cap else F(0)
    out["aligned" if aligned else "anti_aligned"]={
        "conditional_losses":list(map(str,cond)),
        "strict_cap_actions":["rewrite" if good(x,F(1,10)) else "keep" for x in cond],
        "preview_gain_loose_cap":str(sum(good(x,F(1,6)) for x in cond)/2-good(avg,F(1,6))),
        "paired_equality_probability":str(F(df[0,0]+df[1,1],8))}
    margins.append((dy,fm))
assert margins[0]==margins[1]
print(json.dumps(out,separators=(",",":")))
