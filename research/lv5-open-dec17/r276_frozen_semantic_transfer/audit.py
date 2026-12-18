from fractions import Fraction as F
from collections import Counter
from itertools import product
import json
def truth(x,b):return (x&1)^(b*(x>>1))
hist=Counter()
for m in range(16):
    score=[]
    for b in (0,1):
        v=sum((1-2*(m>>x&1))*(1-2*truth(x,b)) for x in range(4))
        score.append(str(F(1,2)+F(abs(v),8)))
    hist[",".join(score)]+=1
arms={}
for name in ("raw","old","dual","bypass","wrong"):
    c=[0,0]
    for x,b,r,w in product(range(4),(0,1),(0,1),(0,1)):
        u=x&1; v=x>>1
        sign_src=1-2*u
        for jitter in (F(-1,4),F(1,4)):
            assert ((sign_src+jitter)<0)==bool(u)
        p=truth(x,b) if name=="raw" else u if name=="old" else u&(u^v)
        ref=0 if name=="bypass" else w if name=="wrong" else r
        c[b]+=(p^ref)==(truth(x,b)^r)
    arms[name]=[str(F(v,16)) for v in c]
print(json.dumps({"deterministic_scores":dict(sorted(hist.items())),"arm_accuracy":arms},separators=(",",":")))
