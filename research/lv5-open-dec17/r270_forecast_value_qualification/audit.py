from collections import Counter
from math import log2
import json
def h(p):return -p*log2(p)-(1-p)*log2(1-p) if 0<p<1 else 0.
def d(u):
    a,b=0.,.5
    for i in range(54):
        m=(a+b)/2
        if h(m)<u:a=m
        else:b=m
    return (a+b)/2 if 0<u<1 else u/2
def val(p):
    z=[]
    for i in range(1001):
        u=i/1000;v=1-u
        z.append((1-p)*u+p*v+p*d(u)+(1-p)*d(v))
    return min(z)
vals=[val(p) for p in (0,.25,.5)]
assert vals[0]<vals[1]<vals[2]
for f in (2,4):
    wrong=Counter((t^(j<f),u) for t in (0,1) for u in (0,1) for j in range(8))
    assert set(wrong.values())=={8} and len(wrong)==4
print(json.dumps({"scalar_values_grid":list(map(lambda x:round(x,6),vals)),
                  "wrong_root_counts":[8]*4},separators=(",",":")))
