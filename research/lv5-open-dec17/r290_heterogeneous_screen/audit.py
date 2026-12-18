import json
from fractions import Fraction as Q
def one(p,a):
    out=0
    for response in (0,1):
        out+=max(p*(a if response else 1-a),(1-p)*(1-a if response else a))
    return out
p0=Q(1,2)
p1=Q(25,34)
rows=[]
for p in (p0,p1):
    weak=one(p,Q(7,10))
    skip=(one(p,Q(4,5))+p)/2
    rows.append([int(340*p),int(340*weak),int(340*skip),"complete" if weak>skip else "skip"])
assert rows==[[170,238,221,"complete"],[250,250,261,"skip"]]
print(json.dumps(rows))
