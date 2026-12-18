from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
def incr(tag):
    d=defaultdict(F)
    for a,b in product((-1,1),repeat=2):
        if tag:
            d[4*a]+=F(1,8)
            d[2*a+2*b]+=F(1,8)
        else:d[3*a+b]+=F(1,4)
    return d
def gain(n,tag):
    d={0:F(1)}
    t=incr(tag)
    for _ in range(n):
        q=defaultdict(F)
        for a,p in d.items():
            for b,w in t.items():q[a+b]+=p*w
        d=q
    return sum(abs(i)*v for i,v in d.items())/(8*n)
var=[sum(F(i*i,16)*v for i,v in incr(t).items()) for t in (False,True)]
assert var==[F(5,8),F(3,4)]
out=[]
for n in (4,8):
    a,b=gain(n,False),gain(n,True)
    assert b>a
    out.append({"n":n,"without":str(a),"early_tag":str(b),"extra":str(b-a)})
print(json.dumps({"variances":list(map(str,var)),"fixtures":out},separators=(",",":")))
