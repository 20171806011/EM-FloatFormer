from fractions import Fraction as Q
from functools import lru_cache
import json
@lru_cache(None)
def risk(b,x,y):
    vals=[min(x,y)]
    if b>=2:
        vals.extend((risk(b-2,x,y/2),risk(b-2,x/2,y),risk(b-2,x/2,y/2)+min(x/2,y/2)))
    if b>=3:
        vals.append(risk(b-3,x/2,y/2))
    return min(vals)
r=[str(risk(b,Q(1,2),Q(1,2))) for b in range(11)]
assert r==[str(Q(1,2**(b//2+1))) for b in range(11)]
print(json.dumps(r))
