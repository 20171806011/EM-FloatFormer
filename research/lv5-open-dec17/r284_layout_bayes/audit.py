from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
@lru_cache(None)
def adaptive(w,s,b):
    if b==0 or not w:return Fraction(abs(s))
    return max((adaptive(w[:i]+w[i+1:],s+a,b-1)+adaptive(w[:i]+w[i+1:],s-a,b-1))/2 for i,a in enumerate(w))
def fixed(w):
    return Fraction(sum(abs(sum(a*z for a,z in zip(w,eps))) for eps in product((-1,1),repeat=len(w))),2**len(w))
def curve(w):
    ans=[]
    for b in range(len(w)+1):
        a=adaptive(w,0,b)
        assert a==fixed(w[:b])
        ans.append(str(Fraction(1,2)+a/(2*sum(w))))
    return ans
p=curve((4,3,2,1))
u=curve((1,1))
assert p==["1/2","7/10","7/10","29/40","29/40"] and u==["1/2","3/4","3/4"]
print(json.dumps(dict(nonuniform=p,uniform=u),sort_keys=True))
