from fractions import Fraction as F
from itertools import combinations, product
import json, math
n,k=4,2
w=list(product((0,1),repeat=n))
supports=list(combinations(range(n),k))
def best(m):
    return min(F(sum(min(sum(x[i]!=a[i] for i in e) for e in u)
                     for x in w),n*len(w))
               for a in w for u in combinations(supports,m))
p=.25
h=-p*math.log2(p)-(1-p)*math.log2(1-p)
a,b,c=map(str,(best(1),best(2),best(6)))
assert (a,b,c)==("1/4","5/32","3/32")
print(json.dumps({"one_support":a,"two_supports":b,"all_supports":c,
                  "asymptotic_private_threshold_rounded":round(h-.5,6)},separators=(",",":")))
