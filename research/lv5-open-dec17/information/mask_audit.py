from fractions import Fraction as F
from itertools import combinations, product
import json
V=frozenset(range(4))
E=[frozenset(e) for e in combinations(V,2)]
R=[frozenset(e) for e in combinations(V,3)]
M=[frozenset(j for j in V if z>>j&1) for z in range(16)]
X=list(product((-1,1),repeat=4))
def f(x,h,r):
    return sum((F(h[e]*x[i]*x[j],6) for e in E if e<=r for i,j in [tuple(e)]), F(0))
def rule(x):
    return R[0] if x[0]==x[1] else R[1]
h={e: -1 if e==frozenset((1,3)) else 1 for e in E}
adaptive=sorted(str(abs(2*f(x,h,rule(x)))) for x in X)
assert adaptive==['1']*8+['1/3']*8
checks=0
for signs in product((-1,1),repeat=6):
    h=dict(zip(E,signs))
    for r in R:
        assert sum(abs(2*f(x,h,r))==1 for x in X)==4
    for x in X:
        for r in M:
            for s in M:
                assert abs(f(x,h,r)-f(x,h,s))<=F(sum((e<=r)!=(e<=s) for e in E),6)
                checks+=1
print(json.dumps({'adaptive_abs_corr_1':8,'fixed_abs_corr_1':4,'fixed_predicate_tables':64,'mask_interval_checks':checks},sort_keys=True))
