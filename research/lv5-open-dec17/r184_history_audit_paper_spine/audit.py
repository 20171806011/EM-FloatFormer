from fractions import Fraction as F
from itertools import product,combinations
import json
H=range(3)
acts=[(None,(y,)) for y in (0,1)]+[(i,ans) for i in H for ans in product(range(2),repeat=2)]
def cost(h,act,c):
    i,ans=act
    if i is None:return F(1,2)
    miss=0
    for W,n in product(range(2),repeat=2):
        observed=n if h==i else W
        miss+=ans[observed]!=W
    return c+F(miss,4)
def value(code,c):
    return sum((min(sum(cost(h,t,c) for h in H if code[h]==m) for t in acts) for m in set(code)), F())/3
x=[]
for c,e in [(F(1,8),F(7,24)),(F(2,5),F(1,2)),(F(3,5),F(1,2))]:
    y=value([0,0,0],c);b=min(value(code,c) for code in product(range(2),repeat=3));f=value([0,1,2],c)
    assert y==e and b==f==min(c,F(1,2))
    x.append(dict(price=str(c),erased=str(y),best_binary=str(b),full=str(f)))
c=F(1,8)
opt={h:{t for t in acts if cost(h,t,c)==c} for h in H}
assert all(opt[i]&opt[j] for i,j in combinations(H,2)) and not set.intersection(*opt.values())
print(json.dumps(dict(exhaustive_tree_catalog=len(acts),binary_archives_per_price=8,examples=x,
 pairwise_shared=[len(opt[i]&opt[j]) for i,j in combinations(H,2)],all_shared=0),indent=2))
