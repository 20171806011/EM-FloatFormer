from itertools import product, combinations
from fractions import Fraction as F
from collections import defaultdict
import json
m=3
panels=range(m+1) # - convention: header is m, candidate index otherwise
roots=[(j,k,b) for j in range(m) for k in (0,1) for b in product((0,1),repeat=m)]
def obs(root,a):
    j,k,b=root
    return (j,k) if a==m else b[a]
def target(x):return x[1]^x[2][x[0]]
def static(a):
    groups=defaultdict(list)
    for r in roots:groups[tuple(obs(r,j) for j in a)].append(target(r))
    resolved=sum(len(v) for v in groups.values() if len(set(v))==1)
    success=sum(max(v.count(0),v.count(1)) for v in groups.values())
    return F(resolved,len(roots)),F(success,len(roots))
best=[]
for k in range(m+2):
    val=max(static(a)[0] for a in combinations(panels,k))
    assert val==F(max(0,k-1),m)
    best.append(str(val))
assert all(static((j,))[1]==F(1,2) for j in panels)
aligned=sum((r[1]^obs(r,r[0]))==target(r) for r in roots)
shuffled=sum((h[1]^obs(r,h[0]))==target(r) for r,h in product(roots,repeat=2))
assert F(aligned,len(roots))==1 and F(shuffled,len(roots)**2)==F(1,2)
# Enumerate allocation of 2G calls to static blocks and exact pilot/working loss mean.
G=6;w=16;kappa=3
vals=[]
for counts in product(range(m+2),repeat=G):
    c=sum(counts)
    if c<=2*G: vals.append((kappa*c+F(w,2)*sum(1-F(max(0,j-1),m) for j in counts))/G)
assert min(vals)==8
print(json.dumps(dict(static_resolution_by_calls=best, aligned=str(F(aligned,len(roots))),
                      shuffled=str(F(shuffled,len(roots)**2)),
                      adaptive_rate=2*kappa,static_rate=str(min(vals)),static_allocations=len(vals)),indent=2,sort_keys=True))
