from fractions import Fraction as F
import json
N=8; best=F(0)
for m in range(1<<N):
    c=[]
    for q in range(1,N):
        c.append(abs(F(sum((1-2*(m>>x&1))*(-1)**((q&x).bit_count()) for x in range(N)),N)))
    assert sum(t*t for t in c)<=1
    best=max(best,min(c)/2)
a,e=F(3,4),F(1,8)
assert best==F(1,8)
print(json.dumps({"exhaustive_deterministic_maps":256,"best_unsigned_advantage":str(best),
                  "matched_factor":str(a*(1-2*e)),"fixture_signed_advantage":str(best*a*(1-2*e))},separators=(",",":")))
