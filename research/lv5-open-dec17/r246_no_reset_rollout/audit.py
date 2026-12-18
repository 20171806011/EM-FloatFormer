from fractions import Fraction as F
import json
T,r=6,F(1,2)
def wt(l): return sorted([1-r**a for a in range(1,l+1)]+[r**l*(1-r**a) for a in range(1,T-l+1)])
def best(U):
    costs=[sum(wt(l)[:U]) for l in range(1,T)]
    v=min(costs)
    return {"cost":str(v),"first_lengths":[i for i,c in enumerate(costs,1) if c==v]}
a=sorted(1-r**i for l in (1,5) for i in range(1,l+1))
print(json.dumps({"full":best(6),"partial_one":best(1),"partial_four":best(4),
                  "balanced_full":str(sum(wt(3))),
                  "restart_unbalanced_four":str(sum(a[:4]))},separators=(",",":")))
