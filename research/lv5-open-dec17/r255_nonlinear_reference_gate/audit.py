from itertools import product
from fractions import Fraction as F
from collections import Counter
import json
rows=[]; marg=[Counter(),Counter()]
for u,a,b,c,d in product((0,1),repeat=5):
    raw=(u^(a&b),a,b,u^(c&d),c,d)
    first,second=raw[:3],raw[3:]
    marg[0][first]+=1; marg[1][second]+=1
    kept=first[0]^(first[1]&first[2])
    cleared=second[0]^(second[1]&second[2])^kept
    assert kept==u and cleared==0
    rows.append((raw,u))
assert len({x for x,u in rows})==32
assert all(len(r)==8 and set(r.values())=={4} for r in marg)
af=[tuple((co[0]+sum(k*b for k,b in zip(co[1:],x)))%2 for x,u in rows)
    for co in product((0,1),repeat=7)]
def errors(xs):
    c=Counter((s,u) for s,(x,u) in zip(xs,rows))
    return sum(min(c[v,0],c[v,1]) for v in set(xs))
e1=min(errors(x) for x in af)
pairs=sum(errors(tuple(zip(a,b)))==0 for a,b in product(af,repeat=2))
assert e1==8 and pairs==0
assert errors([x[:3] for x,u in rows])==0
print(json.dumps({"source_paths":len(rows),"uniform_raw_states_per_tick":len(marg[0]),
                  "retained_nonlinear_bits":1,"fair_bit_resets":4,
                  "affine_functions_checked":len(af),"best_affine_one_bit_error":str(F(e1,len(rows))),
                  "affine_pairs_checked":len(af)**2,"affine_exact_pairs":pairs},separators=(",",":")))
