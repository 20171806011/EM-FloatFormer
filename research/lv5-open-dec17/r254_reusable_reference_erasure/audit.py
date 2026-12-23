from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log2
import json
p=F(1,4)
paths=Counter(); pairs=[Counter() for _ in range(3)]
for a,*zs in product((0,1),repeat=4):
    x=[a]; prob=F(1,2)
    for z in zs:
        x.append(x[-1]^z); prob*=p if z else 1-p
    paths[tuple(x)]+=prob
    for i,z in enumerate(zs):
        assert x[i]^x[i+1]==z
        pairs[i][x[i+1],z]+=prob
assert sum(paths.values())==1 and len(paths)==16
for a in pairs:
    assert a=={(x,z):F(1,2)*(p if z else 1-p) for x,z in product((0,1),repeat=2)}
h=-sum(float(z)*log2(z) for z in (p,1-p))
assert abs(-sum(float(z)*log2(z) for z in paths.values())-(1+3*h))<1e-12
print(json.dumps({"source_paths":len(paths),"innovation_checks":len(pairs),"zero_carry":4,
                  "one_reusable_bit_terminal_reset":round(1+3*h,6),
                  "one_forced_intermediate_reset":round(2+2*h,6),
                  "temporary_copy_also_reset":round(1+3*(1+h),6)},separators=(",",":")))
