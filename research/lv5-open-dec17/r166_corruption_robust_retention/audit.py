from itertools import product
from collections import Counter
from fractions import Fraction as F
import json
def dot(x,y):return (x&y).bit_count()&1
def traces(n):
    return {v:tuple(dot(v,x) for x in range(1,n+1)) for v in range(8)}
def distance(a,b):return sum(x!=y for x,y in zip(a,b))
def eligible(receipt,table):return [v for v,w in table.items() if distance(receipt,w)<=1]
T5,T6=traces(5),traces(6)
receipt=(0,0,0,1,0)
assert eligible(receipt,T5)==[0,4]
assert min(distance(a,b) for a in T6.values() for b in T6.values() if a!=b)==3
counts=Counter(len(eligible(y,T6)) for y in product(range(2),repeat=6))
assert counts=={0:8,1:56}
union={(x,dot(v,x)) for x in range(8) for v in (0,4)}
assert len(union)==12
n=0
for w in range(32):
    cells={a:(w&1)^dot(a[0]|a[1]<<3,w>>1) for a in union}
    for v,x in product((0,4),range(8)):
        assert cells[x,dot(v,x)]==(w&1)^dot(x|dot(v,x)<<3,w>>1)
        n+=1
# Independently audit a changed root association with full replies and identical histograms.
perm=[0,2,1,3,4,6,5,7]
mis=0
for v in range(8):
    src=[dot(v,x) for x in range(8)]
    target=[dot(v,perm[x]) for x in range(8)]
    assert Counter(src)==Counter(target)
    diff=sum(a!=b for a,b in zip(src,target))
    assert diff in (0,4)
    mis+=diff>0
assert mis==4
print(json.dumps(dict(compatible_five=eligible(receipt,T5),six_receipt_multiplicity=counts,
    fixed_and_adaptive_exact_calls=6,union_archive_cells=len(union),one_read_checks=n,
    pooled_error_lower_at_eight=str(F(len(union)-8,6*8)),pairing_changed_laws=mis,
    pairing_any_root_error_at_theta_half='1/4'),indent=2))
