from fractions import Fraction as F
from itertools import combinations,product
import json
a=(0,0,0,1,1,1,2,2)
b=(2,1,0,2,1,0,1,0)
H=[set(c) for c in combinations(range(8),4)]
def mono(L,H):
    groups=[{i for i,l in enumerate(L) if l==j} for j in range(3)]
    return sum(g<=H or not(g&H) for g in groups)
A=[mono(a,h) for h in H]
n=0; best=8
for L in product(range(3),repeat=8):
    if L.count(0)!=3 or L.count(1)!=3:continue
    n+=1
    best=min(best,max(old+mono(L,h) for old,h in zip(A,H)))
assert best==3==max(old+mono(b,h) for old,h in zip(A,H))
assert max(A)==2==max(mono(b,h) for h in H)
assert F(sum(A),len(H)*16)==F(5,112)
print(json.dumps(dict(exact_layouts=n,balanced_halves=len(H),fixed_worst=str(F(max(A),16)),
                      two_layout_worst=str(F(best,32)),reactive_worst='1/8',uniform_permutation='5/112'),indent=2))
