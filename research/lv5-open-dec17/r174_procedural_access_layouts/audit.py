from itertools import combinations
from fractions import Fraction as F
import json
def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        a<<=1
        if a&4:a^=7
        b>>=1
    return r
L=[[((x>>2) if a==4 else (x&3)^mul(a,x>>2)) for x in range(16)] for a in range(5)]
assert all(sum(z[i]==z[j] for z in L)==1 for i,j in combinations(range(16),2))
blocks=[[sum(1<<i for i,v in enumerate(z) if v==b) for b in range(1,4)] for z in L]
maxsum=maxsingle=0
N=0
for H in combinations(range(16),8):
    S=sum(1<<i for i in H)
    vals=[sum((b&S) in (0,b) for b in p) for p in blocks]
    maxsum=max(maxsum,sum(vals))
    maxsingle=max(maxsingle,max(vals))
    N+=1
assert (N,maxsum,maxsingle)==(12870,3,3)
bound=F(16-4,4*4*15)
assert F(maxsum,5*16)==F(3,80)<bound
assert 6+10*(14+1)==156
print(json.dumps(dict(halves=N,layouts=len(L),pair_coplacements=120,
    pooled_max=str(F(maxsum,80)),analytic=str(bound),reactive=str(F(maxsingle,16)),
    setup_bits=6,fixed_index_bits=3,record_format_bits=1,full_cycles=2,
    procedural_bits=156,raw_bits=160),indent=2))
