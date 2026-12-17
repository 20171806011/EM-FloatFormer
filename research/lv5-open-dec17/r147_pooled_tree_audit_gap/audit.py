from collections import defaultdict
from itertools import combinations,product
from fractions import Fraction as F
from math import ceil
import json
h0=2
paths=[(i//2, i) for i in range(2**h0,2**(h0+1))]
paths=[tuple(p-2 for p in v) for v in paths]
checked=0
for K in range(3):
    for Q in combinations(range(6),K):
        groups=defaultdict(list)
        for i,P in enumerate(paths):
            groups[tuple(int(q in P) for q in Q)].append(i)
        assert len(groups)<=K+1
        # Reconstruct Bayes errors indexed by the actual leaf and its lawful
        # opposite path, for a nontrivial nonlinear archive depending on T.
        for T,L in groups.items():
            err=defaultdict(lambda:[0,0])
            for j in L:
                P=paths[j]
                for a,b in product(range(64),repeat=2):
                    u=a^(b<<1)^sum(T)
                    # two nonlinear bits; archive never sees leaf j
                    M=int(((u&7).bit_count()>=2)) | (int((a&b).bit_count()>=2)<<1)
                    side=tuple(b>>x&1 for x in P)
                    for v in P: err[j,M,side,v][a>>v&1]+=1
            nodes=set().union(*(set(paths[j]) for j in L))
            errors={j:{v:0 for v in paths[j]} for j in L}
            for (j,M,side,v),ct in err.items(): errors[j][v]+=min(ct)
            signal=F(0); weighted=F(0)
            for v in nodes:
                J=[j for j in L if v in paths[j]]
                d=F(sum(errors[j][v] for j in J),len(J)*4096)
                g=F(1,2)-d
                assert g>=0
                signal+=g*g
                weighted+=F(len(J),len(L))*d
            assert weighted==F(sum(d for j in L for d in errors[j].values()),len(L)*4096)
            assert signal<=2*F(7,20)
            checked+=1
# Rigorous finite bound: τ24, q23 and sqrt(2)-1>.4, ln2<.7.
z=F(1,3)
ln2upper=2*sum(z**(2*k+1)/F(2*k+1) for k in range(12))+2*z**25/(25*(1-z*z))
assert ln2upper<F(7,10) and F(7,5)**2<2
coarse=F(1,4)*F(4,25)/F(7,20)*2**23/33
assert ceil(coarse)==29052
q=24;a=5
static=a+2**(q-a+1)-2
assert static==1048579 and (32-q)*F(1,2)/32==F(1,8)
print(json.dumps({'nonlinear_h2_transcript_weight_checks':checked,
                  'h32_K32_pooled_risk':'1/8',
                  'certified_static_lower':ceil(coarse),'explicit_static_upper':static,
                  'explicit_adaptive_upper':q,'added_common_anchors':0},indent=2))
