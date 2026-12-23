import json
from fractions import Fraction as F
from itertools import product
from math import comb,log2
from collections import defaultdict

def error(mask,p,mode):
    risks=defaultdict(lambda:[F(0),F(0)])
    for a,b,z in product((0,1),repeat=3):
        target,other=(a,b) if mode==0 else (b,a)
        label=(mask>>(2*a+b))&1
        risks[label,other^z][target]+=F(1,4)*(p if z else 1-p)
    return sum(min(v) for v in risks.values())
P=(F(1,16),F(3,8))
early=(sum(min(max(error(m,p,j) for j in (0,1)) for m in range(16)) for p in P)/2)
late=min(max(sum(error(m,p,j) for p in P)/2 for j in (0,1)) for m in range(16))
assert (early,late)==(F(5,32),F(7,32))
# Exact explicit code on all possible source pairs, not merely a risk formula.
errs=[0,0]
for aa,bb in product(product((0,1),repeat=4),repeat=2):
    store=((sum(aa[:3])>=2,aa[3]),(sum(bb[:3])>=2,bb[3]))
    for j,x in enumerate((aa,bb)):
        y,b=store[j]
        dec=(y,y,y,b)
        errs[j]+=sum(i!=k for i,k in zip(dec,x))
four=[F(e,256*4) for e in errs]
assert four==[F(3,16),F(3,16)] and early<four[0]<late
V=sum(comb(64,i) for i in range(10))
assert V==32671244073 and V>7*(2**32)
assert F(27,10)**7>1000
# e > 1+1+1/2+1/6+1/24 > 2.7, hence exp(-7)<1/1000.
assert F(65,24)>F(27,10)
bound=F(9,64)+F(1,1000)
assert bound<early
def widths(t):
    return [[2*t+max(0,2*t-b//2-K) for K in range(2*t+1)] for b in range(2*t+1)]
W=widths(1)
assert W==[[4,3,2],[4,3,2],[3,2,2]]
pooled=0; lineage0=0; residual1=0
for a,b,twin,P0 in product(range(2),repeat=4):
    M=a^b
    u_wrong=twin^P0
    u_bad=b^P0^(b^twin)
    assert (M^u_wrong^P0)==(M^u_bad^P0)
    pooled+=(M^u_bad^P0)!=a
    lineage0+=1
    assert u_wrong^twin^P0==0
    residual1+=u_bad^b^P0
assert (pooled,lineage0,residual1)==(8,16,8)
def H(p):
    x=float(p)
    return -sum(t*log2(t) for t in [x,1-x] if t)
lo,hi=0.,.5
he=sum(map(H,P))/2
for it in range(60):
    m=(lo+hi)/2
    if H(m)<he/2: lo=m
    else: hi=m
print(json.dumps({'one_shot_no_phase_audit':[str(early),str(late)],
 'four_root_deterministic_common_archive_errors':list(map(str,four)),
 'radius_nine_ball_m64':V,'m64_noninstalled_existence_upper_lt':str(bound),
 'block_symmetric_outer_lower_R1_no_audit':round((lo+hi)/2,9),
 't1_late_overwrite_widths':W,
 'paired_fault_frequencies':dict(equal_prediction_error='1/2',wrong_root_mismatch='1',
     wrong_root_phase_residual='0',correct_root_abstraction_residual='1/2')},indent=2))
