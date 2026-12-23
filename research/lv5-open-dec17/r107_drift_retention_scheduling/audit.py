import itertools as it,json
from fractions import Fraction as F
def gap(lanes,plan,D):
    for j in (0,1):
        c=0
        for i,a in zip(lanes,plan):
            if i!=j:continue
            if a=='A': c=0
            if a=='C': c+=1
            if c>D:return False
    return True
def sim(lanes,plan,D):
    for j in (0,1):
        for tau in range(len(lanes)+1):
            informed=False; losses=0
            for i,(ell,a) in enumerate(zip(lanes,plan)):
                if ell==j and i>=tau:
                    if a=='A':informed=True
                    if a=='C' and not informed:losses+=1
            if losses>D:return False
    return True
short=0
for n in range(1,6):
    for lanes in it.product(range(2),repeat=n):
        for plan in it.product('ACF',repeat=n):
            for D in (1,2):
                assert gap(lanes,plan,D)==sim(lanes,plan,D)
                short+=1
def best(lanes,D,early,p):
    n=len(lanes); ans=n+1
    for j in range(n):
        if (j<p)!=early:continue
        for mask in range(1<<n):
            if mask>>j&1:continue
            fall=mask.bit_count()
            if fall>=ans:continue
            plan=['A' if i==j else 'F' if mask>>i&1 else 'C' for i in range(n)]
            if gap(lanes,plan,D):ans=fall
    return ans
D=3; h=(D+1)//2; pre=D+h
A=(0,)*(2*D+1)+(1,)*(D+h)
B=(0,)*pre+(1,)*(2*D+1)
r={name:[best(lanes,D,x,pre) for x in (True,False)] for name,lanes in (('A',A),('B',B))}
assert r=={'A':[2,4],'B':[4,2]}
assert len(A)==len(B)==12
print(json.dumps(dict(gap_simulation_cases=short, fixture_silent_counts_early_wait=r,
                      randomized_minimax_excess=str(F(h*(D+1-h),D+1)),horizon=len(A)),sort_keys=True,indent=2))
