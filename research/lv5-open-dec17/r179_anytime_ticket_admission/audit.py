from fractions import Fraction as F
import json
eps=F(1,5)
def r(s,p):return s-(s-p)**2/(1-2*p)
def run(s,p,cap=14):
    n=0;b=None
    steps=[]
    for j in range(4,cap+1):
        h=F(1,2**j);lo=max(F(0),s-h);hi=min(F(2,5),s+h)
        if hi<eps:return dict(choice='ONE',stage=j,nuisance_proxy=n,intervals=steps)
        if j<=4:continue
        if b is None:b=F(1,2)
        while True:
            pl=max(F(0),p-b);pu=min(eps,p+b)
            du=max(F(0),hi-pl)
            if b*b<=h and b*(du+b)<=h:
                break
            b/=2
            n=int(1/(b*b))
        low=r(max(lo,pl),pl); up=r(hi,min(hi,pu))
        assert low<=r(s,p)<=up
        steps.append([j,str(b)])
        if up<eps:return dict(choice='ONE',stage=j,nuisance_proxy=n,intervals=steps)
        if low>eps:return dict(choice='TWO',stage=j,nuisance_proxy=n,intervals=steps)
    return dict(choice='NO_COVERAGE',stage=cap,nuisance_proxy=n,intervals=steps)
far=run(F(3,25),F(1,10))
out=run(F(7,25),F(1,10))
inside=run(F(21,100),F(1,10))
corner=run(eps,eps)
assert far['choice']=='ONE' and far['nuisance_proxy']==0
assert out['choice']=='TWO' and inside['choice']=='ONE'
assert corner['choice']=='NO_COVERAGE'
# At identical stage h, a smaller conditional d cannot require a finer radius.
h=F(1,4096)
def radius(d):
    b=F(1,2)
    while b*b>h or b*(d+h+2*b)>h:b/=2
    return b
assert radius(F(0))>radius(F(1,10))
print(json.dumps(dict(far=far,unsafe=out,safe_by_nuisance=inside,at_threshold=corner,
    controlled_same_stage=dict(h=str(h),boundary_b=str(radius(F(0))),interior_b=str(radius(F(1,10))))),indent=2))
