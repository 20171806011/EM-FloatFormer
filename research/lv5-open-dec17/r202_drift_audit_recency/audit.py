from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
s=r=F(1,2)
p=d=F(1,4)

def oracle(N,h,z,s,r):
    @lru_cache(None)
    def rec(N,h,z):
        if not N:return F(0)
        score=abs(z)
        wait=rec(N-1,h,r*z)
        if not h or N==1:return score+wait
        buy=F(0)
        for y in (-1,1):
            prob=(1+y*s*z)/2
            buy+=prob*rec(N-1,h-1,r*(z+y*s)/(1+y*s*z))
        return score+max(wait,buy)
    return rec(N,h,z)

def forecast(z,reply): return (z+s*reply)/(1+s*z*reply)
def one_path(theta0,noise,flip,timing):
    pilot1=theta0*noise[0]; pilot2=theta0*noise[1]
    z=forecast(forecast(F(0),pilot1),pilot2)
    purchase_at=timing if timing!='flex' else (1 if pilot1!=pilot2 else 2)
    theta=theta0
    errors=[]
    for i in range(1,4):
        # True receipt is BSC(p) at correct orientation, inverted otherwise.
        orient_wrong=F(1,2) if not z else F((z>0)!=(theta>0))
        errors.append(p+(1-2*p)*orient_wrong)
        if i==purchase_at:
            z=forecast(z,theta*noise[2])
        if i<3: theta*=flip[i-1]
        z*=r
    return errors
def actual(theta,policy):
    out=[F(0)]*3
    for a in product((-1,1),repeat=3):
        for b in product((-1,1),repeat=2):
            wt=p**a.count(-1)*(1-p)**a.count(1)*d**b.count(-1)*(1-d)**b.count(1)
            for i,x in enumerate(one_path(theta,a,b,policy)): out[i]+=wt*x
    return out
def main():
    expected=[F(317,768),F(319,768),F(5,12),F(41,96),F(41,96)]
    modes={}
    for timing,e in zip(('flex',1,2,3,0),expected):
        u,v=(actual(t,timing) for t in (-1,1))
        assert u==v and u[0]==F(3,8) and sum(u)/3==e
        modes[str(timing)]={'by_root':u,'pooled_worst_initial':e}
    tests=[]
    for s0,r0 in product(map(F,['1/4','1/2','3/4','7/8']),map(F,['1/8','1/4','1/2','3/4','7/8'])):
        prob=(1+s0*s0)/2
        xx=2*s0/(1+s0*s0)
        def two(x):
            now=(r0+r0*r0)*max(x,s0)
            wait=r0*x+r0*max(r0*x,s0)
            return now,wait
        a0,b0=two(F(0))
        a1,b1=two(xx)
        vals=[(1-prob)*a0+prob*a1, (1-prob)*b0+prob*b1]
        v=(1-prob)*oracle(3,1,F(0),s0,r0)+prob*oracle(3,1,xx,s0,r0)
        assert v==s0+(1-prob)*max(a0,b0)+prob*max(a1,b1)
        assert (v>s0+max(vals))==(r0<prob)
        tests.append([s0,r0,v>s0+max(vals)])
        for t,u,y in product(range(2),repeat=3):
            assert sorted((t^u^y^bad) for bad in (0,1))==[0,1]
    q=(1+s*s)/2
    score=(1-q)*oracle(3,1,F(0),s,r)+q*oracle(3,1,2*s/(1+s*s),s,r)
    assert (1-s*score/3)/2==expected[0]
    return dict(modes=modes,reversal_boundary_tests=tests,initial_agreement=q)
if __name__=='__main__': print(json.dumps(main(),default=str,indent=2,sort_keys=True))
