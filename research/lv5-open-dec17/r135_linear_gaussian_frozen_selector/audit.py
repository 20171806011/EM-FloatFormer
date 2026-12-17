from fractions import Fraction as F
from statistics import NormalDist
import math,json
def exact(p1,p2):
    vals=[]
    for i in (0,1):
        v=[F(0),F(0)]
        for a in (0,1):
            prob=(p1,p2)[i] if a else 1-(p1,p2)[i]
            z=(a+p2)/2 if i==0 else (p1+a)/2
            n=(a-p2) if i==0 else (p1-a)
            v[1]+=prob*n*n/z
            v[0]+=prob*n*n/(1-z)
        vals.append(v)
    return vals
rows=exact(F(1,4),F(3,4))
assert rows==[[F(4,5),F(8,7)],[F(8,7),F(4,5)]]
opt=sum(max(rows[i][j] for i in (0,1)) for j in (0,1))
fixed=max(map(sum,rows))
assert opt-fixed==F(12,35)
c2=1/(4*math.pi)
tail=4*.001/math.sqrt(2*math.pi)+4*math.exp(-50)
penalty=2.76*tail
assert penalty<.0047 and (opt-fixed)*c2-penalty>.022
def analog(sigma,n,mid):
    mu=NormalDist().inv_cdf(.75)
    v=1+sigma*sigma
    h=18/n
    terms=[0.,0.]
    for k in range(n if mid else n+1):
        u=-9+h*(k+.5 if mid else k)
        w=h if mid else h/3*(1 if k in (0,n) else (4 if k%2 else 2))
        # Integrate over standardized pilot U/sqrt(v).
        r=math.erfc((mu-u/math.sqrt(v))*math.sqrt(v)/(sigma*math.sqrt(2)))/2
        p=(r+.75)/2
        x=(r-.75)**2
        w*=math.exp(-u*u/2)/math.sqrt(2*math.pi)
        terms[0]+=w*x/(1-p)
        terms[1]+=w*x/p
    return terms
values=[]
for sigma in (.10,.25,.5):
    r1=analog(sigma,16384,False)
    r2=analog(sigma,16384,True)
    assert max(abs(x-y) for x,y in zip(r1,r2))<1e-10
    assert r1[1]>r1[0]
    values.append(dict(noise_sd=sigma,frozen_fixed=round(1-c2*sum(r1),9),
                       frozen_adaptive=round(1-2*c2*max(r1),9)))
print(json.dumps({'branch_ratios_M0_M1':[list(map(str,r)) for r in rows],
    'perfect_fixed_mse':round(1-float(fixed)*c2,9),
    'perfect_adaptive_mse':round(1-float(opt)*c2,9),
    'guaranteed_adaptive_improvement_vs_perfect_fixed_at_sd_1e-4':round(float(opt-fixed)*c2-penalty,9),
    'unrestricted_optimal_fixed_mse':round(1-1/math.pi,9),'analog_numeric':values},indent=2))
