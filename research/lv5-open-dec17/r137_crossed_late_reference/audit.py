from fractions import Fraction as F
from math import sqrt,pi,asin,erfc,exp,log2,log
import json
signs=[(-1,-1),(-1,1),(1,-1),(1,1)]

def pair(mask,p):
    out=[]
    for q in (0,1):
        gain=F(0)
        for val in (0,1):
            num=den=F(0)
            for i,x in enumerate(signs):
                if ((mask>>i)&1)!=val: continue
                z=(p if x[1-q]==1 else 1-p)/2
                den+=z; num+=z*x[q]
            if den: gain+=num*num/den
        out.append(gain)
    return out
for p in [F(i,20) for i in range(21)]:
    obs=[tuple((a+b)/2 for a,b in zip(pair(m,p),pair(m,1-p))) for m in range(16)]
    u=(2*p-1)**2
    expected={(F(0),F(0)):2,(F(1),F(0)):2,(F(0),F(1)):2}
    for item,count in (((u,u),2),(((3+u)/(9-u),)*2,8)):
        expected[item]=expected.get(item,0)+count
    got={a:obs.count(a) for a in obs}
    assert got==expected
def H(s):
    return -sum(y*log2(y) for y in (s,1-s) if y)
def quad(rho,n,rule):
    if rho in (0,1):
        return (1/3,0,1) if rho==0 else (1/2,1,0)
    c=rho/sqrt(1-rho*rho); h=16/n
    agg=[0.,0.,0.]
    for i in range(n if rule=='mid' else n+1):
        z=-8+h*(i+.5 if rule=='mid' else i)
        w=h if rule=='mid' else h*(1 if i in (0,n) else (4 if i%2 else 2))/3
        p=erfc(-c*z/sqrt(2))/2
        u=(2*p-1)**2
        v=[(3+u)/(9-u),u,H(p)]
        for j in range(3): agg[j]+=w*exp(-z*z/2)/sqrt(2*pi)*v[j]
    return agg
rows=[]
for rho in (0,.5,2**-.5,.8,2**-.25,.9,1):
    a=quad(rho,8192,'sim'); b=quad(rho,8192,'mid')
    assert max(abs(x-y) for x,y in zip(a,b))<1e-11
    f,g,h=a
    assert abs(g-2/pi*asin(rho*rho))<1e-11
    rows.append([round(rho,9),round(f,9),round(g,9),round(1+h,9)])
assert rows[2][-1] < 1+H(.25) < 2
f,g,h=quad(2**-.5,8192,'sim')
assert abs(h-1/(2*log(2)))<1e-12
assert abs(f-(2*log(2)-1))<1e-12 and abs(g-1/3)<1e-12
low,high=0.,1.
for _ in range(35):
    mid=(low+high)/2
    f,g,_=quad(mid,2048,'sim')
    if g>=f: high=mid
    else: low=mid
print(json.dumps({'exact_maps_times_posteriors':16*21,'deterministic_crossover':round((low+high)/2,9),
 'public_seed_crossover':round(2**-.25,9),'columns':['rho','singleton_gain','xor_gain','lossless_common_rate'],
 'analog':rows,'thresholded_rho_1_over_sqrt2_rate':round(1+H(.25),9),
 'per_root_polarity_reset_common_rate':2},indent=2))
