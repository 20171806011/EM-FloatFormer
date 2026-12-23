from fractions import Fraction as F
from itertools import product
from math import sin,pi,log2,log,sqrt
import json

def tv(x):return sum(abs(b-a) for a,b in zip(x,x[1:]))

p=F(1,4);q=1-p;N=4
rules={(F(0),)*N,(F(1),)*N}
for i in range(1,N):
    rules.add((p,)*i+(q,)*(N-i))
    rules.add((q,)*i+(p,)*(N-i))
S={(F(0),)*N};count=0;vv=[]
for _ in range(3):
    U=set()
    for v,a,b in product(S,rules,rules):
        y=tuple(x+z*(u-x) for x,u,z in zip(a,b,v))
        if tv(a) or tv(b):
            assert tv(y)<=q*tv(v)+2*(q-p)
        else: assert tv(y)<=tv(v)
        assert tv(y)<=2*(q-p)/p
        count+=1;U.add(y)
    S=U;vv.append(str(max(map(tv,S))))

def run_test(true,r,n,mass):
    prob=q if true else p
    # [already-target, still opposing candidate w/ viable run, failed run]
    z=list(mass)
    for _ in range(n):
        z[1]+=z[2];z[2]=F(0)
        for i in range(r):
            good=z[1]
            z[1]=prob*good;z[2]+=(1-prob)*good
        z[0]+=z[1];z[1]=F(0)
        assert len(z)==3 and sum(z)==1
    return z[0]
r,n=7,40
for b in [0,1]:
    m=run_test(b,r,n,[F(0),F(1),F(0)])
    assert m==1-(1-(q if b else p)**r)**n

# Scan a six-boundary harmonic sign; labels alternate on seven ordered cells.
worst=F(0); one=max(1-run_test(1,r,n,[F(0),F(1),F(0)]),
                         run_test(0,r,n,[F(0),F(1),F(0)]))
for cell in range(7):
    s=[F(1),F(0)]
    for boundary in range(1,7):
        d=boundary%2
        m=run_test(cell>=boundary,r,n,[s[d],s[1-d],F(0)])
        s[d]=m;s[1-d]=1-m
    worst=max(worst,1-s[cell%2])
assert worst<=6*one
caps=[]
p0=.125; C=1+p0*log2(p0)+(1-p0)*log2(1-p0)
for A in [100,400,1600,6400]:
    logW=A*C
    D=log2((1-p0)/p0)*sqrt(A*log(1/.03)/2)
    norm_joint=sum(2**min(0,t-logW,t*C+D-logW) for t in range(A))
    norm_geo=sum(2**min(0,t-logW) for t in range(A))
    assert norm_joint<=norm_geo+1e-12
    caps.append(dict(A=A,joint_over_W=norm_joint,geom_over_W=norm_geo))
print(json.dumps(dict(width_two_transition_checks=count,max_exact_TV_by_depth=vv,
    three_state_scan_error_numeric=float(worst),six_test_bound_numeric=float(6*one),
    simultaneous_ceiling_scale=caps),indent=2))
