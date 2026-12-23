from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json

def bayes(rows):
    d = defaultdict(lambda:[F(0),F(0)])
    for obs,truth,mass in rows: d[obs][truth]+=mass
    return sum(min(v) for v in d.values())

def af(use,q,b):
    out=[]
    for f in range(256 if b else 1):
        rows=[]
        for x,z,p,w,i,e,u in product(range(2),repeat=7):
            t=(x,z)[i]
            obs=((f>>(x+2*z+4*p))&1,i,t^w)
            if use=='match': obs+=(p^w^e,)
            elif use=='wrong': obs+=(u,)
            rows.append((obs,t,F(1,64)*(q if e else 1-q)))
        out.append(bayes(rows))
    return min(out)

def bf(s):
    out=[]
    for f in range(16):
        rows=[]
        for a,b,d,x in product(range(2),repeat=4):
            target=(a,b)[d]
            if s is None:
                rows.append((((f>>(a+2*b))&1,d,None),target,F(1,16)))
            else:
                rows.append((((f>>(a+2*b))&1,d,(a,b)[1-d]),target,F(1,16)*s))
                rows.append((((f>>(a+2*b))&1,d,None),target,F(1,16)*(1-s)))
        out.append(bayes(rows))
    return min(out)

# Independently compute fixed and routed diagnostic probabilities.
def route(mode):
    rows=[]
    for u,theta,e0,e1 in product(range(2),repeat=4):
        z=(theta if not u else e0,theta if u else e1)
        j=u if mode=='adaptive' else 0
        rows.append(((u,z[j]),theta,F(1,16)))
    return 1-bayes(rows)
def c_fair(m,s):
    M=1<<s
    return F(1,2)*(1-F(M//m,M))
out={
 'A':dict(no_archive=af('match',F(0),0),silent=af('none',F(0),1),
          clean_pilot=af('match',F(0),1),noisy_pilot=af('match',F(1,8),1),
          wrong_root=af('wrong',F(0),1),destructive=bf(None)),
 'B':dict(route_adaptive=route('adaptive'),route_fixed=route('fixed'),
          joint_adaptive=bf(route('adaptive')),joint_fixed=bf(route('fixed')),target_only=bf(None)),
 'C':dict(m3_arbitrary_W012=[F(1,2),F(1,2),F(1,3)],
          m3_fair_two_bits=c_fair(3,2),m2_fair_one_bit=c_fair(2,1))
}
assert out['A']==dict(no_archive=F(1,2),silent=F(1,4),clean_pilot=F(0),
                     noisy_pilot=F(1,8),wrong_root=F(1,4),destructive=F(1,4))
assert out['B']==dict(route_adaptive=F(1),route_fixed=F(3,4),
                     joint_adaptive=F(0),joint_fixed=F(1,8),target_only=F(1,4))
assert out["C"]==dict(m3_arbitrary_W012=[F(1,2),F(1,2),F(1,3)],m3_fair_two_bits=F(3,8),m2_fair_one_bit=F(1,4))
# Independent linear-session endpoint replay.
rows=[]
for m in (3,5,7):
    n=m+1
    A=[0,(1<<n)-1]
    D=[x for x in range(1<<n) if (x>>1).bit_count()%2==0]
    best=F(0)
    for mask in range(1,1<<n):
        aa,dd={x&mask for x in A},{x&mask for x in D}
        ratio=max(len(aa),len(dd))//len(aa&dd)
        assert ratio&(ratio-1)==0
        best=max(best,F(ratio.bit_length()-1,mask.bit_count()))
    def trace(x):
        first=(x>>1)&1
        mask=((1<<n)-2) if first else (((1<<n)-1)^(1<<m))
        return first,x&mask
    common=[x for x in D if trace(x) in {trace(y) for y in A}]
    assert common==[0] and len(D)==1<<m and best==F(m,m+1)
    rows.append(dict(m=m,fixed_exponent=best,adaptive_exponent=F(1),
                     common_H0=F(1,2),common_H1=F(1,len(D))))
out['B2']=rows
print(json.dumps(out,default=str,sort_keys=True,separators=(',',':')))
