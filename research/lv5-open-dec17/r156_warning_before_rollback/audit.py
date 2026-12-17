from itertools import product
from fractions import Fraction as F
import json
p=F(1,4);hit=F(4,5);fp=F(1,5);lam=F(1,10)
m=4;B=0;C=4
f0=1-F(2)**(B-m); f1=1-F(2)**(B+C-m);delta=f0-f1
def weight(d,w):
    r=hit if d else fp
    return (p if d else 1-p)*(r if w else 1-r)
scenarios=[(x,weight(x[0],x[1])*weight(x[2],x[3])) for x in product((0,1),repeat=4)]
def score(pol,early):
    err=starts=false=caught=F(0)
    for (d,w,e,z),prob in scenarios:
        take=pol[w] if early else pol[0]
        if take:
            starts+=prob
            false+=prob*(1-d)
            caught+=prob*d
        if d: err+=prob*(f1 if take else f0)
        else:
            follow=(pol[2+2*w+z] if early else pol[1+w]) and not take
            if follow:
                starts+=prob
                false+=prob*(1-e)
                caught+=prob*e
            if e:err+=prob*(f1 if follow else f0)
    return (err+lam*starts,err,starts,false,caught)
et=min((score(x,True),x) for x in product((0,1),repeat=6))
lt=min((score(x,False),x) for x in product((0,1),repeat=3))
assert et[0]==(F(5317,32000),F(141,1280),F(14,25),F(6,25),F(8,25))
assert lt[0]==(F(353,1280),F(45,256),F(1),F(3,4),F(1,4))

def dyn(early,n=2,C=C):
    dlt=F(2)**(B+C-m)-F(2)**(B-m)
    V=F(0)
    for t in range(n):
        if early:
            q=F(0)
            for w in (0,1):
                mass=weight(0,w)+weight(1,w)
                r=weight(1,w)/mass
                q+=mass*max(dlt*r-lam,(1-r)*V)
            V=q
        else:V=max(dlt*p-lam,(1-p)*V)
    return V
bas=f0*(1-(1-p)**2)
assert dyn(True)==F(61,250)==bas-et[0][0]
assert dyn(False)==F(43,320)==bas-lt[0][0]
assert dyn(True,C=0)==dyn(False,C=0)==0

count=0
for H in range(5):
    for C0 in range(5-H):
        succ=[0,0]
        for Y in range(16):
            def masked(k): return Y&((1<<m)-(1<<(m-k)))
            succ[0]+=masked(H)==Y
            succ[1]+=masked(H+C0)==Y
            count+=1
        assert [F(x,16) for x in succ]==[F(2)**(H-m),F(2)**(H+C0-m)]
assert f0/2==F(15,32)
def printable(x):return dict(zip(('total','error','starts','false_starts','caught'),map(str,x[0])))
print(json.dumps({'identical_raw_alert_demand_law':True,'early':printable(et),'late':printable(lt),
   'policy_counts_early_late':[64,8],'explicit_prefix_outcomes_checked':count,
   'no_cold_alert_gain':'0','same_early_warning_adverse_minimax':'15/32',
   'pre_restore_hot_payload_bits':0,'physically_resident_cold_payload_bits':4,
   'transient_added_hot_bits_on_restore':4},indent=2))
