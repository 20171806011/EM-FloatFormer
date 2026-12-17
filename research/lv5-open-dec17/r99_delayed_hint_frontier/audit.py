from fractions import Fraction as F
from itertools import product
import json
def points(d,q):
    return [x for x in product(range(q),repeat=d+1) if next((v for v in x if v),0)==1]
def hit(h,y,q):return sum(a*b for a,b in zip(h,y))%q==0
checks=0
for q,d in [(2,1),(2,2),(3,1)]:
    P=points(d,q); Q=len(P)
    a=F(sum(hit(P[0],y,q) for y in P),Q)
    def K(t,h,y):
        return (t/(a*Q) if hit(h,y,q) else (1-t)/((1-a)*Q))
    for vx in [(F(1),a),(F(1),F(3,4)),(F(3,4),a),(F(3,4),F(2,3))]:
        v,x=vx; beta=(x-a)/(v-a)
        for h,y in product(P,repeat=2):
            composed=sum(K(v,h,z)*(beta*(z==y)+(1-beta)/Q) for z in P)
            assert composed==K(x,h,y)
            assert sum(K(v,z,y) for z in P)==1
            checks+=1
# Route a tiny nested q=2 line block: write actual matching points (fine),
# coarse point is fixed so the provisional layer may be removed after h.
P=points(1,2)
fine=lambda H:next(y for y in P if hit(H,y,2))
l=F(1,2); gamma=F(3,4); acc=F(0)
for H1,H2 in product(P,repeat=2):
    z=fine(H1)
    for h,j in product(range(2),repeat=2):
        priority=z if h==0 else fine(H2)
        point=priority if h==j else P[0]
        acc+=F(1,2*len(P)**2)*(gamma if h==j else 1-gamma)*hit((H1,H2)[j],point,2)
assert acc==gamma+(1-gamma)*F(1,3)==F(5,6)
rewrite=gamma+(1-gamma)*F(1,2)
append=gamma*(l*F(1,2)+1-l)+(1-gamma)*F(1,2)
assert (rewrite,append)==(F(7,8),F(11,16))
print(json.dumps(dict(markov_channel_entries=checks,finite_rewrite_mean=str(acc),
                      limiting_rewrite=str(rewrite),limiting_append_only=str(append)),indent=2,sort_keys=True))
