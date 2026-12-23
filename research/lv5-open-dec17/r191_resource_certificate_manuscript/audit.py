from fractions import Fraction as F
from itertools import product
import json
c=F(1,8)
cost=lambda h,a:c+(F(1,2) if h==a else 0)
locks=[{a for a in range(3) if cost(h,a)==c} for h in range(3)]
assert all(locks[i]&locks[j] for i in range(3) for j in range(i)) and not set.intersection(*locks)
zero=min(sum(cost(h,a) for h in range(3))/3 for a in range(3))
assert zero==F(7,24)
c6=[(x,x,y,y,z,z) for x,y,z in product(range(3),repeat=3)]
n=0
for H in product(range(3),repeat=6):
    ordinal=next(i for i,A in enumerate(c6) if all(a!=h for a,h in zip(A,H)))
    cold=[ordinal>>j&1 for j in range(5)]
    a=c6[sum(v<<j for j,v in enumerate(cold))]
    for k in range(6):
        assert a[k]!=H[k]
        n+=1
assert n==4374
options=list(product(range(3),repeat=2))
assert all(any(not any(all(i!=j for i,j in zip(t,H)) for t in (s,v))
               for H in options) for s,v in product(options,repeat=2))
known=matched=decoy=total=0
for w in product(range(3),repeat=4):
    p=[min((0,1),key=lambda u:sum(z==u for z in w[i:i+2])) for i in (0,2)]
    for i,wrong,erase in product(range(4),range(3),range(2)):
        h=w[i]
        chosen=p[i//2]
        known+=chosen==h
        matched+=(chosen if erase else int(h==0))==h
        decoy+=(chosen if erase else int(wrong==0))==h
        total+=1
assert [F(x,total) for x in (known,matched,decoy)]==[F(1,9),F(1,18),F(2,9)]
def release(t,p,j):
    return sum(p**sum(w)*(1-p)**(t-sum(w)) for w in product(range(2),repeat=t) if sum(w)<=j)
a,b=F(1,4),F(3,4)
r=release(2,a,0);u=release(2,b,0)
assert r==F(9,16) and u==F(1,16)
assert all(release(t,b,j)>=F(7,15)*release(t,a,j)-F(t,10) for t in range(3) for j in range(-1,t+1))
W=[F(1,20),F(3,20),F(4,5)]
rr=sum(w*release(t,a,j) for t,(w,j) in enumerate(zip(W,[-1,0,0])))
ff=sum(w*release(t,b,j) for t,(w,j) in enumerate(zip(W,[-1,0,0])))
assert rr==r and ff==F(7,80) and sum(t*w for t,w in enumerate(W))==1+(1-a)
print(json.dumps(dict(full_one_lane=str(c),erased_one_lane=str(zero),six_lane_accesses=n,
 archived_labels=27,cold_bits=5,auxiliary_bad_action=list(map(str,[F(known,total),F(matched,total),F(decoy,total)])),
 stable_release=str(r),stable_expected_checks=str(1+(1-a)),unsafe_fixed=str(ff),unsafe_adaptive=str(u)),indent=2))
