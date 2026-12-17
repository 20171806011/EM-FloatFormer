from fractions import Fraction as F
from itertools import product
import json

def sched(m,T,S):
    return [max(0,min(m,S-m*t)) for t in range(T)]
def risk(m,b,p):
    return sum(p*(1-p)**i*(1-F(2)**(k-m)) for i,k in enumerate(b))
m,T=4,5;p=F(1,4)
possible=list(product(range(m+1),repeat=T))
# Independent exhaustive search: includes increasing/non-causal capacity
# reallocations, generous to the converse.
best={}
for x in possible:
    cost=sum(x);z=risk(m,x,p);best[cost]=min(best.get(cost,F(1)),z)
for S in range(m*T+1):
    assert min(best[i] for i in range(S+1))==risk(m,sched(m,T,S),p)
b=sched(m,T,10)
assert b==[4,4,2,0,0]
a=F(1,2);N=1
total=F(0)
# Direct whole-word replay with independent word, pre-validation and first request.
for Y,witness,t in product(range(1<<m),range(2),range(T+1)):
    p0=(a if witness else 1-a)/2**m
    p0*=p*(1-p)**t if t<T else (1-p)**T
    if witness or t==T: continue
    prefix_mask=(1<<m)-(1<<(m-b[t]))
    z=Y & prefix_mask
    total+=p0*(z!=Y)
r0=risk(m,b,p);r4=risk(m,sched(m,T,14),p)
assert total==(1-a)*r0
threshold=1-r4/r0
assert F(1,4)<threshold<F(1,2)
for bb in range(m+1):
    assert F(2)**(bb-m)<=F(2)**(-m)+(1-F(2)**(-m))*bb/m
print(json.dumps({'archive_round_caps':b,'all_fixed_cap_schedules_checked':len(possible),
   'worst_stable_risk':str(total),'one_more_independent_validation_risk':str(total/2),
   'four_more_bit_ticks_risk':str(r4/2),'validation_probability_threshold':str(threshold),
   'validation_probability_threshold_decimal':round(float(threshold),10),
   'word_validation_request_histories':2**m*2*(T+1),
   'arbitrary_hidden_future_switch_deterministic_full_bit_ticks_required':m*T},indent=2))
