"""A self-contained rational-only proof for label w. No imports from solver code."""
from fractions import Fraction as F
from pathlib import Path
import json
home=Path(__file__).resolve().parent
p=json.loads((home/'freeze/input.json').read_text())
q=[F(t,20) for t in p['target_conditional_weights']['w']]
def log_up(x):
    # log x=2(y+y^3/3+...), y=(x-1)/(x+1). For negative y the tail is negative.
    y=(x-1)/(x+1)
    return 2*y+2*max(F(0),y)**3/(3*(1-y*y))
lo,hi=map(F,p['cost_endpoints'])
upper={};caps=dict(zip('ABCD',[2735,1251,21173,5766]))
b=p['bernoulli_one']
for j in 'ABCD':
    r=[F(t,b[j]['den']) for t in b[j]['base']]
    mean=sum(u*v for u,v in zip(q,r))
    bound=sum(u*(v*log_up(v/mean)+(1-v)*log_up((1-v)/(1-mean))) for u,v in zip(q,r))
    assert bound<F(caps[j],10**6)
    upper[j]=bound
cap=F(sum(caps.values()),10**6)
assert sum(upper.values())<cap<lo
# In I, every transcript is a function of the full vector. Conditional independence
# and entropy subadditivity bound its information by the sum above.
# In H and R, calculate the probability of equal first two letters for each t.
e=[]
for t in range(3):
    x=F()
    for sign in [-1,1]:
        a,z=[F(b[j]['base'][t]+sign*b[j]['shift'][t],b[j]['den']) for j in 'AB']
        x+=(a*z+(1-a)*(1-z))/2
    e.append(x)
assert e==[F(43,50),F(7,50),F(7,40)]
m=sum(y*z for y,z in zip(q,e))
# d''(p||m)=1/[p(1-p)]>=4 and d(m||m)=d'(m||m)=0.
pair_lower=2*sum(y*(z-m)**2 for y,z in zip(q,e))
assert pair_lower==F(1466979,8000000) and pair_lower>2*hi
out=dict(label='w',prior=q,single_upper=upper,total_upper=sum(upper.values()),cap=cap,
    I_forced_net_strictly_below=cap-lo,e=e,e_bar=m,H_R_pair_lower=pair_lower,
    H_R_pair_net_at_least=pair_lower-2*hi)
(home/'results/rational.json').write_text(json.dumps(out,default=str,indent=2)+'\n')
print('I: Q <',cap-lo,'; H and R: Q >=',pair_lower-2*hi)
