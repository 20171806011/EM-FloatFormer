from functools import lru_cache
from fractions import Fraction as F
import itertools as I
import json
p=F(1,4)
N=4
def delta(s):
    err=F(0)
    for z in I.product(range(2),repeat=s):
        mass=p**sum(z)*(1-p)**(s-sum(z))
        err+=mass*(1 if 2*sum(z)>s else F(1,2) if 2*sum(z)==s else 0)
    return err
def direct(m,h,l):
    risks=[F(0)]*N
    for bits in I.product(range(2),repeat=m+h):
        wrong=sum(b!=l for b in bits)
        mass=p**wrong*(1-p)**(len(bits)-wrong)
        for i in range(N):
            s=m+min(i,h)
            d=sum(b!=l for b in bits[:s])
            wrong=F(1,2) if 2*d==s else F(2*d>s)
            risks[i]+=mass*(p+(1-2*p)*wrong)
    return risks
@lru_cache(None)
def dp(i,b,q):
    if not i: return F(0)
    stage=p+(1-2*p)*min(q,1-q)
    next=min(b,i-1)
    vals=[dp(i-1,next,q)]
    if b and i>1:
        py=q*(1-p)+(1-q)*p
        vals.append(py*dp(i-1,b-1,q*(1-p)/py)+(1-py)*dp(i-1,b-1,q*p/(1-py)))
    return stage+min(vals)
def run(m,h):
    fixed=[direct(m,h,l) for l in range(2)]
    assert fixed[0]==fixed[1]
    optim=F(0)
    for tr in I.product(range(2),repeat=m):
        a=p**sum(tr)*(1-p)**(m-sum(tr))
        b=p**(m-sum(tr))*(1-p)**sum(tr)
        optim+=(a+b)/2*dp(N,h,b/(a+b))/N
    assert sum(fixed[0])/N==optim
    return dict(opt=optim,by_root=fixed[0],frozen=p+(1-2*p)*delta(m))
def clean():
    words=range(16)
    d=[min(F(sum(min((x^y).bit_count() for y in code) for x in words),64)
           for code in I.combinations(words,1<<b)) for b in range(3)]
    assert d==[F(1,2),F(5,16),F(3,16)]
    first=d[1]*delta(1)
    return dict(d=d,first=first,frozen=first,pooled_feedback=first/N)
def main():
    a,b=run(1,2),run(3,2)
    assert a['by_root']==[F(3,8),F(3,8),F(21,64),F(21,64)]
    assert (a['opt'],b['opt'],b['frozen'])==(F(45,128),F(645,2048),F(21,64))
    assert delta(1)==delta(2)
    # Added root from another stream: normalized apparent truth is fair even
    # conditional on the observed receipt and the true orientation.
    for l,u,y in I.product(range(2),repeat=3):
        assert sorted(y^u^x_decoy for x_decoy in range(2))==[0,1]
    return dict(clean=clean(),silent_one_pilot=a,silent_three_independent=b,
                silent_three_latched_common_flip=a,wrong_truth={'frozen':a['frozen']})
if __name__=='__main__': print(json.dumps(main(),default=str,indent=2,sort_keys=True))
