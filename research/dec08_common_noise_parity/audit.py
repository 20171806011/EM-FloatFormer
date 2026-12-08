from fractions import Fraction
from itertools import combinations, product
import json

cols=[0,1,2,4,8,15]
def parity(x,q):
    return (x&q).bit_count()%2

def syn(q):
    out=0
    for i,c in enumerate(cols):
        if (q>>i)&1:
            out ^= c
    return out

def recode(x):
    return x&1,parity(x,62)

pairs={}
for i,j in combinations(range(6),2):
    s=cols[i]^cols[j]
    assert s!=0 and s not in pairs
    pairs[s]=(i,j)
assert len(pairs)==15
checks=0
for x,q,e in product(range(64),range(64),range(2)):
    s=syn(q)
    correction=0
    observed_parity=0
    if s:
        i,j=pairs[s]
        correction=(1<<i)|(1<<j)
        observed_parity=(((x>>i)&1)^e)^(((x>>j)&1)^e)
    m=q^correction
    assert m in (0,1,62,63)
    a,b=recode(x)
    assert ((a if m&1 else 0)^(b if m&62 else 0)^observed_parity)==parity(x,q)
    checks+=1

def binary_dp(x0,x1,n,t,m0,m1,p):
    if t==0:
        return min(m0,m1)
    a,b=p.denominator-p.numerator,p.numerator
    return min(
        sum(binary_dp(x0,x1,n,t-1,
            m0*(a if y==(x0>>i)&1 else b),
            m1*(a if y==(x1>>i)&1 else b),p) for y in (0,1))
        for i in range(n))

dp_checks=0
for n in range(1,5):
    for x0,x1 in combinations(range(1<<n),2):
        for p in map(Fraction,('1/10','1/4','1/3','1/2')):
            for k in (1,2):
                v=binary_dp(x0,x1,n,k,1,1,p)
                assert Fraction(v,2*p.denominator**k)==p
                dp_checks+=1

p,w=Fraction(1,10),Fraction(1,5)
laws=[]
for rho in (Fraction(0),w,Fraction(1)):
    den=1000
    tbl={ (u,v): (1-rho)*(p if u else 1-p)*(u==v) +
        rho*(p if u else 1-p)*(p if v else 1-p) for u,v in product((0,1),repeat=2)}
    assert sum(tbl.values())==1
    assert tbl[1,0]+tbl[1,1]==tbl[0,1]+tbl[1,1]==p
    diff=tbl[1,0]+tbl[0,1]
    assert diff==rho*2*p*(1-p)
    laws.append({'independent_mix':str(rho),'marginal_flip':str(p),
                'pair_quotient_error':str(diff),'weights_per_1000':{str(k):int(v*den) for k,v in tbl.items()}})
print(json.dumps(dict(masks=64,shared_noise_decoder_cases=checks,noise_testing_DP_cases=dp_checks,laws=laws),indent=2))
