"""Standard-library rational checks for AUDIT.md. No private or physical data."""
from fractions import Fraction as F
from itertools import product
from math import comb
import json

def binomial_tail(n,k,p):
    a,b=p.numerator,p.denominator
    return F(sum(comb(n,i)*a**i*(b-a)**(n-i) for i in range(k,n+1)),b**n)

def hamming():
    n=512;k=162;rg=F(1,100);rb=rg+F(1,4)*(1-2*rg)
    a,b=F(1,4),F(1,2)
    fp=binomial_tail(n,k,a+b*rg)
    power=binomial_tail(n,k,a+b*rb)
    bad=(power*sum((1-fp)**j for j in range(14))+(1-fp)**14)/16
    blind=rg+(rb-rg)/16
    noisy=rg+(rb-rg)*bad
    exposed=rg+(rb-rg)*F(15,16)
    assert blind==F(81,3200) and exposed==F(767,3200)
    assert blind<F(35,1000)<F('.22')<noisy<exposed
    return dict(binomial_N=n,cutoff=k,false_trigger=float(fp),power=float(power),selected_bad=float(bad),
                blind=float(blind),noisy=float(noisy),exposed=float(exposed))

def support(a,b):
    mu=a+b/2
    if b==0:return F(0),[F(0),F(0)]
    return b*b/(mu*(1-mu)),[-b/(1-mu),b/mu]
def meter():
    n=0
    for a,b,rho,r in product([F(0),F(1,10),F(1,2),F(1)], [F(0),F(1,80),F(1,3),F(1,2),F(1)], [F(0),F(1,7),F(2,3),F(1)], [F(0),F(1,9),F(1,2),F(1)]):
        if a+b>1:continue
        p=a+b*rho;j,v=support(a,b)
        z=[x-j*(r-F(1,2)) for x in v]
        mean=(1-p)*z[0]+p*z[1]
        sec=(1-p)*z[0]**2+p*z[1]**2
        assert max(map(abs,z))<=4 and mean==j*(rho-r)
        assert sec-mean**2<=2*j and sec<=6*j
        n+=1
    return n

def predictive():
    # Vary the actual risk arbitrarily from step to step. No clairvoyant use of z_t.
    periods=[(F(0),F(1)),(F(1,4),F(1,2)),(F(1,2),F(0)),(F(0),F(1,3)),(F(1,3),F(1,3)),(F(1,8),F(3,4))]
    r=F(2,5);lam=F(1,9)
    checked=truncs=0
    for eta in [F(1,100),F(1,10),F(1,4)]:
        for risks in product([F(1,5),F(7,8)],repeat=len(periods)):
            true=est=prob=F(0)
            for ys in product([0,1],repeat=len(periods)):
                potential=eta;unspent=pathprob=F(1);pathgain=pathest=F(0)
                for (a,b),rho,y in zip(periods,risks,ys):
                    j,v=support(a,b)
                    w=min(unspent,j*potential)
                    if 0<w<j*potential:truncs+=1
                    unspent-=w
                    pathgain+=w*(rho-r)
                    p=a+b*rho;pathprob*=p if y else 1-p
                    D=v[y]-j*(r-F(1,2))
                    if j:pathest+=w*D/j
                    potential*=1+lam*D
                assert pathest>=-eta/lam and 0<=unspent<=1
                true+=pathprob*pathgain;est+=pathprob*pathest;prob+=pathprob
                checked+=1
            assert prob==1 and true==est and true>=-eta/lam
    assert truncs>0
    return dict(path_pairs=checked,truncated=truncs)

if __name__=='__main__':
    print(json.dumps(dict(witness=hamming(),scores=meter(),predictable=predictive()),indent=2))
