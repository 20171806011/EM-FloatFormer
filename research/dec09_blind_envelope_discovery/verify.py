"""Exact blind envelope audit; no RF files, model calls or fitted noise."""
from fractions import Fraction as F
from itertools import product
from math import comb,prod

def mass(n,k,p):
    if not 0<=k<=n: return F(0)
    return comb(n,k)*p**k*(1-p)**(n-k)

def presence(n,p,q,alpha):
    """Exact Neyman-Pearson selection using the count distributions."""
    null=F(0)
    power=F(0)
    for k in range(n,-1,-1):
        m=mass(n,k,p)
        z=q*mass(n-1,k-1,p)+(1-q)*mass(n-1,k,p)
        if null+m>=alpha:
            tie=(alpha-null)/m
            return (k,tie,power+tie*z,null)
        null+=m
        power+=z
    raise AssertionError("unreachable")

def offline_enum(n,p,q,alpha,localized):
    """Independent pattern-level LP: allowed action masses are consumed by
    descending advantage per unit of null alarm, with ties fractional."""
    atoms=[]
    for x in product((0,1),repeat=n):
        P0=prod(p if z else 1-p for z in x)
        Li=[(q/p if z else (1-q)/(1-p)) for z in x]
        v=(max(Li) if localized else sum(Li))/n
        atoms.append((v,P0))
    power=F(0); remaining=alpha
    for v,m in sorted(atoms,reverse=True):
        take=min(remaining,m)
        power+=v*take
        remaining-=take
        if not remaining:return power

def online(n,p,q,alpha):
    survival=F(1)
    powers=[]; rates=[]
    for i in range(n):
        hazard=alpha/(n*p*survival)
        assert 0<=hazard<=1
        false=survival*p*hazard
        powers.append(survival*q*hazard)
        rates.append(false)
        survival-=false
        assert survival==1-F(i+1,n)*alpha
    assert sum(rates)==alpha
    assert set(powers)=={q*alpha/(n*p)}
    return powers[0]

def main():
    p=alpha=F(1,100);q=F(9,10);n=100
    assert online(n,p,q,alpha)==F(9,1000)
    c,tie,pow0,base=presence(n,p,q,alpha)
    assert c==4 and F(1,25)<pow0<F(1,20)
    print(f'100 slots: per-record false budget {alpha}; known-time {q}; exact blind time-localization optimum {online(n,p,q,alpha)}.')
    print(f'Presence only: alarm on count greater than {c}, randomize at {c} with probability {float(tie):.12f}; optimum {float(pow0):.12f}.')
    print(f'Null strict count tail at this cutoff = {float(base):.12f}; the tie uses the rest of the false budget exactly.')
    tests=0
    for n0 in range(1,11):
        for p0,q0,a0 in ((F(1,10),F(4,5),F(1,10)),(F(1,4),F(2,3),F(1,20)),(F(1,7),F(3,4),F(1,7))):
            local=offline_enum(n0,p0,q0,a0,True)
            assert local==online(n0,p0,q0,a0)
            assert offline_enum(n0,p0,q0,a0,False)==presence(n0,p0,q0,a0)[2]
            tests+=1
    print(f'{tests} exact small pattern-LP comparisons validate both count optimality and scheduled causal optimal localization.')
    p_rare=F(1,10000)
    close=q*(1-p_rare)**99
    assert n*p_rare==alpha and close>=q*(1-alpha)
    print(f'Rare marker closure (same n, α, q): p=1/10000, causal first-hit worst exact-localization {float(close):.12f}.')

if __name__=="__main__":main()
