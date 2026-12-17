"""Rational certificates for the cross-question obstruction. No measured inputs."""
from fractions import Fraction as F
import itertools, json, math

def log_bounds(x,n=80):
    assert x>0
    t=(x-1)/(x+1)
    z=sum(2*t**(2*j+1)/(2*j+1) for j in range(n))
    err=2*abs(t)**(2*n+1)/((2*n+1)*(1-t*t))
    return z-err,z+err

def entropy(x):
    a,b=log_bounds(x)
    c,d=log_bounds(1-x)
    return -x*b-(1-x)*d,-x*a-(1-x)*c

def enclosure(x):
    return [math.floor(x[0]*10**9),math.ceil(x[1]*10**9)]

def constants():
    ln2=log_bounds(F(2))
    ln4=log_bounds(F(4))
    slope=(F(12,5)/ln4[1],F(12,5)/ln4[0])
    p=F(1,5)
    a=F(7,16)
    b=F(1,12)
    k=F(2,5)
    alpha=F(1,120)
    hp=entropy(p)
    def tangent(x):
        hx=entropy(x)
        vals=[4*x*(1-x)-4*p*(1-p)-s*(j-i)
              for s,i,j in itertools.product(slope,hp,hx)]
        return min(vals),max(vals)
    ha=entropy(a)
    values=[s*(l-h) for s,l,h in itertools.product(slope,ln2,ha)]
    bound={'alpha_imbalance':(min(values),max(values)),
           'small_p':tuple(a*v for v in tangent(b)),
           'large_p':tuple(a*v for v in tangent(k))}
    assert all(v[0]>alpha for v in bound.values())
    assert 4*a*b*b>alpha and 12*a*b*(1-b)>alpha
    assert a*(1-k)>F(1,4) and (1-a)*k<F(1,4)
    assert 4*p*(1-p)/16==F(1,25)
    assert alpha/4/16==F(1,7680)
    rate=(1-hp[1]/ln2[0],1-hp[0]/ln2[1])
    # A deterministic lexicographic greedy binary covering certificate.
    # One binomial term suffices. No giant codebook is materialized.
    J,m,r=100000,27807,20025
    assert F(m,J)<rate[0]
    hits=(1<<m)*math.comb(J,r)
    assert hits > J*(1<<J)
    e=(4*p*p+4*(1-2*p)*F(r,J))/16
    cut=F(1,25)+F(1,15360)
    assert e==F(3203,80000)<cut<F(1,25)+F(1,7680)
    assert e<F(2001,10000)**2 and F(2003,10000)**2 < F(1,25)+F(1,7680)
    assert (F(1,5)+F(2,8000))**2 < F(1,25)+F(1,7680)
    # For each of 16 tasks and three score correlations, two tails:
    # 96 exp(-16) < 1/90000 via exp(16) >= (1+16/16384)^16384.
    assert (1+F(16,16384))**16384 > 96*90000
    return dict(finite=dict(J=J,m=m,r=r,coverage_floor=hits>>J,upper_C=str(e),lower_F=str(F(1,25)+F(1,7680)),cut=str(cut)),scale=10**9,old_rate=enclosure(rate),slope=enclosure(slope),
                excess_gap_raw='1/7680',
                tangent_residuals={k:enclosure(v) for k,v in bound.items()})

SYMS=[(x,y,x*y) for x,y in itertools.product((-1,1),repeat=2)]
def tasks(spec):
    return [(u,v,k) for (u,v,n) in spec for k in (-1,1) for _ in range(n)]
A=tasks([(0,2,4),(1,2,4)])
B=tasks([(0,1,3),(1,0,3),(2,0,1),(2,1,1)])
def column(t):
    u,v,k=t
    return [2*x[u]+k*x[v] for x in SYMS]
def gram(ts):
    return [[sum((z:=column(t))[i]*z[j] for t in ts) for j in range(4)] for i in range(4)]
def graph(ts):
    edges=set()
    for t in ts:
        z=column(t)
        assert sorted(z)==[-3,-1,1,3]
        order=sorted(range(4),key=lambda x:z[x])
        edges.update(tuple(sorted(order[i:i+2])) for i in [0,2])
        f=[F(sum(r*v[k] for r,v in zip(z,SYMS)),16) for k in range(3)]
        assert f[t[0]]==F(1,2) and f[t[1]]==F(t[2],4)
    colors=[c for c in itertools.product((0,1),repeat=4)
            if all(c[i]!=c[j] for i,j in edges)]
    return dict(edges=sorted(edges),splits=colors)
def check():
    assert len(A)==len(B)==16 and gram(A)==gram(B)
    a,b=graph(A),graph(B)
    assert len(a['edges'])==4 and len(a['splits'])==2
    assert len(b['edges'])==6 and not b['splits']
    # Check equal aggregate blind gain for all integer combinations
    # of the four source symbols with counts up to four; the Gram
    # equality is the exact all-distributions identity.
    n=0
    for cnt in itertools.product(range(5),repeat=4):
        val=lambda ts:sum(sum(x*y for x,y in zip(cnt,column(t)))**2 for t in ts)
        assert val(A)==val(B)
        n+=1
    return dict(unnormalized_gram=gram(A),compatible=a,incompatible=b,weight_vectors=n,
                checked_correlations=3*(len(A)+len(B)))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    print(json.dumps(dict(scope='SYMBOLIC_AND_RATIONAL_ONLY',constants=constants(),
                          experiment=check()),sort_keys=True,indent=2))
