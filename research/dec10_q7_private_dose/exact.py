"""Exact finite laws computed from primitive, independent Bernoulli factors."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json

S=(-1,1)
ROLES=((1,1),(1,-1),(0,1),(0,-1))

def rates(theta):
    return (Q(5,8)-3*theta/2,Q(1,8)+theta/2,-Q(1,8)+3*theta/2,Q(3,8)-theta/2)

def pmf_flip(sign,p):
    return p if sign==-1 else 1-p

def triple(theta,eta,xi):
    acc=Counter({k:Q(0) for k in product(S,repeat=3)})
    ps=rates(theta)
    for (copy,delta),h in zip(ROLES,ps):
        for s,e0,ech,ez in product(S,repeat=4):
            t=s*delta
            x=s*e0
            y=x if copy else t*ech
            w=t*ez
            acc[x,y,w]+=h*pmf_flip(e0,Q(1,4))*pmf_flip(ech,eta)*pmf_flip(ez,xi)/2
    assert min(acc.values())>=0 and sum(acc.values())==1
    return dict(acc)

def collapse(table):
    acc=Counter()
    for (x,y,z),v in table.items():
        acc[x*y,x*z]+=v
    return dict(acc)

def ef(theta,eta,xi):
    return (1-xi)*eta*theta+xi*(1-eta)/4, xi*eta*theta+(1-xi)*(1-eta)/4

def observe(theta,eta,xi,rho):
    return {(j,*signs): mass*(rho if j else 1-rho)
            for j in (False,True)
            for signs,mass in triple(theta,eta if j else Q(0),xi).items()}

def chi(p,q):
    assert set(p)==set(q)
    assert all(q[k]>0 or p[k]==0 for k in q)
    return sum((p[k]-q[k])**2/q[k] for k in q if q[k]>0)

def common_noise(law,eta):
    x=Counter({k:Q(0) for k in law})
    for (i,y,z),v in law.items():
        x[i,y,z]+=(1-eta)*v
        x[i,-y,z]+=eta*v
    return dict(x)

def dose(eta,xi):
    return eta*eta/(eta+xi) if eta else Q(0)

def verify():
    ts=(Q(1,8),Q(3,16),Q(1,4),Q(5,16),Q(3,8))
    es=tuple(Q(1,2**r) for r in range(1,9))
    zs=(Q(0),)+es
    rho=(Q(1,16),Q(1,3),Q(1))
    prob_n=0; variance_n=0; shared_noise_n=0; transfer_n=0
    for theta,xi in product(ts,zs):
        n0=triple(theta,Q(0),xi)
        assert n0==triple(Q(1,4),Q(0),xi)
        for eta in es:
            altered=common_noise(n0,eta)
            assert altered==common_noise(triple(Q(1,4),Q(0),xi),eta)
            shared_noise_n+=1
            t=triple(theta,eta,xi)
            e,f=ef(theta,eta,xi)
            assert collapse(t)=={(-1,1):e,(-1,-1):f,(1,1):Q(1,2)-e,(1,-1):Q(1,2)-f}
            assert t!=altered
            prob_n+=1
            for r in rho:
                p=r*e
                variance=p*(1-p)/(r*(1-xi)*eta)**2
                assert (p/r-xi*(1-eta)/4)/((1-xi)*eta)==theta
                assert variance<=Q(3,2)*(eta+xi)/(r*eta**2)
                variance_n+=1
    for t0,t1,xi,eta in product(ts,ts,zs,es):
        p,q=triple(t1,eta,xi),triple(t0,eta,xi)
        e,f=ef(t0,eta,xi)
        h=(eta*(t1-t0))**2*((1-xi)**2*(1/e+1/(Q(1,2)-e))+xi**2*(1/f+1/(Q(1,2)-f)))
        assert chi(p,q)==h
        assert h<=25*dose(eta,xi)*(t1-t0)**2
        for r in rho:
            assert chi(observe(t1,eta,xi,r),observe(t0,eta,xi,r))==r*h
            transfer_n+=1
    budget_n=0
    allocation_examples=[]
    for xi in zs:
        for d,cap in product(es,es):
            if d>cap:continue
            assert dose(d,xi)<=d*cap/(cap+xi)
            budget_n+=1
        a=Q(1,64); c=Q(1,2)
        spread=32*dose(a,xi); concentrated=dose(c,xi)
        assert spread<=concentrated
        if xi in (Q(0),Q(1,16),Q(1,2)):
            allocation_examples.append({'xi':str(xi),'budget':'1/2','32_at_1/64':str(spread),
                                         '1_at_1/2':str(concentrated),'information_ratio':str(concentrated/spread)})
    result={'exact_event_law_checks':prob_n,'pointwise_variance_checks':variance_n,
            'complete_trial_random_assignment_chi_checks':transfer_n,'uniform_postprocessing_alias_checks':shared_noise_n,
            'peak_dose_inequality_checks':budget_n,'same_expected_noise_budget_examples':allocation_examples,
            'scope':'exact synthetic probabilities, no physical data'}
    print(json.dumps(result,sort_keys=True))

if __name__=='__main__': verify()
