#!/usr/bin/env python3
"""Boundary, explicit-rank, and all-scale budget regressions; no fitted ranks."""
import itertools, json, math
import numpy as np
rng=np.random.default_rng(20261130)
results=[]
for p,n,s in [(1,3,4),(2,3,5),(3,2,5)]:
    vertices=np.array(list(itertools.product(range(n+1),repeat=p)))/n
    actions=[np.zeros(p),np.ones(p)]+[np.array(a,dtype=float) for a in itertools.product([0,1],repeat=p)]
    actions+=list(rng.uniform(0,1,(120,p)))
    worst=0.; partition=0.
    for a in actions:
        w=np.prod(np.maximum(1-n*np.abs(vertices-a),0),axis=1)
        partition=max(partition,abs(float(w.sum())-1))
        assert np.min(w)>=0 and abs(w.sum()-1)<2e-14
        for state in rng.uniform(-1,1,(20,p)):
            offset=(a-vertices)@state
            T=np.exp(vertices@state)*sum(offset**k/math.factorial(k) for k in range(s))
            error=abs(float(w@T)-math.exp(float(a@state)))
            worst=max(worst,error)
            assert error<=math.exp(p)*p**s/n**s+1e-12
    results.append({'p':p,'mesh_n':n,'order_s':s,'explicit_coordinate_count':s**p*(n+1)**p,
        'bound_D_n_power':(2*s)**p*n**p,'max_error':worst,'proved_error_upper':math.exp(p)*p**s/n**s,
        'partition_max_roundoff':partition})
budgets=[]
# B for f(a,x)=exp(a dot x); all derivative suprema <=exp(p).
for p,C,c,rho in [(1,2,1,1),(2,3,2,.7),(3,1,1,.5)]:
    gamma=C/2+c; theta=rho/(2*p)
    q=1+math.ceil((gamma+1)/theta); s=p+q
    D=(2*s)**p; B=max(1,math.exp(p)*p**s); H=max(1,2*D*B)
    for eta in [1/4,.071,1e-3,1e-9,1e-27]:
        t=-math.log(eta); n=math.ceil(H*math.exp(theta*t))
        log_tv=math.log(D)+math.log(B)+gamma*t-q*math.log(n)
        log_allowed=math.log(eta/2)
        log_overhead=2*math.log(D)+2*p*math.log(n)
        log_limit=2*math.log(D)+2*p*math.log(2*H)+rho*t
        assert log_tv<=log_allowed+1e-10
        assert log_overhead<=log_limit+1e-10
        budgets.append({'p':p,'C':C,'c':c,'rho':rho,'eta':eta,'fixed_order_s':s,
            'log_TV_bound':log_tv,'log_half_risk':log_allowed,
            'log_physical_overhead_bound':log_overhead,'log_theorem_budget':log_limit})
print(json.dumps({'status':'PASS','scope':'finite regressions, not universal proof',
    'approximation':results,'all_scale_budget_samples':budgets},indent=2,sort_keys=True))
