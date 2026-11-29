#!/usr/bin/env python3
"""Representable fixed-source experiment + logarithmic all-scale noise audit.
Neither floating experiment is substituted for the written smoothness/miss proofs.
"""
import json,math
import numpy as np
rng=np.random.default_rng(2026112907)

def profile(u):
    z=(4/3)*(1-u*u); out=np.zeros_like(z); out[z>=1]=1
    mask=(z>0)&(z<1)
    out[mask]=np.exp(-np.logaddexp(0,1/z[mask]-1/(1-z[mask])))
    return out
rows=[]
for m in [1,2]:
    eta=1/32; n=200000; H0=1/16
    a_eta=(eta/128)**m; L=math.log(32/eta); nu=a_eta/(16*math.sqrt(L))
    assert np.finfo(float).eps/nu<1e-5 # avoid pretending unresolvable subtraction works
    x=rng.uniform(.25,.75,n); h=rng.uniform(0,H0,n)
    sign=rng.choice([-1.,1.],n); mag=rng.uniform(.5,1,n); b=sign*mag
    first=x+nu*rng.normal(size=n); action=np.clip(first,0,1)
    second=x+b*h**m*profile((action-x)/h)+nu*rng.normal(size=n)
    patch=np.where(second-first>=0,1.,-1.)
    loss=(patch-sign)**2/4
    bound=(eta/2+eta**2/64)/4
    assert loss.mean()<=bound+8*loss.std()/math.sqrt(n)
    # Fixed two-point design, strengthened only AFTER sampling by free x,h,|b|.
    actions=np.array([.375,.625]); shape=profile((actions[None,:]-x[:,None])/h[:,None])
    known_amp=mag[:,None]*h[:,None]**m*shape
    reads=x[:,None]+sign[:,None]*known_amp+nu*rng.normal(size=(n,2))
    posterior=np.tanh(np.sum(known_amp*(reads-x[:,None]),axis=1)/nu**2)
    pre=(posterior-sign)**2/4; miss=np.all(shape==0,axis=1)
    np.testing.assert_array_equal(pre[miss],np.full(miss.sum(),.25))
    rows.append({'m':m,'joint_smoothness_s':m-1,'eta':eta,'nu':nu,'trials':n,
        'adaptive_calls':2,'preselected_calls':2,'adaptive_normalized_risk':float(loss.mean()),
        'written_adaptive_upper':bound,'preselected_free_location_width_magnitude_risk':float(pre.mean()),
        'miss_fraction':float(miss.mean()),'subtraction_roundoff_to_noise_ratio':np.finfo(float).eps/nu,
        'scope':'representable finite-source functional test; asymptotic floor audited separately below'})
audit=[]
for m in [1,2,5,12]:
    log_eta=min(-math.log(64),-math.log(32)-m*math.log(128))-2
    eta=math.exp(log_eta); L=math.log(32)-log_eta
    log_nu=m*(log_eta-math.log(128))-math.log(16)-.5*math.log(L)
    log_floor=(m+2)*log_eta
    assert eta<=1/32 and log_eta<=-math.log(16)-m*math.log(128)
    assert log_nu>=log_floor
    audit.append({'m':m,'log_eta':log_eta,'log_nu':log_nu,'log_eta_power_m_plus_2':log_floor,
        'scope':'analytic log-budget audit; no floating waveform simulation at this tiny noise'})
print(json.dumps({'status':'PASS','seed':2026112907,'full_source_regressions':rows,
    'polynomial_floor_audits':audit,'unbounded_loss_counter':{'TV_formula':'e','same_fixed_loss':'max(x,0)',
    'expectation_gap':1,'scope':'two-atom arithmetic and written measure construction, not a sensing lower'}},indent=2))
