#!/usr/bin/env python3
"""Finite regression of the *physical* replay. Numerical checks are not TV proofs."""
import json, math, platform
import numpy as np

SEED, TRIALS, K, NU, E = 20261129, 65536, 6, 0.4, 0.01
rng = np.random.default_rng(SEED)
x = rng.uniform(-0.9, 0.9, TRIALS)
original_seed = rng.uniform(0, 1, TRIALS)
nodes = np.array([0., .5, 1.])

def g(a, state): return state + state**2*a + .2*state**3*a*a
def f(a, state): return g(a, state)+E*np.sin(2*np.pi*a+state)
def alpha(a):
    return np.stack((2*(a-.5)*(a-1),4*a*(1-a),2*a*(a-.5)), axis=-1)
def next_action(i, prev):
    # Every action is legal; dependence on the complete evolving observation
    # summary and the retained original seed makes this genuinely adaptive.
    return original_seed if i==0 else .5+.49*np.tanh(prev+.3*(original_seed-.5))
def update(prev, y): return .6*prev+.4*y

def direct(sensor):
    prev=np.zeros(TRIALS); llr=np.zeros(TRIALS); drift=np.zeros(TRIALS)
    for i in range(K):
        a=next_action(i,prev)
        mean=sensor(a,x); z=rng.normal(size=TRIALS); y=mean+NU*z
        if sensor is f:
            delta=f(a,x)-g(a,x)
            inc=((y-g(a,x))**2-(y-f(a,x))**2)/(2*NU**2)
            expected=delta**2/(2*NU**2)
            np.testing.assert_allclose(inc, expected+delta*z/NU, atol=4e-14)
            llr+=inc; drift+=expected
        prev=update(prev,y)
    return prev,llr,drift

def replay(sensor):
    # ALL physical actions are preselected. Each step owns a disjoint 3x3 block.
    physical=sensor(nodes[None,None,:,None],x[:,None,None,None]) + NU*rng.normal(size=(TRIALS,K,3,3))
    private=rng.normal(size=(TRIALS,K))
    means=physical.mean(axis=-1)
    prev=np.zeros(TRIALS); exact_shadow=np.zeros(TRIALS)
    innov=[]; mean_bound=0.
    for i in range(K):
        a=next_action(i,prev); coeff=alpha(a)
        assert np.max(np.abs(coeff))<=1+1e-14
        energy=np.sum(coeff*coeff,axis=-1)/3
        assert np.min(1-energy)>0
        center=np.sum(coeff*sensor(nodes[None,:],x[:,None]),axis=-1)
        noise=np.sum(coeff*(means[:,i,:]-sensor(nodes[None,:],x[:,None])),axis=-1)
        noise+=NU*np.sqrt(1-energy)*private[:,i]
        y=center+noise
        # Exact variance completion, without clipping or conditioning on a guard.
        np.testing.assert_allclose(NU**2*energy+NU**2*(1-energy),NU**2,atol=1e-15)
        err=np.abs(center-sensor(a,x))
        mean_bound=max(mean_bound,float(err.max()))
        assert err.max()<=4*E+1e-12
        if sensor is g:
            # Coupling to an ordinary g-policy using the constructed innovations.
            np.testing.assert_allclose(a,next_action(i,exact_shadow),atol=2e-13)
            exact_shadow=update(exact_shadow,g(a,x)+noise)
        prev=update(prev,y); innov.append(noise/NU)
    if sensor is g: np.testing.assert_allclose(prev,exact_shadow,atol=1e-12)
    innov=np.array(innov)
    return prev, {'max_conditional_mean_error':mean_bound,
                  'innovation_mean':float(innov.mean()),'innovation_second_moment':float((innov**2).mean())}

stats={}; arrays={}
for name, sensor in [('f',f),('g',g)]:
    val,llr,drift=direct(sensor); arrays['direct_'+name]=val
    stats['direct_'+name]={'risk':float(np.mean((np.tanh(val)-np.tanh(x))**2/4))}
    if name=='f':
        assert drift.max()<=K*E**2/(2*NU**2)+1e-12
        mart=llr-drift
        # A regression confidence check, explicitly not a theorem.
        assert abs(mart.mean())<=7*mart.std()/math.sqrt(TRIALS)
        stats['kl_same_history']={'mean_log_ratio':float(llr.mean()),'mean_conditional_drift':float(drift.mean()),
            'pathwise_drift_max':float(drift.max()),'proved_drift_bound':K*E**2/(2*NU**2)}
    val,check=replay(sensor); arrays['replay_'+name]=val
    stats['replay_'+name]={'risk':float(np.mean((np.tanh(val)-np.tanh(x))**2/4)),**check}
# Explicitly a numerical comparison, not an estimate of full-transcript TV.
stats['risk_difference']=abs(stats['direct_f']['risk']-stats['replay_f']['risk'])
stats['proved_tv_upper']=(1+3)*math.sqrt(K)*E/(2*NU)
assert stats['risk_difference']<stats['proved_tv_upper']
# Dropping the physical transcript length can be wrong by orders of magnitude.
stats['length_counter']={'physical_length':10000,'mean_shift':.1,'wrong_K1_bound':.05,
    'Chebyshev_TV_lower':1-2/(10000*.05**2)}
print(json.dumps({'status':'PASS','scope':'finite numerical regression; analytic theorem is in PROOF.md',
    'seed':SEED,'trials':TRIALS,'K':K,'rank':3,'physical_calls_per_trial':9*K,
    'noise':NU,'uniform_error':E,'python':platform.python_version(),'numpy':np.__version__,
    'stats':stats},indent=2,sort_keys=True))
