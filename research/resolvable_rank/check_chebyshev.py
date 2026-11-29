#!/usr/bin/env python3
"""Actual Chebyshev-node replay; finite checks do not substitute for Fourier proofs."""
import json,math
import numpy as np
rng=np.random.default_rng(2026112911)
checks=[]
for d in [1,2,3,4,7,16,32]:
    theta_j=(np.arange(d)+.5)*np.pi/d
    theta=np.r_[0.,np.pi,np.linspace(0,np.pi,511),rng.uniform(0,np.pi,200)]
    k=np.arange(1,d)
    U=np.cos(theta[:,None]*k[None,:]); V=np.cos(k[:,None]*theta_j[None,:])
    weights=(1+2*U@V)/d
    energy=np.sum(weights**2,axis=1)
    identity=(1+2*np.sum(U**2,axis=1))/d
    np.testing.assert_allclose(energy,identity,atol=3e-13)
    assert energy.max()<=2-1/d+3e-13
    alias_error=0.
    for freq in range(0,8*d+1):
        q,k0=divmod(freq,2*d); sign=(-1)**q
        if k0==d: alias=np.zeros_like(theta)
        elif k0<d: alias=sign*np.cos(k0*theta)
        else: alias=-sign*np.cos((2*d-k0)*theta)
        interpolated=weights@np.cos(freq*theta_j)
        alias_error=max(alias_error,float(np.max(np.abs(alias-interpolated))))
        np.testing.assert_allclose(alias,interpolated,atol=4e-12)
    checks.append({'nodes':d,'energy_max':float(energy.max()),'energy_upper':2-1/d,
                  'DCT_identity_max_roundoff':float(np.max(abs(energy-identity))),
                  'alias_max_roundoff':alias_error,'frequencies_tested':8*d+1})
# A true smooth sensor that is NOT a low-degree polynomial.
N,K,d,nu=32768,6,8,.35
x=rng.uniform(-1,1,N); seed=rng.uniform(0,1,N)
theta_j=(np.arange(d)+.5)*np.pi/d; nodes=(1+np.cos(theta_j))/2
modes=np.arange(1,d); cos_nodes=np.cos(modes[:,None]*theta_j)
def f(t,x): return np.exp(t*x)
def action(i,previous): return seed if i==0 else .5+.49*np.tanh(previous-.6+.2*seed)
def w(t): return (1+2*np.cos(np.arccos(2*t-1)[:,None]*modes)@cos_nodes)/d
# Entire physical pool preselected, then divided into fresh blocks.
physical=f(nodes[None,None,:,None],x[:,None,None,None])+nu*rng.normal(size=(N,K,d,2))
mean=physical.mean(axis=-1); completion=rng.normal(size=(N,K))
previous=np.zeros(N); mean_error=0.; energy_max=0.
for i in range(K):
    t=action(i,previous); weights=w(t); energy=np.sum(weights*weights,axis=1)
    assert energy.max()<=2-1/d+1e-12
    y=np.sum(weights*mean[:,i,:],axis=1)+nu*np.sqrt(1-energy/2)*completion[:,i]
    interp=np.sum(weights*f(nodes[None,:],x[:,None]),axis=1)
    mean_error=max(mean_error,float(np.max(abs(interp-f(t,x)))))
    energy_max=max(energy_max,float(energy.max()))
    previous=.6*previous+.4*y
# Whole-Gaussian numerical regression only; no output/observation clipping.
assert mean_error<1e-8
print(json.dumps({'status':'PASS','scope':'finite numerical checks; infinite Fourier/operational connections in CHEBYSHEV.md',
 'seed':2026112911,'DCT_and_alias':checks,'true_sensor_replay':{'sensor':'exp(t*x)','source':'x uniform [-1,1]',
 'trials':N,'original_calls':K,'physical_calls':2*d*K,'noise':nu,'nodes':d,
 'max_sampled_uniform_mean_error':mean_error,'energy_max':energy_max,
 'mean_bounded_output':float(np.tanh(previous).mean()),
 'note':'sampled mean error is not a proof of the uniform interpolation bound'}},indent=2))
