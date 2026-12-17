#!/usr/bin/env python3
"""Actual fixed two-point geometry experiment. No source location is given to
adaptive choice. The preselected comparator is strengthened by x after sensing.
"""
import argparse,json,math,platform
import numpy as np
SEED=2026112905

def profile(u):
    s=(4/3)*(1-u*u);out=np.zeros_like(s);out[s>=1]=1
    mask=(s>0)&(s<1);z=1/s[mask]-1/(1-s[mask])
    out[mask]=np.exp(-np.logaddexp(0,z))
    return out

def experiment(n,A,h,nu,rng):
    x=rng.uniform(.25,.75,n);b=rng.choice([-1.,1.],n)
    first=x+nu*rng.normal(size=n)
    action=np.clip(first,0,1)
    second=x+b*A*profile((action-x)/h)+nu*rng.normal(size=n)
    patch=np.where(second-first>=0,1.,-1.)
    loss=(patch-b)**2
    # Two legal points chosen in advance; measurements acquired before revealing x.
    points=np.array([.375,.625])
    g=profile((points[None,:]-x[:,None])/h)
    reads=x[:,None]+b[:,None]*A*g+nu*rng.normal(size=(n,2))
    # Exact Bayes posterior mean under equal signs, AFTER free true x is revealed.
    # This makes the comparison stronger than any algorithm without the free reveal.
    oracle_patch=np.tanh(A*np.sum(g*(reads-x[:,None]),axis=1)/(nu*nu))
    preloss=(oracle_patch-b)**2
    miss=np.all(g==0,axis=1)
    assert np.all(preloss[miss]==1)
    assert np.all((action>=0)&(action<=1))
    return dict(A=A,h=h,nu=nu,trials=n,adaptive_raw_calls=2*n,preselected_raw_calls=2*n,
        adaptive_mean_loss=float(np.mean(loss)),adaptive_loss_SE=float(np.std(loss,ddof=1)/np.sqrt(n)),
        preselected_with_free_x_mean_loss=float(np.mean(preloss)),preselected_loss_SE=float(np.std(preloss,ddof=1)/np.sqrt(n)),
        miss_fraction=float(np.mean(miss)),preselected_points=points.tolist(),
        analytic_adaptive_upper=16*math.exp(-A*A/(32*nu*nu)),universal_preselected_lower=max(0,1-8*h))

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--trials',type=int,default=100000);args=ap.parse_args()
    rng=np.random.default_rng(SEED)
    A=h=1/64
    rows=[experiment(args.trials,A,h,h/16,rng),experiment(args.trials,A,h,h/2,rng)]
    guard=np.linspace(-2,2,20001);g=profile(guard)
    assert np.all((g>=0)&(g<=1)) and np.all(g[np.abs(guard)<=.5]==1) and np.all(g[np.abs(guard)>=1]==0)
    scale=[]
    for eta in [.25,.1,.01,.001]:
        he=(1/16)*eta/8;L=math.log(32/eta);q=1;lognu=-1/he**2-math.log(16)-.5*math.log(L)
        bound=4*eta/8+16*math.exp(-2*L)
        assert bound<=eta
        scale.append(dict(eta=eta,h_eta=he,log_nu=lognu,adaptive_calls=2*q,
                          preselected_required_calls_at_least=2/eta,risk_upper=bound,
                          simulation='NOT RUN: ordinary doubles cannot represent this noise amplitude; analytic/log-budget audit only'))
    print(json.dumps(dict(status='PASS',seed=SEED,python=platform.python_version(),numpy=np.__version__,
        fixed_sensor_experiments=rows,profile_checks=len(guard),fixed_source_noise_curve=scale,
        scope='Monte Carlo at fixed representable A=h only. All-scale fixed-source conclusion is analytic, not simulated. No Gaussian noise or outcome is clipped; only the chosen physical action is clipped to its legal domain.'),indent=2))
if __name__=='__main__':main()
