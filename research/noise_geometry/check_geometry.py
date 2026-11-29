#!/usr/bin/env python3
"""Fixed circle sensor, all continuous actions; preselected physical quadratures.
Regression compares full nonlinear-history statistics, not just one-step means.
"""
import argparse,json,math,platform
import numpy as np
SEED=2026112904

def experiment(x,tau,K,n,rng,preselected):
    # Entire schedule and all physical values selected BEFORE any policy outcomes.
    raw=None
    if preselected:
        raw=np.stack([np.cos(x)+tau*rng.normal(size=(K,n)),
                      np.sin(x)+tau*rng.normal(size=(K,n))],axis=2)
    hist=np.empty((K,n));angles=np.empty((K,n));a=np.full(n,.37)
    for k in range(K):
        angles[k]=a
        if preselected:
            y=np.cos(a)*raw[k,:,0]+np.sin(a)*raw[k,:,1]
        else:y=np.cos(a-x)+tau*rng.normal(size=n)
        hist[k]=y
        # History-dependent continuum action, with threshold and nonlinear feedback.
        a=np.mod(.41+(k+1)*.17+np.arctan(y)*1.3+np.mean(hist[:k+1],axis=0)
                 +np.where(y>0,1.1,-.8),2*np.pi)
    stats=np.stack([hist[0],hist[-1],hist[-1]**2,hist[0]*hist[-1],
        (hist[-1]>0).astype(float),np.cos(angles[-1]),
        np.mean(hist,axis=0),np.max(hist,axis=0)],axis=1)
    return stats,raw

def gaussian_prior_contrast(n,rng):
    theta=rng.normal(size=(n,2))*np.array([2.,1.])
    P=np.broadcast_to(np.diag([.25,1.]),(n,2,2)).copy()
    rhs=np.zeros((n,2));a=np.full(n,.37)
    for k in range(2):
        c=np.stack([np.cos(a),np.sin(a)],axis=1)
        y=np.sum(c*theta,axis=1)+rng.normal(size=n)
        P+=c[:,:,None]*c[:,None,:];rhs+=c*y[:,None]
        mu=np.linalg.solve(P,rhs[:,:,None])[:,:,0]
        a=np.mod(np.arctan2(mu[:,1],mu[:,0])+.19,2*np.pi)
    cov=np.linalg.inv(P);risk_paths=np.trace(cov,axis1=1,axis2=2)
    assert np.all(risk_paths>=16/13-1e-12)
    beta=math.acos(math.sqrt(11/16));cs=np.array([[math.cos(beta),math.sin(beta)],[math.cos(beta),-math.sin(beta)]])
    fixedP=np.diag([.25,1.])+cs.T@cs
    fixedrisk=float(np.trace(np.linalg.inv(fixedP)))
    assert abs(fixedrisk-16/13)<1e-12
    actual=np.sum((mu-theta)**2,axis=1)
    return dict(prior_covariance=[[4,0],[0,1]],noise=1,K=2,trials=n,
        adaptive_conditional_covariance_risk_mean=float(np.mean(risk_paths)),
        adaptive_sample_loss_mean=float(np.mean(actual)),adaptive_sample_loss_SE=float(np.std(actual,ddof=1)/math.sqrt(n)),
        fixed_optimal_risk=fixedrisk,exact_fixed_optimal_risk='16/13',
        fixed_angles=[beta,2*math.pi-beta],scope='Noncompact Gaussian prior contrast only; not the compact positive-volume waveform source.')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--trials',type=int,default=20000);args=ap.parse_args()
    rng=np.random.default_rng(SEED);rows=[]
    for x,tau,K in [(0.,.4,8),(.7,1.,12),(3.2,2.,6),(2*np.pi,.01,10)]:
        direct,_=experiment(x,tau,K,args.trials,rng,False)
        replay,raw=experiment(x,tau,K,args.trials,rng,True)
        dif=direct.mean(0)-replay.mean(0)
        se=np.sqrt(direct.var(0,ddof=1)/args.trials+replay.var(0,ddof=1)/args.trials)
        z=np.abs(dif)/np.maximum(se,1e-14)
        assert max(z)<7, 'Diagnostic divergence: inspect, do not reseed.'
        rows.append(dict(x=x,tau=tau,K=K,trials=args.trials,direct_calls=K*args.trials,
            preselected_calls=2*K*args.trials,physical_angles=[0.,float(np.pi/2)],
            statistics=['first','last','last_square','first_times_last','last_positive','cos_last_action','mean','max'],
            direct_means=direct.mean(0).tolist(),preselected_means=replay.mean(0).tolist(),
            difference_standard_errors=z.tolist()))
    # A deliberate falsifier of the tempting uncounted block-reuse shortcut.
    eps=rng.normal(size=(2,args.trials))
    fresh_difference_variance=float(np.var(eps[0]-eps[1]))
    reused_difference_variance=float(np.var(eps[0]-eps[0]))
    assert 1.8<fresh_difference_variance<2.2 and reused_difference_variance==0
    print(json.dumps(dict(status='PASS',seed=SEED,python=platform.python_version(),numpy=np.__version__,
        comparisons=rows,gaussian_prior_contrast=gaussian_prior_contrast(args.trials,rng),reuse_counterexample=dict(fresh_variance=fresh_difference_variance,reused_variance=reused_difference_variance),
        scope='Monte Carlo regression only. The proof is exact conditional Gaussian law and kernel induction. No action grid restricts the adaptive policy; no block is reused.'),indent=2))
if __name__=='__main__':main()
