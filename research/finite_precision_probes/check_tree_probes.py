#!/usr/bin/env python3
"""Restricted binary-tree mechanism probes. Mathematical bounds are in PROBES.md.
Finite Gaussian runs are Monte Carlo DIAGNOSTICS, not a proof or noiseless oracle.
"""
import argparse,itertools,json,math,platform,time
from fractions import Fraction
import numpy as np

def bounds(node,N):
    depth=node.bit_length()-1;span=N>>depth;start=(node-(1<<depth))*span
    assert 1<=node<N and span>=2
    return start,start+span//2,start+span,depth

def response(node,theta,N):
    lo,mid,hi,_=bounds(node,N)
    return -1 if lo<=theta<mid else (1 if mid<=theta<hi else 0)

def deepest_key(nodes,theta,N):
    active=[v for v in nodes if response(v,theta,N)]
    if not active:return None
    v=max(active,key=lambda v:v.bit_length())
    return v,response(v,theta,N)

def reconstruct(nodes,key,N):
    if key is None:return tuple(0 for _ in nodes)
    v,sign=key;lo,mid,hi,depth=bounds(v,N);representative=lo if sign<0 else mid
    return tuple(response(u,representative,N) if bounds(u,N)[3]<=depth else 0 for u in nodes)

def capacity_check(nodes,N):
    patterns=set()
    for theta in range(N):
        tr=tuple(response(v,theta,N) for v in nodes)
        assert reconstruct(nodes,deepest_key(nodes,theta,N),N)==tr
        patterns.add(tr)
    assert len(patterns)<=min(N,2*len(nodes)+1)
    return len(patterns)

class ProbeWorld:
    def __init__(self,theta,N,tau,rng):self._theta=theta;self.N=N;self.tau=tau;self.rng=rng;self.calls=0
    def probe(self,node):
        self.calls+=1
        return response(node,self._theta,self.N)+self.tau*self.rng.normal()

def adaptive(world,m,repetitions):
    node=1
    for _ in range(m):
        total=sum(world.probe(node) for _ in range(repetitions))
        node=2*node+(total>=0)
    return int(node-world.N)

def preselected(world,k):
    return np.array([world.probe(world.N//2+j) for j in range(k)])

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--m',type=int,default=10)
    ap.add_argument('--delta',type=float,default=.1);ap.add_argument('--tau',type=float,default=1.)
    ap.add_argument('--trials',type=int,default=4000);a=ap.parse_args();start=time.monotonic()
    rng=np.random.default_rng(2026112909);N=2**a.m
    ell=max(1,math.ceil(2*a.tau*a.tau*math.log(a.m/a.delta)));k=a.m*ell
    assert 2*k<N
    sets_checked=0
    for m in [1,2,3,4]:
        small=2**m;internal=list(range(1,small))
        for mask in range(2**len(internal)):
            selected=[u for j,u in enumerate(internal) if mask>>j&1]
            capacity_check(selected,small);sets_checked+=1
    for _ in range(100):
        selected=rng.choice(np.arange(1,32),size=int(rng.integers(0,32)),replace=False).tolist()
        capacity_check(selected,32);sets_checked+=1
    C=capacity_check(list(range(N//2,N//2+k)),N)
    assert C==2*k+1
    exact=Fraction(N-C,N)
    adaptive_losses=[];relaxed_losses=[];map_losses=[];calls=0
    for _ in range(a.trials):
        theta=int(rng.integers(N));wa=ProbeWorld(theta,N,a.tau,rng);guess=adaptive(wa,a.m,ell)
        assert wa.calls==k;calls+=wa.calls;adaptive_losses.append(0 if guess==theta else 2)
        wn=ProbeWorld(theta,N,a.tau,rng);y=preselected(wn,k);assert wn.calls==k;calls+=wn.calls
        logp=np.column_stack(((-2*y-1)/(2*a.tau*a.tau),(2*y-1)/(2*a.tau*a.tau))).reshape(-1)
        weights=np.exp(logp);den=N-2*k+np.sum(weights)
        ptheta=(weights[theta] if theta<2*k else 1.)/den
        relaxed_losses.append(1-2*ptheta+(N-2*k+np.sum(weights**2))/den**2)
        imax=int(np.argmax(logp));mapguess=imax if logp[imax]>0 else 2*k
        map_losses.append(0 if mapguess==theta else 2)
    def stats(v):return dict(mean=float(np.mean(v)),standard_error=float(np.std(v,ddof=1)/math.sqrt(len(v))))
    pair=[]
    for theta in [0,1]:
        world=ProbeWorld(theta,4,0.,np.random.default_rng(2026112910))
        first=world.probe(1);second=world.probe(2)
        assert first==-1 and second==(-1 if theta==0 else 1) and world.calls==2
        pair.append(dict(theta=theta,old_root_feedback=first,new_left_child_feedback=second,calls=world.calls))
    pair_risk=math.erfc(1/math.sqrt(2));assert pair_risk<.5
    print(json.dumps(dict(status='DIAGNOSTIC_COMPLETED',python=platform.python_version(),numpy=np.__version__,seed=2026112909,
        minimal_pair=pair,minimal_pair_noise_one_expected_patch_risk=pair_risk,N=N,m=a.m,tau=a.tau,delta=a.delta,repetitions_per_level=ell,probes_each=k,global_patch_index_bits=a.m,
        dictionary='ONLY internal binary-tree nodes; -1 left, +1 right, 0 outside',
        exact_small_and_random_designs_checked=sets_checked,chosen_noiseless_transcript_count=C,
        noiseless_bayes_risk=str(exact),all_preselected_noisy_lower_bound=str(exact),
        adaptive_gaussian_union_error_bound=a.m*math.exp(-ell/(2*a.tau*a.tau)),
        adaptive_patch_risk_upper=2*a.delta,trials=a.trials,actual_probe_calls=calls,
        adaptive=stats(adaptive_losses),preselected_MAP_m_bit_patch=stats(map_losses),
        preselected_relaxed_posterior_oracle=stats(relaxed_losses),
        query_risk_identity='For independent X uniform on [-sqrt(3),sqrt(3)]^N, E[(dot(w-e_theta,X))^2]=sum_j(w_j-e_theta_j)^2.',
        scope='All-design lower is written proof; exhaustive checks are finite regressions. Noisy runs are Monte Carlo with reported SE. Relaxed posterior oracle gets MORE storage than the m-bit patch, so its lower bound remains valid under the actual budget.',
        elapsed_seconds=time.monotonic()-start),indent=2))
if __name__=='__main__':main()
