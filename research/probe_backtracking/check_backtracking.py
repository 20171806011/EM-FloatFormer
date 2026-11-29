#!/usr/bin/env python3
"""One legal probe batch per round. Actual feedback controller, fixed horizon.
certify_fixture.py supplies an independent exact-rational certificate for q=3,T=18.
"""
import argparse,json,math,platform,time
from fractions import Fraction
from collections import defaultdict
import numpy as np
from check_two_test import World,signal,potential,up,Phi,budget
from certify_fixture import GIVEN,Q,propagate,exact_intervals

SEED=2026112912

def one_round(world,state,q,h,g):
    node,chain=state;N=1<<world.m
    if node<N:
        y=world.batch(node,q)
        if y < -h:return 2*node,0
        if y > h:return 2*node+1,0
        return (1,0) if node==1 else (node//2,0)
    sign=-1 if node%2==0 else 1
    y=world.batch(node//2,q)
    return (node,chain+1) if sign*y>g else up(state,N)

def run(world,q,T,h=.5,g=.5,trace=False):
    state=(1,0);records=[];first=None
    for j in range(T):
        before=state;state=one_round(world,state,q,h,g)
        if state[0]>=(1<<world.m) and first is None:first=(j+1,state[0]-(1<<world.m))
        if trace:records.append(dict(round=j+1,before=before,after=state))
    assert world.calls==q*T
    reached=state[0]>=(1<<world.m)
    return dict(state=state,reached=reached,guess=int(state[0]-(1<<world.m)) if reached else 0,first_leaf=first,trace=records)

def transitions(state,theta,m,q,tau,h=.5,g=.5):
    node,chain=state;N=1<<m;s=math.sqrt(q)/tau
    if node<N:
        mu=signal(node,theta,m)
        left=Phi((-h-mu)*s);right=Phi((mu-h)*s)
        parent=(1,0) if node==1 else (node//2,0)
        return [((2*node,0),left),((2*node+1,0),right),(parent,1-left-right)]
    signed=(-1 if node%2==0 else 1)*signal(node//2,theta,m)
    forward=Phi((signed-g)*s)
    return [((node,chain+1),forward),(up(state,N),1-forward)]

def compressed(state,theta,m):
    node,c=state;d=node.bit_length()-1;path=node-(1<<d);truth=theta>>(m-d)
    l=d if path==truth else d-(path^truth).bit_length()
    return l,d+c

def geometry():
    count=0;minimum=1.
    for m in range(1,7):
        N=1<<m
        for theta in range(N):
            for node in range(1,2*N):
                for c in (range(5) if node>=N else [0]):
                    state=node,c;v=potential(state,theta,m)
                    if v>=m:assert node-N==theta
                    for tau in [.5,1.,2.]:
                        q,_,_=budget(m,Fraction(1,10),tau)
                        good=0.
                        for nxt,p in transitions(state,theta,m,q,tau):
                            step=potential(nxt,theta,m)-v
                            assert step in [-1,1] or (node==1 and nxt==(1,0) and step==0)
                            if step==1:good+=p
                        assert good>=7/8;minimum=min(minimum,good);count+=1
    return count,minimum

def transition_equivalence():
    # Full physical nodes versus the proposed six-probability (l,d) compression.
    count=0;worst=0.
    q=3;tau=1.;h=.3;g=.1;s=math.sqrt(3)
    A=Phi(.7*s);B=Phi(-1.3*s);D=2*Phi(.3*s)-1;C=Phi(.9*s);E=Phi(-1.1*s);F=Phi(-.1*s)
    for m in range(1,7):
        N=1<<m
        for theta in range(N):
            for node in range(1,2*N):
                for c in (range(4) if node>=N else [0]):
                    state=node,c;l,d=compressed(state,theta,m)
                    full=defaultdict(float)
                    for nxt,p in transitions(state,theta,m,q,tau,h,g):full[compressed(nxt,theta,m)]+=p
                    want=defaultdict(float)
                    if d<m:
                        if l==d:rows=[((l+1,d+1),A),((l,d+1),B),((max(0,l-1),max(0,d-1)),1-A-B)]
                        else:rows=[((l,d-1),D),((l,d+1),1-D)]
                    else:
                        p=C if l==m else (E if l==m-1 else F)
                        par=(m-1,m-1) if l==m and d==m else (l,d-1)
                        rows=[((l,d+1),p),(par,1-p)]
                    for st,p in rows:want[st]+=p
                    assert full.keys()==want.keys()
                    err=max(abs(full[k]-want[k]) for k in full)
                    assert err<3e-15;worst=max(worst,err);count+=1
    return count,worst

def trial(m,q,T,tau,h,g,n,rng):
    bad=mistakes=recovers=calls=0
    for _ in range(n):
        theta=int.from_bytes(rng.bytes((m+7)//8),'little')%(1<<m)
        world=World(m,theta,tau,rng);ans=run(world,q,T,h,g)
        fail=not ans['reached'] or ans['guess']!=theta
        bad+=fail;mistakes+=ans['guess']!=theta;calls+=world.calls
        recovers+=ans['first_leaf'] is not None and ans['first_leaf'][1]!=theta and ans['reached'] and ans['guess']==theta
    return dict(m=m,q=q,T=T,tau=tau,h=h,g=g,raw_calls_each=q*T,trials=n,
        certification_failures=int(bad),misidentifications=int(mistakes),observed_patch_loss=2*mistakes/n,patch_loss_standard_error=2*math.sqrt((mistakes/n)*(1-mistakes/n)/n),
        actual_raw_calls=calls,recovered_after_wrong_first_leaf=int(recovers),global_mechanism_bits=m,extra_sample_cache_bits=0)

def recovery():
    world=World(2,0,1.,np.random.default_rng(SEED),[1,-1,0,0,-1,-1,-1,-1])
    out=run(world,3,8,.3,.1,True)
    assert out['first_leaf']==(2,2) and out['guess']==0 and out['state']==(4,2) and world.calls==24
    return dict(**out,raw_calls=world.calls,batches=world.log,
        scope='Forced strict-margin regression. An open Gaussian-probability neighborhood preserves every decision. It is not a random-sampling risk estimate.')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--trials',type=int,default=4000);a=ap.parse_args()
    start=time.monotonic();rng=np.random.default_rng(SEED)
    count,minimum=geometry();cc,err=transition_equivalence()
    intervals,_=exact_intervals();success,_,_=propagate(10,18,GIVEN)
    rows=[trial(10,3,18,1.,.3,.1,a.trials,rng)]
    asym=[]
    for m,delta,trials in [(10,Fraction(1,10),1000),(40,Fraction(1,1000),1000),(160,Fraction(1,10),200)]:
        q,T,b=budget(m,delta,1.);row=trial(m,q,T,1.,.5,.5,trials,rng);row.update(delta=str(delta),analytic_failure_bound=str(b));asym.append(row)
    print(json.dumps(dict(status='PASS',python=platform.python_version(),numpy=np.__version__,seed=SEED,
        geometry_checks=count,minimum_certified_parameter_good_probability=minimum,
        physical_to_compressed_checks=cc,max_transition_roundoff=err,
        exact_fixture_lower_units=success,Q=Q,independent_CDF_intervals=intervals,
        fixture_monte_carlo=rows,asymptotic_monte_carlo=asym,recovery=recovery(),
        scope='Actual one-batch feedback policy; every legal physical call is counted. Floating transition checks and Monte Carlo are diagnostics. The independent exact rational certificate proves the fixture subject to the written analytic/operational assembly, not to sampling. q=3 does NOT satisfy the uniform-drift certificate.',elapsed_seconds=time.monotonic()-start),indent=2))
if __name__=='__main__':main()
