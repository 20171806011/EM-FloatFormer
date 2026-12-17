#!/usr/bin/env python3
"""Legal internal-node Gaussian probes. Fixed-time controller, no leaf oracle.
CDF propagation integrates Gaussian decisions numerically; Monte Carlo is separate.
"""
import argparse,json,math,platform,time
from collections import defaultdict
from fractions import Fraction
import numpy as np

SEED=2026112911

def signal(node,theta,m):
    N=1<<m
    assert 1<=node<N,('illegal physical probe',node,m)
    d=node.bit_length()-1;span=1<<(m-d);lo=(node-(1<<d))*span
    return -1 if lo<=theta<lo+span//2 else (1 if lo+span//2<=theta<lo+span else 0)

def potential(state,theta,m):
    node,chain=state;d=node.bit_length()-1
    assert chain>=0 and (chain==0 or d==m)
    path=node-(1<<d);truth=theta>>(m-d)
    common=d if path==truth else d-(path^truth).bit_length()
    if common==m:return m+chain
    return 2*common-d-chain

def up(state,N):
    node,chain=state
    if chain:return node,chain-1
    assert node>1
    return node//2,0

def mean_batch(world,node,R):return world.batch(node,R)

def round_step(world,state,R):
    node,chain=state;N=1<<world.m
    if node==1:
        y=mean_batch(world,node,R)
        return 2+(y>=0),0
    expected=-1 if node%2==0 else 1
    y=mean_batch(world,node//2,R)
    if expected*y<=.5:return up(state,N)
    if node>=N:return node,chain+1
    y=mean_batch(world,node,R)
    return 2*node+(y>=0),0

class World:
    def __init__(self,m,theta,tau,rng,forced_means=None):
        self.m=m;self._theta=theta;self.tau=tau;self.rng=rng;self.calls=0;self.batches=0
        self.forced_means=None if forced_means is None else iter(forced_means)
        self.log=[]
    def batch(self,node,R):
        mu=signal(node,self._theta,self.m)
        if self.forced_means is None:y=float(np.mean(mu+self.tau*self.rng.normal(size=R)))
        else:
            # Deterministic regression: all R displayed observations equal y.
            # Strict decision margins give an open positive-Gaussian-probability tube.
            y=float(next(self.forced_means));self.log.append(dict(node=node,mean=mu,observed_batch_mean=y,raw_calls=R))
        self.calls+=R;self.batches+=1
        return y

def run(world,R,T,trace=False):
    state=(1,0);records=[];first=None
    for j in range(T):
        before=state;state=round_step(world,state,R)
        if state[0]>=(1<<world.m) and first is None:first=(j+1,state[0]-(1<<world.m))
        if trace:records.append(dict(round=j+1,before=before,after=state))
    reached=state[0]>=(1<<world.m)
    guess=state[0]-(1<<world.m) if reached else 0
    assert R*T<=world.calls<=2*R*T
    return dict(guess=int(guess),reached=bool(reached),state=state,first_leaf=first,trace=records)

def Phi(x):return .5*math.erfc(-x/math.sqrt(2))

def transitions(state,theta,m,R,tau):
    node,chain=state;N=1<<m;s=math.sqrt(R)/tau
    if node==1:
        right=Phi(signal(node,theta,m)*s)
        return [((2,0),1-right),((3,0),right)],1.
    expected=-1 if node%2==0 else 1
    passed=Phi((expected*signal(node//2,theta,m)-.5)*s)
    if node>=N:return [(up(state,N),1-passed),((node,chain+1),passed)],1.
    right=Phi(signal(node,theta,m)*s)
    return [(up(state,N),1-passed),((2*node,0),passed*(1-right)),((2*node+1,0),passed*right)],1+passed

def budget(m,delta,tau):
    rat=Fraction(str(tau));q=32*rat*rat
    R=max(1,(q.numerator+q.denominator-1)//q.denominator)
    T=0;bound=Fraction(1<<m)
    while bound>delta:T+=1;bound*=Fraction(11,16)
    return R,T,bound

def geometry_regressions():
    checked=0;minimum=1.
    for m in range(1,7):
        N=1<<m
        for theta in range(N):
            for node in range(1,2*N):
                for c in (range(5) if node>=N else [0]):
                    state=node,c;v=potential(state,theta,m)
                    if v>=m:assert node-N==theta and node>=N
                    for tau in [.5,1.,2.]:
                        R,_,_=budget(m,Fraction(1,10),tau)
                        tr,_=transitions(state,theta,m,R,tau)
                        assert abs(sum(p for _,p in tr)-1)<2e-15
                        good=0.
                        for nxt,p in tr:
                            step=potential(nxt,theta,m)-v
                            assert step in [-1,1]
                            if step==1:good+=p
                        assert good>=7/8
                        minimum=min(minimum,good);checked+=1
    return checked,minimum

def gaussian_dp(m,theta,R,T,tau):
    mass={(1,0):1.};calls=0.
    for _ in range(T):
        nxt=defaultdict(float)
        for state,p in mass.items():
            tr,batches=transitions(state,theta,m,R,tau);calls+=p*batches*R
            for st,q in tr:nxt[st]+=p*q
        mass=dict(nxt)
    assert abs(sum(mass.values())-1)<2e-12
    bad=sum(p for (node,c),p in mass.items() if node<(1<<m) or node-(1<<m)!=theta)
    return dict(failure=bad,expected_raw_calls=calls,final_support_states=len(mass))

def recovery_trace():
    # m=2, theta=0. First reach WRONG leaf 2 at round 2; then retreat twice and recover.
    means=[1,1,-1,0,-1,-1,-1,-1,-1,-1]
    world=World(2,0,1.,np.random.default_rng(SEED),means)
    ans=run(world,32,8,True)
    assert ans['first_leaf']==(2,2) and ans['guess']==0 and ans['state']==(4,2)
    assert world.calls==320
    return dict(**ans,raw_calls=world.calls,probe_batches=world.log,
        scope='Forced strict-margin regression, not random sampling. A neighborhood of every batch mean preserves this wrong-leaf/recovery event and has positive Gaussian probability.')

def trial(m,delta,tau,trials,rng,R_override=None,T_override=None):
    R,T,bound=budget(m,delta,tau)
    certified=R_override is None and T_override is None
    if R_override is not None:R=R_override
    if T_override is not None:T=T_override
    bad=mistakes=calls=0;recovered=0
    for _ in range(trials):
        theta=int.from_bytes(rng.bytes((m+7)//8),'little')% (1<<m)
        world=World(m,theta,tau,rng);ans=run(world,R,T)
        fail=not ans['reached'] or ans['guess']!=theta
        bad+=fail;mistakes+=ans['guess']!=theta;calls+=world.calls
        recovered+=ans['first_leaf'] is not None and ans['first_leaf'][1]!=theta and ans['guess']==theta and ans['reached']
    return dict(m=m,delta=str(delta),tau=tau,R=R,T=T,max_raw_calls=2*R*T,certified_parameters=certified,
        analytic_failure_bound=str(bound) if certified else None,
        trials=trials,certification_failures=int(bad),misidentifications=int(mistakes),
        observed_patch_loss=2*mistakes/trials,actual_raw_calls=calls,
        recovered_after_wrong_first_leaf=int(recovered),
        global_patch_index_bits=m,extra_persistent_sample_bits=0)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--trials',type=int,default=1000);a=ap.parse_args()
    start=time.monotonic();rng=np.random.default_rng(SEED)
    count,minimum=geometry_regressions()
    exact=[]
    for m in [1,2,3]:
        R,T,b=budget(m,Fraction(1,10),1.)
        for theta in range(1<<m):
            x=gaussian_dp(m,theta,R,T,1.);assert x['failure']<=float(b)+1e-15
            exact.append(dict(m=m,theta=theta,R=R,T=T,bound=str(b),**x))
    stress_dp=[gaussian_dp(3,t,1,24,1.) for t in range(8)]
    rows=[trial(10,Fraction(1,10),1.,a.trials,rng),trial(40,Fraction(1,1000),1.,a.trials,rng),
          trial(160,Fraction(1,10),1.,max(50,a.trials//5),rng),
          trial(3,Fraction(1,10),1.,max(4000,a.trials),rng,1,24)]
    # Worst-case symmetric mechanism performance is checked by full small-tree DP above.
    print(json.dumps(dict(status='PASS',baseline='468a5379bf9cf2fbaa841360d5e42398ec82e0d2',
        python=platform.python_version(),numpy=np.__version__,seed=SEED,
        all_state_history_geometry_checks=count,minimum_gaussian_good_step_probability=minimum,
        small_full_gaussian_CDF_propagations=exact,stress_full_CDF=stress_dp,
        recovery=recovery_trace(),monte_carlo=rows,
        scope='CDF decisions integrate the full Gaussian distribution numerically, not outward-certified intervals. Monte Carlo is separate. Lean and written proof establish all-scale bounds. Stress override is NOT claimed to satisfy the certified p>=7/8 parameters. Every validation call is counted; no leaf oracle, early stopping, or extra sample cache.',
        elapsed_seconds=time.monotonic()-start),indent=2))
if __name__=='__main__':main()
