from pathlib import Path
from fractions import Fraction as F
from itertools import product
import math,random,json
P=json.loads(Path(__file__).with_name('PLAN.json').read_text())
E=float(F(P['ceiling'])); pi=F(P['observed_disagreement'])
models={k:tuple(map(F,v)) for k,v in P['qualified_models'].items()}
sg=P['seeds'];signs=list(product(range(2),repeat=2))
def synth_y(rng):
    a=rng.getrandbits(1);b=a^(rng.random()<float(pi))
    return ((2*a-1)*(1-rng.random()),(2*b-1)*(1-rng.random()))
def adc(Y):return tuple(int(v>0) for v in Y)
Q=[];rng=random.Random(sg['pair_train'])
for _ in range(max(P['pair_prefixes'])):
    a,b=adc(synth_y(rng))
    Q.append((Q[-1] if Q else 0)+(a!=b))
def anchor_stats(p):
    rng=random.Random(sg['anchor_train']); vals=[]
    for _ in range(max(P['anchor_prefixes'])):
        truth=rng.getrandbits(1); j=truth^(rng.random()<float(p)); y=(2*j-1)*(1-rng.random())
        vals.append((vals[-1] if vals else 0)+(adc((y,))[0]!=truth))
    return vals
A={p:anchor_stats(p) for p in {x[0] for x in models.values()}}
den=2*(len(P['pair_prefixes'])+len(P['anchor_prefixes']))
def interval(count,n):
    rad=math.sqrt(math.log(den/P['delta'])/(2*n))
    return max(0,count/n-rad),min(1,count/n+rad)
def rr(pi,p):return (pi-2*p*p)/(2*(1-2*p))
def s(pi):return .5*(1-math.sqrt(max(0,1-2*pi)))
def extrema(w,v):
    lows=[];highs=[]
    for q,D in ((w[0],lows),(w[1],highs)):
        D.extend(rr(q,p) for p in [v[0],v[1],max(v[0],min(v[1],s(q)))])
    return min(lows),max(highs)
def choose(recorded,real,permit,settings=None):
    if recorded!='local' or real is None:
        return ('RAW_SAFE_FALLBACK' if permit else 'NO_COVERAGE'),0,0,None
    j=0;n=m=0;CI=None
    for ni in P['pair_prefixes'][:settings]:
        n=ni; w=interval(Q[n-1],n)
        if s(w[1])<E:return 'PROJECTED',n,m,[0,s(w[1])]
        while True:
            m=P['anchor_prefixes'][j]
            v=interval(A[real][m-1],m);v=(v[0],min(v[1],.2))
            if v[0]>v[1]:
                return ('RAW_SAFE_FALLBACK' if permit else 'NO_COVERAGE'),n,m,None
            CI=extrema(w,v)
            if CI[1]<E:return 'PROJECTED',n,m,CI
            if CI[0]>E:return ('RAW_FORMAT' if permit else 'NO_COVERAGE'),n,m,CI
            vp=extrema([(w[0]+w[1])/2]*2,v)
            if j+1==len(P['anchor_prefixes']) or vp[1]-vp[0]<=w[1]-w[0]:break
            j+=1
    return ('RAW_SAFE_FALLBACK' if permit else 'NO_COVERAGE'),n,m,CI
held=random.Random(sg['heldout_pairs'])
adc_tape=[adc(synth_y(held)) for _ in range(P['heldout_roots'])]
random_choice=random.Random(sg['heldout_task'])
targets=[random_choice.getrandbits(1) for _ in adc_tape]
def label_tape(law):
    p,theta=models[law]; rng=random.Random(sg['heldout_truth'])
    dist={}
    for obs in signs:
        a=[]
        for truth in signs:
            u,v=truth
            a.append(F(1,2)*(theta if u!=v else 1-theta)*
                      (p if obs[0]!=u else 1-p)*(p if obs[1]!=v else 1-p))
        assert sum(a)==(pi if obs[0]!=obs[1] else 1-pi)/2
        dist[obs]=[float(sum(a[:i+1])/sum(a)) for i in range(4)]
    return [signs[next(i for i,w in enumerate(dist[ab]) if rng_value<w)]
            for ab in adc_tape for rng_value in [rng.random()]]
# All scoring is held out from choose(); identical visible tape across mechanisms by construction.
truths={law:label_tape(law) for law in models}
case=[('safe_matched','safe','local',models['safe'][0],True,None),
      ('unsafe_matched','unsafe','local',models['unsafe'][0],True,None),
      ('visible_remote','unsafe','remote',models['safe'][0],False,None),
      ('missing_with_reserve','unsafe','missing',None,True,None),
      ('forged_remote_negative','unsafe','local',models['safe'][0],True,None),
      ('budget_capped','unsafe','local',models['unsafe'][0],False,1)]
out={}
for name,law,seen,anchor,reserve,settings in case:
    route,n,m,ci=choose(seen,anchor,reserve,settings)
    assert route==P['expected_routes'][name],(name,route)
    bits=(1 if route=='PROJECTED' else 0 if route=='NO_COVERAGE' else 2)
    e=None
    if bits:
        states=[a[:bits] for a in adc_tape]
        e=sum(s[t if bits==2 else 0]!=truth[t] for s,t,truth in zip(states,targets,truths[law]))
    p,theta=models[law]
    exact=None if not bits else p if bits==2 else p+(1-2*p)*theta/2
    out[name]=dict(route=route,pair_roots=n,physical_like_adc_samples=2*n+m,anchor_roots=m,
                   abstract_paid_cost=n*P['pair_price']+m*P['anchor_price'],
                   ci=None if ci is None else [round(z,8) for z in ci],
                   committed_bits=bits,heldout_scored=len(adc_tape) if bits else 0,
                   heldout_errors=e,analytic_risk=None if exact is None else str(exact),
                   calibrated_failure_bound=P['delta'] if name in ('safe_matched','unsafe_matched') else None)
print(json.dumps(dict(cases=out,paired_observation_law=str(pi),scorer_tape_roots=len(adc_tape),
                      calibration_stage_counts_only=True),indent=2))
