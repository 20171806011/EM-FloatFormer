"""Blind precommit/audit pipeline for the controlled two-sign bench.

The supplied fixture is only synthetic. A physical export must be supplied
by an independent acquisition controller under PROTOCOL.md. Receipt syntax
checks cannot verify hardware or noise independence.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations,product
import json
import math
from pathlib import Path
import random

SIGNS=(-1,1)
Q=('copy_same','copy_changed','live_same','live_changed')
def norm(obj): return json.dumps(obj,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
def read(p): return json.loads(p.read_bytes())
def digest(p): return sha256(p.read_bytes()).hexdigest()

def emit(path,obj):
    with path.open('x',encoding='utf-8') as f:f.write(norm(obj))
    return digest(path)

def mean(x):
    x=list(x)
    return F(sum(x),len(x))

def clip(x,l=-1.,u=1.):
    if x[1]<l or u<x[0]: raise ValueError('calibration range excludes admitted model')
    return max(l,x[0]),min(u,x[1])
def plus(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[1],-x[0]
def sub(x,y): return plus(x,neg(y))
def mul(x,y):
    vals=[a*b for a,b in product(x,y)]
    return min(vals),max(vals)
def div(x,y):
    if y[0]<=0: raise ValueError('calibration intervals reach a singular boundary')
    return mul(x,(1/y[1],1/y[0]))

def box(a,b,z,u,v,t):
    one=(1.,1.);two=(2.,2.)
    bb=mul(b,b)
    c=div(plus(sub(u,bb),mul(div(b,z),sub(t,v))), sub(one,bb))
    d=div(v,mul(a,z));bz=mul(b,z)
    dc=div(plus(sub(t,bz),mul(bz,c)),mul(a,z))
    dl=sub(d,dc); live=sub(one,c)
    return (div(plus(c,dc),two),div(sub(c,dc),two),
            div(plus(live,dl),two),div(sub(live,dl),two))

def err_width(n,alpha):
    # Union bound over three calibration means and three blind moments.
    return math.sqrt(2*math.log(12/alpha)/n)

def interval(v,e): return float(v)-e,float(v)+e

def validate_common(r):
    assert all(type(r[k]) is int and r[k] in SIGNS for k in ('x','y','z'))
    assert all(type(r[k]) is int for k in ('old_tick','later_tick','witness_tick'))
    assert r['old_tick']<r['later_tick']==r['witness_tick']
    assert r['old_iftag']!=r['later_iftag'] and r['witness_lane']!=r['primary_lane']
    assert bool(r['id']) and bool(r['parent']) and bool(r['witness_capture'])
    assert bool(r['admitted_controlled_timing']) and r['admitted_controlled_timing'] is True

COMMON={'id','parent','old_tick','later_tick','witness_tick','old_iftag','later_iftag',
        'witness_lane','primary_lane','witness_capture','admitted_controlled_timing','x','y','z'}

def series(p,stage):
    d=read(p)
    if d['source_mode'] not in ('SYNTHETIC','PHYSICAL_CONTROLLER_EXPORT') or d['stage']!=stage:
        raise ValueError('source mode or stage')
    assert set(d)=={'stage','source_mode','trials'}
    seen=set()
    for row in d['trials']:
        assert row['id'] not in seen
        seen.add(row['id'])
        if stage=='audit':
            assert set(row)=={'id','parent','old_tick','later_tick','s0','s1','copy','physical_reference'}
            assert type(row['copy']) is bool and all(type(row[s]) is int and row[s] in SIGNS for s in ('s0','s1'))
            assert bool(row['physical_reference'])
        else:
            assert set(row)==COMMON|({'s0','s1','physical_reference'} if stage=='cal' else set())
            validate_common(row)
            if stage=='cal':
                assert all(type(row[s]) is int and row[s] in SIGNS for s in ('s0','s1'))
                assert bool(row['physical_reference'])
    return d['source_mode'],d['trials']

def diagnostics(rows):
    # All eight residual patterns under each of four independently keyed
    # physical sign pairs. Finite discrepancies are diagnostics, not proof.
    out={}
    for s0,s1 in product(SIGNS,repeat=2):
        es=[(r['s0']*r['x'],r['s1']*r['y'],r['s1']*r['z']) for r in rows
            if (r['s0'],r['s1'])==(s0,s1)]
        if not es: raise ValueError('empty scheduled calibration polarity cell')
        def empirical(f):return mean(f(e) for e in es)
        rates=[empirical(lambda e:e[k]) for k in range(3)]
        dist=Counter(es)
        def err_prob(e):
            q=F(1)
            for k in range(3):q*= (1+e[k]*rates[k])/2
            return q
        tv=sum(abs(F(dist[e],len(es))-err_prob(e)) for e in product(SIGNS,repeat=3))/2
        cov=[empirical(lambda e:e[i]*e[j])-rates[i]*rates[j] for i,j in combinations(range(3),2)]
        third=empirical(lambda e:e[0]*e[1]*e[2])-rates[0]*rates[1]*rates[2]
        out[f'{s0},{s1}']={'n':len(es),'mean_noise_signs':list(map(float,rates)),
            'eight_noise_pattern_counts':{','.join(map(str,e)):dist[e] for e in product(SIGNS,repeat=3)},
            'tv_from_product_of_empirical_marginals':float(tv),'private_pair_covariances':list(map(float,cov)),
            'third_product_residual':float(third)}
    return out

def commit(cal,blind,out,alpha):
    if not (0<alpha<1):raise ValueError('invalid alpha')
    mode,c=series(cal,'cal'); m2,r=series(blind,'blind')
    if mode!=m2:raise ValueError('mixed simulation / physical inputs')
    if {t['id'] for t in c}&{t['id'] for t in r} or {t['parent'] for t in c}&{t['parent'] for t in r}:
        raise ValueError('calibration and eval parents must not overlap')
    for seq in (c,r):
        if not seq or len({t['witness_capture'] for t in seq})!=len(seq):
            raise ValueError('insufficient unique witness captures')
    if {t['witness_capture'] for t in c}&{t['witness_capture'] for t in r}:
        raise ValueError('witness receipt recycled across calibration and eval')
    a=mean(v['s0']*v['x'] for v in c); b=mean(v['s1']*v['y'] for v in c); z=mean(v['s1']*v['z'] for v in c)
    u=mean(v['x']*v['y'] for v in r); v=mean(v['x']*v['z'] for v in r); t=mean(v['y']*v['z'] for v in r)
    status='CONDITIONAL_ESTIMATES_ONLY'; point=None; rates=None
    try:
        if a<=0 or z<=0 or b<0 or b>=1:raise ValueError('point estimate not in invertible model')
        c0=(u-b*b+(b/z)*(t-v))/(1-b*b); d=v/(a*z); dc=(t-b*z+b*z*c0)/(a*z)
        point=dict(zip(Q,map(float,((c0+dc)/2,(c0-dc)/2,(1-c0+d-dc)/2,(1-c0-d+dc)/2))))
        ec=err_width(len(c),alpha); er=err_width(len(r),alpha)
        aa,bb,zz=[clip(interval(h,ec),0.,1.) for h in (a,b,z)]
        uu,vv,tt=[clip(interval(h,er)) for h in (u,v,t)]
        raw=box(aa,bb,zz,uu,vv,tt)
        rates=dict(zip(Q,[clip(j,0.,1.) for j in raw]))
    except (ValueError,ZeroDivisionError) as e:
        status='ABSTAIN: '+str(e)
    answer={'mode':mode,'calibration_sha256':digest(cal),'blind_sha256':digest(blind),'n_cal':len(c),'n_blind':len(r),
            'alpha':alpha,'status':status,'reliability_point':[float(a),float(b),float(z)],
            'observation_moments':[float(u),float(v),float(t)],'four_cells_point':point,
            'conditional_boxes':rates,'calibration_conditionals_unqualified':diagnostics(c)}
    print(emit(out,answer))

def audit(blind,label,pre,token):
    p=read(pre)
    if digest(pre)!=token or p['blind_sha256']!=digest(blind):
        raise ValueError('precommit or original blind report mismatch')
    mode,x=series(blind,'blind'); m2,y=series(label,'audit')
    assert mode==m2==p['mode']
    key=lambda r:tuple(r[k] for k in ('id','parent','old_tick','later_tick'))
    b={key(r):r for r in x}; lab={key(r):r for r in y}
    assert set(b)==set(lab)
    count=Counter()
    for k,r in b.items():
        v=lab[k]
        if v['copy'] and r['y']!=r['x']:raise ValueError('illegal literal copy receipt')
        case=('copy' if v['copy'] else 'live')+('_same' if v['s0']==v['s1'] else '_changed')
        count[case]+=1
    obs={k:count[k]/len(x) for k in Q}
    print(norm({'mode':mode,'precommit_sha256':token,'audit_truth_sha256':digest(label),
                'controller_class_frequencies':obs,
                'all_controller_frequencies_in_conditional_box':None if p['conditional_boxes'] is None else all(
                  p['conditional_boxes'][k][0]<=obs[k]<=p['conditional_boxes'][k][1] for k in Q)}),end='')

def fixture(out,n):
    rng=random.Random(2701601)
    out.mkdir(parents=True,exist_ok=True)
    trip={'cal':[],'blind':[],'audit':[]}
    sgn=lambda:-1 if rng.randrange(4)==0 else 1
    for stage in ('cal','blind'):
        for k in range(n):
            s0=rng.choice(SIGNS)
            if stage=='cal':
                delta=rng.choice(SIGNS);cop=False
            else:
                role=rng.randrange(10)
                cop=role<4
                delta=1 if role<3 or 4<=role<6 else -1
            s1=delta*s0
            x=s0*sgn();actual_y=s1*sgn();z=s1*sgn()
            y=x if cop else actual_y
            ids={'id':f'{stage}-{k:05d}','parent':f'{stage}-synthetic',
                 'old_tick':4*k,'later_tick':4*k+1}
            states={'s0':s0,'s1':s1,'physical_reference':f'{stage}-{k:05d}-synthetic-latents'}
            r={**ids,'witness_tick':4*k+1,'old_iftag':f'{stage}-{k:05d}-old',
               'later_iftag':f'{stage}-{k:05d}-late','primary_lane':'primary',
               'witness_lane':'external','witness_capture':f'{stage}-{k:05d}-z',
               'admitted_controlled_timing':True,'x':x,'y':y,'z':z}
            if stage=='cal':
                trip['cal'].append(r|states)
            else:
                trip['blind'].append(r)
                trip['audit'].append(ids|states|{'copy':cop})
    for stage,t in trip.items():
        emit(out/f'{stage}.json',{'stage':stage,'source_mode':'SYNTHETIC','trials':t})

if __name__=='__main__':
    p=argparse.ArgumentParser(); sp=p.add_subparsers(dest='step',required=True)
    f=sp.add_parser('fixture');f.add_argument('out',type=Path);f.add_argument('--n',type=int,default=16384)
    c=sp.add_parser('commit'); c.add_argument('cal',type=Path);c.add_argument('blind',type=Path)
    c.add_argument('out',type=Path);c.add_argument('--alpha',type=float,default=.05)
    a=sp.add_parser('audit'); a.add_argument('blind',type=Path);a.add_argument('label',type=Path)
    a.add_argument('pre',type=Path);a.add_argument('token')
    v=p.parse_args()
    if v.step=='fixture':fixture(v.out,v.n)
    elif v.step=='commit':commit(v.cal,v.blind,v.out,v.alpha)
    else:audit(v.blind,v.label,v.pre,v.token)
