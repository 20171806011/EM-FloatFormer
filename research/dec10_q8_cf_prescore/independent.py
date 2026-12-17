"""Cross-check paired replay with exact binary rational arithmetic on released features.
This verifies numerical scoring and protocol receipts, not how raw CSI was estimated.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import struct

ARMS=('A','D')
TO=F(float(.2))
HI=F(1,2)
POLS=('risk','old_quality','dev_fixed','always_A','always_D','oracle')

def mean(vals):
    xs=list(vals)
    return sum(xs,F()) / len(xs)

def shape(vec):
    assert len(vec)==12
    return tuple(F(v) for v in vec)

def meanvec(xs):
    return tuple(mean(l) for l in zip(*xs))

def nearest(vec,ref):
    dc=lambda z:sum((a-b)**2 for a,b in zip(vec,z[0]))
    return mean(z[2] for z in sorted(ref,key=lambda z:(dc(z),z[1]))[:3])

def read(p):
    return json.loads(p.read_bytes())

def age(x):
    return x['x'] is not None and x['age'] is not None and 0<=F(x['age'])<=HI

def f32(x):
    return struct.unpack('<f',struct.pack('<f',float(x)))[0]

def key(r):
    v=r['id']
    return (v['parent'],v['window'],v['episode'],tuple(v['ordinals']),tuple(v['times']),tuple(v['packet_sha256']))

def gap(r):
    return F(r['id']['times'][-1])-F(r['id']['times'][-2])

def check(res,run):
    fore=read(run/'forecasts.json')
    assert sha256((run/'forecasts.json').read_bytes()).hexdigest()==res['forecast_sha256']
    for name in ('blind','book','candidates','truth'):
        assert sha256((run/f'{name}.json').read_bytes()).hexdigest()==res[f'{name}_sha256']
    bix={key(r):r for r in read(run/'blind.json')['episodes']}
    fix={key(r):r for r in fore['episodes']}
    rc={key(r):r['new'] for r in read(run/'candidates.json')['episodes']}
    ty={key(r):r['truth'] for r in read(run/'truth.json')['episodes']}
    assert set(fix)==set(rc)==set(ty)=={key(r) for r in res['rows']}
    assert set(fix)<set(bix) and len(fix)==24
    refs={a:[] for a in ARMS}; cv={a:[] for a in ARMS}
    cal=[r for r in bix.values() if r['id']['parent']=='cf13']
    refs_time=[]; test_time=[min(k[4]) for k in fix]
    for r in cal:
        for h,y,oid,t in zip(r['old']+[r['new']],r['truth'],r['id']['ordinals'],r['id']['times']):
            if age(y):
                for a in ARMS:
                    refs[a].append((shape(h[a]['h']),oid,F(y['x']),r['id']['window']))
                refs_time.append(t)
    assert max(refs_time)<min(test_time)
    assert len(refs_time)==48
    for r in cal:
        tr=r['truth'][-1]
        if not age(tr) or gap(r)>TO:continue
        for a in ARMS:
            p=nearest(shape(r['new'][a]['h']),[q for q in refs[a] if q[3]!=r['id']['window']])
            e=(p-F(tr['x']))**2
            old=meanvec([shape(v[a]['h']) for v in r['old']])
            cv[a].append((old,r['id']['ordinals'][-1],e))
    fixed=min(ARMS,key=lambda a:mean(z[2] for z in cv[a]))
    assert fixed=='A'==res['fixed'] and all(len(cv[a])==11 for a in ARMS)
    for a in ARMS:
        assert abs(float(mean(z[2] for z in cv[a]))-res['dev_mean_cross_excerpt_loss_m2'][a])<1e-12
    loo=min(max(c[2] for c in refs[a]) for a in ARMS)
    lob=max(min(c[2] for c in refs[a]) for a in ARMS)
    ag={n:{p:[] for p in POLS} for n in ('cf14','cf15')}
    eligibility=Counter(); floors={n:[] for n in ag}; outside=Counter()
    risk_hit=Counter()
    for q in res['rows']:
        i=key(q)
        assert set(bix[i])=={'id','old'}
        assert q['reference_x_m']==ty[i]['x'] and q['tachymeter_interp_age_s']==ty[i]['age']
        if gap(q)>TO:
            state='timing'
        elif not age(ty[i]):
            state='tachymeter'
        else:
            state='scored'
        assert state==q['eligibility']
        n=q['id']['parent']
        eligibility[n,state]+=1
        forecast={}; quality={}
        assert q['arms']['dev_fixed']==fixed and q['arms']['always_A']=='A' and q['arms']['always_D']=='D'
        for a in ARMS:
            prior=bix[i]['old']
            xold=meanvec([shape(v[a]['h']) for v in prior])
            forecast[a]=nearest(xold,cv[a])
            quality[a]=mean(F(v[a]['snr_reported']) for v in prior)
            assert f32(forecast[a])==fix[i]['future_risks_m2'][a]==q['future_risks_m2'][a]
            assert f32(quality[a])==fix[i]['old_quality'][a]==q['old_quality'][a]
        route=min(ARMS,key=lambda a:f32(forecast[a]))
        qs=max(ARMS,key=lambda a:f32(quality[a]))
        assert route==fix[i]['arms']['risk']==q['arms']['risk']
        assert qs==fix[i]['arms']['old_quality']==q['arms']['old_quality']
        if state!='scored': continue
        y=F(ty[i]['x'])
        preds={a:nearest(shape(rc[i][a]['h']),refs[a]) for a in ARMS}
        evals={a:(y-p)**2 for a,p in preds.items()}
        for a in ARMS:
            assert abs(float(preds[a])-q['candidate_x_m'][a])<1e-12
            assert abs(float(evals[a])-q['actual_risks_m2'][a])<1e-12
        pstar=min(ARMS,key=lambda a:evals[a])
        assert q['arms']['oracle']==pstar
        for p in POLS:
            ag[n][p].append(evals[q['arms'][p]])
        risk_hit[n]+=route==pstar and evals['A']!=evals['D']
        outside[n]+=not(lob<=y<=loo)
        f=max(F(0),lob-y,y-loo)**2
        assert f<=evals['A'] and f<=evals['D']
        floors[n].append(f)
    out={}
    for n in ('cf14','cf15'):
        q=res['by_parent'][n]
        assert q['post_outcome_risk_rank_hits']==risk_hit[n]
        assert q['scored']==eligibility[n,'scored']
        assert q['excluded']=={x:eligibility[n,x] for x in ('timing','tachymeter')}
        for p in POLS:
            assert abs(float(mean(ag[n][p]))-q['mse_m2'][p])<1e-12
        out[n]={'x_outside_Cal13':outside[n], 'interval_floor_m2':float(mean(floors[n])),
                'common_exclusions':q['excluded']}
    print(json.dumps({'candidate_answers_agree_with_rational_reference':42,
                      'risk_forecasts_float32_agree_exactly':48,
                      'seed':None,'fixed_a_chosen_before_outcomes':fixed,
                      'by_parent_descriptive':out},sort_keys=True))

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('run',type=Path)
    p.add_argument('--result',type=Path,default=Path(__file__).parent/'RESULT.json')
    a=p.parse_args(); check(read(a.result),a.run)
