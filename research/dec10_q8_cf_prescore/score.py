"""Adjudicate committed forecasts using jointly recorded candidate windows and tachymeter."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from common import ARMS,CAL,HOLD,GAP_MAX,MIN_GAIN,average,choose_max,choose_min,digest,eid,fitmean,load,truth_y

POLICIES=('risk','old_quality','dev_fixed','always_A','always_D','oracle')
BASELINES=('old_quality','dev_fixed')

def require_join(items,qualify=None):
    rows={eid(r):r for r in items if qualify is None or qualify(r)}
    if len(rows)!=sum(1 for r in items if qualify is None or qualify(r)):
        raise ValueError('duplicate receipt key')
    return rows

def summarize(rows):
    def arm(u,p): return u['arms'][p]
    def wmse(seq,p): return average(v['actual_risks_m2'][arm(v,p)] for v in seq)
    def paired(seq,base):
        deltas=[v['actual_risks_m2'][arm(v,base)]-v['actual_risks_m2'][arm(v,'risk')] for v in seq]
        md=average(deltas)
        bp=wmse(seq,base)
        d=average(abs(v['candidate_x_m'][arm(v,'risk')]-v['candidate_x_m'][arm(v,base)]) for v in seq)
        W,L,T=sum(x>0 for x in deltas),sum(x<0 for x in deltas),sum(x==0 for x in deltas)
        return {'risk_gain_m2':md,'risk_reduction_fraction':md/bp if bp>0 else None,
                'win_loss_tie':[W,L,T],'mean_abs_position_disagreement_m':d,
                'strict_sign_reference_radius_m':max(0.,md)/(2*d) if d>0 else None}
    use=[u for u in rows if u['eligibility']=='scored']
    excluded={e:sum(r['eligibility']==e for r in rows) for e in ('timing','tachymeter')}
    rank_hits=sum(arm(r,'risk')==arm(r,'oracle') for r in use if r['actual_risks_m2']['A']!=r['actual_risks_m2']['D'])
    mm={'attempts':len(rows),'scored':len(use),'scored_excerpts':len({u['id']['window'] for u in use}),
        'scored_gaps_seconds':[min((u['gap_s'] for u in use),default=None), max((u['gap_s'] for u in use),default=None)],
        'excluded':excluded,'post_outcome_risk_rank_hits':rank_hits,
        'post_outcome_risk_rank_non_ties':sum(u['actual_risks_m2']['A']!=u['actual_risks_m2']['D'] for u in use),
        'arm_counts_attempted':{p:{a:sum(arm(r,p)==a for r in rows) for a in ARMS}
                               for p in ('risk','old_quality','dev_fixed')},
        'arm_counts_scored':{p:{a:sum(arm(r,p)==a for r in use) for a in ARMS} for p in POLICIES}}
    if not use:
        mm.update({'mse_m2':None,'paired_vs':None,'passes':False})
        return mm
    mm['mse_m2']={p:wmse(use,p) for p in POLICIES}
    mm['prescore_m2']={'mean_forecast':{a:average(u['future_risks_m2'][a] for u in use) for a in ARMS},
                       'mean_actual':{a:average(u['actual_risks_m2'][a] for u in use) for a in ARMS},
                       'paired_margin_mae':average(abs((u['future_risks_m2']['A']-u['future_risks_m2']['D'])-
                                                      (u['actual_risks_m2']['A']-u['actual_risks_m2']['D'])) for u in use)}
    mm['paired_vs']={p:paired(use,p) for p in POLICIES if p not in ('risk','oracle')}
    enough=len(use)>=8 and mm['scored_excerpts']>=3 and all(mm['mse_m2'][p]>0 for p in BASELINES)
    mm['coverage_and_nonzero_baselines']=enough
    mm['passes']=enough and all(mm['arm_counts_scored']['risk'][a]>0 for a in ARMS) and all(
         mm['mse_m2']['risk'] <= (1-MIN_GAIN)*mm['mse_m2'][c] for c in BASELINES)
    return mm

def score(run,commit):
    forecast=load(run/'forecasts.json')
    book=load(run/'book.json')
    blind=load(run/'blind.json')
    assert digest(run/'forecasts.json')==commit and digest(run/'book.json')==forecast['book_sha256']
    assert digest(run/'blind.json')==forecast['blind_sha256'] and book['dev_only']==CAL
    candidates=load(run/'candidates.json'); external=load(run/'truth.json')
    prior=require_join(forecast['episodes'])
    blind_h=require_join(blind['episodes'],lambda r: r['id']['parent'] in HOLD)
    cand=require_join(candidates['episodes'])
    truth=require_join(external['episodes'])
    if not set(prior)==set(cand)==set(truth)==set(blind_h) or set(
        r['id']['parent'] for r in prior.values())!=set(HOLD) or len(prior)!=24:
        raise ValueError('exact forecast/receipt/truth join failed')
    rows=[]
    for i,r in prior.items():
        c,t=cand[i],truth[i]
        if set(c)!= {'id','new'} or set(t)!= {'id','truth'} or set(c['new'])!=set(ARMS):
            raise ValueError('candidate/target field separation failed')
        uid=r['id']
        gap=uid['times'][-1]-uid['times'][-2]
        y=truth_y(t['truth'])
        arms=r['arms']|{'always_A':'A','always_D':'D'}
        assert book['fixed']==forecast['fixed']==arms['dev_fixed']==choose_min(book['dev_rmse_sq'])
        assert arms['risk']==choose_min(r['future_risks_m2']) and arms['old_quality']==choose_max(r['old_quality'])
        record={**r,'gap_s':gap,'arms':arms,'reference_x_m':t['truth']['x'],
            'tachymeter_interp_age_s':t['truth']['age']}
        if gap>GAP_MAX:
            record['eligibility']='timing'
        elif y is None:
            record['eligibility']='tachymeter'
        else:
            record['eligibility']='scored'
            # Each branch calls the same decoder on that arm only. That is also
            # exactly what would happen if the other spatial window were withheld.
            xpos={a:fitmean(c['new'][a]['h'],book['arm_answer_reference'][a]) for a in ARMS}
            q={a:(xpos[a]-y)**2 for a in ARMS}
            record.update({'candidate_x_m':xpos,'actual_risks_m2':q,'arms':arms|{'oracle':choose_min(q)}})
        rows.append(record)
    by_parent={n:summarize([r for r in rows if r['id']['parent']==n]) for n in HOLD}
    gate='GO' if all(v['passes'] for v in by_parent.values()) else (
      'UNDERCOVERED' if not all(v.get('coverage_and_nonzero_baselines',False) for v in by_parent.values())
      else 'NO_GO')
    obj={'forecast_sha256':commit,'book_sha256':forecast['book_sha256'],
         **{f'{k}_sha256':digest(run/f'{k}.json') for k in ('blind','candidates','truth')},
         'gate':gate,'fixed':book['fixed'],'cache_bytes':forecast['episode_cache_bytes'],
         'dev_refs_per_arm':{a:len(book['arm_answer_reference'][a]) for a in ARMS},
         'dev_episode_scores':len(book['dev_eligible_outcomes']),'dev_mean_cross_excerpt_loss_m2':book['dev_rmse_sq'],
         'dev_x_m_interval':[min(v[2] for v in book['arm_answer_reference']['A']),
                             max(v[2] for v in book['arm_answer_reference']['A'])],
         'by_parent':by_parent,'rows':rows}
    print(json.dumps(obj,sort_keys=True,separators=(',',':'),allow_nan=False))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path);p.add_argument('--commit',required=True)
    args=p.parse_args()
    score(args.out,args.commit)
