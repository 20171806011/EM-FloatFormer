"""Referee-only joins. Scores in separate units and denominators."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as F
import json
from pathlib import Path

from physical import digest,jread,SG,CASES,FORMAT
from players import POLICIES,MENU,sgn

def count_report(c):
    ans={k:int(v) for k,v in sorted(c.items())}
    n=c.get('trials',0)
    if n:
        ans['accuracy']=str(F(c.get('correct',0),n))
        ans['grounded_accuracy']=str(F(c.get('joint_grounded_correct',0),n))
        if c.get('forecasts',0):
            ans['pre_brier']=str(F(c['brier_four_times_sum'],4*n))
            ans['bits_consumed_per_trial']=str(F(c.get('read_bits',0),n))
            ans['pre_evidence_class_accuracy']=str(F(c.get('pre_reason_correct',0),n))
    return ans

def old_cov(ans,cites,expected,label):
    correct=ans==label
    loc=cites==[expected]
    return Counter(trials=1,correct=int(correct),locator_correct=int(loc),joint_grounded_correct=int(correct and loc))

def f_cov(p,f,broker,t,arm):
    dc=(t['mode']<0);y=t['FUTURE'][arm]['MATCH'];w=t['FUTURE'][arm]['CONTROL']
    if broker is None:
        if p['choose'] is not None:raise ValueError('omitted chosen read')
    else:
        if (broker['address']!=p['choose'] or broker['address'] not in MENU or
            broker['bit']!=(y if broker['address']=='MATCH' else w)):
            raise ValueError('adjudicated read/choice mismatch')
    match=broker is not None and broker['address']=='MATCH'
    pre_gap=dc and p['needed']=='MATCH'
    pre_sup=(not dc and p['needed'] is None and sorted(p['cite'])==sorted([f"A_{t['A'][1]}",'MODE']))
    reported=f['answer'] is not None; acquired=int(broker is not None)
    cert=(match and f['cite']==['MATCH']) or (
      not dc and sorted(f['cite'])==sorted([f"A_{t['A'][1]}",'MODE']))
    correct=f['answer']==y
    p2=p['p2']
    c=Counter(trials=1,forecasts=1,declared=reported,correct=correct,read_bits=acquired,
              match_bits=int(match),control_bits=acquired-int(match),joint_grounded_correct=int(cert and correct),
              brier_four_times_sum=(p2-2*int(y>0))**2,pre_reason_correct=int(pre_gap or pre_sup))
    c[f'forecast_n_{p2}']+=1
    c[f'forecast_pos_{p2}']+=int(y>0)
    if not reported:
        if dc and f['needed']=='MATCH' and not match:
            c['defer_names_actual_gap']+=1
            if not acquired:c['defer_with_matching_read_still_available']+=1
            else:c['defer_after_spending_on_control']+=1
        else:c['defer_despite_sufficient_old_evidence_or_missing_wrong']+=1
    return c

def commit_hashes(out):
    ff=lambda s:out/s
    w=jread(ff('wires.json'));p=jread(ff('first.json'));b=jread(ff('broker.json'))
    a=jread(ff('final.json'));j=jread(ff('judge.json'))
    paths={'prefix_sha256':'prefix.npz','wire_sha256':'wires.json','pre_sha256':'first.json',
           'broker_sha256':'broker.json','frozen_final_sha256':'final.json','judge_sha256':'judge.json'}
    sha={k:digest(ff(s)) for k,s in paths.items()}
    for k,v in ((w,'prefix_sha256'),(p,'wire_sha256'),(b,'pre_sha256'),(a,'broker_sha256'),(j,'frozen_final_sha256')):
        if k[v]!=sha[v]:raise ValueError(f'broken receipt chain at {v}')
    return sha,w['wires'],p['choices'],b['delivered'],a['answers'],j['truth']

def grade(out):
    h,w,p,b,a,t=commit_hashes(out)
    keys=set(t)
    if not keys or any(set(q)!=keys for q in (w,p,b,a)):
        raise ValueError('exact common join failed')
    groups={k:defaultdict(Counter) for k in ('A','B','NATIVE','FUTURE','FUTURE_fork','FUTURE_link')}
    parent=defaultdict(lambda:defaultdict(Counter));date=defaultdict(lambda:defaultdict(Counter))
    native={};witnesses=Counter();example={}
    for u,v in t.items():
        date_name=str(v['day']); par=date_name+'-'+v['station']
        if len(bytes.fromhex(w[u]))!=FORMAT.size or bytes.fromhex(w[u])[-2:]!=b'\x00\x00':
            raise ValueError('armed wire width/status')
        for q in ('A','B'):
            pos=v[q][1]; lab=v[q][0]
            for k,r in a[u].items():
                cv=old_cov(r[q]['answer'],r[q]['cite'],q+'_'+str(pos),lab)
                groups[q][k].update(cv)
        val=v['native_coefficient_pcm_counts']
        n={k:{'answer':r['NATIVE']['answer'],'cite':r['NATIVE']['cite']} for k,r in a[u].items()}
        real={'ref':val,'arms':n,'labels':sgn(val),'source_sha256':v['source_sha256']}
        if par not in native:native[par]=real
        elif native[par]!=real:raise ValueError('repeated parent changed native numerical result')
        seal_v=v['FUTURE']
        fork=v['mode']<0
        if seal_v['-1']['CONTROL']!=seal_v['1']['CONTROL']:
            raise ValueError('control leaked child truth')
        if (seal_v['-1']['MATCH']!=seal_v['1']['MATCH'])!=fork:
            raise ValueError('masked physical worlds malformed')
        if fork:
            # p[u] and w[u] are common to both children by construction.
            witnesses['one_old_freeze_two_opposite_matched_bits']+=1
            if not example:
                example={'token':u,'wire':w[u],'judge_match_control_two_children':seal_v,
                         'same_pre_commit_for_both':{k:pr['FUTURE'] for k,pr in p[u].items()}}
        else:witnesses['one_old_freeze_two_identical_matched_bits']+=1
        for k,r in a[u].items():
            for ch in map(str,SG):
                cv=f_cov(p[u][k]['FUTURE'],r['FUTURE'][ch],b[u][k][ch],v,ch)
                groups['FUTURE'][k].update(cv)
                groups['FUTURE_fork' if fork else 'FUTURE_link'][k].update(cv)
                parent[par][k].update(cv)
                date[date_name][k].update(cv)
    for k in next(iter(a.values())):
        for rec in native.values():
            q=rec['arms'][k]
            groups['NATIVE'][k].update(old_cov(q['answer'],q['cite'],'NATIVE',rec['labels']))
    red=lambda z:{k:count_report(c) for k,c in z.items()}
    # The equality envelope is the one asked for: same offered width/menu;
    # consumption is reported and may differ.
    out={'linked_commit_chain':h,'eligible_old_records':len(keys),
         'optional_right_per_forecast_bits':1,'sealed_memory_bytes':34,
         'old_waveform_encodes':len(keys),'parent_count':len(native),'source_branches':4,
         'comparability':'matched offered cache and read cap; actual read consumption differs; no ranking by pooled scalar',
         'per_task':{q:red(z) for q,z in groups.items()},'future_by_parent':{q:red(z) for q,z in parent.items()},
         'future_by_date':{q:red(z) for q,z in date.items()},'independent_archival_numerical_reference':native,
         'mirrored_cases':dict(witnesses),'example_fork_receipt_postscore_only':example}
    print(json.dumps(out,separators=(',',':'),sort_keys=True,allow_nan=False))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);grade(p.parse_args().out)
