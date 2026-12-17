"""No-fit V42 mixed-vs-hard-top control on the remaining frozen 115 layouts.

The exact previously approved connector is optional only through the
established private local checkpoint path supplied by the caller. No Qwen,
tokenizer, raw waveform, new samples, CUDA, training, or native replay.
"""
import argparse
from collections import Counter,defaultdict
import json
import os
from pathlib import Path
import sys
from types import SimpleNamespace

from connector_attribution42 import digest,read,rows,read_private_connector,project,stat
from connector_inverse_witness42 import eligible,reconstruct_from_projected
from preprojection_v39_witness42 import decide,overlap

def winner(y,np,tally):
    """First maximal saved weight in serialized order. Never uses truth."""
    x=np.zeros_like(y.x);w=np.zeros_like(y.w)
    for k,row in enumerate(y.w):
        assert np.isfinite(row).all() and row.max()>0
        j=int(np.argmax(row))
        tally['posterior_ties']+=int(int(np.sum(row==row[j]))>1)
        x[k,0]=y.x[k,j];w[k,0]=1.
    return SimpleNamespace(x=x,w=w)

def bucket(q):
    # Predefined absolute posterior confidence bins, no outcome quantiles.
    assert 0<q<=1
    if q<.5:return 'under_0.50'
    if q<.9:return '0.50_to_0.90'
    if q<.99:return '0.90_to_0.99'
    if q<1:return '0.99_to_1'
    return 'exact_FP32_1'

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--custodian-held',required=True,type=Path)
    ap.add_argument('--scalar-dir',required=True,type=Path)
    ap.add_argument('--connector',required=True,type=Path)
    a=ap.parse_args()
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    os.environ['CUDA_VISIBLE_DEVICES']=''
    for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
    import numpy as np,torch as t,dataset42 as d
    t.set_num_threads(1)
    local=Path(__file__).parent
    l=read(a.scalar_dir/'provider-return.json')['ledger']
    assert all(digest(a.scalar_dir/k)==l[k]['sha256'] for k in ('AUDIT-CONTRACT.json','checkpoints.json'))
    assert digest(Path(d.__file__))==read(a.scalar_dir/'AUDIT-CONTRACT.json')['audit_source']['dataset42.py']
    assert d.accepted()
    sys.path.insert(0,str(d.V39/'impl'));import soft39 as soft
    c=read(local/'V42-FINAL-COMMIT.json')
    assert c['connector']['parameter_root']==read(a.scalar_dir/'checkpoints.json')['after']['connector_sha']
    W,bias=read_private_connector(a.connector,c,t,np)
    with t.no_grad():pinv=t.linalg.pinv(W.to(t.float64))
    br=a.custodian_held;m=read(br/'bank.json')
    assert all(digest(br/n)==m['files'][n] for n in ('input.jsonl','truth.jsonl','features.bin'))
    R={q['id']:q for q in rows(br/'input.jsonl') if q['domain']=='wave' and q['mother']<4}
    G={q['id']:q for q in rows(br/'truth.jsonl') if q['id'] in R}
    assert len(R)==len(G)==36
    counts=defaultdict(Counter);con=defaultdict(Counter);special=Counter();rec=defaultdict(set)
    raw_conf=[];margin_delta=[]
    mods=('posterior_mixture','hard_top_direct','hard_top_project_FP32_left_inverse','hard_top_project_BF16_left_inverse')
    def variants(f):
        top=winner(f,np,special)
        y=project(top,W,bias,t,mode='FP32')
        v=[f,top,reconstruct_from_projected(y,pinv,bias,t,np),
           reconstruct_from_projected(y.to(t.bfloat16),pinv,bias,t,np)]
        assert all(x is not None for x in v),'inverse saturation in this witness; no tolerance or reselection'
        return v
    with t.no_grad():
     for key,root in R.items():
        g=G[key]
        assert g['root_sha']==root['root_sha']
        rc=[d.feature_read(br/'features.bin',root['refs'][str(j)]) for j in range(10)]
        rv=[variants(q) for q in rc]
        for l0 in range(4):
            f=d.feature_read(br/'features.bin',root['main'][str(l0)]['features'])
            if eligible(f):continue # the previous two-singles layout panel is explicitly excluded
            fv=variants(f)
            rec[root['condition']].add(key)
            special['mixed_layouts']+=1
            result=[]
            for mode,ff in enumerate(fv):
                z,s=decide(ff,[q[mode] for q in rv],tally=Counter(),np=np,soft=soft)
                result.append((z,s))
            # The labels below are introduced only after all four causal
            # input transforms and both-slot native-free decisions complete.
            for j in range(10):
                fam=d.FAMILIES[j//2]
                pmin=float(min(float(np.min(f.w.max(axis=-1))),float(rc[j].w.max())))
                raw_conf.append(pmin)
                pu=bucket(pmin); truth=g['layouts'][l0]['at'][j%2]
                m0,b0=result[0][0][j],result[0][1][j]
                for mode,(vq,slots) in zip(mods,result,strict=True):
                    z=vq[j]
                    kk=[counts[mode,fam,pu],con[mode,root['condition'],fam]]
                    right=z['decision']=='A' and overlap(z['interval'],[truth,truth+768])>=96 if j<2 else z['decision']=='R'
                    for box in kk:
                        box['n']+=1;box['right']+=int(right);box['admit']+=int(z['decision']=='A')
                        box['reject']+=int(z['decision']=='R');box['abstain']+=int(z['decision']=='U')
                        box['both_slots_compatible']+=int(slots[j]==2);box['no_compatible_pair']+=int(not slots[j])
                        box['decision_disagrees_with_mixture']+=int(z['decision']!=m0['decision'])
                        box['interval_disagrees_with_mixture']+=int(z['interval']!=m0['interval'])
                        box['wrong_slot_after_competition']+=int(j<2 and z['diag'].get('event') is not None and
                            sorted((0,1),key=lambda k:g['layouts'][l0]['at'][k])[z['diag']['event']]!=j)
                th=result[1][0][j]['score']
                if th is not None and m0['score'] is not None:margin_delta.append(abs(th-m0['score']))
    assert special['mixed_layouts']==115
    sums=defaultdict(Counter)
    for (mode,fam,p),q in counts.items():sums[mode+'/'+fam].update(q)
    assert all(sums[t+'/true']['n']==230 for t in mods)
    print(json.dumps(dict(scope='post-hoc matched no-fit control: first four roots per condition, 115 formerly uncovered layouts; not a Qwen-effect measure',
        transformations=list(mods),root_counts_by_condition={k:len(v) for k,v in rec.items()},counts=special,
        minimum_of_two_main_and_ref_max_posterior=stat(np,raw_conf),direct_hard_vs_mixture_absolute_score_delta=stat(np,margin_delta),
        confidence_definition='min(max posterior of slot0, slot1 and reference), measured on original arrays; not used to select outcome',
        totals=sums,by_posterior_bucket={'/'.join(k):v for k,v in counts.items()},by_condition={'/'.join(k):v for k,v in con.items()},
        data_sha=dict(connector=c['connector']['sha256'],feature_bank=m['files']['features.bin'],frozen_soft39=digest(Path(soft.__file__))),
        limits=['hard-top chooses from observation posterior only, with serialized first tie, never truth or reference identity',
                'hard-top retains 24/12 visible dimensions; truth is evaluated only after the original V39 matcher',
                'analytic inverse applies only after forcing single active; this cannot establish original nonlinear mixture invertibility',
                'CPU FP32 and explicitly simulated output BF16 rounding; does not run Qwen or measure effects on native output']),sort_keys=True,indent=2,allow_nan=False))
if __name__=='__main__':main()

