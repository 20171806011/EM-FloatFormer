"""No-fit, two-slot V39 witness from V42's actual sealed preprojection arrays.

Not a new primary gate. No raw I/Q, labels, IDs, waveform generation,
checkpoint, embeddings, model or GPU are used by reconstruct() or decide().
"""
from __future__ import annotations
import argparse
from collections import Counter,defaultdict
import hashlib
import json
import math
import os
from pathlib import Path
import sys

def rows(p):
    with Path(p).open() as f:
        for r in f:yield json.loads(r)
def rd(p):return json.loads(Path(p).read_text())
def h(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def overlap(x,y):
    return 0 if x is None else max(0,min(x[1],y[1])-max(x[0],y[0]))

def reconstruct(shape,*,main,tally,np,soft):
    """Invert only the documented observed fields required by V39 match.

    Period comes from cardinality n=ceil(768/period), not condition or ID.
    Unknown phase/CFO/offset are ignored by match after z/var extraction.
    Reconstruct FP32-clipped logvar and normalized weights as actually
    available. Zero FP32 weights are excluded, not recovered from raw data.
    """
    inv={(soft.PACKET+p-1)//p:p for p in range(4,13)}
    assert len(inv)==9 and len(shape.x)==(2 if main else 1)
    answer=[]
    for e in range(len(shape.x)):
        xx=shape.x[e];w=shape.w[e].astype(np.float64)
        assert np.isfinite(w).all() and np.all(w>=0) and w.sum()>0
        active=[]
        for k in range(3):
            t=xx[k,:,:80].reshape(12,16,5)
            assert np.all((t[...,4]==0)|(t[...,4]==1))
            f=t[t[...,4]>0].astype(np.float64)
            if w[k]==0:
                tally['zero_weight_nonempty']+=int(bool(len(f)))
                continue
            n=len(f);p=inv[n]
            z=f[:,0]+1j*f[:,1]
            lv=5*f[:,2]
            tally['active_hypotheses']+=1
            tally['IQ_coordinates_on_clip_boundary']+=int(np.sum(np.abs(f[:,:2])>=4.))
            tally['logvar_coordinates_on_clip_boundary']+=int(np.sum((lv<=-10.)|(lv>=5.)))
            if main:
                # Exact original block0 is (start+32)/8192 prior to FP32.
                q=float(xx[k,0,-3]);assert 0<q<1
                start=q*soft.TOTAL-soft.PACKET/24
            else:start=0.
            active.append(soft.Hyp(p,start,0.,0.,0.,0.,math.log(w[k]/w.sum()),z,np.exp(lv)))
        answer.append(tuple(active))
    return tuple(answer)

def decide(main,refs,*,tally,np,soft):
    # Both candidate slots compete jointly under the unmodified original
    # independent-observation mixture and fixed +/-log(3) thresholds.
    ev=reconstruct(main,main=True,tally=tally,np=np,soft=soft)
    rh=[reconstruct(z,main=False,tally=tally,np=np,soft=soft)[0] for z in refs]
    evidence=soft.collect(ev,rh)
    pred=[soft._known(e,False) for e in evidence]
    return pred,[len({x[0] for x in e}) for e in evidence]

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--custodian-held',type=Path,required=True)
    ap.add_argument('--scalar-dir',type=Path,required=True)
    opt=ap.parse_args();b=opt.custodian_held;p=opt.scalar_dir
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
    import numpy as np
    import dataset42 as d
    cfg=rd(p/'AUDIT-CONTRACT.json');assert cfg['audit_source']['dataset42.py']==h(Path(d.__file__))
    receipt=rd(p/'provider-return.json')['ledger']['AUDIT-CONTRACT.json']
    assert h(p/'AUDIT-CONTRACT.json')==receipt['sha256']
    assert d.accepted()
    sys.path.insert(0,str(d.V39/'impl'));import soft39 as soft
    bm=rd(b/'bank.json')
    for f in ('input.jsonl','truth.jsonl','v39.jsonl','features.bin'):assert h(b/f)==bm['files'][f],f
    x={z['id']:z for z in rows(b/'input.jsonl') if z['domain']=='wave' and z['mother']<4}
    truth={z['id']:z for z in rows(b/'truth.jsonl') if z['id'] in x}
    orig={z['id']:z['trials'] for z in rows(b/'v39.jsonl') if z['id'] in x}
    assert len(x)==len(truth)==len(orig)==36
    assert Counter(y['condition'] for y in x.values())==dict.fromkeys(d.CONDITIONS,4)
    stats=defaultdict(Counter); fmeta=Counter(); slack=defaultdict(list)
    for key,m in x.items():
        refs=[d.feature_read(b/'features.bin',m['refs'][str(j)]) for j in range(10)]
        # No truth, reference-family metadata or hashes are inputs to decide().
        for l in range(4):
            arr=d.feature_read(b/'features.bin',m['main'][str(l)]['features'])
            pred,slots=decide(arr,refs,tally=fmeta,np=np,soft=soft)
            g=truth[key];u=g['layouts'][l];at=u['at'];anchor=m['main'][str(l)]['parent']['sha']
            hit=[]
            for j,(z,valid_slots) in enumerate(zip(pred,slots,strict=True)):
                k=f'L:{d.LAYOUTS[l]}/W:0/A2:{j}'
                q=orig[key][k]
                assert q['main_sha']==anchor and q['ref_sha']==g['refs'][j]['capture_sha']
                name=(m['condition'],d.FAMILIES[j//2]);r=stats[name]
                r['n']+=1;r['both_slots_compatible']+=int(valid_slots==2)
                r['winner_exists']+=int('event' in z['diag'])
                target=j%2
                winner=z['diag'].get('event')
                order=sorted(range(2),key=lambda k:at[k])
                wrong_relative=(winner is not None and order[winner]!=target)
                if j<2:
                    r['correct_competing_slot']+=int(winner is not None and not wrong_relative)
                    interval=[at[target],at[target]+768]
                    success=z['decision']=='A' and overlap(z['interval'],interval)>=96
                else:success=z['decision']=='R'
                r['success']+=int(success)
                r['admit']+=int(z['decision']=='A');r['reject']+=int(z['decision']=='R');r['abstain']+=int(z['decision']=='U')
                r['identical_original_decision']+=int(z['decision']==q['decision'])
                r['identical_original_interval']+=int(z['interval']==q['interval'])
                r['exact_accept_reject_disagreement']+=int((z['decision'],q['decision']) in (('A','R'),('R','A')))
                v=z['score']
                if v is not None:slack[name].append(min(abs(v-soft.LOG3),abs(v+soft.LOG3)))
                hit.append(success)
            stats[m['condition'],'true_vs_edit2_pair']['strict_both']+=int(hit[0] and hit[4])+int(hit[1] and hit[5])
            stats[m['condition'],'true_vs_edit2_pair']['n']+=2
    totals=defaultdict(Counter)
    for (c,f),v in stats.items():totals[f].update(v)
    n=totals['true']['n']; assert n==288 and sum(totals[f]['n'] for f in d.FAMILIES)==1440
    out=dict(scope='retrospective no-fit diagnostic, fixed first 4 roots per physical cell, all 4 physical layouts and all 10 references; no new deployment gate',
         sibling_slots='both compete in original soft39.collect and soft39._known(hard=False); original thresholds unchanged',
         data_sources={'held_feature_bank_sha':bm['files']['features.bin'],'V39_soft_sha':h(Path(soft.__file__))},
         totals=totals,cells={'/'.join(k):v for k,v in stats.items()},array_reconstruction=fmeta,
         minimum_absolute_log_BF_threshold_distance=min(min(z) for z in slack.values()),
         threshold_distances_by_cell={'/'.join(k):min(v) for k,v in slack.items()},
         limitations=['same analysis after frozen V42 scores, no threshold changes or fit',
                      'FP32 bank rounding, clipping and possible zero-weight components prevent bit-level equivalence with original reference hypotheses',
                      'position reconstructs from block0, not from known truth or observational metadata',
                      'no inference changes, projection weights, BF16 learned projection, raw waveforms or GPU state accessed'])
    print(json.dumps(out,sort_keys=True,allow_nan=False,indent=2))
if __name__=='__main__':main()

