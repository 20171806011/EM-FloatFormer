"""Analytical no-fit connector witness on strictly single-active bank entries.

No claims on multi-hypothesis mixtures; no Qwen, tokenizer, raw I/Q or GPU.
Reads the same authorized connector and 36 already frozen RF mothers.
"""
from __future__ import annotations
import argparse
from collections import Counter,defaultdict
import json
import os
from pathlib import Path
import sys
from types import SimpleNamespace

from connector_attribution42 import digest,read,rows,read_private_connector,project,stat
from preprojection_v39_witness42 import decide,overlap

def eligible(z):
    single=all((w!=0.).sum()==1 for w in z.w)
    if single:assert all((w==1.).sum()==1 for w in z.w),'single active posterior lost exact unit sensor weight'
    return single
def reconstruct_from_projected(y,pinv,b,t,np):
    """Assumption single weight exactly one; no original array values enter."""
    scale=float(t.tensor(.13,dtype=t.float32))
    yy=y.to(t.float64).reshape(-1,12,896)/scale
    if not bool((yy.abs()<1.).all()):return None
    a=(t.atanh(yy)-b.to(t.float64))@pinv.T
    x=a.to(t.float32).numpy()
    z=np.zeros((len(x),3,12,83),dtype='<f4')
    z[:,0]=x
    # Physically recorded binary valid-mask encoding; round at midpoint.
    original_mask=z[:,0,:,:80].reshape(len(x),12,16,5)[...,4]
    original_mask[:]=original_mask>=.5
    w=np.zeros((len(x),3),dtype='<f4');w[:,0]=1.
    return SimpleNamespace(x=z,w=w)
def quality(z,r,np):
    # Only diagnostic error uses original preprojection input; identify
    # the one hypothesis by exactly unit posterior rather than truth.
    a=np.stack([z.x[j,int(np.argmax(w))] for j,w in enumerate(z.w)])
    b=r.x[:,0]
    return float(np.max(np.abs(a.astype(np.float64)-b)))

def main():
    opt=argparse.ArgumentParser()
    opt.add_argument('--custodian-held',required=True,type=Path)
    opt.add_argument('--scalar-dir',required=True,type=Path)
    opt.add_argument('--connector',required=True,type=Path)
    a=opt.parse_args()
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    os.environ['CUDA_VISIBLE_DEVICES']=''
    for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
    import numpy as np,torch as t,dataset42 as d
    t.set_num_threads(1)
    root=Path(__file__).parent;seals=read(a.scalar_dir/'provider-return.json')['ledger']
    assert all(digest(a.scalar_dir/k)==seals[k]['sha256'] for k in ('AUDIT-CONTRACT.json','checkpoints.json'))
    assert digest(Path(d.__file__))==read(a.scalar_dir/'AUDIT-CONTRACT.json')['audit_source']['dataset42.py']
    assert d.accepted()
    sys.path.insert(0,str(d.V39/'impl'));import soft39 as soft
    commit=read(root/'V42-FINAL-COMMIT.json')
    assert commit['connector']['parameter_root']==read(a.scalar_dir/'checkpoints.json')['after']['connector_sha']
    W,b=read_private_connector(a.connector,commit,t,np)
    with t.no_grad():
        pinv=t.linalg.pinv(W.to(t.float64))
        assert pinv.shape==(83,896) and int(t.linalg.matrix_rank(W.to(t.float64)))==83
    z=a.custodian_held
    bank=read(z/'bank.json')
    assert all(digest(z/k)==bank['files'][k] for k in ('input.jsonl','truth.jsonl','features.bin'))
    inp={m['id']:m for m in rows(z/'input.jsonl') if m['domain']=='wave' and m['mother']<4}
    truth={m['id']:m for m in rows(z/'truth.jsonl') if m['id'] in inp}
    assert len(inp)==len(truth)==36
    checked=Counter();stats=defaultdict(Counter);reconstruction_error=defaultdict(list)
    cell_used=defaultdict(set)
    with t.no_grad():
      for id,m in inp.items():
        info=truth[id]; c=m['condition']
        raw_ref=[d.feature_read(z/'features.bin',m['refs'][str(j)]) for j in range(10)]
        use_ref={}
        for j,x in enumerate(raw_ref):
            checked['reference_captures_total']+=1
            if not eligible(x):
                checked['reference_captures_not_single_active']+=1;continue
            checked['reference_captures_single_active']+=1
            y=project(x,W,b,t,mode='FP32')
            use_ref[j]={}
            for v,y0 in (('FP32',y),('direct_BF16_rounding',y.to(t.bfloat16))):
                rr=reconstruct_from_projected(y0,pinv,b,t,np)
                if rr is not None:
                    checked[v+'/reference_inverted']+=1
                    use_ref[j][v]=rr
                    reconstruction_error[v+'/ref'].append(quality(x,rr,np))
                else:checked[v+'/reference_saturation']+=1
        for l in range(4):
            main=d.feature_read(z/'features.bin',m['main'][str(l)]['features'])
            checked['main_layouts_total']+=1
            if not eligible(main):
                checked['main_layouts_not_single_active']+=1
                continue
            checked['main_layouts_both_single_active']+=1
            g=project(main,W,b,t,mode='FP32')
            for v,y in (('FP32',g),('direct_BF16_rounding',g.to(t.bfloat16))):
                mm=reconstruct_from_projected(y,pinv,b,t,np)
                if mm is None:
                    checked[v+'/main_saturation']+=1
                    continue
                reconstruction_error[v+'/main'].append(quality(main,mm,np))
                j0=[i for i in range(10) if i in use_ref and v in use_ref[i]]
                # Evaluation roles and true intervals are used only below
                # the returned original V39 two-slot match.
                if not j0:continue
                checked[v+'/layouts_scored']+=1
                p,slots=decide(mm,[use_ref[i][v] for i in j0],tally=Counter(),np=np,soft=soft)
                out={}
                for i,j,q in zip(j0,slots,p,strict=True):
                    t0=stats[v,c,d.FAMILIES[i//2]];t0['n']+=1
                    t0['two_slots_compatible']+=int(j==2)
                    at=info['layouts'][l]['at'][i%2]
                    ok=q['decision']=='A' and overlap(q['interval'],[at,at+768])>=96 if i<2 else q['decision']=='R'
                    out[i]=ok
                    t0['right']+=int(ok);t0['admit']+=int(q['decision']=='A')
                    t0['reject']+=int(q['decision']=='R');t0['abstain']+=int(q['decision']=='U')
                    cell_used[v,c].add(id)
                for t0,f0 in ((0,4),(1,5)):
                    if t0 in out and f0 in out:
                        key=f'{v}/same_layout_true_edit2_pair'
                        checked[key]+=1;checked[key+'_right']+=int(out[t0] and out[f0])
    sums=defaultdict(Counter)
    for (v,c,f),x in stats.items():sums[v+'/'+f].update(x)
    print(json.dumps(dict(
      scope='near-lossless analytic inverse test for the externally verified exact single-active posterior=1 slice only',
      modes='CPU FP32 connector and direct BF16 rounding of CPU output, not CUDA actor tape',
      checked=checked,cells={'/'.join(k):v for k,v in stats.items()},totals=sums,
      roots_used={'/'.join(k):len(v) for k,v in cell_used.items()},
      reconstruction_max_coordinate_error={k:stat(np,v) for k,v in reconstruction_error.items()},
      receipts=dict(connector_sha=commit['connector']['sha256'],feature_bank_sha=bank['files']['features.bin']),
      limitations=['single-active eligibility is verified on the private preprojection bank; no claim host knows this subset',
                   'pseudoinverse is analytic and never fit on outcome; original V39 thresholds reused',
                   'projection reconstructed without original values, with binary validity-mask rounded at fixed half',
                   'multi-hypothesis mixtures, actual CUDA artifacts and Qwen state remain unmeasured']),sort_keys=True,indent=2))
if __name__=='__main__':main()

