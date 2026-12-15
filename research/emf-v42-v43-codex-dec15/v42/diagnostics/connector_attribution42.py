"""Read-only CPU attribution of one explicitly approved trained V42 connector.

No Qwen, tokenizer, raw waveform, network, CUDA, or fitting. The one
checkpoint path is passed by the authorized local caller; output no path,
weights, features, prediction tape, per-root digest or per-root values.
"""
from __future__ import annotations
import argparse
from collections import Counter,defaultdict
import hashlib
import json
import os
from pathlib import Path
import struct

def digest(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read(p):return json.loads(Path(p).read_text())
def rows(p):
    with Path(p).open() as f:
        for r in f:yield json.loads(r)
def stat(np,x):
    if not x:return {'n':0}
    z=np.asarray(x,dtype=np.float64);q=np.quantile(z,[0,.25,.5,.75,1])
    return dict(n=len(z),minimum=float(q[0]),p25=float(q[1]),median=float(q[2]),p75=float(q[3]),maximum=float(q[4]))

def read_private_connector(p,commit,t,np):
    w=commit['connector']
    assert p.stat().st_size==w['bytes']==301288 and digest(p)==w['sha256']
    assert commit['status']=='PRIVATE_COMPLETE_WEIGHT_RECEIPT' and commit['metadata']['steps']==345
    with p.open('rb') as f:
        n=struct.unpack('<Q',f.read(8))[0]
        assert 0<n<1024
        head=json.loads(f.read(n));body=f.read()
    assert set(head)=={'bias','weight','__metadata__'}
    assert len(body)==301056
    result={}
    for name,shape,off in (('bias',(896,),(0,3584)),('weight',(896,83),(3584,301056))):
        q=head[name];assert q==dict(dtype='F32',shape=list(shape),data_offsets=list(off))
        z=np.frombuffer(body[off[0]:off[1]],dtype='<f4').copy().reshape(shape)
        assert np.isfinite(z).all()
        result[name]=t.from_numpy(z)
    return result['weight'],result['bias']

def project(z,W,b,t,*,mode):
    # Matches dataset42._embedding_segments on CPU dtype/operation order.
    a=t.tensor(z.x,device='cpu',dtype=t.float32)
    w=t.tensor(z.w,device='cpu',dtype=t.float32)
    if mode=='FP32':
        h=t.nn.functional.linear(a,W,b)
        v=(.13*t.tanh(h)*w[:,:,None,None]).sum(dim=1).reshape(-1,896)
        return v
    assert mode=='BF16_factors_surrogate'
    r=lambda a:a.to(t.bfloat16).to(t.float32)
    # This is deliberately a labelled counterfactual. Factor values and
    # intermediate activations are rounded to BF16, while F.linear
    # and reductions accumulate on the CPU in FP32. No CUDA inference.
    h=r(t.nn.functional.linear(r(a),r(W),r(b)))
    v=r(r(.13*r(t.tanh(h)))*r(w)[:,:,None,None])
    return r(v.sum(dim=1).reshape(-1,896))

def pairmetrics(a,b,t):
    x=a.to(t.float64);y=b.to(t.float64)
    delta=x-y
    h=float(t.linalg.vector_norm(delta))
    den=max(float(t.linalg.vector_norm(x)),float(t.linalg.vector_norm(y)))
    return h,h/den if den else 0.,float(t.sqrt((delta*delta).mean())),float(delta.abs().max()),int(t.count_nonzero(delta))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--custodian-held',required=True,type=Path)
    ap.add_argument('--scalar-dir',required=True,type=Path)
    ap.add_argument('--connector',required=True,type=Path)
    args=ap.parse_args();p=args.scalar_dir;b=args.custodian_held
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    os.environ['CUDA_VISIBLE_DEVICES']=''
    for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
    import numpy as np, torch as t
    t.set_num_threads(1)
    import dataset42 as d
    src=Path(__file__).parent
    cfg=read(p/'AUDIT-CONTRACT.json'); led=read(p/'provider-return.json')['ledger']
    assert digest(p/'AUDIT-CONTRACT.json')==led['AUDIT-CONTRACT.json']['sha256'] and digest(Path(d.__file__))==cfg['audit_source']['dataset42.py']
    assert digest(p/'checkpoints.json')==led['checkpoints.json']['sha256']
    commit=read(src/'V42-FINAL-COMMIT.json');cp=read(p/'checkpoints.json')
    assert cp['after']['connector_sha']==commit['connector']['parameter_root']
    assert cp['after']['optimizer_steps']==345 and cp['before']['connector_sha']!=cp['after']['connector_sha']
    W,bias=read_private_connector(args.connector,commit,t,np)
    assert W.device.type==bias.device.type=='cpu'
    bank=read(b/'bank.json')
    for f in ('features.bin','input.jsonl','truth.jsonl'):assert digest(b/f)==bank['files'][f]
    R={x['id']:x for x in rows(b/'input.jsonl') if x['domain']=='wave' and x['mother']<4}
    Q={x['id']:x for x in rows(b/'truth.jsonl') if x['id'] in R}
    assert len(R)==len(Q)==36 and Counter(v['condition'] for v in R.values())==dict.fromkeys(d.CONDITIONS,4)
    stats=defaultdict(Counter);numbers=defaultdict(list);global_num=defaultdict(list)
    def value(cell,m,x):numbers[cell+'/'+m].append(x);global_num[m].append(x)
    svals=t.linalg.svdvals(W.to(t.float64))
    sv={'parameters':int(W.numel()+bias.numel()),'operator_input_dim':83,'operator_output_dim':896,
        'raw_linear_weight_singular_max':float(svals[0]),'raw_linear_weight_singular_min':float(svals[-1]),
        'no_invertibility_assertion_for_pooled_nonlinear_connector':True}
    with t.no_grad():
     for key,r in R.items():
      cell=r['condition'];rec=stats[cell];q=Q[key]
      assert r['root_sha']==q['root_sha']
      main=d.feature_read(b/'features.bin',r['main']['0']['features'])
      zmain=project(main,W,bias,t,mode='FP32')
      assert zmain.shape==(24,896)
      for j in (0,1):
        # Same 72 cohorts already fixed by the V42 no-fit evidence witness.
        pos=d.feature_read(b/'features.bin',r['refs'][str(j)])
        foil=d.feature_read(b/'features.bin',r['refs'][str(j+4)])
        assert q['refs'][j]['family']=='true' and q['refs'][j+4]['family']=='edit2'
        assert q['refs'][j]['capture_sha']!=q['refs'][j+4]['capture_sha']
        a0=project(pos,W,bias,t,mode='FP32');b0=project(foil,W,bias,t,mode='FP32')
        assert a0.shape==b0.shape==(12,896) and a0.dtype==b0.dtype==t.float32
        assert bool(t.isfinite(a0).all() and t.isfinite(b0).all())
        fa,fb=a0.to(t.bfloat16),b0.to(t.bfloat16)
        qa=project(pos,W,bias,t,mode='BF16_factors_surrogate')
        qb=project(foil,W,bias,t,mode='BF16_factors_surrogate')
        rec['paired_true_edit2']+=1
        rec['FP32_exact_numeric_collisions']+=int(t.equal(a0,b0))
        rec['FP32_exact_bit_collisions']+=int(t.equal(a0.view(t.int32),b0.view(t.int32)))
        rec['BF16_roundon_output_exact_bit_collisions']+=int(t.equal(fa.view(t.int16),fb.view(t.int16)))
        rec['BF16_factors_surrogate_exact_bit_collisions']+=int(t.equal(qa.view(t.int32),qb.view(t.int32)))
        rec['identical_FP32_complete_token_rows']+=int((a0==b0).all(-1).sum())
        rec['identical_BF16_rounded_complete_token_rows']+=int((fa==fb).all(-1).sum())
        q0=pairmetrics(a0,b0,t);q1=pairmetrics(fa,fb,t);q2=pairmetrics(qa,qb,t)
        for k0,k1,qq in [('FP32',0,q0),('BF16_output_rounding',1,q1),('BF16_factors_surrogate',2,q2)]:
            for k0a,v in zip(('l2','relative_l2','rms','maxabs','different_coordinates'),qq,strict=True):
                value(cell,k0+'/'+k0a,v)
        d0=float(t.linalg.vector_norm(a0-fa.float()));d1=float(t.linalg.vector_norm(b0-fb.float()))
        value(cell,'BF16_output_rounding/error_sum_over_FP32_pair_distance',(d0+d1)/q0[0] if q0[0] else 0.)
        value(cell,'FP32/absolute_rms_evidence_magnitude',float(t.sqrt(((a0*a0).mean()+(b0*b0).mean())/2)))
        # Within-identity independent addition vs genuinely unrelated sham,
        # fixed Euclidean rank only; not the learned host or decision rule.
        pa=d.feature_read(b/'features.bin',r['refs'][str(j+2)])
        aa=project(pa,W,bias,t,mode='FP32')
        ps=d.feature_read(b/'features.bin',r['additions'][f'{j}:positive'])
        pm=d.feature_read(b/'features.bin',r['additions'][f'{j}:sham'])
        actual={z['kind']:z for z in q['additions'] if z['target']==j}
        assert actual['positive']['code_sha']==q['refs'][j+2]['code_sha'] and actual['sham']['code_sha']!=actual['positive']['code_sha']
        apx=project(ps,W,bias,t,mode='FP32');amx=project(pm,W,bias,t,mode='FP32')
        s0=pairmetrics(aa,apx,t)[0];s1=pairmetrics(aa,amx,t)[0]
        rec['A3_same_code_closer_by_fixed_L2']+=int(s0<s1)
        rec['A3_same_code_farther_by_fixed_L2']+=int(s0>s1)
        rec['A3_tied_by_fixed_L2']+=int(s0==s1)
        value(cell,'A3/sham_minus_same_L2',s1-s0)
    totals=Counter()
    for v in stats.values():totals.update(v)
    assert totals['paired_true_edit2']==72
    out=dict(scope='post-fit CPU scalar audit of the validated private connector only; 36 independent old held roots, two references each, no new model/prediction/fit',
        static_architecture='continuous output and text embeddings are concatenated, not an additive word-embedding offset',
        exact_FP32_note='same algebra/dtype/order as frozen renderer ran on CPU; no claim CPU kernels match historical CUDA bytes',
        emulation_notes=['roundon_output directly rounds the CPU FP32 projected tensor to BF16 then compares bits',
          'factors_surrogate rounds input, weights, bias, intermediate activations and final output with CPU FP32 accumulation',
          'neither emulation measures actual CUDA host BF16 logits, suffix KV, word embeddings or residual interactions',
          'absence of exact aliases in tested inputs does not prove robust separation or invertibility after nonlinear mixing',
          'A3 L2 rank is raw coordinate ranking across independent captures; no cutoff or learned decision'],
        receipts={'connector_sha':commit['connector']['sha256'],'dataset42_sha':cfg['audit_source']['dataset42.py'],'held_feature_bank_sha':bank['files']['features.bin']},
        singular_summary=sv,totals=dict(totals),by_condition=stats,
        summaries={k:stat(np,v) for k,v in global_num.items()},
        per_condition_numeric_stats={k:stat(np,v) for k,v in numbers.items()})
    print(json.dumps(out,sort_keys=True,allow_nan=False,indent=2))
if __name__=='__main__':main()

