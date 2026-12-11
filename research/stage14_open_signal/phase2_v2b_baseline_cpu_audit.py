"""Fixed Dot V2-B encoder, direct H-space readouts, no SSL or endpoint tuning.

DIAGNOSTIC_HISTORY_ONLY. The 24 fits are the two encoders x four endpoints x
three v1 probes. ID timing is a second evaluation of the same weights. All
per-example nuisance checks and extra diagnostics are outside the feature path.
"""
from __future__ import annotations

import gc
import time
from dataclasses import replace

import numpy as np
import torch

from . import phase2_cpu_forensics as old
from .iq_frontend import PAGE_SAMPLES
from .phase1_legibility_probe import build_phase1_coord_features, build_phase1_token_valid_mask
from .phase2_eval import PHASE2_PROBE_TRAIN_SEED_BASE, generate_phase2_endpoint_suite
from .phase2_v2_116tok_cpu_ablation import HERE, PROTOCOL, bounded_cpu, checked_write, peak_private, sides
from .phase2_v2b_encoder import ODD, VARIANTS, encode_batch

OUTPUT = HERE/'results_phase2_v2'/'phase2_v2b_baseline_cpu_audit.json'
ENDPOINTS = ('amplitude_ordering','open_signed_frequency','onset_and_offset','continuous_c5_phase')
KINDS = ('h_linear','h_shallow_with_coords','h_shallow_no_coords')
ID = 'in_dist_same_regime'


def extract(xs, variant, *, conjugate=False):
    """No task, intervals or supervision reach H. Visible == acquired at inference."""
    h = torch.empty(len(xs),24,192)
    metrics = dict(examples=len(xs),num_elements=h.numel(),fp32_abs_max=0.,bf16_abs_max=0.,
        fp32_nonfinite=0,bf16_nonfinite=0,bf16_nonzero_to_zero=0)
    for i in range(0,len(xs),16):
        batch = xs[i:i+16]
        x = np.stack([v.waveform for v in batch])
        m = np.arange(PAGE_SAMPLES)<np.clip([v.metadata.valid_samples for v in batch],0,PAGE_SAMPLES)[:,None]
        feat,_ = encode_batch(x.conj() if conjugate else x,m,variant=variant)
        block = torch.from_numpy(feat).float(); bf = block.bfloat16()
        metrics['fp32_nonfinite'] += (~block.isfinite()).sum().item()
        metrics['bf16_nonfinite'] += (~bf.isfinite()).sum().item()
        metrics['bf16_nonzero_to_zero'] += ((bf==0)&(block!=0)).sum().item()
        metrics['fp32_abs_max'] = max(metrics['fp32_abs_max'],block.abs().max().item())
        metrics['bf16_abs_max'] = max(metrics['bf16_abs_max'],bf.abs().max().item())
        h[i:i+len(batch)].copy_(block)
    assert metrics['fp32_nonfinite']==metrics['bf16_nonfinite']==0
    return h,metrics


def delta(h,other,dtype):
    h = h.to(dtype).float(); other = other.to(dtype).float()
    diff = h-other
    norm = lambda t:t.flatten(1).norm(dim=-1)
    result = old.summarize_array(norm(diff).numpy())
    result.update(distinct_examples=int((norm(diff)>0).sum()),n=len(h),
        mean_relative_l2=float((norm(diff)/norm(h).clamp_min(1e-30)).mean()))
    for name,sl in [('reference',slice(16,32)),('directed_edges',slice(32,144)),
                    ('local_lags',slice(144,192)),('power_visibility',slice(0,16))]:
        result[name+'_mean_l2'] = float(norm(diff[:,:,sl]).mean())
    return result


def coords(xs, ep):
    c = build_phase1_coord_features(xs)[:,64:88].contiguous()
    m = build_phase1_token_valid_mask(xs)[:,64:88].contiguous()
    if ep in ('onset_and_offset','open_signed_frequency'):
        assert not c[:,:,10:14].count_nonzero()
    return c,m


def run(ep, result, journal):
    tr = generate_phase2_endpoint_suite(ep,split='phase2_probe_train',num_pairs=2048)
    ev = generate_phase2_endpoint_suite(ep,split='phase2_promotion',num_pairs=512)
    same = (generate_phase2_endpoint_suite(ep,split='phase2_probe_train',num_pairs=512,
            seed=PHASE2_PROBE_TRAIN_SEED_BASE+500) if ep=='onset_and_offset' else None)
    t0,t1=sides(tr.pairs); e0,e1=sides(ev.pairs); train=t0+t1
    i0,i1=sides(same.pairs) if same else ([],[])
    sig=lambda xs:{v.param_signature for v in xs}
    assert not sig(train).intersection(sig(e0+e1+i0+i1))
    assert not sig(e0+e1).intersection(sig(i0+i1))
    assert len(train)==4096 and len(e0)==len(e1)==512
    c,m=coords(train,ep); c0,m0=coords(e0,ep); c1,m1=coords(e1,ep)
    if same:
        ic0,im0=coords(i0,ep); ic1,im1=coords(i1,ep)
        assert (tr.timing_meta_equal_count,ev.timing_meta_equal_count,same.timing_meta_equal_count)==(2048,512,512)
        result['metadata_only_equal_pairs']=[tr.timing_meta_equal_count,ev.timing_meta_equal_count,same.timing_meta_equal_count]
    if ep=='continuous_c5_phase':
        assert (tr.c5_bf16_power_equal_count,ev.c5_bf16_power_equal_count)==(2048,512)
        result['power_only_equal_pairs']=[tr.c5_bf16_power_equal_count,ev.c5_bf16_power_equal_count]
    result['interval_coords_checked_zero'] = ep in ('onset_and_offset','open_signed_frequency')
    result['train_eval_signatures_disjoint']=True
    empty=np.empty(0,np.complex64)
    labels=[replace(v,waveform=empty) for v in train]
    for variant in VARIANTS:
        print('extract',ep,variant,flush=True)
        row=result[variant]={'features':{},'probes':{}}
        st=row['features']
        ht,st['train']=extract(train,variant)
        h0,st['promotion_0']=extract(e0,variant); h1,st['promotion_1']=extract(e1,variant)
        extra=None
        if same:
            hi0,st['id_0']=extract(i0,variant); hi1,st['id_1']=extract(i1,variant)
            extra={ID:(same.pairs,hi0,hi1,ic0,ic1,im0,im1)}
        if ep=='continuous_c5_phase':
            hc,st['conjugate_0']=extract(e0,variant,conjugate=True)
            assert torch.equal(h0[:,:,~ODD],hc[:,:,~ODD]) and torch.equal(-h0[:,:,ODD],hc[:,:,ODD])
            row['c5_chirality']={k:dict(twin_l2=delta(h0,h1,dt),conjugate_l2=delta(h0,hc,dt))
                                  for k,dt in [('fp32',torch.float32),('bf16',torch.bfloat16)]}
            del hc
        for kind in KINDS:
            out=row['probes'][kind]=old.fit_and_eval_forensic_probe(endpoint=ep,probe_kind=kind,
                train_tokens=ht,train_coords=c,train_mask=m,train_examples=labels,
                eval_pairs=ev.pairs,eval_tokens_m0=h0,eval_tokens_m1=h1,eval_coords_m0=c0,eval_coords_m1=c1,
                eval_mask_m0=m0,eval_mask_m1=m1,extra_eval_slices=extra,seed=PROTOCOL['fit_seed'])
            assert out['fit']['total_steps']==1280
            journal(); print('finished',ep,variant,kind,out['bf16']['both_correct_count'],flush=True)
        del ht,h0,h1,extra
        if same: del hi0,hi1
        gc.collect()


def main():
    start=time.perf_counter(); job=bounded_cpu(); pending=OUTPUT.with_suffix('.partial.json')
    if OUTPUT.exists() or pending.exists():
        raise FileExistsError('preserve the prior diagnostic')
    report=dict(schema='phase2_v2b_baseline_cpu_v1',classification='DIAGNOSTIC_HISTORY_ONLY',device='cpu',
        torch_version=str(torch.__version__), numpy_version=np.__version__, threads=4,
        protocol={**PROTOCOL,'fits':24,'variants':list(VARIANTS),'readers':list(KINDS), 'endpoints':list(ENDPOINTS),
                  'same_regime_timing_seed':PHASE2_PROBE_TRAIN_SEED_BASE+500,'same_regime_eval_pairs':512,
                  'coordinate_policy':'16 legacy spec columns only at the reader; no carrier, query or metadata in H',
                  'feature_dtype':'CPU complex128 -> packed real FP64 -> FP32 -> optional BF16'},
        representation_shape=[24,192],ssl_steps=0,encoder_updates=0,gpu_spend_usd=0.,
        selected_arm=None,phase3a_admitted=False,endpoints={})
    def journal():
        checked_write(pending,{**report,'status':'INCOMPLETE','elapsed_s':time.perf_counter()-start,
                               'peak_private_memory_bytes':peak_private()})
    journal()
    for ep in ENDPOINTS:
        print('generate',ep,flush=True)
        run(ep,report['endpoints'].setdefault(ep,{}),journal); gc.collect()
    report.update(status='COMPLETE',wall_time_s=round(time.perf_counter()-start,3),peak_private_memory_bytes=peak_private())
    checked_write(OUTPUT,report); pending.unlink()
    print('complete',OUTPUT.name,report['wall_time_s'],peak_private(),flush=True)
    assert job


if __name__=='__main__':
    main()
