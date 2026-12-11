"""DIAGNOSTIC_HISTORY_ONLY: seven fixed CPU arms; no checkpoint updates.

Run as a module with OMP_NUM_THREADS=MKL_NUM_THREADS=4. The kernel enforces
private commit, not RSS. All full-dataset ambient tensors are shared file
mappings. Only one arm is mapped at a time; private projections use blocks of
64 examples (identical to extraction), private optimizer minibatches 128.
"""
from __future__ import annotations

import gc
import math
import mmap
import os
import tempfile
import time
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass, replace
from pathlib import Path

import numpy as np
import torch
from torch.nn import functional as F

from research.stage10.common.contracts import check_hygiene
from . import phase2_cpu_forensics as old
from .iq_frontend import RAW_TOKEN_IN_DIM, SPEC_TOKEN_IN_DIM, META_TOKEN_IN_DIM, PAGE_SAMPLES
from .phase1_legibility_probe import PHASE1_MAX_READER_PARAMS, count_trainable_params, write_phase1_sanitized_json
from .phase1_option_a_probe import CalibratedPhase1ShallowProbe, compute_train_only_coord_scale
from .phase2_eval import generate_phase2_endpoint_suite
from .phase2_relational_encoder import STAGE14B_FULL_SHA256
from .phase2_v2_116tok import (DedicatedRelationalFrontend, SPEC, REL, TOTAL_V2_TOKENS,
    build_phase2_v2_116_coord_features, build_phase2_v2_116_token_valid_mask, project_rel)
from .phase2_v2a_cpu_ablation import CONST, RECON, FIT_SEED, LIMIT, endpoint_dsp, guard_commit, load_source, peak_private

HERE = Path(__file__).resolve().parent
OUTPUT = HERE/'results_phase2_v2'/'phase2_v2_116tok_cpu_ablation.json'
EPS = ('open_signed_frequency', 'amplitude_ordering')
PROTOCOL = dict(classification='DIAGNOSTIC_HISTORY_ONLY', train_split='phase2_probe_train',
    eval_split='phase2_promotion', train_seed_base=2241000, eval_seed_base=2341000, fit_seed=FIT_SEED,
    train_pairs=2048, eval_pairs=512, batch_size=128, epochs=40, steps_per_fit=1280,
    order='member_0 then member_1', optimizer='FP32 AdamW', lr=.001, weight_decay=.01,
    clip_grad_norm=1., schedule='cosine to 0.00005', calibration='train only', eval='BF16 tokens, FP32 reader',
    memory_limit_bytes=LIMIT, selection='none', independent_seeds=0)


@dataclass(frozen=True)
class Arm:
    name: str
    n: int
    source: str | None = None
    unit: bool = False


ARMS = (Arm('spec24_qr',24), Arm('rel24_uh_only_beta_s',24,RECON), Arm('rel24_uh_only_unit',24,RECON,True),
        Arm('split48_qr_plus_const',48,CONST), Arm('split48_qr_plus_recon',48,RECON),
        Arm('full116_qr_plus_const',116,CONST), Arm('full116_qr_plus_recon',116,RECON))


def bounded_cpu():
    if os.name != 'nt' or torch.version.cuda is not None:
        raise RuntimeError('requires Windows CPU-only Torch and the kernel commit limit')
    job = guard_commit()
    if any(os.environ.get(k) != '4' for k in ('OMP_NUM_THREADS', 'MKL_NUM_THREADS')):
        raise RuntimeError('requires OMP_NUM_THREADS=4 MKL_NUM_THREADS=4')
    torch.set_num_threads(4)
    peak_private()
    return job


@contextmanager
def mapped(shape):
    size = math.prod(shape) * 4
    with tempfile.TemporaryFile() as f:
        f.truncate(size)
        with mmap.mmap(f.fileno(), size, access=mmap.ACCESS_WRITE) as mm:
            yield torch.frombuffer(mm, dtype=torch.float32).reshape(shape)


def checked_write(path, data):
    write_phase1_sanitized_json(path, data)
    if check_hygiene([path])['hygiene_hits'] != 0:
        raise RuntimeError('output failed hygiene')


@torch.no_grad()
def extract_block(xs, qr, fe):
    x = torch.from_numpy(np.stack([v.waveform for v in xs]))
    ms = [v.metadata for v in xs]
    r, s, m = qr.encode_features(x, ms)
    vs = torch.tensor([[max(0,min(PAGE_SAMPLES,v.valid_samples))] for v in ms])
    h = fe.relational_encoder(x[:,None],valid_samples=vs,metadata_pages=[[v] for v in ms])
    return r, s, m, h


@torch.no_grad()
def bases(qr, sources):
    return ([(p.orthogonal_weight(), float(p.beta)) for p in (qr.raw_proj,qr.spec_proj,qr.meta_proj)],
            {k:fe.orth_proj.orthogonal_u() for k,fe in sources.items()}, sources[CONST].const_nuisance)


@torch.no_grad()
def synthesize(arm, block, weights, active):
    """The same unrounded FP32 GEMMs as the packet builder, at the same B."""
    r,s,m,h = block
    ps,us,template = weights
    def legacy(x, i):
        q,beta = ps[i]
        return F.linear(x, q) * beta
    if arm.source is None:
        return legacy(s, 1)
    if arm.source == CONST:
        h = template.expand(len(s), -1, -1)
    rel = project_rel(h, us[arm.source], 1. if arm.unit else ps[1][1])
    rel = torch.where(active[:,None,None], rel, 0.)
    if arm.n == 24:
        return rel
    spec = legacy(s, 1)
    if arm.n == 48:
        return torch.cat((spec,rel), 1)
    return torch.cat((legacy(r,0), spec, legacy(m,2), rel), 1)


def view_coords(arm, c, m):
    if arm.n == TOTAL_V2_TOKENS:
        return c, m
    # Exactly the historical h-space instrument: all 24-slot views receive
    # spectral structural coords. No new type bit in a 16-dim instrument.
    cc, mm = c[:,SPEC,:16].contiguous(), m[:,SPEC].contiguous()
    if arm.n == 48:
        return torch.cat((cc,cc),1), torch.cat((mm,mm),1)
    return cc, mm


def fit_full(ep, x, c, m, xs):
    """Same forensic schedule; only the coord_dim constructor argument differs."""
    torch.manual_seed(FIT_SEED)
    p = CalibratedPhase1ShallowProbe(x.shape[-1],old._endpoint_out_dim(ep),coord_dim=17)
    params = count_trainable_params(p)
    assert params <= PHASE1_MAX_READER_PARAMS
    calib = compute_train_only_coord_scale(p,x,c,m,calib_split_id='phase2_probe_train')
    p.set_coord_scale(calib['alpha'])
    y = old._build_targets_tensor(ep,xs)
    opt = torch.optim.AdamW(p.parameters(),lr=.001,weight_decay=.01)
    steps = 0
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt,T_max=1280,eta_min=.00005)
    g = torch.Generator().manual_seed(FIT_SEED)
    for _ in range(40):
        for idx in torch.randperm(len(x),generator=g).split(128):
            opt.zero_grad(set_to_none=True)
            loss = old._compute_probe_loss(ep,p(x[idx],c[idx],m[idx]),y[idx])
            if not torch.isfinite(loss):
                raise ValueError('nonfinite reader loss')
            loss.backward()
            torch.nn.utils.clip_grad_norm_(p.parameters(),1.)
            opt.step(); sched.step(); steps += 1
    assert steps == 1280
    return p.eval().requires_grad_(False), dict(probe_kind='shallow_with_coords',n_params=params,total_steps=steps,
        train_final_loss=float(loss.detach()),use_coords=True,coord_scale=calib['alpha'],calib=calib)


@torch.no_grad()
def p0_stress(packet, qr):
    from .analytic_sim import generate_stress_suite_1000
    pages, ms, recs = generate_stress_suite_1000(num_pages=1000,seed=14001)
    errors, silence = [], []
    for i in range(0,len(ms),24):
        sl = slice(i,i+24)
        x = torch.from_numpy(pages[sl])
        base = qr(x,ms[sl],out_dtype=torch.float32)
        y = packet(x,ms[sl],out_dtype=torch.float32)
        assert torch.equal(base.view(torch.int32),y[:,:92].view(torch.int32))
        ref, candidate = qr.reconstruct_raw_from_embeddings(base.bfloat16()), packet.reconstruct_from_embeddings(y.bfloat16())
        assert torch.equal(ref,candidate)
        for j,r in enumerate(recs[sl]):
            if r.is_nonzero and r.in_operating_range:
                errors.append(float((candidate[j].cdouble()-x[j].cdouble()).norm()/x[j].cdouble().norm()))
            elif not r.is_nonzero:
                silence.append(float(candidate[j].abs().max()))
    assert np.mean(np.array(errors)<.02) >= .99 and max(silence)==0
    return dict(pages=len(ms),seed=14001,fp32_prefix_bitwise_equal=True,bf16_inverse_equal=True,
        max_candidate_vs_legacy_inverse_error=0., eligible=len(errors), strict_nrmse_lt_002=int((np.array(errors)<.02).sum()),
        max_nrmse=max(errors), silence_pages=len(silence), silence_max_abs=max(silence))


def sides(pairs):
    return [p.member_0 for p in pairs], [p.member_1 for p in pairs]


def run_endpoint(ep, qr, sources, weights, packet, result, journal):
    tr = generate_phase2_endpoint_suite(ep,split='phase2_probe_train',num_pairs=2048)
    ev = generate_phase2_endpoint_suite(ep,split='phase2_promotion',num_pairs=512)
    t0,t1 = sides(tr.pairs); e0,e1 = sides(ev.pairs)
    xs = t0+t1+e0+e1
    a,b = len(t0)+len(t1), len(xs)-len(e1)
    assert not {v.param_signature for v in xs[:a]}.intersection(v.param_signature for v in xs[a:])
    result['p0'] = endpoint_dsp(ev,packet,qr,batch=16)
    c = build_phase2_v2_116_coord_features(xs); m = build_phase2_v2_116_token_valid_mask(xs)
    if ep == 'open_signed_frequency':
        assert not c[:,:,10:14].count_nonzero()
        result['interval_channels_exact_zero'] = True
    n = len(xs)
    with ExitStack() as stack:
        dims = [(64,RAW_TOKEN_IN_DIM),(24,SPEC_TOKEN_IN_DIM),(4,META_TOKEN_IN_DIM),(24,192)]
        compact = [stack.enter_context(mapped((n,*sh))) for sh in dims]
        for i in range(0,n,64):
            sl = slice(i,i+64)
            for dst,src in zip(compact,extract_block(xs[sl],qr,sources[RECON])):
                dst[sl].copy_(src)
        # Training/scoring need targets but not waveform storage after extraction.
        empty = np.empty(0,dtype=np.complex64)
        labels = [replace(v,waveform=empty) for v in xs[:a]]
        pairs = [replace(p,member_0=replace(p.member_0,waveform=empty),member_1=replace(p.member_1,waveform=empty)) for p in ev.pairs]
        del tr,ev,xs,t0,t1,e0,e1,dst,src
        gc.collect()
        for arm in ARMS:
            cc,mm = view_coords(arm,c,m)
            out = result['arms'][arm.name] = {}
            with mapped((n,arm.n,2560)) as buf:
                for i in range(0,n,64):
                    sl = slice(i,i+64)
                    buf[sl].copy_(synthesize(arm,[v[sl] for v in compact],weights,m[sl,92]))
                kinds = ['spec_shallow_with_coords'] + (['spec_linear'] if arm.n==24 and arm.source else [])
                for kind in kinds:
                    print(ep,arm.name,kind,'peak',peak_private(),flush=True)
                    if arm.n==116:
                        probe, fit = fit_full(ep,buf[:a],cc[:a],mm[:a],labels)
                    else:
                        probe,fit = old.fit_forensic_probe(endpoint=ep,probe_kind=kind,train_tokens=buf[:a],
                            train_coords=cc[:a],train_mask=mm[:a],train_examples=labels,seed=FIT_SEED)
                    kwargs = dict(endpoint=ep,probe=probe,use_coords=fit['use_coords'],pairs=pairs,tokens_m0=buf[a:b],
                        tokens_m1=buf[b:],coords_m0=cc[a:b],coords_m1=cc[b:],mask_m0=mm[a:b],mask_m1=mm[b:],
                        batch_size=256 if arm.n==24 else 64)
                    stats = out[kind] = dict(fit=fit)
                    for key, dt in [('fp32',torch.float32),('bf16',torch.bfloat16)]:
                        stats[key] = old.evaluate_forensic_probe_on_pairs(**kwargs,token_dtype=dt)
                    count = stats['bf16']['both_correct_count']
                    if arm.source is None:
                        assert count == (407 if ep==EPS[0] else 0), 'QR historical cross-check failed'
                    del kwargs,probe
                    journal()
                    print('finished',ep,arm.name,kind,count,flush=True)
                del buf
        del compact


def main():
    start = time.perf_counter()
    job = bounded_cpu()
    pending = OUTPUT.with_suffix('.partial.json')
    if OUTPUT.exists() or pending.exists():
        raise FileExistsError('preserve the prior diagnostic')
    hashes = {'stage14b':STAGE14B_FULL_SHA256}
    qr_source, qr, hashes['qr_rho0'] = load_source('qr_rho0')
    assert qr_source.rho == 0.
    del qr_source
    sources = {}
    for key in (CONST,RECON):
        sources[key], baseline, hashes[key] = load_source(key)
        assert all(torch.equal(p,qr.state_dict()[k]) for k,p in sources[key].legacy_frontend.state_dict().items())
        del baseline
    weights = bases(qr,sources)
    packet = DedicatedRelationalFrontend(sources[RECON])
    template = sources[CONST].const_nuisance
    assert not torch.equal(template,template[:1].expand_as(template))
    result = dict(schema='phase2_v2_116tok_cpu_v1',classification='DIAGNOSTIC_HISTORY_ONLY',device='cpu',
        protocol={**PROTOCOL,'fits':18,'arms':[vars(arm) for arm in ARMS], 'extract_batch':64,
                  'nonregression_reference_count':407,'historical_point_margin_pp':-3.,
                  'coord_policy':'16: reference spectral coordinates repeated per 24 rows; 17: native full packet'},
        gpu_spend_usd=0.,torch_version=str(torch.__version__), threads=4, checkpoint_sha256=hashes,
        beta_s=weights[0][1][1], selected_arm=None,phase3a_admitted=False,
        max_transient_ambient_mapped_bytes=5120*116*2560*4, endpoints={})
    def journal():
        checked_write(pending,{**result,'status':'INCOMPLETE','elapsed_s':time.perf_counter()-start,
                               'peak_private_memory_bytes':peak_private()})
    print('P0 pressure and bitwise parity',flush=True)
    result['p0_stress'] = p0_stress(packet,qr)
    journal()
    for ep in EPS:
        print('extracting',ep,flush=True)
        d = result['endpoints'][ep] = {'arms':{}}
        run_endpoint(ep,qr,sources,weights,packet,d,journal)
        gc.collect()
    result.update(status='COMPLETE',wall_time_s=round(time.perf_counter()-start,3),peak_private_memory_bytes=peak_private())
    checked_write(OUTPUT,result)
    pending.unlink()
    print('complete',OUTPUT.name,result['wall_time_s'],peak_private(),flush=True)
    assert job


if __name__ == '__main__':
    main()
