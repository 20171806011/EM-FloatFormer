"""DIAGNOSTIC_HISTORY_ONLY. Fixed eight-arm CPU experiment, not a promotion tool.

Run with four OMP/MKL threads, as a package module. No split/seed sweep or
checkpoint training. Windows commit limit is enforced, not sampled RSS.
"""
from __future__ import annotations

import ctypes
import gc
import hashlib
import json
import math
import os
import time
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
from pathlib import Path

import numpy as np
import torch

from research.stage10.common.contracts import check_hygiene
from . import phase2_cpu_forensics as old
from .analytic_sim import generate_stress_suite_1000
from .phase1_legibility_probe import (
    _decode_probe_predictions, dsp_estimate_example, score_endpoint_prediction, write_phase1_sanitized_json,
)
from .phase2_eval import generate_phase2_endpoint_suite, load_phase2_candidate_checkpoint
from .phase2_relational_encoder import STAGE14B_FULL_SHA256
from .phase2_v2_interface import ProtectedIQFrontend, ProtectedRouter, RouterConfig, SPEC, S
from .public_datasets import default_external_cache_dir

HERE = Path(__file__).resolve().parent
PRIOR = HERE / 'results_phase2'
OUTPUT = HERE / 'results_phase2_v2' / 'phase2_v2a_interface_cpu_ablation.json'
ENDPOINTS = ('open_signed_frequency', 'amplitude_ordering')
KINDS = ('spec_linear', 'spec_shallow_with_coords')
FIT_SEED = 2241900
A = math.sqrt(.75)
LIMIT = 2_999_984_128  # page aligned, strictly below decimal 3 GB


@dataclass(frozen=True)
class Arm:
    name: str
    scale: float = 1.
    source: str | None = None
    config: RouterConfig | None = None


CONST, RECON = 'const_nuisance', 'global_recon_only'
ARMS = (
    Arm('qr_baseline'), Arm('a_qr_no_u', A),
    Arm('old_mix_rho05_const', A, CONST), Arm('old_mix_rho05_recon', A, RECON),
    Arm('v2a_add_cap0125_centered_const', source=CONST, config=RouterConfig()),
    Arm('v2a_add_cap0125_centered_recon', source=RECON, config=RouterConfig()),
    Arm('v2a_add_cap0125_uncentered_recon', source=RECON, config=RouterConfig(.125, 'none')),
    Arm('v2a_add_cap025_uncentered_recon', source=RECON, config=RouterConfig(.25, 'none')),
)


def guard_commit():
    import win32job as job
    handle = job.CreateJobObject(None, 'Phase2V2A_' + str(os.getpid()))
    cls = job.JobObjectExtendedLimitInformation
    info = job.QueryInformationJobObject(handle, cls)
    info['BasicLimitInformation']['LimitFlags'] |= job.JOB_OBJECT_LIMIT_PROCESS_MEMORY
    info['ProcessMemoryLimit'] = LIMIT
    job.SetInformationJobObject(handle, cls, info)
    job.AssignProcessToJobObject(handle, -1)
    assert job.QueryInformationJobObject(handle, cls)['ProcessMemoryLimit'] == LIMIT
    return handle


def peak_private():
    from ctypes import wintypes as w
    class Counters(ctypes.Structure):
        _fields_ = [('cb', w.DWORD), ('PageFaultCount', w.DWORD)] + [(k, ctypes.c_size_t) for k in (
            'PeakWorkingSetSize', 'WorkingSetSize', 'QuotaPeakPagedPoolUsage', 'QuotaPagedPoolUsage',
            'QuotaPeakNonPagedPoolUsage', 'QuotaNonPagedPoolUsage', 'PagefileUsage', 'PeakPagefileUsage')]
    c = Counters(); c.cb = ctypes.sizeof(c)
    api = ctypes.WinDLL('psapi', use_last_error=True).GetProcessMemoryInfo
    api.argtypes = [w.HANDLE, ctypes.POINTER(Counters), w.DWORD]
    if not api(w.HANDLE(-1), ctypes.byref(c), c.cb):
        raise ctypes.WinError(ctypes.get_last_error())
    if not 0 < c.PeakPagefileUsage < 3_000_000_000:
        raise RuntimeError('private commit outside budget')
    return c.PeakPagefileUsage


def load_source(arm):
    root = default_external_cache_dir() / 'checkpoints'
    path = root / 'phase2_ssl' / old.ARM_CKPT_FILENAMES[arm]
    hashes = json.loads((PRIOR / 'phase2_step12_screen_report.json').read_text('utf8'))['evaluated_ckpt_sha256s']
    with path.open('rb') as f:
        digest = hashlib.file_digest(f, 'sha256').hexdigest()
    if digest != hashes[arm] or hashes['__stage14b__'] != STAGE14B_FULL_SHA256:
        raise ValueError('checkpoint provenance mismatch')
    fe, qr, info = load_phase2_candidate_checkpoint(path, stage14b_ckpt=root/'stage14b'/'stage14b_full_final.pt',
                                                    device='cpu', expected_stage14b_sha256=STAGE14B_FULL_SHA256)
    assert info['arm_name'] == arm and info['orthogonality']['passed']
    return fe, qr, digest


def fixed_gate(router):
    # tanh(20) rounds to exactly +1 in FP32; no infinities or special-case forward.
    router.eval().requires_grad_(False)
    router.gate.fill_(20.)
    assert (router.gate.tanh() == 1).all()
    return router


@contextmanager
def arm_rows(arm, rows, h, mask, sources, router):
    if arm.config is None and arm.source:
        # Exact historical GEMM and order of operations (full U @ h into mmap).
        rows = rows.mixed(sources[arm.source], h)
    with rows.cached_probe_rows() as buf:
        with torch.no_grad():
            if router is not None or arm.name == 'a_qr_no_u':
                i = 0
                for n in rows.qr_blocks:
                    sl = slice(i, i+n)
                    if router is None:
                        buf[sl].mul_(arm.scale)
                    else:
                        mixed, _ = router.bounded_write(buf[sl], h[sl], mask[sl])
                        buf[sl].copy_(mixed)
                    i += n
                assert i == len(buf)
        yield buf


def spectral_errors(s, e, d, q64, u64, beta_a, defects):
    """Per-slot certificate for the *actual* BF16 export, including FP32 synthesis.

    Use the mathematical decoder in double, not a second BF16 GEMM. The
    subnormal absolute rounding term also covers a zero coordinate.
    """
    s, d = s.double(), d.double()
    exact = beta_a * (s @ q64.T) + d @ u64.T
    fp_err = (e.double() - exact).norm(dim=-1)
    y = e.bfloat16().double()
    err = (y @ q64 / beta_a - s).norm(dim=-1)
    sn = s.norm(dim=-1)
    rounding = (2**-8) * e.double().norm(dim=-1) + math.sqrt(e.shape[-1]) * 2**-134
    bound = (defects['q_iso'] * sn + (defects['cross'] * d.norm(dim=-1) +
             math.sqrt(1 + defects['q_iso']) * (fp_err + rounding)) / beta_a)
    assert (err <= bound + 1e-13).all()  # double oracle arithmetic only
    return {'max_l2': float(err.max()), 'max_relative_l2': float((err/sn.clamp_min(1e-30)).max()),
            'max_l2_bound': float(bound.max()), 'max_fraction_of_bound': float((err/bound.clamp_min(1e-30)).max()),
            'max_fp32_write_l2_error': float(fp_err.max())}


@torch.inference_mode()
def stress(sources, qr, routers):
    # Original operating range/strict predicate, not NRMSE interpreted as pp.
    pages, metas, records = generate_stress_suite_1000(num_pages=1000, seed=14001)
    geo = {a.name: {} for a in ARMS}
    nrmse, sil = [], []
    q = qr.spec_proj.orthogonal_weight().double()
    beta = float(qr.spec_proj.beta)
    us = {k: s.orth_proj.orthogonal_u() for k, s in sources.items()}
    defects = {a.source: routers[a.name].defects for a in ARMS if a.config}
    for i in range(0, len(pages), 24):
        sl = slice(i, i+24); x = torch.from_numpy(pages[sl]); ms = metas[sl]
        rf, sf, mf = qr.encode_features(x, ms)
        raw, base, meta = qr.raw_proj(rf), qr.spec_proj(sf), qr.meta_proj(mf)
        ref = torch.cat((raw, base, meta), 1).bfloat16()
        inv = qr.reconstruct_raw_from_embeddings(ref)
        vs = torch.tensor([m.valid_samples for m in ms])
        valid = (vs[:, None] > 0).expand(-1, S)
        hs = {k: fe._compute_lane_summaries(x[:, None], valid_samples=vs[:, None], metadata_pages=[[m] for m in ms])
              for k, fe in sources.items()}
        for arm in ARMS:
            src = arm.source or RECON
            if arm.config:
                e, d = routers[arm.name].bounded_write(base, hs[src], valid)
            elif arm.source:
                e = arm.scale * base + (.5 * beta) * torch.nn.functional.linear(hs[src], us[src])
                d = (.5 * beta) * hs[src].double()
            else:
                e, d = arm.scale * base, torch.zeros_like(hs[src])
            pkt = torch.cat((raw, e, meta), 1).bfloat16()
            assert torch.equal(qr.reconstruct_raw_from_embeddings(pkt), inv)
            out = spectral_errors(sf, e, d, q, us[src].double(), beta*arm.scale, defects[src])
            g = geo[arm.name]
            for k, v in out.items():
                g[k] = max(g.get(k, 0.), v)
        for j, r in enumerate(records[sl]):
            if r.is_nonzero and r.in_operating_range:
                # Use the resident Torch runtime for FP64 norms. NumPy's 1-D
                # BLAS norm can load a second Intel OpenMP DLL on Windows.
                obs = x[j].cdouble()
                nrmse.append(float((inv[j].cdouble()-obs).norm()/obs.norm()))
            elif not r.is_nonzero:
                sil.append(float(inv[j].abs().max()))
    frac = float(np.mean(np.array(nrmse) < .02))
    assert frac >= .99 and max(sil) == 0
    return dict(pages=len(records), stress_seed=14001, all_eight_decoded_waveforms_equal=True,
                eligible_nonzero=len(nrmse), strict_nrmse_lt_002_frac=frac, nrmse_mean=float(np.mean(nrmse)),
                nrmse_max=max(nrmse), silence_pages=len(sil), silence_max_abs=max(sil),
                spectral_Qt_error_per_arm=geo, fp64_operator_norm_defects=defects)


@torch.inference_mode()
def endpoint_dsp(suite, frontend, qr, batch=32):
    """Same paired DSP as v1, streaming *actual* exported packets through both inverses."""
    raw_ok, inv_ok = [], []
    for i in range(0, len(suite.pairs), batch):
        pairs = suite.pairs[i:i+batch]
        sides = []
        for exs in ([p.member_0 for p in pairs], [p.member_1 for p in pairs]):
            x, ms = np.stack([v.waveform for v in exs]), [v.metadata for v in exs]
            tok = frontend(x, ms)
            ref = qr(x, ms, out_dtype=torch.bfloat16)
            actual = frontend.reconstruct_raw_from_embeddings(tok)
            assert torch.equal(actual, qr.reconstruct_raw_from_embeddings(ref))
            sides.append([(score_endpoint_prediction(suite.endpoint, dsp_estimate_example(w, v), v.target_value),
                           score_endpoint_prediction(suite.endpoint, dsp_estimate_example(y, v), v.target_value))
                          for v,w,y in zip(exs, x, actual.numpy())])
        for (r0, b0), (r1, b1) in zip(*sides):
            raw_ok.append(r0 and r1); inv_ok.append(b0 and b1)
    raw, bf = float(np.mean(raw_ok)), float(np.mean(inv_ok))
    assert raw >= .95 and raw - bf <= .02
    return dict(pairs=len(raw_ok), raw_dsp=raw, bf16_inverse_dsp=bf, drop_pp=100*(raw-bf),
                candidate_vs_legacy_inverse_drop_pp=0., decoded_waveforms_exactly_equal=True)


@torch.no_grad()
def paired_scores(ep, probe, buffers, cs, masks, pairs):
    ys = []
    for x, c, m in zip(buffers, cs, masks):
        ys.append(torch.cat([probe(x[i:i+256].bfloat16(), c[i:i+256], m[i:i+256]) for i in range(0,len(x),256)]))
    p0, p1 = [_decode_probe_predictions(ep, y) for y in ys]
    ok = np.array([score_endpoint_prediction(ep, a, p.member_0.target_value) and
                   score_endpoint_prediction(ep, b, p.member_1.target_value) for a,b,p in zip(p0,p1,pairs)], int)
    return ok, float(((ys[0][:, 0] >= 0) != (ys[1][:, 0] >= 0)).float().mean())


def paired_delta(ok, ref, pairs):
    d = ok-ref
    rng = np.random.default_rng(2342000)
    boot = np.zeros(20000)
    strata = np.array([p.stratum_id for p in pairs])
    for sid in sorted(set(strata)):
        sub = d[strata == sid]
        boot += sub[rng.integers(len(sub), size=(len(boot),len(sub)))].sum(1)
    return dict(fixed=int((d>0).sum()), broken=int((d<0).sum()), delta_pp=float(100*d.mean()),
                lcb90_pp=float(100*np.quantile(boot/len(ok), .10)))


def summarize_dc(h0, h1, mask):
    # Orthogonal decomposition of the pre-gate twin difference into DC and AC.
    dif = (h0 - h1).double() * mask[...,None]
    n = mask.sum(1, keepdim=True).clamp_min(1)
    dc = dif.sum(1) / n
    energy = dif.square().sum()
    dc_e = (n[:,0]*dc.square().sum(1)).sum()
    return dict(twin_energy=float(energy), page_dc_twin_energy=float(dc_e),
                dc_fraction=float(dc_e / energy) if energy > 0 else None)


def run_endpoint(ep, sources, qr, routers, adapter, prior, journal):
    print('extract', ep, flush=True)
    tr = generate_phase2_endpoint_suite(ep, split='phase2_probe_train', num_pairs=2048)
    ev = generate_phase2_endpoint_suite(ep, split='phase2_promotion', num_pairs=512)
    def sides(suite):
        return [p.member_0 for p in suite.pairs], [p.member_1 for p in suite.pairs]
    t0,t1 = sides(tr); e0,e1 = sides(ev); tex = t0+t1
    assert not {x.param_signature for x in tex}.intersection(x.param_signature for x in e0+e1)
    t = old.extract_legacy_spectral_suite(qr,t0,t1,endpoint=ep,batch_size=64)
    e = old.extract_legacy_spectral_suite(qr,e0,e1,endpoint=ep,batch_size=64)
    rows = (old.SpectralRows(torch.cat((t.spec_feats_m0,t.spec_feats_m1)),t.q,t.beta,
                             qr_blocks=t.rows(0).qr_blocks+t.rows(1).qr_blocks), e.rows(0), e.rows(1))
    cs = (torch.cat((t.coords_m0,t.coords_m1)), e.coords_m0,e.coords_m1)
    masks = (torch.cat((t.mask_m0,t.mask_m1)), e.mask_m0,e.mask_m1)
    assert t.coords_10_14_zero_leak_ok and e.coords_10_14_zero_leak_ok
    del t, e, tr, t0, t1
    hs = {k: [old.extract_relational_h_for_examples(fe, xs, batch_size=64,
              verify_sample_parity=k==RECON) for xs in (tex,e0,e1)] for k,fe in sources.items()}
    result = dict(arms={}, p0=endpoint_dsp(ev, adapter, qr), frequency_coord_leak_check=(True if ep==ENDPOINTS[0] else None),
                  aligned_h_geometry=summarize_dc(*hs[RECON][1:], masks[1] & masks[2]))
    qr_probe = qr_ok = None
    for arm in ARMS:
        router = routers.get(arm.name)
        h = hs[arm.source] if arm.source else (None,)*3
        out = {}; result['arms'][arm.name] = out
        with ExitStack() as stack:
            tx, x0, x1 = [stack.enter_context(arm_rows(arm,r,hh,m,sources,router)) for r,hh,m in zip(rows,h,masks)]
            # Empirical post-clip ratios (not just the configured ceiling).
            with torch.no_grad():
                ratios = []
                for buf,r in zip((x0,x1), rows[1:]):
                    for i in range(0,len(buf),64):
                        sl = slice(i,i+64); base = r[sl]
                        ratios.append((buf[sl]-arm.scale*base).norm(dim=-1)/base.norm(dim=-1).clamp_min(1e-30))
                ratio = torch.cat(ratios)
                out['injected_over_original_q'] = dict(mean=float(ratio.mean()),max=float(ratio.max()),
                    at_cap_frac=float((ratio >= router.config.cap*(1.-1e-5)).float().mean()) if router else None)
            for kind in KINDS:
                print(ep, arm.name, kind, 'peak', peak_private(), flush=True)
                probe, fit = old.fit_forensic_probe(endpoint=ep,probe_kind=kind,train_tokens=tx,train_coords=cs[0],
                    train_mask=masks[0],train_examples=tex,epochs=40,batch_size=128,lr=.001,weight_decay=.01,seed=FIT_SEED)
                metrics = dict(fit=fit)
                for key,prec in [('fp32',torch.float32),('bf16',torch.bfloat16)]:
                    metrics[key] = old.evaluate_forensic_probe_on_pairs(endpoint=ep,probe=probe,use_coords=fit['use_coords'],
                        pairs=ev.pairs,tokens_m0=x0,tokens_m1=x1,token_dtype=prec,coords_m0=cs[1],coords_m1=cs[2],
                        mask_m0=masks[1],mask_m1=masks[2],batch_size=256)
                out[kind] = metrics
                key = {'qr_baseline':'e_spec_qr','old_mix_rho05_recon':'e_spec_rel_global_recon_only',
                       'old_mix_rho05_const':'e_spec_rel_const_nuisance'}.get(arm.name)
                hist = prior.get(key, {}).get(kind)
                if hist is not None:
                    out.setdefault('history_exact', {})[kind] = metrics == hist
                    if metrics != hist:
                        print('HISTORICAL DIFFERENCE', ep, arm.name, kind, flush=True)
                if kind == KINDS[1]:
                    ok, straddle = paired_scores(ep,probe,(x0,x1),cs[1:],masks[1:],ev.pairs)
                    assert ok.sum() == metrics['bf16']['both_correct_count']
                    if qr_probe is None:
                        qr_probe, qr_ok = probe, ok
                    out['shallow_straddle_zero_frac_bf16'] = straddle
                    out['refit_paired_vs_qr'] = paired_delta(ok, qr_ok, ev.pairs)
                    fixed, _ = paired_scores(ep,qr_probe,(x0,x1),cs[1:],masks[1:],ev.pairs)
                    out['same_qr_weights_bf16_count'] = int(fixed.sum())
            del tx,x0,x1
        journal(result)
        print('completed',arm.name,'BF16 counts',*[out[k]['bf16']['both_correct_count'] for k in KINDS],flush=True)
    return result


def main():
    start = time.perf_counter()
    if os.name != 'nt' or torch.version.cuda is not None:
        raise RuntimeError('requires Windows and a CPU-only Torch build')
    if any(os.environ.get(k) != '4' for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS')):
        raise RuntimeError('requires OMP_NUM_THREADS=4 MKL_NUM_THREADS=4')
    job = guard_commit()
    torch.set_num_threads(4)
    prior = json.loads((PRIOR / 'phase2_step12_cpu_forensics.json').read_text('utf8'))['part_a_direct_h_and_spec_readouts']
    sources, hashes = {}, {'stage14b': STAGE14B_FULL_SHA256}
    for src in ('qr_rho0', CONST, RECON):
        fe, baseline, hashes[src] = load_source(src)
        if src == 'qr_rho0':
            assert fe.rho == 0.; qr = baseline
        else:
            assert fe.rho == .5 and all(torch.equal(v, qr.state_dict()[k]) for k,v in fe.legacy_frontend.state_dict().items())
            sources[src] = fe
    routers = {a.name: fixed_gate(ProtectedRouter.from_phase2(sources[a.source],a.config)) for a in ARMS if a.config}
    adapter = ProtectedIQFrontend(sources[RECON], ARMS[-1].config).eval(); fixed_gate(adapter.router)
    template = sources[CONST].const_nuisance
    assert not torch.equal(template, template[:1].expand_as(template))
    report = dict(schema='phase2_v2a_cpu_v1', classification='DIAGNOSTIC_HISTORY_ONLY',
        protocol=dict(classification='DIAGNOSTIC_HISTORY_ONLY', train_split='phase2_probe_train',
        eval_split='phase2_promotion', train_seed_base=2241000, eval_seed_base=2341000, fit_seed=FIT_SEED,
        train_pairs=2048, eval_pairs=512, batch=128, epochs=40, steps_per_fit=1280, num_fits=32,
        optimizer='FP32 AdamW', lr=.001, weight_decay=.01, clip_grad_norm=1., scheduler='cosine to 0.00005',
        extracts_per_batch=64, train_order='member_0 then member_1', calibrated_on='train only',
        eval_precision=['FP32','FP32 after one RNE BF16 token export'], memory_limit_bytes=LIMIT,
        frequency_point_nonregression_margin_pp=-3., stratified_paired_lower_percentile=10,
        bootstrap_draws=20000, bootstrap_seed=2342000, declared_arms=[dict(name=a.name,qr_scale=a.scale,
        source=a.source,cap=a.config.cap if a.config else None,center_mode=a.config.center_mode if a.config else None,
        tanh_g=1. if a.config else None) for a in ARMS], selection='none; stop after specified matrix'),
        device='cpu', torch_version=str(torch.__version__), omp_threads=4, mkl_threads=4, gpu_spend_usd=0.,
        checkpoint_sha256=hashes, clean_text_bypass=0., task_specific_frontend_heads=0,
        constant_control='Same checkpoint template across samples in both arms; not identical across slots.',
        const_template_centered_l2_over_uncentered=float((template-template.mean(0)).norm()/template.norm()),
        selected_arm=None, phase3a_admitted=False, endpoints={})
    # Fail early at the pressure check. Keep atomic, explicitly incomplete
    # records across hard process failures; only the final file is a result.
    pending = OUTPUT.with_suffix('.partial.json')
    if pending.exists():
        raise FileExistsError('preserve the existing incomplete diagnostic journal')
    print('P0 stress',flush=True)
    report['p0_stress'] = stress(sources,qr,routers)
    def persist():
        write_phase1_sanitized_json(pending, {**report, 'status':'INCOMPLETE',
                                   'elapsed_s':round(time.perf_counter()-start,3), 'peak_private_memory_bytes':peak_private()})
    persist()
    for ep in ENDPOINTS:
        def journal(result):
            report['endpoints'][ep] = result
            persist()
        run_endpoint(ep,sources,qr,routers,adapter,prior[ep]['e_spec_space'],journal)
        gc.collect()
    checks = [b for ep in report['endpoints'].values() for arm in ep['arms'].values() for b in arm.get('history_exact',{}).values()]
    report['history_check'] = dict(available_probe_records=len(checks), exact_full_records=sum(checks), all_exact=all(checks))
    report['peak_private_memory_bytes'] = peak_private()
    report['wall_time_s'] = round(time.perf_counter()-start,3)
    assert len(checks) == 9 and all(checks)
    write_phase1_sanitized_json(OUTPUT, report)
    assert check_hygiene([OUTPUT])['hygiene_hits'] == 0
    print('written',OUTPUT.name,'seconds',report['wall_time_s'],'private peak',peak_private(),'history',report['history_check'],flush=True)
    pending.unlink()
    assert job  # keep the kernel limit live through the final checks


if __name__ == '__main__':
    main()
