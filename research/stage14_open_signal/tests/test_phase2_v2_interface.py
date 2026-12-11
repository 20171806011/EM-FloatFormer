"""V2-A contracts. Real checkpoint tests deliberately fail closed on missing files."""
import copy
import os
from unittest.mock import patch

import numpy as np
import pytest
import torch
from torch.nn import functional as F

from research.stage14_open_signal.analytic_sim import generate_stress_suite_1000
from research.stage14_open_signal.iq_frontend import AcquisitionMetadata as Meta, PAGE_SAMPLES
from research.stage14_open_signal.phase2_eval import generate_phase2_endpoint_suite
from research.stage14_open_signal.phase2_v2_interface import (
    MODES, R, S, SPEC, T, ProtectedIQFrontend, ProtectedRouter, RouterConfig,
)
from research.stage14_open_signal.phase2_v2a_cpu_ablation import (
    ARMS, RECON, arm_rows, endpoint_dsp, fixed_gate, guard_commit, load_source, peak_private, spectral_errors,
)
from research.stage14_open_signal.phase2_cpu_forensics import SpectralRows


@pytest.fixture(scope='module', autouse=True)
def bounded_cpu():
    handle = guard_commit() if os.name == 'nt' else None
    before = torch.get_num_threads()
    torch.set_num_threads(min(4, before))
    yield
    if handle is not None:
        assert peak_private() < 3_000_000_000
    torch.set_num_threads(before)


@pytest.fixture(scope='module')
def real():
    fe, qr, _ = load_source(RECON)
    assert qr.hidden_size == 2560 and fe.d_rel == 192 and fe.orth_mode == 'joint'
    return fe, qr


@pytest.fixture(scope='module')
def stress_pages():
    return generate_stress_suite_1000(num_pages=32, seed=14001)


def same_bits(a, b):
    assert a.shape == b.shape and a.dtype == b.dtype == torch.bfloat16
    assert torch.equal(a, b) and torch.equal(a.contiguous().view(torch.int16), b.contiguous().view(torch.int16))


def synthetic(config=RouterConfig()):
    gen = torch.Generator().manual_seed(31)
    basis = torch.linalg.qr(torch.randn(2560, 12, generator=gen))[0]
    q, u = basis[:, :8], basis[:, 8:]
    r = ProtectedRouter(q, u, config)
    x = torch.randn(3, T, 2560, generator=gen)
    x[:, SPEC] = F.linear(torch.randn(3, S, 8, generator=gen), q)
    h = torch.randn(3, S, 4, generator=gen)
    v = torch.ones(3, S, dtype=torch.bool)
    return r, x, h, v


def test_true_constant_anchor_empty_first_invalid_and_uncentered():
    r,x,h,v = synthetic(); fixed_gate(r)
    n = fixed_gate(ProtectedRouter(r.q_s, r.u, RouterConfig(.125, 'none')))
    v[0,:3] = False; v[1,1:] = False; v[2] = False
    h = torch.where(v[...,None], h[:,7:8].expand_as(h), float('nan'))
    x[0,R+4,0] = -0.0  # torch.equal alone would miss a sign-bit flip
    same_bits(r(x,'full',lambda:h,v), x.bfloat16())
    assert r.coefficients(h,v).count_nonzero() == 0
    q = x[:, SPEC]; y,d = n.bounded_write(q,h,v)
    ratios = (y-q).norm(dim=-1)[v] / q.norm(dim=-1)[v]
    assert torch.allclose(ratios, torch.full_like(ratios,.125), atol=2e-7, rtol=0)
    assert not torch.equal(y[v].bfloat16(),q[v].bfloat16())
    assert torch.equal(y[~v],q[~v]) and not d[~v].count_nonzero()


def test_zero_q_cap_and_single_rounding():
    r,x,h,v = synthetic(RouterConfig(.25,'none')); fixed_gate(r)
    x[0,R] = 0; q = x[:,SPEC]
    with torch.autocast('cpu',dtype=torch.bfloat16):
        bf = r(x,'full',lambda:h,v)
    f = r(x,'full',lambda:h,v,out_dtype=torch.float32)
    assert torch.isfinite(f).all() and not f[0,R].count_nonzero()
    same_bits(bf, f.bfloat16())
    assert ((f[:,SPEC]-q).norm(dim=-1) <= .25*q.norm(dim=-1)+3e-7).all()
    assert not torch.equal((q.bfloat16()+(f[:,SPEC]-q).bfloat16()), bf[:,SPEC])


def test_config_basis_and_input_guards():
    for kwargs in [dict(cap=-.1), dict(cap=float('nan')),dict(center_mode='all_pages')]:
        with pytest.raises(ValueError):
            RouterConfig(**kwargs)
    r,x,h,v = synthetic()
    with pytest.raises(ValueError):
        ProtectedRouter(r.q_s,r.q_s)
    with pytest.raises(ValueError):
        r(x.bfloat16(),'full')
    with pytest.raises(ValueError):
        r(x,'unrecognized')
    with pytest.raises(ValueError):
        r(x,'full',lambda:h,v.long())
    with pytest.raises(ValueError):
        r(x,'full',lambda:h+float('nan'),v)
    same_bits(r(x,'full',enabled=False),x.bfloat16())


def test_real_zero_gate_eval_and_train_gradient(real, stress_pages):
    fe,qr = real; x,ms,_ = stress_pages; x,ms=x[:8],ms[:8]
    f = ProtectedIQFrontend(fe).eval()
    ref = qr(x,ms,out_dtype=torch.bfloat16)
    assert not f.router.gate.count_nonzero()
    assert [k for k,p in f.named_parameters() if p.requires_grad] == ['router.gate']
    with patch.object(f.encoder,'forward',wraps=f.encoder.forward) as spy:
        with torch.autocast('cpu', dtype=torch.bfloat16):
            same_bits(f(x,ms),ref)
        assert spy.call_count == 0
        f.train()
        y = f(x,ms)
        same_bits(y,ref)
        direction = torch.randn(y[:,SPEC].shape,generator=torch.Generator().manual_seed(47))
        (y[:,SPEC].float()*direction).sum().backward()
        assert spy.call_count == 1
        assert f.router.gate.grad.isfinite().all() and f.router.gate.grad.norm() > 0
        assert not any(p.grad is not None for p in f.encoder.parameters())


@pytest.mark.parametrize('mode', MODES)
def test_real_modes_preserve_protected_slices(mode, real, stress_pages):
    fe,qr = real; x,ms,_ = stress_pages; x,ms=x[:8],ms[:8]
    f = ProtectedIQFrontend(fe,RouterConfig(.25,'none'),mode=mode).eval(); fixed_gate(f.router)
    oracle = copy.deepcopy(qr); oracle.ablation_mode = mode
    with torch.no_grad(), patch.object(f.encoder,'forward',wraps=f.encoder.forward) as spy:
        y = f(x,ms); ref = oracle(x,ms,out_dtype=torch.bfloat16)
        assert y.shape == (8,92,2560) and spy.call_count == int(mode=='full')
        same_bits(y[:,:R],ref[:,:R]); same_bits(y[:,R+S:],ref[:,R+S:])
        if mode == 'full':
            assert not torch.equal(y[:,SPEC],ref[:,SPEC])
        else:
            same_bits(y,ref)
    assert qr.ablation_mode == fe.ablation_mode == 'full'


def test_real_c5_entire_power_packet_no_summary(real):
    fe,qr = real
    f = ProtectedIQFrontend(fe,mode='power_only').eval(); fixed_gate(f.router)
    oracle = copy.deepcopy(qr); oracle.ablation_mode = 'power_only'
    suite = generate_phase2_endpoint_suite('continuous_c5_phase', split='phase2_promotion', num_pairs=16,
                                          fe_power_check=oracle)
    packs = []
    with torch.no_grad(), patch.object(f.encoder,'forward',side_effect=AssertionError('lane called')) as spy:
        for exs in ([p.member_0 for p in suite.pairs],[p.member_1 for p in suite.pairs]):
            x,ms=np.stack([v.waveform for v in exs]),[v.metadata for v in exs]
            y = f(x,ms); same_bits(y,oracle(x,ms,out_dtype=torch.bfloat16)); packs.append(y)
        assert spy.call_count == 0
    assert all(p.member_0.metadata == p.member_1.metadata and
               not np.array_equal(p.member_0.waveform,p.member_1.waveform) for p in suite.pairs)
    assert packs[0].shape == (16,92,2560)
    same_bits(*packs)


def test_real_cross_page_context_padding_and_holes(real,stress_pages):
    fe,qr = real; x,_,_ = stress_pages
    x=torch.from_numpy(x[:6]).reshape(2,3,PAGE_SAMPLES)
    vs=[[1024,0,PAGE_SAMPLES],[333,4097,PAGE_SAMPLES]]
    grid=[[Meta(valid_samples=n,start_sample_offset=j*7168,page_index=j,total_pages=3) for j,n in enumerate(row)] for row in vs]
    pvm=torch.tensor([[True,True,False],[True,True,True]])
    holes=torch.ones_like(x,dtype=torch.bool); holes[:,:,16:128]=False; holes[1,0]=False
    ref_x = torch.where(holes,x,0.)
    f = ProtectedIQFrontend(fe, RouterConfig(.25,'none')).eval()
    with torch.no_grad(),patch.object(f.encoder,'forward',wraps=f.encoder.forward) as spy:
        ref=qr.forward_pages(ref_x,grid,page_valid_mask=pvm,out_dtype=torch.bfloat16)
        same_bits(f.forward_pages(x,grid,page_valid_mask=pvm,sample_valid_mask=holes),ref)
        assert spy.call_count == 0
        fixed_gate(f.router)
        y=f.forward_pages(x,grid,page_valid_mask=pvm,sample_valid_mask=holes)
        assert spy.call_count == 1 and spy.call_args.args[0].shape == (2,3,PAGE_SAMPLES)
        assert spy.call_args.kwargs['valid_samples'].tolist() == [[1024,0,0],[333,4097,PAGE_SAMPLES]]
        assert [[m.valid_samples for m in row] for row in spy.call_args.kwargs['metadata_pages']] == [
            [1024,0,0],[333,4097,PAGE_SAMPLES]]
        same_bits(f.forward_pages(torch.where(holes,x,5000+4000j),grid,page_valid_mask=pvm,sample_valid_mask=holes),y)
        same_bits(f(x,grid),f.forward_pages(x,grid))
        group=y.reshape(2,3,T,-1); rg=ref.reshape_as(group)
        same_bits(group[:,:,:R],rg[:,:,:R]); same_bits(group[:,:,R+S:],rg[:,:,R+S:])
        same_bits(group[0,1:],rg[0,1:]); assert not group[0,1:].count_nonzero()
        same_bits(group[1,0],rg[1,0]); assert not torch.equal(group[1,1,SPEC],rg[1,1,SPEC])
        assert torch.equal(f.reconstruct_pages_from_embeddings(y),qr.reconstruct_pages_from_embeddings(ref))
        with pytest.raises(ValueError,match='page cap'):
            f.forward_pages(x,grid,context_budget_tokens=200)


def test_center_each_page_not_whole_observation(real, stress_pages):
    fe,_ = real; x,_,_ = stress_pages
    f=ProtectedIQFrontend(fe).eval(); fixed_gate(f.router)
    x=torch.from_numpy(x[:6]).reshape(2,3,PAGE_SAMPLES)
    h=torch.randn((2,3,1,fe.d_rel),generator=torch.Generator().manual_seed(43))
    h=h.expand(-1,-1,S,-1).reshape(2,3*S,-1)
    with torch.no_grad(),patch.object(f.encoder,'forward',return_value=h):
        y=f(x); same_bits(y,f.legacy.forward_pages(x,out_dtype=torch.bfloat16))
    assert not torch.equal(h[:,0],h[:,S])


@pytest.mark.parametrize('idx',[5,6,7])
@torch.inference_mode()
def test_streamed_production_parity_and_exact_spectral_bound(idx,real,stress_pages):
    fe,qr = real; x,ms,_=stress_pages; x,ms=x[:8],ms[:8]
    arm=ARMS[idx]; f=ProtectedIQFrontend(fe,arm.config).eval(); fixed_gate(f.router)
    _,s,_=qr.encode_features(x,ms); beta=float(qr.spec_proj.beta); q=qr.spec_proj.orthogonal_weight()
    h=fe._compute_lane_summaries(torch.from_numpy(x)[:,None],valid_samples=torch.tensor([[m.valid_samples] for m in ms]),
                                  metadata_pages=[[m] for m in ms])
    mask=torch.ones(h.shape[:2],dtype=torch.bool)
    src=SpectralRows(s,q,beta,qr_blocks=(len(x),))
    y=f(x,ms)
    with arm_rows(arm,src,h,mask,{RECON:fe},f.router) as streamed:
        same_bits(y[:,SPEC],streamed.bfloat16())
    e,d=f.router.bounded_write(src[:],h,mask)
    same_bits(y[:,SPEC],e.bfloat16())
    st=spectral_errors(s,e,d,q.double(),f.router.u.double(),beta,f.router.defects)
    assert 0 < st['max_fraction_of_bound'] < 1 and st['max_relative_l2'] < .0041
    # Independent direct measurement against the undisturbed spectrum, not
    # merely a small error after a new learned decoder or a fitted rescaling.
    recovered=(y[:,SPEC].double() @ q.double())/beta
    assert float((recovered-s.double()).norm(dim=-1).max()) == st['max_l2']


@torch.inference_mode()
def test_real_bf16_inverse_nrmse_and_silence(real,stress_pages):
    fe,qr=real; x,ms,recs=stress_pages
    f=ProtectedIQFrontend(fe,RouterConfig(.25,'none')).eval(); fixed_gate(f.router)
    actual=f.reconstruct_raw_from_embeddings(f(x,ms)); ref=qr.reconstruct_raw_from_embeddings(qr(x,ms,out_dtype=torch.bfloat16))
    assert torch.equal(actual,ref)
    nz=[i for i,r in enumerate(recs) if r.is_nonzero and r.in_operating_range]
    silent=[i for i,r in enumerate(recs) if not r.is_nonzero]
    obs=torch.from_numpy(x[nz]).cdouble()
    err=(actual[nz].cdouble()-obs).norm(dim=-1)/obs.norm(dim=-1)
    assert float((err<.02).float().mean()) >= .99 and silent and not actual[silent].count_nonzero()


@pytest.mark.parametrize('ep',['amplitude_ordering','open_signed_frequency'])
def test_real_p0_pair_success_within_two_pp(ep,real):
    fe,qr=real
    f=ProtectedIQFrontend(fe,RouterConfig(.25,'none')).eval(); fixed_gate(f.router)
    suite=generate_phase2_endpoint_suite(ep,split='phase2_promotion',num_pairs=16)
    p0=endpoint_dsp(suite,f,qr,batch=8)
    assert p0['raw_dsp']>=.95 and p0['drop_pp']<=2 and p0['candidate_vs_legacy_inverse_drop_pp']==0


@torch.inference_mode()
def test_real_constant_vector_is_not_the_old_slot_template(real, stress_pages):
    fe,qr=real; pages,ms,_=stress_pages
    nuisance,_,_=load_source('const_nuisance')
    template=nuisance.const_nuisance[None]
    packet=qr(pages[:4],ms[:4],out_dtype=torch.float32)
    valid=torch.ones(4,S,dtype=torch.bool)
    one=template[:,:1].expand(len(packet),S,-1)
    slots=template.expand_as(one)
    centered=fixed_gate(ProtectedRouter.from_phase2(fe,RouterConfig(.125,'valid_slot_mean')))
    plain=fixed_gate(ProtectedRouter.from_phase2(fe,RouterConfig(.125,'none')))
    same_bits(centered(packet,'full',lambda:one,valid),packet.bfloat16())
    for router,h in [(plain,one),(centered,slots)]:
        y=router(packet,'full',lambda:h,valid,out_dtype=torch.float32)
        ratios=(y[:,SPEC]-packet[:,SPEC]).norm(dim=-1)/packet[:,SPEC].norm(dim=-1)
        assert torch.allclose(ratios,torch.full_like(ratios,.125),rtol=0,atol=2e-7)
        assert not torch.equal(y[:,SPEC].bfloat16(),packet[:,SPEC].bfloat16())
