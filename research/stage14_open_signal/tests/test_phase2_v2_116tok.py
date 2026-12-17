"""Contracts use the real full/s24101 exports; missing weights fail rather than skip."""
import copy
from dataclasses import replace
from unittest.mock import patch

import numpy as np
import pytest
import torch

from research.stage14_open_signal.analytic_sim import generate_stress_suite_1000
from research.stage14_open_signal.iq_frontend import AcquisitionMetadata as Meta, PAGE_SAMPLES
from research.stage14_open_signal.phase1_legibility_probe import (build_phase1_coord_features,
    build_phase1_token_valid_mask,count_trainable_params,PHASE1_MAX_READER_PARAMS)
from research.stage14_open_signal.phase1_option_a_probe import CalibratedPhase1ShallowProbe
from research.stage14_open_signal.phase2_eval import generate_phase2_endpoint_suite
from research.stage14_open_signal.phase2_v2_116tok import (DedicatedRelationalFrontend,SPEC,REL,TOTAL_V2_TOKENS,
    build_phase2_v2_116_coord_features,build_phase2_v2_116_token_valid_mask)
from research.stage14_open_signal.phase2_v2_116tok_cpu_ablation import (ARMS,CONST,RECON,bases,extract_block,
    guard_commit,load_source,mapped,peak_private,synthesize,view_coords)


@pytest.fixture(scope='module',autouse=True)
def bounded():
    job = guard_commit()
    old = torch.get_num_threads()
    torch.set_num_threads(4)
    yield
    assert job and peak_private()<3_000_000_000
    torch.set_num_threads(old)


@pytest.fixture(scope='module')
def real():
    rec,qr,_ = load_source(RECON)
    const,_,_ = load_source(CONST)
    return {RECON:rec,CONST:const},qr


def bits(a,b):
    assert a.dtype==b.dtype and a.shape==b.shape and torch.equal(a,b)
    fmt = torch.int16 if a.dtype==torch.bfloat16 else torch.int32
    assert torch.equal(a.contiguous().view(fmt),b.contiguous().view(fmt))


@pytest.mark.parametrize('ep',['amplitude_ordering','continuous_c5_phase','onset_and_offset','open_signed_frequency'])
def test_coords_masks_no_answer_boundaries(ep):
    base = generate_phase2_endpoint_suite(ep,split='phase2_promotion',num_pairs=16).pairs[0].member_0
    xs = [replace(base,metadata=replace(base.metadata,valid_samples=n,is_calibrated=True)) for n in (0,1,3589,8192)]
    orig = build_phase1_coord_features(xs)
    c,m = build_phase2_v2_116_coord_features(xs), build_phase2_v2_116_token_valid_mask(xs)
    assert TOTAL_V2_TOKENS==116 and c.shape==(4,116,17) and m.shape==(4,116)
    bits(c[:,:92,:16],orig); bits(c[:,REL,3:16],orig[:,SPEC,3:16])
    assert not c[:,:92,16].any() and c[:,REL,16].eq(1).all() and not c[:,REL,:3].any()
    assert torch.equal(m[:,:92],build_phase1_token_valid_mask(xs)) and torch.equal(m[:,REL],m[:,SPEC])
    assert not m[0,REL].any() and m[1:,REL].all()
    if ep in ('onset_and_offset','open_signed_frequency'):
        assert not c[:,:,10:14].count_nonzero()
    else:
        assert c[:,REL,10].any() and c[:,REL,12].any()
    for arm in ARMS:
        cc,mm = view_coords(arm,c,m)
        assert cc.shape==(4,arm.n,17 if arm.n==116 else 16) and mm.shape==(4,arm.n)
        if arm.n!=116:
            bits(cc[:,:24],orig[:,SPEC])


@pytest.mark.parametrize('out_dim,expected',[(1,232193),(2,232322)])
def test_reader_cap(out_dim,expected):
    p = CalibratedPhase1ShallowProbe(2560,out_dim,coord_dim=17)
    assert count_trainable_params(p)==expected<=PHASE1_MAX_READER_PARAMS==250000


@pytest.mark.parametrize('ep,mode', [('continuous_c5_phase','power_only'),('onset_and_offset','metadata_only')])
@torch.no_grad()
def test_real_twins_entire_packet_early_cutoff(ep,mode,real):
    sources,qr = real
    f = DedicatedRelationalFrontend(sources[RECON],mode=mode)
    ref = copy.deepcopy(qr); ref.ablation_mode = f.mode
    kw = {'fe_power_check':ref} if mode=='power_only' else {'fe_meta_check':ref}
    ps = generate_phase2_endpoint_suite(ep,split='phase2_promotion',num_pairs=16,**kw).pairs
    assert all(p.member_0.metadata==p.member_1.metadata and not np.array_equal(p.member_0.waveform,p.member_1.waveform) for p in ps)
    ys = []
    with patch.object(f.encoder,'forward',side_effect=AssertionError('must bypass')) as spy:
        for xs in ([p.member_0 for p in ps],[p.member_1 for p in ps]):
            x,ms = np.stack([v.waveform for v in xs]),[v.metadata for v in xs]
            y = f(x,ms); bits(y[:,:92],ref(x,ms,out_dtype=torch.bfloat16))
            assert y.shape==(16,116,2560) and not y[:,REL].count_nonzero()
            assert not y[:,:64 if mode=='power_only' else 88].count_nonzero()
            ys.append(y)
        assert spy.call_count==0
    bits(*ys)


@torch.no_grad()
def test_multipage_prefix_inverse_masks_and_budget(real):
    sources,qr = real
    f = DedicatedRelationalFrontend(sources[RECON])
    x = torch.from_numpy(generate_stress_suite_1000(num_pages=16,seed=14001)[0][:6]).reshape(2,3,-1)
    grid = [[Meta(valid_samples=n,page_index=j,total_pages=3,start_sample_offset=7168*j) for j,n in enumerate(row)]
            for row in [[8192,53,0],[999,13,8192]]]
    pvm = torch.tensor([[True,False,True],[True,True,True]])
    holes = torch.ones_like(x,dtype=torch.bool); holes[1,1]=False; holes[:,:,5:11]=False
    clean = torch.where(holes,x,0.); dirty = torch.where(holes,x,complex(float('nan'),float('inf')))
    for dt in (torch.float32,torch.bfloat16):
        base = qr.forward_pages(clean,grid,page_valid_mask=pvm,out_dtype=dt)
        with patch.object(f.encoder,'forward',wraps=f.encoder.forward) as spy,torch.autocast('cpu',dtype=torch.bfloat16):
            y = f.forward_pages(dirty,grid,page_valid_mask=pvm,sample_valid_mask=holes,out_dtype=dt)
            assert spy.call_count==1 and spy.call_args.args[0].shape==(2,3,PAGE_SAMPLES)
            assert spy.call_args.kwargs['valid_samples'].tolist()==[[8192,0,0],[999,13,8192]]
        pages = y.reshape(2,3,116,-1)
        bits(pages[:,:,:92],base.reshape(2,3,92,-1))
        assert not pages[0,1:,REL].any() and not pages[1,1,REL].any() and pages[1,0,REL].any()
        assert torch.equal(f.reconstruct_from_embeddings(y),qr.reconstruct_pages_from_embeddings(base))
    with pytest.raises(ValueError,match='116-token page cap'):
        f.forward_pages(x,grid,context_budget_tokens=360,prompt_tokens=13)


@torch.no_grad()
def test_real_single_page_p0_and_streamed_fp32_before_bf16_all_arms(real):
    sources,qr = real
    # Exercise the production 64-row GEMMs, not just a mocked small projection.
    ps = generate_phase2_endpoint_suite('amplitude_ordering',split='phase2_probe_train',num_pairs=64).pairs
    xs = [p.member_0 for p in ps]
    xs[3] = replace(xs[3],metadata=replace(xs[3].metadata,valid_samples=0))
    x,ms = np.stack([v.waveform for v in xs]),[v.metadata for v in xs]
    active = torch.tensor([v.valid_samples>0 for v in ms])
    block, w = extract_block(xs,qr,sources[RECON]), bases(qr,sources)
    base = qr(x,ms,out_dtype=torch.float32)
    for arm in ARMS:
        with mapped((len(x),arm.n,2560)) as rows:
            rows.copy_(synthesize(arm,block,w,active))
            if arm.source is None:
                ref = base[:,SPEC]
            else:
                f = DedicatedRelationalFrontend(sources[arm.source],beta_r=1. if arm.unit else None)
                pkt = f(x,ms,out_dtype=torch.float32)
                bits(pkt[:,:92],base)
                if arm.n == 116:
                    ref = pkt
                    with torch.autocast('cpu',dtype=torch.bfloat16):
                        bf = f(x,ms)
                    bits(bf,pkt.bfloat16())
                    assert torch.equal(f.reconstruct_from_embeddings(bf),qr.reconstruct_raw_from_embeddings(base.bfloat16()))
                elif arm.n == 48:
                    ref = torch.cat((pkt[:,SPEC],pkt[:,REL]),1)
                else:
                    ref = pkt[:,REL]
            bits(rows,ref); bits(rows.bfloat16(),ref.bfloat16())
            del rows,ref
