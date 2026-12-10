#!/usr/bin/env python3
"""Actual native Phase 2A torch tensors; no trained checkpoint, sealed outputs, or GPU."""
from __future__ import annotations
import argparse, hashlib, json, math, sys, types
from importlib import import_module
from pathlib import Path
from unittest.mock import patch

import numpy as np
import torch
audit_helper = Path(__file__).resolve().parent.parent / "dec10_phase2a_operator_blind_audit"
if audit_helper.is_dir():
    sys.path.insert(0, str(audit_helper))
from crossover import native_crossover

NATIVE = {
    'iq_frontend.py': 'c2293e5e983e94b344e10c809344d67ce68beaa3',
    'phase2_relational_encoder.py': '8be24830b2067f941775b610d73a4b6f24b7d359',
    'public_datasets.py': 'f883870d316ec49c24c4b17279e7875a9004dae5',
}
COMMIT = 'eff5d5f08f3f39185478efd8acab157f76599fcd'
AUX_COMMIT = '66e0fde2b5a08fe8061a71329b4749d36a8b65c1'
N_PAIRS = 16
ENCODER_SEED = 24101
DATA_SEED = 202612100820

def load_native(directory: Path):
    directory = directory.resolve()
    for name, digest in NATIVE.items():
        data = (directory / name).read_bytes()
        assert hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest() == digest, name
    pkg = types.ModuleType('audit_native_phase2a')
    pkg.__path__ = [str(directory)]
    sys.modules[pkg.__name__] = pkg
    return tuple(import_module(f'{pkg.__name__}.{name}') for name in ('iq_frontend', 'phase2_relational_encoder'))

def identical_bytes(a, b):
    return a.shape == b.shape and a.dtype == b.dtype and torch.equal(
        a.contiguous().view(torch.uint8), b.contiguous().view(torch.uint8))

def synthetic_pairs(iq):
    # Fresh out-of-study C5-like pulses, based on two disjoint supports in a single page.
    # In eight templates the query order is reversed independently of waveform time.
    rng = np.random.default_rng(DATA_SEED)
    n = iq.PAGE_SAMPLES
    t = np.arange(n)
    rows = []
    for k in range(N_PAIRS):
        on_early = 172 + (k % 8)*61
        early = (on_early, on_early + 768 + (k % 3)*128)
        on_late = early[1] + 2688 + (k % 8)*96
        late = (on_late, on_late + 1024 + (k % 3)*128)
        ivs = (early, late) if k < N_PAIRS//2 else (late, early)
        amp = rng.uniform(0.3, 1.2)
        f = rng.choice(np.array([-1., 1.]))*rng.uniform(0.2201, 0.36)
        phi, offset = rng.uniform(-np.pi, np.pi, 2)
        c = amp * np.exp(1j*(2*np.pi*f*t + phi))
        pulse = []
        for lo, hi in ivs:
            u = np.zeros(n)
            u[lo:hi] = np.hanning(hi-lo)
            pulse.append(c*u)
        p1 = pulse[0]
        p2 = pulse[1]*np.exp(1j*offset)
        metadata = iq.AcquisitionMetadata(sample_rate_hz=1_150_000.0, center_freq_hz=934_500_000.0, valid_samples=n)
        rows.append(((p1+p2).astype(np.complex64),(p1-p2).astype(np.complex64),ivs,metadata,np.exp(1j*offset)))
    x0,x1,ivs,meta,truth = zip(*rows)
    return np.stack(x0),np.stack(x1),ivs,meta,np.asarray(truth)

def raw_dsp_angles(raw, query_ivs):
    # IQ reader has only recovered IQ and query intervals, never f, phi, role, target or h.
    pred = []
    for x,ivs in zip(raw.numpy().astype(np.complex128),query_ivs):
        segs = [x[a:b] for a,b in ivs]
        omega = np.angle(sum(np.vdot(z[:-1],z[1:]) for z in segs))
        q = [np.sum(z*np.exp(-1j*omega*np.arange(a,b))) for z,(a,b) in zip(segs,ivs)]
        k=q[1]*q[0].conjugate()
        pred.append(k/abs(k))
    return np.asarray(pred)

class FingerprintReader:
    """Frozen per-pair route canary, NOT a physical-phase task readout.
    
    Construction accepts the factual h prototypes but never a physical phase or label.
    At score time it only accepts the mixed spectral rows and reads U^T projection.
    It may identify the donor within these designed pairs; this is not generalization.
    """
    def __init__(self,u,b0,b1,beta,rho,invert):
        self.u = u; self.b0=b0.clone(); self.b1=b1.clone()
        self.beta=beta; self.rho=rho; self.invert=invert
    def __call__(self,spec):
        h=self.invert(spec,self.u,self.beta,self.rho)
        d0=(h-self.b0).square().sum(dim=(1,2)).sqrt()
        d1=(h-self.b1).square().sum(dim=(1,2)).sqrt()
        return torch.where(d0.eq(d1),-1,d1.lt(d0).long()),h

def maxabs(a): return float(a.abs().max().item())

def run_dtype(iq,rel,fe,x0,x1,ivs,meta,truth,dtype):
    enc = fe.legacy_frontend
    mats = []
    originals = enc.encode_features
    def capture(*args,**kw):
        v=originals(*args,**kw)
        mats.append(tuple(t.clone() for t in v))
        return v
    initial_relation=fe.relation_calls
    initial_orth=fe.orth_mix_calls
    with patch.object(enc,'encode_features',side_effect=capture):
        t = native_crossover(fe,x0,x1,meta,dtype=dtype)
    # Six calls in pinned crossover.py: observed A,B, identity A,B, intervened C,D.
    assert len(mats)==6
    lane_pure = dict(zip(('pre_mix_raw', 'pre_mix_spectral', 'pre_mix_meta'),[
        all(identical_bytes(mats[i][j],mats[k][j]) for i,k in [(0,2),(0,4),(1,3),(1,5)])
        for j in range(3)
    ]))
    nr,ns=iq.NUM_RAW_TOKENS,iq.NUM_SPEC_TOKENS
    sp=slice(nr,nr+ns)
    pairs=[('A','C'),('B','D')]
    lane_pure['raw_token_bytes']=all(identical_bytes(t[a][:,:nr],t[b][:,:nr]) for a,b in pairs)
    lane_pure['metadata_token_bytes']=all(identical_bytes(t[a][:,nr+ns:],t[b][:,nr+ns:]) for a,b in pairs)
    lane_pure['mixed_spectral_token_bytes_identical']=all(identical_bytes(t[a][:,sp],t[b][:,sp]) for a,b in pairs)
    assert all(v for k,v in lane_pure.items() if k!='mixed_spectral_token_bytes_identical')
    assert fe.relation_calls-initial_relation==2 and fe.orth_mix_calls-initial_orth==6
    
    uc=fe.orth_proj.orthogonal_u()
    qc=enc.spec_proj.orthogonal_weight()
    beta=enc.spec_proj.beta
    canary=FingerprintReader(uc,t['h0'],t['h1'],beta,fe.rho,rel.invert_relational_summaries)
    r={}; h_diffs={}; quant={}
    raw_output={}; corr={}
    maps={'A':(0,0),'B':(1,1),'C':(0,1),'D':(1,0)}
    def avgrel(ref,current):
        return float((torch.linalg.vector_norm(ref-current,dim=(1,2))/torch.linalg.vector_norm(ref,dim=(1,2))).max().item())
    for cell,(i_raw,i_h) in maps.items():
        v=t[cell]
        rd,h = canary(v[:,sp])
        r[cell]=rd
        h_exact=t[f'h{i_h}']
        h_diffs[cell]=maxabs(h-h_exact)
        # This is recovered s, NOT the unchanged pre-mix s (rounding of the sum still couples lanes).
        s_hat=rel.invert_spectral_features(v[:,sp],qc,beta,fe.rho)
        quant[cell]=dict(S_hat=s_hat,rel_max=avgrel(mats[i_raw][1],s_hat))
        raw=enc.reconstruct_raw_from_embeddings(v)
        raw_output[cell]=raw_dsp_angles(raw,ivs)
        target = truth if i_raw==0 else -truth
        h_target = truth if i_h==0 else -truth
        res = raw_output[cell]
        corr[cell] = dict(canary_follows_h_donor=int((rd==i_h).sum()),canary_ties=int((rd==-1).sum()),raw_dsp_recipient_within_pi4=int((np.abs(np.angle(res*target.conjugate()))<=math.pi/4).sum()),raw_dsp_h_donor_within_pi4=int((np.abs(np.angle(res*h_target.conjugate()))<=math.pi/4).sum()),raw_dsp_max_error_rad=round(float(np.max(np.abs(np.angle(res*target.conjugate())))),9))
    assert all(np.array_equal(raw_output[a],raw_output[b]) for a,b in pairs)
    assert [corr[c]['raw_dsp_recipient_within_pi4'] for c in 'ABCD']==[N_PAIRS]*4
    assert all(corr[c]['raw_dsp_h_donor_within_pi4']==0 for c in 'CD')
    if dtype in (torch.float32,torch.bfloat16):
        assert sum(corr[c]['canary_follows_h_donor'] for c in 'ABCD')==N_PAIRS*4
    return dict(
        bitwise=lane_pure,
        relation_forwards=fe.relation_calls-initial_relation,orthogonal_mixes=fe.orth_mix_calls-initial_orth,
        changed_mixed_rows={a+b:int((t[a][:,sp]!=t[b][:,sp]).any(-1).sum().item()) for a,b in pairs},
        difference_per_pair_h_frobenius_min=float((t['h1']-t['h0']).square().sum(dim=(1,2)).sqrt().min().item()),
        raw_dsp_angle_bytes_identical_at_fixed_iq=True,
        max_abs_h_recovery_error=max(h_diffs.values()),
        max_abs_change_in_recovered_s_at_fixed_iq=max(maxabs(quant[a]['S_hat']-quant[b]['S_hat']) for a,b in pairs),
        max_relative_frobenius_error_recovered_s=max(x['rel_max'] for x in quant.values()),
        cell_counts=corr)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source-dir',type=Path,required=True)
    args=ap.parse_args()
    torch.set_num_threads(2)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.manual_seed(ENCODER_SEED)
    assert torch.empty(0).device.type=='cpu'
    iq,rel=load_native(args.source_dir)
    legacy=iq.ReversibleIQFrontend(hidden_size=2560,beta_init=1.0,learn_beta=False,ablation_mode='full',seed=14001)
    enc=rel.ComplexRelationalEncoder(d_rel=192,c_complex=64,c_real=64,num_heads=4,r_loc=3,encoder_mode='global_4layer',seed=ENCODER_SEED)
    fe=rel.Phase2ProtectedRelationalFrontend(legacy,relational_encoder=enc,rho=0.5,d_rel=192,orth_mode='joint',lane_mode='relational').cpu().eval()
    fe.requires_grad_(False)
    x0,x1,ivs,meta,truth=synthetic_pairs(iq)
    with torch.inference_mode():
        out={name:run_dtype(iq,rel,fe,x0,x1,ivs,meta,truth,dt) for name,dt in [('fp32',torch.float32),('bf16',torch.bfloat16)]}
    print(json.dumps(dict(native=COMMIT,audit_parent=AUX_COMMIT,weight_origin='deterministic random initialization of native relational and legacy frontend; not trained; no weights loaded',torch=str(torch.__version__),numpy=np.__version__,architecture=dict(hidden=2560,c_complex=64,c_real=64,d_rel=192,heads=4,encoder_mode='global_4layer',rho=0.5,orth_mode='joint'),synthetic_pairs=N_PAIRS,reverse_order_pairs=N_PAIRS//2,data_seed=DATA_SEED,encoder_seed=ENCODER_SEED,measured_device='cpu',results=out),indent=2,sort_keys=True))
if __name__=='__main__':main()
