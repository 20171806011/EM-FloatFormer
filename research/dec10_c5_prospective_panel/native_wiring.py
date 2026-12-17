#!/usr/bin/env python3
"""Run the six-donor panel through real native float tensors (CPU random init only)."""
from __future__ import annotations
import argparse, sys
from pathlib import Path
from unittest.mock import patch
import torch
from panel import read_inputs, dump, sha

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for f in ('source-dir','native-helper','input','out'):
        p.add_argument('--'+f,type=Path,required=True)
    a=p.parse_args()
    # Native package loading at pinned source hashes via already-published verifier.
    import runpy
    sys.path.insert(0,str(a.native_helper.parent.parent/'dec10_phase2a_operator_blind_audit'))
    sys.path.insert(0,str(a.native_helper.parent))
    assert sha(a.native_helper)=='908eff32275c79320363352181d9a823c2524d29156727914c577df47a6e935b'
    loader=runpy.run_path(str(a.native_helper))
    iq,rel=loader['load_native'](a.source_dir)
    eq=loader['identical_bytes']
    torch.set_num_threads(2);torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True);torch.manual_seed(24101)
    legacy=iq.ReversibleIQFrontend(hidden_size=2560,beta_init=1.0,learn_beta=False,ablation_mode='full',seed=14001)
    encoder=rel.ComplexRelationalEncoder(d_rel=192,c_complex=64,c_real=64,num_heads=4,r_loc=3,encoder_mode='global_4layer',seed=24101)
    fe=rel.Phase2ProtectedRelationalFrontend(legacy,relational_encoder=encoder,rho=0.5,d_rel=192,orth_mode='joint',lane_mode='relational').cpu().eval().requires_grad_(False)
    ids,l,d,_,meta=read_inputs(a.input)
    r=iq.NUM_RAW_TOKENS; s=r+iq.NUM_SPEC_TOKENS
    results={dtype:{'protected_rows_identical':0,'pre_mix_lanes_identical':0,'identity_replays_exact':0,
                    'donor_h_exact_before_mix':0,'inverted_cross_closer_to_donor_than_recipient':0,
                    'changed_mixed_rows':0,'max_abs_recovered_s_change':0.} for dtype in ('fp32','bf16')}
    jobs=0
    with torch.inference_mode():
        u=fe.orth_proj.orthogonal_u();q=legacy.spec_proj.orthogonal_weight();beta=legacy.spec_proj.beta
        for st in range(0,len(ids),8):
            sl=slice(st,st+8)
            md=[iq.AcquisitionMetadata(sample_rate_hz=float(fs),center_freq_hz=float(fc),valid_samples=iq.PAGE_SAMPLES) for fs,fc in meta[sl]]
            rx,h_r,f=fe.forward_with_summaries(l[sl],md,out_dtype=torch.float32)
            _,h_d,_=fe.forward_with_summaries(d[sl],md,out_dtype=torch.float32)
            def force(h):
                with patch.object(fe,'_compute_lane_summaries',return_value=h):
                    return fe.forward_with_summaries(l[sl],md,out_dtype=torch.float32)
            replay,_,_=force(h_r)
            crossed,used,fx=force(h_d)
            assert all(eq(f[k],fx[k]) for k in range(3)) and eq(used,h_d) and eq(rx,replay)
            for name,dtype in [('fp32',torch.float32),('bf16',torch.bfloat16)]:
                a0,c0,ar=(t.to(dtype) for t in (rx,crossed,replay))
                assert eq(a0[:,:r],c0[:,:r]) and eq(a0[:,s:],c0[:,s:]) and eq(a0,ar)
                hhat=rel.invert_relational_summaries(c0[:,r:s],u,beta,fe.rho)
                y0=rel.invert_spectral_features(a0[:,r:s],q,beta,fe.rho)
                y1=rel.invert_spectral_features(c0[:,r:s],q,beta,fe.rho)
                rr=results[name]
                rr['protected_rows_identical']+=len(a0);rr['pre_mix_lanes_identical']+=len(a0)
                rr['identity_replays_exact']+=len(a0);rr['donor_h_exact_before_mix']+=len(a0)
                rr['inverted_cross_closer_to_donor_than_recipient']+=int(((hhat-h_d).square().sum((1,2))<(hhat-h_r).square().sum((1,2))).sum())
                rr['changed_mixed_rows']+=int((a0[:,r:s]!=c0[:,r:s]).any(-1).sum())
                rr['max_abs_recovered_s_change']=max(rr['max_abs_recovered_s_change'],float((y0-y1).abs().max()))
            jobs+=1
    assert fe.relation_calls==2*jobs and fe.orth_mix_calls==4*jobs
    assert all(rr['inverted_cross_closer_to_donor_than_recipient']==len(ids) for rr in results.values())
    dump(a.out,dict(artifact='native CPU tensor route only; fresh random encoder and both lanes untrained; no labels read',
                    native='eff5d5f08f3f39185478efd8acab157f76599fcd',input_sha256=sha(a.input),torch=str(torch.__version__),
                    rows=len(ids),eligible_mixed_rows=len(ids)*24,batches=jobs,native_relation_forwards=fe.relation_calls,
                    native_mix_calls=fe.orth_mix_calls,results=results))
if __name__=='__main__':main()
