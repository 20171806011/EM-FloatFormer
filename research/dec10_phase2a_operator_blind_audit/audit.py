#!/usr/bin/env python3
"""CPU-only witness of the pinned Phase 2A C5 nuisance donor protocol; no checkpoint."""
from __future__ import annotations
import argparse, ast, contextlib, dataclasses, hashlib, json, math
from pathlib import Path
from types import SimpleNamespace
from typing import Any
import numpy as np

BLOB = {'phase2_eval.py':'32823524b37cd2310bf510755850c8842b791363','phase2_relational_encoder.py':'8be24830b2067f941775b610d73a4b6f24b7d359','phase1_legibility_probe.py':'5e5591e17f99cf431ea1047cc6f5f926d721a8ed','analytic_sim.py':'37e76605282698d0d3720c2655adb8e744d6f097'}
def sources(d):
    src={}
    for name,expected in BLOB.items():
        b=(d/name).read_bytes(); digest=hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
        assert digest==expected,(name,digest,expected)
        src[name]=ast.parse(b)
    return src

@dataclasses.dataclass
class Meta:
    sample_rate_hz: float
    center_freq_hz: float
    valid_samples: int
    is_calibrated: bool
    adc_fullscale: float|None
    def to_allowlist_dict(self): return dataclasses.asdict(self)
def allow(d): assert set(d)==set(Meta.__dataclass_fields__)
class Array(np.ndarray):
    @property
    def device(self): return SimpleNamespace(type="cpu")
    def cpu(self): return self
    def index_select(self,k,ids): return np.take(self,ids,axis=k).view(Array)
class TorchCPUIndices:
    long=np.int64
    float32=np.float32
    bfloat16=None
    @staticmethod
    def tensor(x,*,device,dtype): return np.asarray(x,dtype=dtype)
    inference_mode=staticmethod(contextlib.nullcontext)
    cat=staticmethod(lambda xs,dim:np.concatenate(xs,axis=dim))
class MarkerFront:
    lane_mode='shuffled_mismatch'
    relation_calls=0
    d_rel=1
    def __init__(self, method): self.method=method
    def relational_encoder(self,iq_pages,**kw):
        return np.array(iq_pages[:,0,:1]).view(Array)
    def __call__(self,bx,bm,out_dtype):
        x=bx[:,None,:].view(Array)
        return self.method(self,x,valid_samples=None,metadata_pages=None)
def run_code(node,env):
    tm=ast.Module([node],type_ignores=[])
    exec(compile(ast.fix_missing_locations(tm),'<pinned subset>','exec',flags=__import__('__future__').annotations.compiler_flag),env)
def load_runtime(src):
    env=dict(np=np,math=math,hashlib=hashlib,dataclass=dataclasses.dataclass,replace=dataclasses.replace,
             Any=Any,PAGE_SAMPLES=8192,NUM_SPEC_TOKENS=24,PHASE1_ENDPOINTS=('continuous_c5_phase',),
             torch=TorchCPUIndices,AcquisitionMetadata=Meta,assert_allowlist_clean=allow,
             _frontend_device=lambda fe:SimpleNamespace(type='cpu'),apply_probe_row_mask=lambda x,row_mode:x)
    for mod,names in [('analytic_sim.py',['_hann_pulse']),('phase1_legibility_probe.py',['Phase1Example','Phase1TwinPair','Phase1EndpointSuite','wrap_pi','_mix_phase1_seed','_make_raised_cosine_envelope'])]:
        for nd in src[mod].body:
            if getattr(nd,'name','') in names: run_code(nd,env)
    for nd in src['phase2_eval.py'].body:
        if isinstance(nd,ast.AnnAssign) and isinstance(nd.target,ast.Name) and (nd.target.id.endswith('SEED_BASE') or nd.target.id=='PHASE2_SPLIT_NAMESPACES'): run_code(nd,env)
        if getattr(nd,'name','') in ('_build_phase2_amp_templates','_build_phase2_c5_templates','_phase2_n_valid_choices','_encode_phase2_examples'): run_code(nd,env)
        if getattr(nd,'name','')=='generate_phase2_endpoint_suite':
            # Skip torch-only power-cutoff instantiation and equality audit; no changes
            # to RNG, waveforms, intervals, targets, order, IDs, or donor mapping.
            guards=[st for st in nd.body if isinstance(st,ast.If) and 'fe_power_check' in ast.unparse(st.test)]
            assert len(guards)==2
            nd.body=[st for st in nd.body if st not in guards]
            run_code(nd,env)
    cl=next(c for c in src['phase2_relational_encoder.py'].body if getattr(c,'name','')=='Phase2ProtectedRelationalFrontend')
    method=next(n for n in cl.body if getattr(n,'name','')=='_compute_lane_summaries');run_code(method,env)
    return env

def raw_proxy(ex):
    # Reader sees ONLY waveform and question intervals; no target, filename, split, pair or member ID.
    x=ex.waveform.astype(np.complex128)
    a,b=ex.query_intervals
    s1=x[slice(*a)];s2=x[slice(*b)]
    omega=np.angle(np.vdot(s1[:-1],s1[1:])+np.vdot(s2[:-1],s2[1:]))
    q=[np.sum(x[lo:hi]*np.exp(-1j*omega*np.arange(lo,hi))) for lo,hi in (a,b)]
    cross=q[1]*q[0].conjugate()
    return cross/abs(cross)
def native_donors(env,rows,batch):
    # Replace the learned h extractor with an identity marker. Native functions still
    # run batch splitting, the real shuffled_mismatch arm and its index selection.
    examples=[SimpleNamespace(waveform=np.array([k]),metadata=None) for k in rows]
    out=env['_encode_phase2_examples'](MarkerFront(env['_compute_lane_summaries']),examples,out_dtype=None,row_mode='full',batch_size=batch)
    return np.asarray(out).ravel().astype(int)
def group_derange(pairs,seed):
    # Match template and acquisition stratum, *pair* level and a common donor for both phases.
    groups={}
    for i,p in enumerate(pairs): groups.setdefault((p.template_id,p.stratum_id),[]).append(i)
    rng=np.random.default_rng(seed);ds=np.empty(len(pairs),dtype=int)
    for ids in groups.values():
        assert len(ids)>1
        ids=rng.permutation(ids);ds[ids]=np.roll(ids,-1)
    return ds
def member_rows(dp):
    return (2*dp[:,None]+np.arange(2)).ravel()
def score(pred,y):
    err=np.abs(np.angle(pred*y.conjugate())).reshape(-1,2)
    ok=err<=math.pi/4
    return dict(both_correct=int(ok.all(1).sum()),pairs=len(ok),correct_members=int(ok.sum()),max_wrapped_error=round(float(err.max()),9))
def evaluate(env,sp,batch,split_i):
    suite=env['generate_phase2_endpoint_suite']('continuous_c5_phase',split=sp)
    ex=[ex for p in suite.pairs for ex in (p.member_0,p.member_1)]
    key=np.arange(len(ex));truth=np.exp(1j*np.array([e.target_value for e in ex]))
    h=np.array([raw_proxy(e) for e in ex])
    assert np.max(np.abs(np.angle(h*truth.conjugate())))<1e-3
    tr=sp=='phase2_probe_train'
    if tr: original=native_donors(env,key,batch)
    else:
        original=np.empty(len(key),dtype=int)
        for m in (0,1): original[m::2]=native_donors(env,key[m::2],batch)
    replacement=member_rows(group_derange(suite.pairs,104729+split_i))
    assert not np.any(replacement//2==key//2)
    same=(original//2==key//2);paired=(original[::2]//2==original[1::2]//2)
    q=lambda a: float(np.round(a,9))
    def resultant(d):
        m=np.mean(truth*np.conj(h[d]))
        return dict(length=q(abs(m)),phase_rad=q(np.angle(m))),m/(abs(m) or 1.)
    rr0,alpha0=resultant(original);rr1,alpha1=resultant(replacement)
    r=dict(actual_pairs=len(suite.pairs),templates=len(set(p.template_id for p in suite.pairs)),
           native_same_parent_rows=int(same.sum()),native_same_parent_by_member=[int(same[i::2].sum()) for i in (0,1)],
           native_common_donor_parent_pairs=int(paired.sum()),corrected_same_parent_rows=0,
           corrected_common_donor_parent_pairs=len(suite.pairs),native_alignment=rr0,corrected_alignment=rr1,
           waveform_proxy_alone=score(h,truth))
    return r,(original,replacement,h,truth,alpha0,alpha1)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--source-dir',type=Path,required=True);a=ap.parse_args()
    env=load_runtime(sources(a.source_dir))
    out={'upstream':'eff5d5f08f3f39185478efd8acab157f76599fcd','batch_size':128,
         'artifact':'synthetic positive-control and exact row-index audit; not a trained checkpoint, native neural probe or P0 pass','splits':{}}
    for i,sp in enumerate(('phase2_probe_train','phase2_promotion','phase2_heldout_tpl')):
        result,data=evaluate(env,sp,128,i)
        native,corrected,h,truth,b0,b1=data
        if i==0: beta0,beta1=b0,b1
        result['native_donor_only_probe_fit_on_train']=score(beta0*h[native],truth)
        result['corrected_donor_only_probe_fit_on_train']=score(beta1*h[corrected],truth)
        result['constant_prediction_no_inputs']=score(np.ones_like(truth),truth)
        out['splits'][sp]=result
    assert [v['native_same_parent_rows'] for v in out['splits'].values()]==[2048,0,0]
    assert [v['native_common_donor_parent_pairs'] for v in out['splits'].values()]==[0,512,512]
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__': main()
