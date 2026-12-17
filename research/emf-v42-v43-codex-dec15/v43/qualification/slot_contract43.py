"""Pure CPU cold contract for MIX versus adaptive disjoint hypothesis slots.

No learned weight files, Qwen, raw-data generator, real assay or execution
on import. Test only with hand-authored feature/weight arrays at this stage.
"""
from __future__ import annotations
from dataclasses import dataclass
from hashlib import sha256
import json
import math
import numpy as np

D=83
H=896
BLOCKS=12
MAX_K=3
MAIN_N=24
LATE_N=12
PARENT_B=14024
PARAMETERS=(D+1)*H
SLOT_WIDTHS={1:(896,),2:(448,448),3:(299,299,298)}
MODES=('MIX','SLOT')
ROLE_SCHEDULE=('true0','true1','nearfoil','wrong_mother')
SHAPE=(24,12,896)
CAP_BYTES=(MAIN_N+LATE_N)*H*4
assert PARAMETERS==75264 and CAP_BYTES==129024

@dataclass(frozen=True)
class Features:
    x:np.ndarray # [event, candidate, chronological block, field]
    w:np.ndarray # [event, candidate], normalized across observed support
    def __post_init__(self):
        assert self.x.ndim==4 and self.x.shape[1:]==(MAX_K,BLOCKS,D)
        assert len(self.x) in (1,2) and self.w.shape==self.x.shape[:2]
        assert self.x.dtype==self.w.dtype==np.dtype('f4') and np.isfinite(self.x).all() and np.isfinite(self.w).all()
        assert (self.w>=0).all() and np.allclose(self.w.sum(1,dtype=np.float64),1.,rtol=0,atol=2e-6)
        self.x.setflags(write=False);self.w.setflags(write=False)

@dataclass(frozen=True)
class Spec:
    weights:np.ndarray  # one shared affine 83→896 bank, both arms
    bias:np.ndarray
    def __post_init__(self):
        assert self.weights.shape==(H,D) and self.bias.shape==(H,)
        assert self.weights.dtype==self.bias.dtype==np.dtype('f4')
        assert np.isfinite(self.weights).all() and np.isfinite(self.bias).all()
        self.weights.setflags(write=False);self.bias.setflags(write=False)

def full_projections(F:Features, spec:Spec):
    # Both arms compute these same K padded affine operations and tanh
    # before choosing output mode: same input, shapes, table, nonlinear
    # map, effective token budget and leading dense arithmetic cost.
    q=np.matmul(F.x,spec.weights.T)+spec.bias
    return np.float32(.13)*np.tanh(q)

def render(F:Features, projection, mode):
    if mode not in MODES:raise ValueError('fixed matched interface only')
    assert projection.shape==(*F.x.shape[:3],H) and projection.dtype==np.dtype('f4')
    assert np.isfinite(projection).all()
    W=F.w[:,:,None,None]
    y=(projection*W).sum(1,dtype=np.float32)
    if mode=='SLOT':
        y=y.copy()
        for event,prior in enumerate(F.w):
            live=np.flatnonzero(prior>0)
            k=len(live)
            if k==1:continue  # exact old mixture fallback, same active width
            widths=SLOT_WIDTHS[k]
            start=0
            for r,n in zip(live,widths,strict=True):
                hi=start+n
                # Fixed no-fit gain restores ordinary scale when equally
                # weighted candidates have identical projected values.
                y[event,:,start:hi]=np.float32(k)*prior[r]*projection[event,r,:,start:hi]
                start=hi
            assert start==H
    assert y.shape==(len(F.x),BLOCKS,H) and y.dtype==np.dtype('f4')
    assert np.isfinite(y).all()
    return y.reshape(len(F.x)*BLOCKS,H)

def both_arms(F,spec):
    p=full_projections(F,spec)
    return {m:render(F,p,m) for m in MODES}
def digest(y):
    return sha256(memoryview(np.ascontiguousarray(y)).cast('B')).hexdigest()
def fps_bits(y):
    return y.nbytes*8
def permute_slots(F:Features, orders):
    assert len(orders)==len(F.x)
    assert all(sorted(a)==list(range(MAX_K)) for a in orders)
    # Callers choose orders from precommitted separate nuisance RNGs;
    # this api neither accepts nor generates labels/prompt/world truth.
    x=np.stack([z[list(j)] for z,j in zip(F.x,orders,strict=True)])
    w=np.stack([z[list(j)] for z,j in zip(F.w,orders,strict=True)])
    return Features(x,w)
def effective_power_control(y,rms=0.01):
    # Supplemental only; comparing fixed scales does not prove signal is
    # unchanged. A zero tensor stays zero, not switched to random noise.
    assert y.dtype==np.dtype('f4') and y.shape[-1]==H
    norm=np.sqrt(np.mean(y.astype(np.float64)**2,axis=-1,keepdims=True))
    z=np.divide(y,norm,out=np.zeros_like(y),where=norm>0,casting='unsafe')
    return np.float32(rms)*z
def zero_projected(y):
    return np.zeros_like(y)
def two_clock_qualified(periods,weights):
    # A single-clock two-code tie is explicitly excluded; never use
    # raw/member/class truth to choose the candidate order.
    d={}
    for q,w in zip(periods,weights,strict=True):
        assert type(q) is int and 4<=q<=12 and math.isfinite(w) and w>=0
        d[q]=d.get(q,0.)+w
    assert abs(sum(d.values())-1.)<2e-6
    ranked=sorted(d.items(),key=lambda kv:(-kv[1],kv[0]))
    return len(ranked)>=2 and ranked[0][1]<=.90 and {ranked[0][0],ranked[1][0]}=={8,12}

def check_reference_only_intake(rows):
    """Verify compiled evidence symmetry without reading truth or native outputs."""
    assert len(rows)==len(ROLE_SCHEDULE) and {z['registered_role'] for z in rows}==set(ROLE_SCHEDULE)
    first=rows[0]
    keys=('parent_sha','prompt_sha','main_tokens','late_tokens','width','dtype','query_sample_count',
          'physical_band_profile','clock_panel','location_prior_profile','main_candidate_slots')
    assert first['main_tokens']==24 and first['late_tokens']==12 and first['width']==896
    assert first['dtype']=='FP32' and first['query_sample_count']==768
    assert all(tuple(z[k] for k in keys)==tuple(first[k] for k in keys) for z in rows)
    assert len({z['late_capture_sha'] for z in rows})==4
    assert all(abs(z['late_record_mean_power']-1)<=1e-6 for z in rows)
    assert all(z['label_in_evidence'] is False and z['query_sees_previous_branch'] is False for z in rows)
    return {'input_bytes':CAP_BYTES,'visible_shape':SHAPE,'same_main_prompt_profile':True,'unique_late_captures':4,
            'precise_power_match':True,'latent_answer_not_in_input':True}

def simulation_diagnostics():
    return dict(parameter_scalars=PARAMETERS,main_tokens=24,late_tokens=12,
                output_float32_bytes=129024,output_BF16_bytes=64512,
                main_raw_receipt_bytes=PARENT_B,k_max=3,rank_widths=SLOT_WIDTHS,
                arithmetic_match='same common full projection of all K slots',
                limitations='matching channel width and observations does not assert equal information rank or entropic capacity')

