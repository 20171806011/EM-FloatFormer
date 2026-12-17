"""Cold V40 stage-B feature specification. No Qwen, data, training or model priors."""
from __future__ import annotations
from dataclasses import dataclass
import math
import hashlib
import numpy as np

SCENE=8192
PACKET=768
WIDTH=128
K=3
EVENTS=2
BLOCKS=12
PER_BLOCK=16
SYMBOL_DIM=5
TAIL_DIM=3
DIM=PER_BLOCK*SYMBOL_DIM+TAIL_DIM
HIDDEN=896
VOCAB=151936
MAIN_TOKENS=EVENTS*BLOCKS
REF_TOKENS=BLOCKS
PARAMETERS=(DIM+1)*HIDDEN
QWEN_LAYERS=24
KV_HEADS=2
HEAD_WIDTH=64
FP32=4
KV_B_PER_TOKEN=2*QWEN_LAYERS*KV_HEADS*HEAD_WIDTH*FP32
PARENT_B=14024
assert (DIM,MAIN_TOKENS,REF_TOKENS,PARAMETERS,KV_B_PER_TOKEN)==(83,24,12,75264,24576)
# Label-independent derangement of 24 physical block indices. Coordinates, masks
# and modality fields stay at destination; phase-bearing samples are reassigned.
SHUFFLE=tuple((5*i+7)%MAIN_TOKENS for i in range(MAIN_TOKENS))
assert len(set(SHUFFLE))==MAIN_TOKENS and all(a!=b for a,b in enumerate(SHUFFLE))

@dataclass(frozen=True)
class Continuous:
    x:np.ndarray  # [observed event-or-one-reference, K, 12, 83] FP32
    w:np.ndarray  # [observed event-or-one-reference, K] FP32 normalized within event
    def __post_init__(self):
        n=len(self.x)
        if self.x.shape!=(n,K,BLOCKS,DIM) or self.w.shape!=(n,K) or not (1<=n<=2):
            raise ValueError("unlocked continuous feature shape")
        if self.x.dtype!=np.dtype('<f4') or self.w.dtype!=np.dtype('<f4'):
            raise ValueError("continuous arrays must be FP32")
        if not (np.isfinite(self.x).all() and np.isfinite(self.w).all() and (self.w>=0).all()):
            raise ValueError("nonfinite or negative physical feature arrays")
        self.x.setflags(write=False);self.w.setflags(write=False)

def features(events,*,main):
    """Coordinates and chronology only; no positive/negative/accepted class or region labels."""
    events=tuple(events)
    if len(events)!=(EVENTS if main else 1) or any(len(h)>K for h in events):
        raise ValueError("expected two parent estimates or one reference estimate")
    x=np.zeros((len(events),K,BLOCKS,DIM),'<f4')
    w=np.zeros((len(events),K),'<f4')
    for e,hyp in enumerate(events):
        if not hyp:continue
        lw=np.asarray([h.logw for h in hyp],'<f8')
        weight=np.exp(lw-np.logaddexp.reduce(lw))
        if not np.isfinite(weight).all():raise ValueError("invalid clock posterior")
        w[e,:len(hyp)]=weight.astype('<f4')
        for k,h in enumerate(hyp):
            n=len(h.z)
            z=np.asarray(h.z,dtype='<c16');v=np.asarray(h.var,dtype='<f8')
            if not(1<=n<=192 and z.shape==v.shape==(n,) and np.isfinite(z).all() and np.isfinite(v).all() and (v>0).all()):
                raise ValueError("unsealed soft-symbol fields")
            block=np.arange(n)*BLOCKS//n # consecutive symbols; covers every recorded symbol
            pos=2*((np.arange(n)+.5)/n)-1
            for j in range(BLOCKS):
                ix=np.flatnonzero(block==j)
                if len(ix)>PER_BLOCK:raise AssertionError("deterministic no-crop grouping")
                bits=x[e,k,j,:PER_BLOCK*SYMBOL_DIM].reshape(PER_BLOCK,SYMBOL_DIM)
                bits[:len(ix),0]=np.clip(z[ix].real,-4.,4.)
                bits[:len(ix),1]=np.clip(z[ix].imag,-4.,4.)
                bits[:len(ix),2]=np.clip(np.log(v[ix]),-10.,5.)/5.
                bits[:len(ix),3]=pos[ix]
                bits[:len(ix),4]=1.
                x[e,k,j,-3:]=[
                    np.clip((float(h.start)+(j+.5)*PACKET/BLOCKS)/SCENE,0.,1.) if main else 0.,
                    2*((j+.5)/BLOCKS)-1.,
                    0. if main else 1.,
                ]
    return Continuous(x,w)

def main_features(parent,decode):
    if type(parent) is not bytes or len(parent)!=PARENT_B:
        raise ValueError("exact frozen V39 parent bytes required")
    before=hashlib.sha256(parent).digest()
    ev,_=decode(parent) # measured V39 class-anchor row intentionally ignored
    out=features(ev,main=True)
    if hashlib.sha256(parent).digest()!=before:raise AssertionError("parent changed")
    return out

def ref_features(h):
    return features([h],main=False)

def chronology_only(y):
    if len(y.x)!=2:raise ValueError("chronology intervention on main")
    a=y.x.copy()
    original=y.x.transpose(1,0,2,3).reshape(K,MAIN_TOKENS,DIM)
    t=original.copy()
    # Reassign I/Q/log variance only, not coordinates, masks or type metadata.
    b=original[:,:,:PER_BLOCK*SYMBOL_DIM].reshape(K,MAIN_TOKENS,PER_BLOCK,SYMBOL_DIM)
    bo=t[:,:,:PER_BLOCK*SYMBOL_DIM].reshape(K,MAIN_TOKENS,PER_BLOCK,SYMBOL_DIM)
    bo[...,:3]=b[:,SHUFFLE,:,:3]
    # Destination pad entries must remain pad; no spurious observations from shuffle.
    bo[...,:3]*=bo[...,4,None]
    a[:]=t.reshape(K,EVENTS,BLOCKS,DIM).transpose(1,0,2,3)
    return Continuous(a,y.w.copy())

def power_position(y):
    a=y.x.copy()
    v=a[...,:PER_BLOCK*SYMBOL_DIM].reshape(*a.shape[:-1],PER_BLOCK,SYMBOL_DIM)
    v[...,0]=np.hypot(v[...,0],v[...,1])
    v[...,1]=0
    return Continuous(a,y.w.copy())

def ledger(static_tokens=0):
    if int(static_tokens)!=static_tokens or static_tokens<0:raise ValueError("static token count")
    return dict(candidate_parent_bytes=PARENT_B,projected_main_tokens=MAIN_TOKENS,late_reference_tokens=REF_TOKENS,
                projection_parameters=PARAMETERS,projection_bytes_f32=PARAMETERS*FP32,
                projected_main_embedding_bytes=MAIN_TOKENS*HIDDEN*FP32,
                projected_late_embedding_bytes=REF_TOKENS*HIDDEN*FP32,
                kv_bytes_per_token=KV_B_PER_TOKEN,
                base_parent_kv_bytes=KV_B_PER_TOKEN*(MAIN_TOKENS+static_tokens),
                numeric_main_kv_bytes=MAIN_TOKENS*KV_B_PER_TOKEN,
                added_late_kv_bytes=REF_TOKENS*KV_B_PER_TOKEN)
