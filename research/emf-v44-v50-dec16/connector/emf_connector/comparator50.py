"""V50 comparator: frozen physical event masks restrict V49 history pooling only."""
from __future__ import annotations
import numpy as np
from . import comparator49 as v49
torch=v49.torch

# Direct storage schema of frozen features40.Continuous: two estimator event
# pages, up to three clock hypotheses, 12 consecutive 16-symbol blocks apiece.
EVENTS=2; CLOCKS=3; BLOCKS=12; F=83; SCENE=8192.; PACKET=768.
BLOCK_CENTER=(np.arange(BLOCKS,dtype=np.float64)+.5)*(PACKET/BLOCKS)
BLOCK_ID=(2*((np.arange(BLOCKS,dtype=np.float64)+.5)/BLOCKS)-1).astype(np.float32)
U32=2.0**-24
PARAMETER_COUNT=v49.PARAMETER_COUNT
NAMES=('P-earlier-observed-page','Q-later-observed-page')

def need(q,text):
    if not bool(q):raise ValueError(text)

def derive_v39_slot_mask(main_x,main_w):
    """Old detector output ONLY -> [N,2,24] boolean evidence masks.

    The two already-serialized events (not arbitrary twelve-row slices) are
    bound to P and Q by their observed chronological order over *all* active
    clock candidates. Never move original H rows or consult later reference,
    UID, acquisition target windows, simulated content or task supervision.
    """
    need(isinstance(main_x,np.ndarray) and isinstance(main_w,np.ndarray) and
         main_x.ndim==5 and main_x.shape[0]>0 and main_x.shape[1:]==(EVENTS,CLOCKS,BLOCKS,F) and
         main_w.shape==(main_x.shape[0],EVENTS,CLOCKS) and
         main_x.dtype==main_w.dtype==np.float32,'frozen V39 main page schema mismatch')
    need(np.isfinite(main_x).all() and np.isfinite(main_w).all() and (main_w>=0).all() and
         np.all(np.abs(main_w.astype(np.float64).sum(-1)-1)<=4*U32),
         'missing/invalid event posterior: routing is unresolved (do not replace an enrolled root)')
    active=main_w>0
    page=main_x[active]   # ordered [history, observed event, clock] selections
    visibility=main_x[...,4:80:5]
    live_vis=visibility[active]
    need(((live_vis==0)|(live_vis==1)).all(),'observed symbol visibility is not binary')
    need(np.array_equal(page[...,81],np.broadcast_to(BLOCK_ID,page[...,81].shape)) and
         (page[...,82]==np.float32(0)).all(),
         'not the immutable main-only block sequence/page serialization')
    valid=np.any(np.any(visibility==1,axis=-1)&active[...,None],axis=2)
    need(valid.shape==(main_x.shape[0],EVENTS,BLOCKS) and valid.any(-1).all(),
         'one event page has no defensible visible row')
    coords=page[...,80].astype(np.float64)
    interior=(coords>0.)&(coords<1.)
    need(((0.<=coords)&(coords<=1.)).all() and interior.any(-1).all(),
         'no identifiable measured acquisition time for an active event clock')
    # In features40, x[...,80]=(h.start + center[j])/8192 (clipped to
    # [0,1]). Invert one interior point and require all 12 measured points
    # to agree within a conservative FP32 serialization-rounding envelope.
    pivot=interior.argmax(axis=-1)
    st=coords[np.arange(len(page)),pivot]*SCENE-BLOCK_CENTER[pivot]
    reconstructed=np.clip((st[:,None]+BLOCK_CENTER[None,:])/SCENE,0.,1.)
    need(np.all(np.abs(coords-reconstructed)<=2*U32),
         'observed per-page times inconsistent with original serializer')
    lo=np.min(np.where(active,_scatter(active,st),np.inf),axis=-1)
    hi=np.max(np.where(active,_scatter(active,st),-np.inf),axis=-1)
    # Strict all-hypothesis chronological separation, including the small
    # propagation of quantization in the recorded position. No range/clock
    # truth and no guessed event identity are supplied as fallback.
    precision=4*U32*SCENE
    p0=hi[:,0]+precision<lo[:,1]
    p1=hi[:,1]+precision<lo[:,0]
    need(np.all(p0^p1),'observed event ordering ambiguous (stop rather than curate cases)')
    out=np.zeros((len(main_x),EVENTS,EVENTS*BLOCKS),dtype=np.bool_)
    # Frozen projector flattens [event page, consecutive block, vector] in
    # this order. Assign only real legal rows; preserve original H positions.
    slot0=np.where(p0,0,1)
    for e in range(EVENTS):
        rs=slice(e*BLOCKS,(e+1)*BLOCKS)
        out[np.arange(len(main_x)),np.where(e==0,slot0,1-slot0),rs]=valid[:,e,:]
    need(not np.any(out[:,0]&out[:,1]) and np.array_equal(out.any(1),valid.reshape(len(main_x),-1)),
         'physical slot masks do not give a disjoint complete valid-row partition')
    return out

def _scatter(active,v):
    s=np.zeros(active.shape,dtype=np.float64)
    s[active]=v
    return s

class Comparator50(v49.Comparator49):
    """Same parameters and shared row/reference match, physically masked pools."""
    def seal_history(self,H,*,slot_mask,h_mask=None):
        # Copy the three unchanged history-key/gate lines of V49; restrict
        # only the support of each original learned P/Q pooling softmax.
        v49._evidence(H,v49.HISTORY_ROWS,v49.FEATURE_WIDTH,'H')
        v49._need(all(p.dtype==torch.float32 and p.device.type=='cpu' for p in self.parameters()),
                  'comparator needs CPU FP32 parameters')
        v49._need(isinstance(slot_mask,torch.Tensor) and slot_mask.dtype==torch.bool and
                  slot_mask.device.type=='cpu' and tuple(slot_mask.shape)==(H.shape[0],EVENTS,v49.HISTORY_ROWS),
                  'require actual observed CPU boolean [B,2,24] slot masks')
        v49._need(slot_mask.any(-1).all().item() and not (slot_mask[:,0]&slot_mask[:,1]).any().item(),
                  'each physical slot must have disjoint nonempty legal evidence')
        union=slot_mask.any(dim=1)
        mask=v49._observed_mask(union if h_mask is None else h_mask,H.shape[0],v49.HISTORY_ROWS,'H')
        v49._need(torch.equal(union,mask),'slot masks do not cover precisely the original observed H rows')
        K=H.masked_fill(~mask[...,None],0.)@self.W_H
        v49._need(K.dtype==torch.float32,'autocast on sealed projection forbidden')
        gate=(K@self.q.T).transpose(-2,-1)+self.b_si[None,...]
        v49._need(torch.isfinite(gate).all().item(),'non-finite slot key')
        weights=torch.softmax(gate.masked_fill(~slot_mask,-torch.inf),dim=-1)
        return v49.SealedHistory(K,weights,mask,self._seal_owner)

    def forward(self,H,R,*,slot_mask,h_mask=None,r_mask=None):
        return self.score_late(self.seal_history(H,slot_mask=slot_mask,h_mask=h_mask),R,r_mask)
