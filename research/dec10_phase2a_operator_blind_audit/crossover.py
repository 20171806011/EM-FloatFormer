#!/usr/bin/env python3
"""C5 trained-checkpoint helper. Test the replacement logic with: python crossover.py."""
from unittest.mock import patch
import contextlib
import numpy as np

def _collect(fe, x0, x1, metadata, dtype, equal):
    """A,B factual; C/D exchange *only* h. Rows of x0 and x1 must be matched twins.
    Metadata, reader coords, and masks must agree within every pair. Supply one shared
    metadata batch (after asserting equality); the external frozen reader is not refit.
    Never use this dialog-style intervention to replace the unaffected nuisance gate.
    """
    def forward(x):
        tokens,h,_=fe.forward_with_summaries(x,metadata,out_dtype=dtype)
        if h is None: raise ValueError("Requires active relational lane and nonzero rho")
        return tokens,h
    def force(x,h):
        def replacement(*args,**kwargs): return h
        with patch.object(fe,"_compute_lane_summaries",side_effect=replacement):
            t,h_used=forward(x)
            if not equal(h,h_used): raise RuntimeError("replaced h not used")
            return t
    A,h0=forward(x0);B,h1=forward(x1)
    if not(equal(force(x0,h0),A) and equal(force(x1,h1),B)):
        raise RuntimeError("identity transplant differs from native tokens; do not score")
    C=force(x0,h1);D=force(x1,h0)
    return dict(A=A,B=B,C=C,D=D,h0=h0,h1=h1)

def native_crossover(fe,x0,x1,metadata,*,dtype=None):
    """Call after loading a frozen eval-mode frontend. No target is accepted."""
    import torch
    if fe.training or any(p.requires_grad for p in fe.parameters()):
        raise ValueError("load and freeze the eval-mode frontend before intervention")
    if fe.lane_mode!="relational" or fe.ablation_mode!="full" or not 0 < fe.rho < 1:
        raise ValueError("expected full active relational lane, 0 < rho < 1")
    with torch.inference_mode():
        return _collect(fe,x0,x1,metadata,torch.bfloat16 if dtype is None else dtype,torch.equal)

if __name__=="__main__":
    class Fixture:
        def _compute_lane_summaries(self,x): return 3*x
        def forward_with_summaries(self,x,metadata,out_dtype):
            h=self._compute_lane_summaries(x)
            return np.stack([x,h+7.0],axis=-1),h,None
    x=np.array([1.2,-2.3,4.1]);y=-x
    a=_collect(Fixture(),x,y,None,None,np.array_equal)
    for side,hside,key in ((x,x,"A"),(y,y,"B"),(x,y,"C"),(y,x,"D")):
        assert np.array_equal(a[key][:,0],side)
        assert np.array_equal(a[key][:,1],3*hside+7)
    print("C5 2x2 fixture: 4/4 source combinations and both identity replays passed (no checkpoint).")
