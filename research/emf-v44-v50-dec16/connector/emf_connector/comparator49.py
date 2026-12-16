"""V49-A reference-conditioned, three-way low-width CPU comparator.

Implements the locked Stage A equation only. Does not load a dataset,
generate a model answer, compute a label/loss, or update parameters.
Canonical labels: P = earlier declared acquisition, Q = later,
ABSENT = literal zero logit. No supplied reference, ground-truth slot list,
inferred answer, row slicing, or textual location enters the pre-reference
state. All legal 24 old rows enter both learned slot pools.
"""
from dataclasses import dataclass
import math
import torch
from torch import nn
from torch.nn import functional as F

FEATURE_WIDTH=896
HISTORY_ROWS=24
REFERENCE_ROWS=12
LATENT_WIDTH=32
PARAMETER_COUNT=59569
DEFAULT_INITIAL_SEED=4901
LABELS=("P","Q","ABSENT")

def _need(ok,reason):
    if not ok:raise ValueError(reason)

def _evidence(z,rows,dim,what):
    _need(isinstance(z,torch.Tensor) and z.ndim==3 and z.shape[0]>0
          and z.shape[1:]==(rows,dim),f"{what} needs [batch,{rows},{dim}]")
    _need(z.device.type=="cpu" and z.dtype==torch.float32,
          f"{what} needs CPU FP32")
    _need(torch.isfinite(z).all().item(),f"{what} contains non-finite values")

def _observed_mask(x,b,n,what):
    if x is None:return torch.ones((b,n),dtype=torch.bool,device="cpu")
    _need(isinstance(x,torch.Tensor) and x.device.type=="cpu" and
          x.dtype==torch.bool and tuple(x.shape)==(b,n),
          f"{what} mask requires CPU bool [batch,{n}]")
    _need(x.any(dim=-1).all().item(),f"{what} contains an empty observation")
    return x.clone()

@dataclass(frozen=True,slots=True)
class SealedHistory:
    """K and both slot distributions computed before any late reference.

    Callers treat these tensors as immutable; score_late never mutates them.
    Use a fresh seal after any future trained-parameter update. Do not
    detach during a separately authorized future gradient experiment.
    This state contains no native answer, teacher label, locator, or R.
    """
    keys: torch.Tensor
    slot_weights: torch.Tensor
    valid: torch.Tensor
    _owner: object

class Comparator49(nn.Module):
    """Learned low-width join with explicit zero missing-hypothesis score."""
    labels=LABELS
    width=LATENT_WIDTH
    parameter_count=PARAMETER_COUNT

    def __init__(self,seed: int=DEFAULT_INITIAL_SEED):
        super().__init__()
        _need(type(seed) is int,"a fixed initialization seed is required")
        f=lambda *sh:nn.Parameter(torch.empty(sh,dtype=torch.float32,device="cpu"))
        d=LATENT_WIDTH
        self.W_H=f(FEATURE_WIDTH,d)
        self.W_R=f(FEATURE_WIDTH,d)
        self.B=f(d,2*d)
        self.b=f(d)
        self.w=f(d)
        self.c=f(1)
        self.q=f(2,d)
        self.b_si=f(2,HISTORY_ROWS)
        self._seal_owner=object()
        rng=torch.Generator(device="cpu").manual_seed(seed)
        # Reproducible cold initialization only. No data or feedback.
        # Do not step parameters until a separately authorized run.
        with torch.no_grad():
            nn.init.xavier_uniform_(self.W_H,generator=rng)
            nn.init.xavier_uniform_(self.W_R,generator=rng)
            nn.init.xavier_uniform_(self.B,generator=rng)
            nn.init.uniform_(self.w,-1/math.sqrt(d),1/math.sqrt(d),generator=rng)
            nn.init.normal_(self.q,mean=0.,std=1/math.sqrt(d),generator=rng)
            self.b.zero_()
            self.c.zero_()
            self.b_si.zero_()
        _need(sum(x.numel() for x in self.parameters())==PARAMETER_COUNT,"parameter budget drift")

    def seal_history(self,H,h_mask=None):
        """Compute complete H state before any reference is accepted."""
        _evidence(H,HISTORY_ROWS,FEATURE_WIDTH,"H")
        _need(all(p.dtype==torch.float32 and p.device.type=="cpu" for p in self.parameters()),
              "comparator needs CPU FP32 parameters")
        mask=_observed_mask(h_mask,H.shape[0],HISTORY_ROWS,"H")
        # Generic upstream observation legality, never per-slot masks.
        K=H.masked_fill(~mask[...,None],0.)@self.W_H
        _need(K.dtype==torch.float32,"autocast on sealed projection forbidden")
        gate=(K@self.q.T).transpose(-2,-1)+self.b_si[None,...]
        _need(torch.isfinite(gate).all().item(),"non-finite slot key")
        weights=torch.softmax(gate.masked_fill(~mask[:,None,:],-torch.inf),dim=-1)
        return SealedHistory(K,weights,mask,self._seal_owner)

    def score_late(self,seal,R,r_mask=None):
        """Return [ell_P, ell_Q, +0] from sealed K, slot pools, and late R."""
        _need(isinstance(seal,SealedHistory) and seal._owner is self._seal_owner,
              "need this comparator's pre-reference seal")
        _evidence(R,REFERENCE_ROWS,FEATURE_WIDTH,"R")
        _need(seal.keys.shape[0]==R.shape[0],"sealed history/late batch mismatch")
        # Align by normalized dot product, using all legal late tokens.
        mask=_observed_mask(r_mask,R.shape[0],REFERENCE_ROWS,"R")
        V=R.masked_fill(~mask[...,None],0.)@self.W_R
        _need(V.dtype==torch.float32,"autocast on late projection forbidden")
        att=(seal.keys@V.transpose(-2,-1))/math.sqrt(LATENT_WIDTH)
        _need(torch.isfinite(att).all().item(),"non-finite key/ref alignment")
        att=torch.softmax(att.masked_fill(~mask[:,None,:],-torch.inf),dim=-1)
        matched=att@V
        joined=torch.cat(((seal.keys-matched).abs(),seal.keys*matched),dim=-1)
        # Exactly one comparison per old row, reused by both slot readouts.
        u=F.gelu(F.linear(joined,self.B,self.b),approximate="none")@self.w+self.c
        u=u.masked_fill(~seal.valid,0.)
        ell=(seal.slot_weights@u.unsqueeze(-1)).squeeze(-1)
        result=torch.cat((ell,torch.zeros_like(ell[...,:1])),dim=-1)
        _need(result.shape==(R.shape[0],3) and result.dtype==torch.float32 and
              torch.isfinite(result).all().item(),"bad comparator output")
        return result

    def forward(self,H,R,h_mask=None,r_mask=None):
        return self.score_late(self.seal_history(H,h_mask),R,r_mask)
