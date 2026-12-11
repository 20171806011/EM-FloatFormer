"""Dot V2-B: fixed, task-blind, directed 3 x 8 complex page sketches.

The three FIRs and all region edges point backward; the phase anchor (and
optional RMS) are statistics of the *visible page*, not online causal state.
No absolute phase, scale factor, chosen index or reconstruction decoder is
part of H. Single-page contract; overlapping copies must be masked upstream.
"""
from __future__ import annotations

from functools import lru_cache
import numpy as np

SCALES = (1, 4, 16)
LAGS = (1, 2, 4)
VARIANTS = ('v2b_raw', 'v2b_rms_norm')
ODD = np.zeros(192, dtype=bool)
ODD[17::2] = True


@lru_cache(maxsize=8)
def _basis(width):
    basis = np.random.default_rng(167).choice([-1.,1.], size=(8,width))
    basis[0] = 1.
    basis.setflags(write=False)
    return basis


def _pack(z):
    return np.stack((z.real,z.imag),axis=-1).reshape(*z.shape[:-1],-1)


def encode_batch(x, acquired, hidden=None, *, variant='v2b_raw'):
    """(B,L) -> (B,24,192) float64 plus training-only unit carrier (or zero).

    Uses Dot's complex128 oracle arithmetic to avoid a narrow intermediate
    before the FP32 feature store / BF16 export. Reductions never span examples.
    Input to every energy, selection and filter is where(A & ~T, x, 0).
    """
    if variant not in VARIANTS:
        raise ValueError('unknown V2-B variant')
    x, m = np.asarray(x), np.asarray(acquired)
    if x.ndim != 2 or m.shape != x.shape or m.dtype != np.bool_ or x.shape[1]<128 or x.shape[1]%64:
        raise ValueError('expected aligned pages and a matching boolean acquisition mask')
    if hidden is not None:
        t = np.asarray(hidden)
        if t.shape != m.shape or t.dtype != np.bool_:
            raise ValueError('invalid hidden mask')
        m = m & ~t
    x = np.where(m,x,0j).astype(np.complex128,copy=False)
    if not np.isfinite(x).all():
        raise ValueError('nonfinite visible sample')
    if variant == 'v2b_rms_norm':
        rms = np.sqrt((np.abs(x)**2).sum(1)/np.maximum(1,m.sum(1)))
        x = x / np.maximum(rms,1e-12)[:,None]
    b, length = x.shape
    amp = np.abs(x)
    peak = amp.max(axis=1,keepdims=True)
    first = (m & (amp >= .5*peak)).argmax(axis=1)
    ref = x[np.arange(b), first]
    u = np.divide(ref,np.abs(ref),out=np.zeros_like(ref),where=(ref!=0))
    width = length//8
    x = x.reshape(b,8,width); m = m.reshape(b,8,width)
    H = np.zeros((b,3,8,192),dtype=np.float64)
    def blocks(v):
        return v.reshape(b,8,8,width//8)
    window = np.lib.stride_tricks.sliding_window_view
    for s,w in enumerate(SCALES):
        z,ok = np.zeros_like(x),np.zeros_like(m)
        ok[...,w-1:] = window(m,w,axis=-1).all(axis=-1)
        z[...,w-1:] = np.where(ok[...,w-1:],window(x,w,axis=-1).mean(axis=-1),0j)
        # No second threaded BLAS runtime is needed beside the PyTorch reader.
        proj = np.einsum('bgr,kr->bgk',z,_basis(width),optimize=False) / np.maximum(1,ok.sum(-1))[...,None]
        h = H[:,s]
        h[...,:8] = np.log1p((np.abs(blocks(z))**2).sum(-1)/np.maximum(1,blocks(ok).sum(-1)))
        h[...,8:16] = blocks(ok).mean(-1)
        h[...,16:32] = _pack(proj * u.conj()[:,None,None])
        for d in range(1,8):
            h[:,d:,32+16*(d-1):32+16*d] = _pack(proj[:,d:] * proj[:,:-d].conj())
        for j,lag in enumerate(LAGS):
            support, corr = np.zeros_like(ok), np.zeros_like(z)
            support[...,lag:] = ok[...,lag:] & ok[...,:-lag]
            corr[...,lag:] = np.where(support[...,lag:],z[...,lag:] * z[...,:-lag].conj(),0j)
            h[...,144+16*j:160+16*j] = _pack(blocks(corr).sum(-1)/np.maximum(1,blocks(support).sum(-1)))
    return H.reshape(b,24,192),u


def encode(x, acquired, hidden=None, *, variant='v2b_raw'):
    """Single-page contract/oracle API. Do not give the phase carrier to a reader."""
    h,u = encode_batch(np.asarray(x)[None],np.asarray(acquired)[None],
                       None if hidden is None else np.asarray(hidden)[None],variant=variant)
    return h[0],u[0]


def v2b_raw(x, acquired, hidden=None):
    return encode(x,acquired,hidden,variant='v2b_raw')[0]


def v2b_rms_norm(x, acquired, hidden=None):
    return encode(x,acquired,hidden,variant='v2b_rms_norm')[0]
