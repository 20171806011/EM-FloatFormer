"""Dot's eight synthetic checks verbatim, run on BOTH encoders. The tiny
masked decoder below is test-only: no weights/features from it enter the audit.
"""
import sys
import os
import numpy as np
import pytest
import torch
from numpy.testing import assert_allclose
from research.stage14_open_signal.phase2_v2b_encoder import ODD, VARIANTS, encode as _encode, encode_batch


@pytest.fixture(scope='module',autouse=True)
def bounded():
    from research.stage14_open_signal.phase2_v2a_cpu_ablation import guard_commit, peak_private
    job = guard_commit() if os.name=='nt' else None
    before = torch.get_num_threads()
    torch.set_num_threads(min(4,before))
    yield
    if job:
        assert peak_private()<3_000_000_000
    torch.set_num_threads(before)


@pytest.fixture(params=VARIANTS,autouse=True)
def variant(request,monkeypatch):
    monkeypatch.setattr(sys.modules[__name__],'encode',lambda x,m:_encode(x,m,variant=request.param),raising=False)
    return request.param


def context(H):
    # Small task-blind contextual decoder input, with no target samples or positions.
    h = np.asarray(H).reshape(3,8,192).transpose(1,0,2).reshape(8,576)
    pad = np.pad(h,((1,1),(0,0)))
    h = np.concatenate([pad[i:i+8] for i in range(3)],axis=-1)
    sign = np.tile(ODD,9)
    rng = np.random.default_rng(731)  # fixed label-independent projections for a tiny CPU example
    return [np.einsum('ij,jk->ik',h[:,sel],rng.standard_normal((sel.sum(),12))/np.sqrt(sel.sum()),optimize=False)
            for sel in (~sign,sign)]

def fit_masked(records):
    """Only labels are held-out complex observations. Mask covers RAW parent indices.
    Training-only decoder; no coordinates, phase labels, timing labels, or evaluation readers.
    Each record (x, acquired, hidden), common page length. Omit unacquired positions.
    If u==0, prediction must be zero and its MSE is constant in decoder params."""
    e, b, y, mask = [], [], [], []
    for x, acquired, hidden in records:
        x = np.asarray(x)
        a, t = np.asarray(acquired,bool), np.asarray(hidden,bool)
        h, u = encode(x,a & ~t)
        p, q = context(h)
        e.extend(p); b.extend(q)
        y.extend((x*np.conj(u)).reshape(8,-1))
        mask.extend((a&t&(abs(u)>0)).reshape(8,-1))
    if not y: raise ValueError("empty training set")
    y, m = np.array(y), np.array(mask)
    weights = []
    for design, target in [(np.array(e),y.real),(np.array(b),y.imag)]:
        w = np.zeros((design.shape[1],y.shape[1]))
        for i,M in enumerate(m.T):
            if M.any(): # Same FP64 SVD least squares, using only one OpenMP runtime on Windows.
                w[:,i] = torch.linalg.lstsq(torch.from_numpy(design[M]),torch.from_numpy(target[M,i]),
                                             rcond=1e-8,driver='gelsd').solution.numpy()
        weights.append(w)
    return weights

def predict(H,u,weights):
    e, b = context(H)
    return (u*(np.einsum('ij,jk->ik',e,weights[0]) + 1j*np.einsum('ij,jk->ik',b,weights[1]))).ravel()

def masked_mse(pred,x,acquired,hidden):
    idx = np.asarray(acquired,bool)&np.asarray(hidden,bool)
    if not idx.any(): raise ValueError("no evaluable target")
    return float(np.mean(np.abs(np.asarray(pred)[idx]-np.asarray(x)[idx])**2))

def sample(seed, n=512):
    rng = np.random.default_rng(seed)
    return (rng.normal(size=n)+1j*rng.normal(size=n))*0.2, rng.random(n)>.15

def test_packet_unitary_and_conjugation():
    x,m=sample(1)
    h,u=encode(x,m)
    a=np.exp(1j*.77)
    g,v=encode(a*x,m)
    k,w=encode(x.conj(),m)
    assert h.shape==(24,192) and np.isfinite(h).all()
    assert_allclose(g,h,atol=1e-12); assert_allclose(v,a*u)
    assert_allclose(k[:,~ODD],h[:,~ODD],atol=1e-12)
    assert_allclose(k[:,ODD],-h[:,ODD],atol=1e-12)
    assert_allclose(w,u.conjugate())

def test_hidden_and_padding_noninterference():
    rng=np.random.default_rng(8)
    x,acq=sample(2)
    target=rng.random(len(x))<.25
    m=acq&~target
    h,u=encode(x,m)
    bad=x.copy(); bad[~m]=complex(np.nan,np.inf)
    g,v=encode(bad,m)
    assert np.array_equal(h,g) and u==v
    weights=[np.ones((12,len(x)//8)),np.ones((12,len(x)//8))]
    assert np.array_equal(predict(h,u,weights),predict(g,v,weights))
    alt=x.copy(); alt[acq&target] += 91+7j
    assert masked_mse(predict(h,u,weights),alt,acq,target)!=masked_mse(predict(h,u,weights),x,acq,target)

def test_ordered_cross_region_changes_sign_at_equal_power():
    x=np.zeros(512,complex); x[80:96]=1; x[330:346]=1j
    a=np.ones(512,bool)
    h,_=encode(x,a); k,_=encode(x.conj(),a)
    # Region 5 relative to region 1: lag 4, DC channel 0; positive after-minus-before.
    j=32+16*3
    assert h[5,j+1]>1e-4 and k[5,j+1]<-1e-4
    assert_allclose(h[:,:8],k[:,:8],atol=1e-14)
    # Later-vs-earlier toy witness; no C5 labels in encoder.
    y=np.zeros_like(x); y[80:96]=1j; y[330:346]=1
    r,_=encode(y,a)
    assert_allclose(h[5,j:j+2],r[5,j:j+2]*[1,-1],atol=1e-14)

def test_nonperiodic_translation_and_boundary():
    x,m=sample(12); x[:64]=x[-128:]=0; m[:64]=m[-128:]=False
    k=64
    h,u=encode(x,m)
    y=np.r_[np.zeros(k,complex),x[:-k]]
    v=np.r_[np.zeros(k,bool),m[:-k]]
    g,w=encode(y,v)
    h=h.reshape(3,8,192); g=g.reshape(3,8,192)
    assert_allclose(g[:,1:],h[:,:-1],atol=1e-12)
    assert_allclose(g[:,0],0); assert_allclose(u,w)
    # last-bin signal must disappear, not reappear at time zero.
    x[:]=0; x[-4:]=1+1j; shifted=np.r_[np.zeros(k),x[:-k]]
    t,_=encode(shifted,np.ones(len(x),bool))
    assert np.max(np.abs(t[:,:8]))==0

def test_fully_unobserved_and_unpredictable():
    x,m=sample(3)
    h,u=encode(x,np.zeros_like(m))
    assert u==0 and not h.any()
    w=[np.ones((12,len(x)//8))]*2
    p=predict(h,u,w)
    assert np.all(p==0) and masked_mse(p,x,np.ones_like(m),np.ones_like(m))>0
    a=x.copy(); q=np.ones_like(m)
    a[-1]=2+3j; b=a.copy(); b[-1]=-2-3j; q[-1]=False
    ha,ua=encode(a,q); hb,ub=encode(b,q)
    assert np.array_equal(ha,hb) and ua==ub
    assert abs(a[-1]-b[-1])>1 and np.array_equal(predict(ha,ua,w),predict(hb,ub,w))

def test_pure_masked_complex_fit_and_rotation():
    rng=np.random.default_rng(66); n=256
    rec=[]
    for i in range(18):
        theta=rng.uniform(-np.pi,np.pi)
        a=np.ones(n,bool); t=rng.random(n)<.18
        x=(1+0.15*np.cos(np.arange(n)*np.pi/32))*np.exp(1j*(theta+np.arange(n)*.013))
        rec.append((x,a,t))
    w=fit_masked(rec)
    x,a,t=rec[0]; m=a&~t
    h,u=encode(x,m); p=predict(h,u,w)
    old=sum(masked_mse(0*r,r,ac,ta)*np.sum(ac&ta) for r,ac,ta in rec)
    new=sum(masked_mse(predict(*encode(r,ac&~ta),w),r,ac,ta)*np.sum(ac&ta) for r,ac,ta in rec)
    assert np.isfinite(new) and new<.99*old    # fit/smoke, not held-out evidence
    c=np.exp(.53j); g,v=encode(c*x,m); z=predict(g,v,w)
    assert_allclose(z,c*p,atol=1e-8); assert_allclose(masked_mse(z,c*x,a,t),masked_mse(p,x,a,t))
    g,v=encode(x.conj(),m); assert_allclose(predict(g,v,w),p.conj(),atol=1e-8)

def test_partial_shift_not_promised_and_no_hidden_rms_leak():
    x=np.zeros(512,complex); x[63]=3j; m=np.ones(512,bool)
    g,_=encode(x,m)
    r=np.r_[0j,x[:-1]]; z,_=encode(r,m)
    assert g[0,:8].sum()>0 and z[0,:8].sum()==0 and z[1,:8].sum()>0
    a=np.ones_like(m); a[64]=False
    p,u=encode(r,a); r[64]*=1e12; q,v=encode(r,a)
    assert np.array_equal(p,q) and u==v


def test_antipodal_is_not_reflection():
    # Held-out endpoint geometry is theta vs theta+pi. Signed reflection is a separate dev test.
    def rows(theta):
        x=np.zeros(512,complex); x[80:96]=1; x[330:346]=np.exp(1j*theta)
        h,_=encode(x,np.ones(len(x),bool))
        return h[5,80:82]  # g=5, lag=4, DC channel
    t=.37
    assert_allclose(rows(t+np.pi),-rows(t),atol=1e-14)
    assert_allclose(rows(-np.pi/3),rows(np.pi/3)*[1,-1],atol=1e-14)
    assert abs(rows(np.pi/3)[1])>1e-4


def test_visible_rms_sweep_and_exact_target_mask(variant):
    x,m = sample(91,8192); a = np.ones_like(m); a[7::21] = False
    visible = a & m
    unit = np.sqrt(np.sum(np.abs(np.where(visible,x,0.))**2)/visible.sum())
    assert unit > 1e-12
    clean = _encode(x,a,~m,variant=variant)[0]
    for db in (-60,-40,-20,0,20):
        scaled = x * 10**(db/20)
        bad = np.where(visible,scaled,complex(np.nan,np.inf))
        h,u = _encode(bad,a,~m,variant=variant)
        ref,v = _encode(scaled,visible,variant=variant)
        assert np.array_equal(h,ref) and u==v
        bf = torch.from_numpy(h).float().bfloat16()
        assert bf.isfinite().all() and bf[:,ODD].any()
        if variant=='v2b_rms_norm':
            assert_allclose(ref,clean,rtol=0,atol=2e-14)
            oracle = _encode(x/unit,visible,variant='v2b_raw')[0]
            assert_allclose(h,oracle,rtol=0,atol=2e-14)
            assert torch.equal(bf,torch.from_numpy(clean).float().bfloat16())
        elif db != 0:
            assert not np.array_equal(h,clean)


def test_batch_no_cross_example_anchor_or_rms(variant):
    x,m = sample(83); b = np.stack((x,x.conj()*19,0.*x)); masks = np.stack((m,~m,m))
    h,u = encode_batch(b,masks,variant=variant)
    for j in range(len(b)):
        ref, v = _encode(b[j],masks[j],variant=variant)
        assert np.array_equal(h[j],ref) and u[j]==v
    poisoned = x.copy(); poisoned[m] = complex(float('inf'),float('nan'))
    with pytest.raises(ValueError,match='nonfinite visible'):
        _encode(poisoned,m,variant=variant)
