"""CPU-only synthetic Jacobian checks for published EM-FloatFormer V49/V50.
No historic samples, checkpoints, labels, updates, or optimizer.
"""
import os
os.environ.update(OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',CUDA_VISIBLE_DEVICES='')
import math,json
import torch as t
from torch.nn import functional as F
from emf_connector import comparator49 as c49, comparator50 as c50,training

t.set_num_threads(1)
t.set_num_interop_threads(1)
def same(x,y):return float((x-y).abs().max().detach())

def one(v50):
    rng=t.Generator().manual_seed(921)
    wide,d,T,Q=896,32,24,12
    m=(c50.Comparator50 if v50 else c49.Comparator49)()
    H=(t.randn(3,T,wide,generator=rng)*.091).requires_grad_()
    R=(t.randn(3,Q,wide,generator=rng)*.071).requires_grad_()
    A_mask=t.ones((3,2,T),dtype=t.bool)
    if v50:
        A_mask[:,0,12:]=False; A_mask[:,1,:12]=False
    y=m(H,R,slot_mask=A_mask) if v50 else m(H,R)
    names=dict(m.named_parameters())
    g=t.tensor([[.2,-.7,9.],[.315,.51,3.],[-.1,.98,-14.]],dtype=t.float32)
    native=t.autograd.grad((y*g).sum(),list(names.values())+[H,R])
    t0=math.sqrt(d)
    with t.no_grad():
        K=H@m.W_H; V=R@m.W_R
        G=(K@m.q.T).transpose(-2,-1)+m.b_si[None,...]
        A=t.softmax(G.masked_fill(~A_mask,-t.inf),dim=-1)
        E=(K@V.transpose(-2,-1))/t0
        S=t.softmax(E,dim=-1)
        vs=S@V
        Z=t.cat(((K-vs).abs(),K*vs),dim=-1)
        B=F.linear(Z,m.B,m.b)
        gel=F.gelu(B,approximate='none')
        u=gel@m.w+m.c
        ell=(A@u.unsqueeze(-1)).squeeze(-1)
        qgrad=g[:,:2]
        ea=qgrad[:,:,None]*A*(u[:,None,:]-ell[:,:,None])
        gu=(qgrad[:,:,None]*A).sum(dim=1)
        phi=t.exp(-.5*B.square())/math.sqrt(2*math.pi)
        Phi=(1+t.erf(B/math.sqrt(2)))*.5
        Gb=gu[...,None]*m.w*(Phi+B*phi)
        J=Gb@m.B
        da,dp=J.split(d,dim=-1)
        absdiff=(K-vs).sign()
        directK=da*absdiff+dp*vs
        matchedGrad=-da*absdiff+dp*K
        Fatt=S*((matchedGrad@V.transpose(-2,-1))-(matchedGrad*vs).sum(-1,keepdim=True))
        GK=directK+Fatt@V/t0+ea.transpose(-2,-1)@m.q
        GV=S.transpose(-2,-1)@matchedGrad+Fatt.transpose(-2,-1)@K/t0
        explicit=dict(W_H=H.flatten(0,1).T@GK.flatten(0,1),
          W_R=R.flatten(0,1).T@GV.flatten(0,1),B=Gb.flatten(0,1).T@Z.flatten(0,1),
          b=Gb.sum((0,1)),w=(gel*gu[...,None]).sum((0,1)),c=qgrad.sum().view(1),
          q=t.einsum('bsi,bid->sd',ea,K),b_si=ea.sum(0),
          H=GK@m.W_H.T,R=GV@m.W_R.T)
        residual={k:same(explicit[k],v) for k,v in zip([*names,'H','R'],native)}
        assert max(residual.values())<2e-6 and same(y[:,:2],ell)<2e-7
        assert abs(float(explicit['c'])-1.205)<2e-7
        if v50:
            invalid=~A_mask.any(0)
            assert native[list(names).index('b_si')][invalid].count_nonzero()==0
        else:
            invalid=None
        E_scaled=((.13*H)@m.W_H)@((.13*R)@m.W_R).transpose(-2,-1)/t0
        gscale=same(E_scaled,.13**2*E)
        assert gscale<1e-7
        return dict(dimensions=[T,Q,d],forward_err=same(y[:,:2],ell),analytic_gradient_maxres=residual,
            grad_b_si_maxabs=float(explicit['b_si'].abs().max()), grad_c=float(explicit['c']),
            masked_bias_grad_exact_zero=(True if v50 else None),
            synthetic_gain_quadratic_error=gscale,not_historic_gradient=True)

def hinge():
    y=(t.arange(18)%3)[None,:]
    a=[]
    for z in (-.001,0.,.001):
        c=t.tensor(z,dtype=t.float32,requires_grad=True)
        L=t.stack((c.repeat(18),c.repeat(18),t.zeros(18)),-1)[None,...]
        both,q=training.paired_ce_worst_margin(t,L,y)
        hinges=.5*q['root_worst_hinge'].mean()
        dce=float(t.autograd.grad(q['root_ce'].mean(),c,retain_graph=True)[0])
        dh=float(t.autograd.grad(hinges,c,retain_graph=True)[0])
        dt=float(t.autograd.grad(both,c)[0])
        assert abs((dce+dh)-dt)<1e-6
        a.append(dict(c=z,CE_deriv=dce,half_hinge_deriv=dh,total_deriv=dt))
    assert [r['half_hinge_deriv'] for r in a]==[-.5,0.,.5]
    exact=t.tensor(0.,requires_grad=True)
    return dict(balanced_homogeneous_tied_score_rows=a,
          clamp_min_boundary_derivative=float(t.autograd.grad(exact.clamp_min(0),exact)[0]))

def inverse():
    g=t.Generator().manual_seed(49)
    W=t.randn(896,83,generator=g)*.03
    b=t.randn(896,generator=g)*.02
    x=t.randn(83,generator=g)*.22
    p=t.linalg.pinv(W.double())
    y=.13*t.tanh(W@x+b)
    xhat=p@(t.atanh(y.double()/float(t.tensor(.13)))-b.double())
    err=same(x.double(),xhat)
    assert err<2e-7
    # Witness only against the *naive* projected-plane rotation, not every
    # possible nonlinear induced group action on the one-hot image.
    i=x.clone();i[:2]=t.stack((-x[1],x[0]))
    actual=.13*t.tanh(W@i+b)
    naive=y.clone();naive[:2]=t.stack((-y[1],y[0]))
    mis=same(actual,naive);assert mis>1e-6
    phi=lambda a:t.tanh(W@a)
    ymix=.13*(.5*phi(x)+.5*phi(-x))
    yz=.13*phi(t.zeros_like(x))
    assert t.equal(ymix,yz)
    return dict(one_hot_left_inverse_maxabs_fp32=err,naive_rotation_commutator=mis,
                symmetric_mixture_collision_zero_bias_synthetic=True,
                fp32_tanh_at_12=float(t.tanh(t.tensor(12.))))

def contrast():
    m=12
    S=t.ones(m)/m
    Jac=t.diag(S)-S[:,None]*S[None,:]
    eig=t.linalg.eigvalsh(Jac)
    return dict(uniform_attention_nonconstant_eigenvalues=[float(eig[1]),float(eig[-1])],
                uniform_constant_eigenvalue=float(eig[0]))

if __name__=='__main__':
    print(json.dumps(dict(scope='synthetic CPU, actual public comparators and objective; no fit/checkpoint',
           V49=one(False),V50=one(True),loss=hinge(),inverse=inverse(),attention=contrast()),
           sort_keys=True,indent=2))

