"""V39 shared blind symbol front-end; NumPy only, no file or dataset access."""
from __future__ import annotations
import functools
import numpy as np

N,D,W,K=8192,768,128,3
PERIODS=tuple(range(4,13))
LAGS=np.arange(-1,4)
CONST=np.array([1.,1j,-1.,-1j])
FFT=2048
T=np.arange(D,dtype='f8')-(D-1)/2
U=T/((D-1)/2)
SWEEPS=np.linspace(-.08,.08,161)
_COARSE=np.arange(0,len(SWEEPS),4)
_CHIRP=np.exp(-4j*np.pi/(D-1)*SWEEPS[:,None]*(T[None,:]**2))
_FREQUENCY=np.fft.fftfreq(FFT)
_FREQ_OK=np.abs(_FREQUENCY)<=.4
_J=np.arange(D)
_RIDGE=8.
for _const in (LAGS,CONST,T,U,SWEEPS,_COARSE,_CHIRP,_FREQUENCY,_FREQ_OK,_J):
    _const.flags.writeable=False

def _p(x):return x.real*x.real+x.imag*x.imag
def _lse(xs):
    xs=np.asarray(xs,dtype="f8")
    a=float(np.max(xs))
    return a+float(np.log(np.exp(xs-a).sum()))

def _safe(x,n):
    q=np.asarray(x)
    if q.dtype.kind!='c' or q.shape!=(n,) or not np.isfinite(q).all():
        raise ValueError(f'one finite complex trace of length {n}')
    return q

def _rows(x):
    sums=np.sum(_p(x.reshape(N//W,W)),axis=1,dtype='f8')
    es=np.convolve(sums,np.ones(6),'valid')
    f=int(np.argmax(es))
    es[max(0,f-5):f+6]=-np.inf
    return sorted((f,int(np.argmax(es))))

def _region(j):return [W*(j+2),W*(j+3)]
def _onset(x,j):
    l,r=max(0,W*j-144),min(N-D,W*j+144)
    p=np.r_[0.,np.cumsum(_p(x),dtype='f8')]
    return l+int(np.argmax(p[l+D:r+D+1]-p[l:r+1]))

def _oscillator(y):
    q=y.astype('c16',copy=False);p=_p(q)
    u=(q**4)*(np.minimum(1.,p)/np.maximum(.25,p)**2)
    def scan(ids):
        bank=np.fft.fft(_CHIRP[ids]*u[None,:],n=FFT,axis=1)
        es=_p(bank);es[:,~_FREQ_OK]=-np.inf
        return es
    coarse=scan(_COARSE)
    top=_COARSE[np.argsort(-coarse.max(axis=1),kind='stable')[:2]]
    ids=np.unique(np.clip(top[:,None]+np.arange(-3,4)[None,:],0,len(SWEEPS)-1))
    es=scan(ids)
    j,k=np.unravel_index(int(es.argmax()),es.shape)
    f=float(_FREQUENCY[k]/4)
    d=float(SWEEPS[ids[j]])
    # Optimize in scaled variables: fourth-angle coefficients in u and u**2.
    radius=(D-1)/2
    bound=np.array([8*np.pi*.10*radius,4*np.pi*.08*radius**2/(D-1)])
    a=np.array([8*np.pi*f*radius,4*np.pi*d*radius**2/(D-1)])
    S=np.stack((U,U*U),axis=0)
    pairs=(S[:,None,:]*S[None,:,:]).reshape(4,D)
    def residual(x):
        v=u*np.exp(-1j*(x@S))
        z=v.sum()
        return v,z,float(_p(z))
    v,z,best=residual(a)
    for _ in range(6):
        g0=-1j*(S@v)
        h0=-(pairs@v).reshape(2,2)
        g=2*(g0*z.conjugate()).real
        h=2*(h0*z.conjugate()+g0[:,None]*g0[None,:].conjugate()).real
        # Safe for flat/empty toy windows or zero signal.
        if not np.isfinite(h).all() or abs(np.linalg.det(h))<1e-16:break
        step=np.linalg.solve(h,-g)
        step=np.clip(step,-np.array([2.,3.]),np.array([2.,3.]))
        improved=False
        for frac in (1.,.5,.25):
            b=np.clip(a+frac*step,-bound,bound)
            vb,zb,nb=residual(b)
            if nb>best+1e-12:
                a,v,z,best=b,vb,zb,nb;improved=True;break
        if not improved or np.max(np.abs(step))<1e-5:break
    return float(a[0]/(8*np.pi*radius)),float(a[1]*(D-1)/(4*np.pi*radius**2)),float(np.angle(z)/4)

def _demod(x,starts,center,f,d,theta,exact_phase):
    time=starts[:,None]+_J[None,:]-(center+(D-1)/2)
    angle=(2*np.pi*f*time+np.pi*d*time*time/(D-1))
    if exact_phase is not None:angle+=exact_phase-angle[:,[0]]
    else:angle+=theta
    return x[starts[:,None]+_J].astype('c16')*np.exp(-1j*angle)

def _guess(y,p):
    lo=np.arange(0,D,p)
    hi=np.minimum(lo+p,D)
    q0=np.minimum(lo+1,hi-1)
    c=np.pad(np.cumsum(y,axis=1),((0,0),(1,0)))
    a=(c[:,hi]-c[:,q0])/(hi-q0)[None,:]
    # Map [1,+i,-1,-i] via nearest cardinal axis without atan or phase labels.
    return np.where(np.abs(a.real)>=np.abs(a.imag),
                    np.where(a.real>=0,0,2),np.where(a.imag>=0,1,3)).astype('u1')

def _kernel(s):
    m=len(s);A=np.zeros((m,D,len(LAGS)),dtype='c16')
    for k,j in enumerate(LAGS):
        if j==0:A[:,:,k]=s
        elif j>0:A[:,j:,k]=s[:,:-j]
        else:A[:,:j,k]=s[:,-j:]
    return A

def _profiles(y,starts,p,noise,prior):
    symbols=_guess(y,p)
    sequence=CONST[symbols[:,_J//p]]
    a=_kernel(sequence)
    ah=a.conj().swapaxes(1,2)
    G=ah@a
    rhs=(ah@y[:,:,None])[:,:,0]
    g=G+(_RIDGE*np.eye(len(LAGS)))[None,:,:]
    h=np.linalg.solve(g,(rhs+_RIDGE*prior[None,:])[:,:,None])[:,:,0]
    err=np.maximum(0.,np.sum(_p(y),axis=1)
             -2*np.sum((h.conj()*rhs).real,axis=1)
             +np.einsum('bi,bij,bj->b',h.conj(),G,h).real)
    obj=-((err+_RIDGE*np.sum(_p(h-prior),axis=1))/noise
          +symbols.shape[1]*np.log(4))
    for k,(w,z,rr,ss) in enumerate(zip(obj,h,err,symbols)):
        code=bytes((ss-ss[0])&3)
        yield (p,code),float(w),k,z,float(rr)

@functools.lru_cache(maxsize=9)
def _bounds(p):
    low=np.arange(0,D,p)
    hi=np.minimum(low+p,D)
    lo=np.clip(low[:,None]+LAGS[None,:],0,D)
    end=np.clip(hi[:,None]+LAGS[None,:],0,D)
    max0=np.maximum(lo[:,:,None],lo[:,None,:])
    min0=np.minimum(end[:,:,None],end[:,None,:])
    diag=np.maximum(0,min0-max0).astype('f8')
    off=np.maximum(0,np.minimum(end[:-1,:,None],end[1:,None,:])
        -np.maximum(lo[:-1,:,None],lo[1:,None,:])).astype('f8')
    return lo,end,diag,off

def _sufficient(y,h,p,noise):
    lo,hi,diag,off=_bounds(p)
    sh=np.concatenate(([0.],np.cumsum(y)))
    rhs=(sh[hi]-sh[lo])@h.conj()
    ds=np.einsum('ijk,j,k->i',diag,h.conj(),h).real+1e-8
    off_up=np.einsum('ijk,j,k->i',off,h.conj(),h)
    # Hermitian SPD Thomas via A=L D L*: off_up[i]=A[i,i+1].
    dd=ds.copy();z=rhs.copy()
    lower=off_up.conj()
    for i in range(len(lower)):
        lower[i]/=dd[i]
        dd[i+1]-=(lower[i]*off_up[i]).real
        z[i+1]-=lower[i]*z[i]
    z/=dd
    v=1/dd
    l2=_p(lower)
    for i in range(len(dd)-2,-1,-1):
        z[i]-=lower[i].conjugate()*z[i+1]
        v[i]+=l2[i]*v[i+1]
    return z,np.maximum(1e-8,noise*v)

def _ref_noise(y):
    return float(max(np.quantile(_p(np.diff(y)),.25)/(-2*np.log(.75)),1e-6))

def _extract(x,center,noise=None,oracle=None,oscillator=None):
    main=len(x)==N
    starts=np.arange(max(0,center-8),min(len(x)-D,center+8)+1) if main else np.array([0])
    f,sweep,phase=(_oscillator(x[center:center+D]) if oscillator is None else oscillator)
    exact=None
    periods=PERIODS
    prior=np.zeros(len(LAGS),dtype='c16');prior[1]=1
    if oracle is not None:
        if set(oracle)!={'period','phase_cycles','d'} or int(oracle['period']) not in PERIODS:
            raise ValueError('oracle restricted to period and two phases')
        if not 0<=float(oracle['d'])<=1:raise ValueError('invalid clock phase')
        periods=(int(oracle['period']),)
        exact=2*np.pi*float(oracle['phase_cycles'])
        prior[1]=1-float(oracle['d']);prior[2]=float(oracle['d'])
    y=_demod(x,starts,center,f,sweep,phase,exact)
    if noise is None:noise=_ref_noise(y[0])
    options={}
    for p in periods:
        for key,w,i,h,err in _profiles(y,starts,p,noise,prior):
            if key not in options:options[key]=[w,(w,i,h,err)]
            else:
                v,b=options[key]
                options[key]=[float(np.logaddexp(v,w)),max(b,(w,i,h,err),key=lambda x:x[0])]
    ordered=sorted(options,key=lambda q:-options[q][0])[:K]
    norm=_lse([options[q][0] for q in ordered])
    if not main:
        opt=options[ordered[0]][1]
        noise=float(np.clip(opt[3]/D,.50*noise,1.50*noise))
    out=[]
    for p,code in ordered:
        w,(_,i,h,err)=options[p,code]
        z,v=_sufficient(y[i],h,p,noise)
        amp=_p(h)
        f0=f+sweep*(int(starts[i])-center-(D-1)/2)/(D-1)
        phi=phase+2*np.pi*f*(int(starts[i])-center-(D-1)/2)+np.pi*sweep*(int(starts[i])-center-(D-1)/2)**2/(D-1)
        out.append(dict(period=int(p),start=int(starts[i]),offset=float((amp@LAGS)/amp.sum()) if amp.sum() else 0.,
                     f0=float(f0),sweep=float(sweep),phase=float(phi if exact is None else exact),logw=float(w-norm),
                     z=z,variance=v))
    return out,norm

def main_hypotheses(x,oracle=None):
    """Two time-ordered interval/hypothesis dicts from a single raw main."""
    x=_safe(x,N);rows=_rows(x)
    outside=np.ones(N,dtype=bool)
    for k in rows:outside[max(0,W*k-144):min(N,W*k+D+144)]=False
    nv=float(max(np.median(_p(x[outside]))/np.log(2),1e-6))
    centers=[_onset(x,k) for k in rows]
    if oracle is None:
        opts=[_extract(x,k,nv)[0] for k in centers]
    else:
        if len(oracle)!=2:raise ValueError('two nuisance-only oracle records')
        oracle=sorted(oracle,key=lambda o:(int(o['period']),float(o['d']),float(o['phase_cycles'])))
        oscs=[_oscillator(x[k:k+D]) for k in centers]
        options=[[_extract(x,k,nv,o,osc) for o in oracle] for k,osc in zip(centers,oscs)]
        diagonal=options[0][0][1]+options[1][1][1]
        anti=options[0][1][1]+options[1][0][1]
        perm=(0,1) if diagonal>=anti else (1,0)
        opts=[options[j][k][0] for j,k in enumerate(perm)]
    return [dict(interval=_region(k),hypotheses=q) for k,q in zip(rows,opts)]

def ref_hypotheses(x,oracle=None):
    """At most three hypotheses from ONE independent late reference."""
    return _extract(_safe(x,D),0,None,oracle)[0]
