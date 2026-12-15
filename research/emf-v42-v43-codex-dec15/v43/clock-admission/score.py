"""Read-only relational clock scope detector. NumPy only; no identity labels."""
import json,sys
from pathlib import Path
import numpy as np

N=768
CLOCKS=(6,8,12)
COMMON=24
EPS=np.pi/60
TOL=1e-10
T=np.arange(N,dtype=np.int64)
DITHER=np.array([1,0,-1,0],dtype=np.int64)
PHI=np.arange(192,dtype='f8')*(np.pi/(2*192))
GAMMA=np.pi/2
KAPPA=EPS**-2
SLOPES=np.exp(-2j*np.pi*(np.arange(24)[:,None]*(T%24)[None,:])/24)
ROT=np.exp(-1j*PHI)
LOG4=np.log(4.)
for a in (T,DITHER,PHI,SLOPES,ROT):a.flags.writeable=False

def pilot(p):
    return DITHER[(T%p)%4]*np.pi/12

def format_vector(x):
    q=np.asarray(x)
    if q.dtype.kind!='c' or q.shape!=(N,) or not np.isfinite(q).all():
        raise ValueError("one finite complex vector of 768 observable samples")
    if float(np.max(np.abs(np.abs(q)-1)))>TOL:
        raise ValueError("outside immutable unit-envelope acquisition contract")
    return q.astype('c16',copy=False)

def lse(a,axis=None):
    if axis is None:return np.logaddexp.reduce(a.reshape(-1))
    return np.logaddexp.reduce(a,axis=axis)

def adequacy(v,block):
    """Entire necessary and sufficient bounded-phase fit within fixed slope bank.

    Modding out QPSK gives a common phase arc; any narrow feasible phase arc
    has the same relative quadrant labels, up to one global quarter turn.
    """
    a=np.angle(v)
    u=np.sort(np.mod(a,GAMMA),axis=1)
    gaps=np.diff(np.concatenate([u,u[:,[0]]+GAMMA],axis=1),axis=1)
    j=np.argmax(gaps,axis=1)
    ix=np.arange(len(v))
    radius=(GAMMA-gaps[ix,j])/2
    cnt=0
    structurally_compatible=[]
    only_angular=float(radius.min())
    for k in range(len(v)):
        q0=u[k,(int(j[k])+1)%N]+radius[k]
        phase_guess=np.rint((a[k]-q0)/GAMMA).astype('int64')%4
        row=phase_guess.reshape(-1,block)
        valid=bool(np.all(row==row[:,[0]]))
        if valid:
            structurally_compatible.append(float(radius[k]))
            if radius[k]<=EPS+TOL:cnt+=1
    return dict(adequate=bool(cnt),adequate_slope_count=cnt,
                best_group_compatible_radius=min(structurally_compatible,default=None),
                best_mod_quarter_radius=only_angular)

def loglikelihood(v,block):
    groups=v.reshape(len(SLOPES),N//block,block).sum(axis=2,dtype='c16')
    z=KAPPA*groups[:,None,:]*ROT[None,:,None]
    raw=np.logaddexp(np.logaddexp(z.real,-z.real),
                     np.logaddexp(z.imag,-z.imag))-LOG4
    # An x-independent likelihood normalizer common to all hypotheses is
    # omitted. The continuous phase prior integral alone uses quadrature.
    return float(lse(raw.sum(axis=2))-np.log(raw.shape[0]*raw.shape[1]))

def detector(x):
    y=format_vector(x)
    out={'shared':{},'iid':{}}
    for p in CLOCKS:
        v=(y*np.exp(-1j*pilot(p)))[None,:]*SLOPES
        for family,block in [('shared',COMMON),('iid',p)]:
            score=loglikelihood(v,block)
            assert np.isfinite(score) # nonzero prior/evidence behind the absolute gate
            out[family][str(p)]=dict(log_evidence=score,
                  independent_symbols=N//block,**adequacy(v,block))
    for family in out.values():
        obs=np.array([x['log_evidence'] for x in family.values()])
        d=lse(obs)
        for v in family.values():
            v['log_posterior']=float(v['log_evidence']-d)
            v['posterior']=float(np.exp(v['log_posterior']))
    shared=[int(p) for p,v in out['shared'].items() if v['adequate']]
    iid=[int(p) for p,v in out['iid'].items() if v['adequate']]
    delta=float(out['shared']['8']['log_evidence']-out['shared']['12']['log_evidence'])
    if shared==[8,12] and abs(delta)<=TOL:decision='EQUAL_8_12_EXCLUDES_6'
    elif shared==[6]:decision='P6_SUPPORTED'
    elif not shared and iid:decision='NOT_COMMON'
    else:decision='UNRESOLVED'
    return dict(decision=decision,shared_adequate=shared,iid_adequate=iid,
         shared_gap_8_minus_12=delta,
         iid_gap_12_minus_8=float(out['iid']['12']['log_evidence']-out['iid']['8']['log_evidence']),
         fits=out)

if __name__=='__main__':
    if len(sys.argv)!=2:sys.exit('usage: python3 -B score.py path/to/one_768_sample_complex_vector.npy')
    wave=np.load(Path(sys.argv[1]),allow_pickle=False)
    print(json.dumps(detector(wave),indent=2,sort_keys=True,allow_nan=False))
