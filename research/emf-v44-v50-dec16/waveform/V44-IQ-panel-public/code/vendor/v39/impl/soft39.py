"""Fixed clock posterior/readout for V39. No generator, model, fitting or oracle fields."""
from __future__ import annotations
import math
from dataclasses import dataclass, replace
import numpy as np

TOTAL=8192
PACKET=768
REGION=128
EVENTS=2
K=3
MAX_SYMBOLS=192
LOG4=math.log(4.0)
LOG3=math.log(3.0)
LOG2=math.log(2.0)
PH=np.array([1,1j,-1,-1j],dtype=np.complex128)
PH.setflags(write=False)
LSE=np.logaddexp.reduce
MIN_VARIANCE=1e-12

@dataclass(frozen=True)
class Hyp:
    period:int
    start:float
    offset:float
    f0:float
    sweep:float
    phase:float
    logw:float
    z:np.ndarray
    var:np.ndarray

def wrap(h) -> Hyp:
    if isinstance(h,Hyp):
        return h
    p=int(h['period'])
    n=(PACKET+p-1)//p
    z=np.array(h['z'],np.complex128,copy=True)
    var=np.array(h['variance'],np.float64,copy=True)
    if var.ndim==0:var=np.full(n,var,dtype=np.float64)
    if not (4<=p<=12 and int(h['period'])==h['period'] and z.shape==var.shape==(n,) and
            3<=n<=MAX_SYMBOLS and np.isfinite(z).all() and np.isfinite(var).all() and (var>0).all()):
        raise ValueError("invalid clock hypothesis or partial end")
    var=np.maximum(MIN_VARIANCE,var)
    fields=[float(h[k]) for k in ['start','offset','f0','sweep','phase','logw']]
    if not all(math.isfinite(x) for x in fields):
        raise ValueError("clock hypothesis must be finite")
    z.setflags(write=False);var.setflags(write=False)
    return Hyp(p,*fields,z,var)

def weights(hs):
    if not hs:return ()
    base=[wrap(h) for h in hs]
    # Stable ties: ordered by canonical clock then physical onset and then source order.
    base.sort(key=lambda h:(-h.logw,h.period,h.start))
    out=base[:K]
    z=float(LSE(np.array([h.logw for h in out],dtype=np.float64)))
    return tuple(replace(h,logw=h.logw-z) for h in out)

def events_of(event_iter):
    ev=tuple(weights(e['hypotheses'] if isinstance(e,dict) else e) for e in event_iter)
    if len(ev)!=EVENTS:raise ValueError("expected two ordered physical event estimates")
    return ev

def interval(start):
    i=min((TOTAL-REGION)//REGION,max(0,math.ceil((start+256)/REGION)))
    return [i*REGION,(i+1)*REGION]

def _class_evidence(h):
    # Divide by iid QPSK likelihood for this clock. BPSK has 2 coherent,
    # equiprobable common axes; choosing a separate axis at every symbol is prohibited.
    z=2*h.z/h.var
    a=np.logaddexp(z.real,-z.real)-LOG2
    b=np.logaddexp(z.imag,-z.imag)-LOG2
    q=np.logaddexp(a,b)-LOG2
    db=np.logaddexp(a.sum(),b.sum())-LOG2-q.sum()
    return float(db)

def classes(ev,hard=False,anchors=None):
    out=[]
    for event_row,e in enumerate(ev):
        if not e:
            out.append(dict(metric=None,interval=None,period=None,**{'class':None}))
            continue
        e=e[:1] if hard else e
        prior=np.array([0.] if hard else [h.logw for h in e],dtype=np.float64)
        likelihood=prior+np.array([_class_evidence(h) for h in e])
        bf=float(LSE(likelihood))
        t=likelihood if bf>=0 else prior
        posterior=np.exp(t-LSE(t))
        start=float(posterior@np.array([h.start for h in e]))
        i=int(np.argmax(t))
        out.append(dict(metric=bf,interval=interval(start) if anchors is None else [anchors[event_row],anchors[event_row]+REGION],
                        period=e[i].period,**{'class':0 if bf>=0 else 1}))
    return out

def _edit_evidence(a,b,va,vb):
    """Return log BF against each pair's iid baseline: equal, exactly 1, exactly 3.
    All rows in a batch use identical symbol count and otherwise separate data.
    """
    n=a.shape[1]
    w=2*(a[:,None,:]/va[:,None,:]+PH[None,:,None]*b[:,None,:]/vb[:,None,:])
    log=np.logaddexp(np.logaddexp(w.real,-w.real),np.logaddexp(w.imag,-w.imag))-LOG4
    q0=log.sum(2)
    dense=(LSE(log,axis=1)-LOG4).sum(1)
    same=LSE(q0,axis=1)-LOG4
    ratios=LSE(np.stack([np.roll(log,i,axis=1) for i in (1,2,3)]),axis=0)-LOG3-log
    single=LSE(ratios,axis=2)-math.log(n)
    left=np.logaddexp.accumulate(ratios,axis=2)
    right=np.logaddexp.accumulate(ratios[:,:,::-1],axis=2)[:,:,::-1]
    triple=LSE(left[:,:,:-2]+ratios[:,:,1:-1]+right[:,:,2:],axis=2)-math.log(math.comb(n,3))
    one=LSE(q0+single,axis=1)-LOG4
    three=LSE(q0+triple,axis=1)-LOG4
    return np.column_stack([same-dense,one-dense,three-dense])

def collect(ev,ref_list):
    """Shared noninteracting branch arithmetic; reuse simple subfamily for HARD_MAP."""
    stacks={}
    for r,ref in enumerate(ref_list):
        for e,event in enumerate(ev):
            for i,a in enumerate(event):
                for j,b in enumerate(ref):
                    if a.period==b.period and len(a.z)==len(b.z):
                        stacks.setdefault(len(a.z),[]).append((r,e,i,j,a,b))
    outs=[[] for _ in ref_list]
    for n,s in stacks.items():
        a=np.stack([h[4].z for h in s]);va=np.stack([h[4].var for h in s])
        b=np.stack([h[5].z for h in s]);vb=np.stack([h[5].var for h in s])
        ll=_edit_evidence(a,b,va,vb)
        if not np.isfinite(ll).all():raise ArithmeticError("nonfinite locked Bayes factors")
        for (r,e,i,j,ha,hb),l in zip(s,ll):
            outs[r].append((e,i,j,ha,hb,l))
    return outs

def _known(logpairs,hard):
    include=[s for s in logpairs if not hard or s[1]==s[2]==0]
    if not include:
        return dict(decision='R',interval=None,score=None,diag=dict(compatible=0))
    # Independent-measurement posteriors are normalized. A pair contributes
    # likelihood relative to its own iid evidence. Dense total is exactly 1,
    # including incompatible clocks. Same/sparse alternates require compatible
    # clocks. Prior odds for event 0/1 are fixed 1/2 independent of estimates.
    lw=np.array([-LOG2 if hard else a.logw+b.logw-LOG2 for e,i,j,a,b,v in include])
    factors=np.stack([s[5] for s in include])+lw[:,None]
    logS,log1,log3=LSE(factors,axis=0)
    log_mix=float(LSE(np.array([0.,log1,log3]))-LOG3)
    score=float(logS-log_mix)
    decision='A' if score>=LOG3 else 'R' if score<=-LOG3 else 'U'
    partition=[]
    for event in range(EVENTS):
        idx=[i for i,s in enumerate(include) if s[0]==event]
        partition.append((float(LSE(factors[idx,0])) if idx else None,idx))
    win=max((i for i,s in enumerate(partition) if s[0] is not None),key=lambda i:partition[i][0])
    evll,idx=partition[win]
    prob=np.exp(factors[idx,0]-evll)
    starts=np.array([include[k][3].start for k in idx])
    start=float(prob@starts)
    q=idx[int(np.argmax(factors[idx,0]))]
    return dict(decision=decision,interval=interval(start) if decision=='A' else None,score=score,diag=dict(
       compatible=len(include),period=include[q][3].period,event=win,start=start,log_dense=float(logS),
       log_one=float(log1),log_three=float(log3),log_mixture=score))

def match(ev,ref_list,hard_too=False):
    t=collect(ev,ref_list)
    out=[_known(r,False) for r in t]
    return (out,[_known(r,True) for r in t]) if hard_too else out
