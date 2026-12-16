"""Exact frozen projection and analytic V44–V46 readout primitives, path-neutral."""
import numpy as np
import torch as t
from . import v39_soft as soft
PERIODS={(768+p-1)//p:p for p in range(4,13)}

def check(predicate,why):
    if not predicate: raise ValueError(why)

def project(x,w,W,b):
    a=t.tensor(x,dtype=t.float32,device="cpu");weights=t.tensor(w,dtype=t.float32,device="cpu")
    # Exact rank/order of V42 dataset42._embedding_segments, not folded or batch reshaped.
    y=(.13*t.tanh(t.nn.functional.linear(a,W,b))*weights[:,:,None,None]).sum(dim=1).reshape(-1,896)
    check(y.dtype==t.float32 and t.isfinite(y).all().item(),"invalid projection")
    return y

class Unsupported(Exception):pass

def reconstruct(y,b,pinv,main,soft):
    """Only projected vector, public layout role, fixed inverse and bias.
    For a mixed posterior this is an effective slot, not exact inversion.
    """
    q=y.to(t.float64).reshape(-1,12,896)/float(np.float32(.13))
    if not (q.abs()<1.).all().item():raise Unsupported("saturation_or_nonfinite")
    xx=((t.atanh(q)-b.double())@pinv.T).float().numpy()
    if not np.isfinite(xx).all():raise Unsupported("nonfinite_inverse")
    out=[]
    for x in xx:
        tok=x[:,:80].reshape(12,16,5)
        f=tok[tok[...,4]>=.5].astype(np.float64)
        p=PERIODS.get(len(f))
        if p is None:raise Unsupported("invalid_clock_cardinality")
        if main and not 0.<float(x[0,80])<1.:raise Unsupported("invalid_coordinate")
        start=float(x[0,80])*8192.-32. if main else 0.
        z=f[:,0]+1j*f[:,1]
        with np.errstate(over="ignore",invalid="ignore"):var=np.exp(5.*f[:,2])
        if not (np.isfinite(var).all() and (var>0).all()):raise Unsupported("invalid_variance")
        out.append(soft.Hyp(p,start,0.,0.,0.,0.,0.,z,var))
    return tuple(out)

def decide(main,ref,soft):
    """No IDs, labels, weights, raw waveform, metadata, other rows or sibling references."""
    try:
        e=soft.collect(tuple((h,) for h in main),[(ref[0],)])[0]
        q=soft._known(e,False)
        score=q["score"]
    except (ArithmeticError,FloatingPointError):
        raise Unsupported("invalid_score")
    if score is not None and not np.isfinite(score):raise Unsupported("invalid_score")
    interval=q["interval"];d=q["decision"]
    if d=="A":answer=f"PRESENT R{int(interval[0]//128):02d}"
    elif d=="R":answer="ABSENT NONE"
    else:answer="UNRESOLVED"
    return dict(answer=answer,decision=d,interval=interval),score

def answer(soft,x,y):
    # V44 exact detector. An untrusted diagnostic cannot change the fixed answer.
    ans,b=decide(x,y,soft)
    q=soft._known(soft.collect(tuple((v,) for v in x),[(y[0],)])[0],False)
    check(ans["decision"]==q["decision"] and ans["interval"]==q["interval"] and b==q["score"],"diagnostic parity")
    d=q["diag"]
    return ans|dict(membership={"A":"YES","R":"NO","U":"UNRESOLVED"}[ans["decision"]],
                    observed_start=float(d["start"]) if ans["decision"]=="A" else None,
                    observed_slot=int(d["event"]) if ans["decision"]=="A" else None,
                    log_bf=b,compatible=int(d["compatible"]))

def read_pair(history, reference, affine_weight, affine_bias):
    """Read one FP32 pair in the reproduced boundary (no model or labels).

    Build the pseudoinverse once and call reconstruct/decide directly
    to amortize it over a panel. For mixtures this is an effective readout,
    not a guaranteed inverse of every generating clock hypothesis.
    """
    pinv=t.linalg.pinv(affine_weight.detach().double())
    h=reconstruct(history,affine_bias,pinv,True,soft)
    r=reconstruct(reference,affine_bias,pinv,False,soft)
    return answer(soft,h,r)
