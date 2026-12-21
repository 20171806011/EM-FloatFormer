"""Rebuild a certificate with NumPy, SciPy and the exact kernel tables.
From the research directory, use python3 -B repro/s69/generate.py OUTPUT.
"""
import os
for env in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[env] = "1"
import sys, json
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
import verify as v

def mid(x):
    return (x.a+x.b)/(2*v.D)

from pathlib import Path
import array, time

def gather(v):
    rid,hx={},{}
    rr,rc,rx=array.array('i'),array.array('i'),array.array('d')
    hi=[[],[]];hj=[[],[]];hw=[[],[]]
    c=[];names=[]
    for j,col in enumerate(v.columns()):
        names.append(col.name)
        c.append(mid(col.c))
        for k,x in col.rows.items():
            i=rid.setdefault(k,len(rid))
            if x.a or x.b:
                rr.append(i)
                rc.append(j)
                rx.append(mid(x))
        for k,z,w in col.ent:
            hi[z].append(hx.setdefault(k,len(hx)));hj[z].append(j);hw[z].append(float(w))
    n=len(c)
    R=sp.csr_matrix((rx,(rr,rc)),shape=(len(rid),n))
    R.eliminate_zeros()
    H=[sp.csr_matrix((hw[z],(hi[z],hj[z])),shape=(len(hx),n)) for z in (0,1)]
    return list(rid),list(hx),R,H,np.array(c),names

def cutdriver(v,tbl,steps=10,rounds=35,trial=None,early=4.e-6,start=None,nkeep=2,pr=2,method="highs-ipm",const=None,few=0):
    rows,prob,R,H,C,names=tbl
    n,h=len(C),len(prob)
    if const is None:const={}
    ic=np.array([i for i,t in enumerate(prob) if t in const],int)
    ifree=np.array([i for i,t in enumerate(prob) if t not in const],int)
    bp=np.array([const[prob[i]] for i in ic])
    C=C-H[0][ic].T@np.log(1.-bp)-H[1][ic].T@np.log(bp)
    H=[J[ifree] for J in H]
    prob=[prob[i] for i in ifree]
    h=len(prob)
    eq=np.array([k.startswith("e/") for k in rows])
    poss=np.asarray(R.max(axis=1).toarray()).ravel()>1.e-8
    base=[k.startswith(("u/left","u/many")) for k in rows]
    use=(np.array(base)|eq)
    if start is not None:
        use |= np.array([k in start for k in rows])
    sources={}
    for j,k in enumerate(rows):
        if eq[j] or use[j] or not poss[j]:continue
        t=k.split("/")
        sources.setdefault('/'.join(t[:5] if t[1]=='form' else t[:4]),[]).append(j)
    print("variables",n,"possible",poss.sum(),"rows",len(rows),"codes",h,"groups",len(sources),flush=True)
    aeq = sp.vstack([R[eq],sp.csr_matrix(np.ones((1,n)))],format="csr")
    aeq = sp.hstack([aeq,sp.csr_matrix((aeq.shape[0],h))],format="csr")
    beq = np.zeros(aeq.shape[0])
    beq[-1] = 1
    upper = []
    test = []
    def tangent(p):
        p = np.broadcast_to(p,(h,)).clip(1.e-7,1-1.e-7)
        Ht = sp.diags(np.log(1-p))@H[0]+sp.diags(np.log(p))@H[1]
        upper.append(sp.hstack((Ht,sp.eye(h)),format="csr"))
        test.append(p)
    for p in ([.07,.115,.175,.24,.40,.64]if few else [.02,.07,.10,.125,.15,.17,.19,.22,.29,.44,.63,.8]):
        tangent(p)
    if trial is not None:tangent(np.array([trial.get(t,.17) for t in prob]))
    t0=time.time(); stepsleft=steps
    for step in range(rounds):
        idx=use&~eq
        A=sp.vstack([sp.hstack((R[idx],sp.csr_matrix((idx.sum(),h))),format="csr")]+upper,format="csr")
        print("LP",step,A.shape,idx.sum(),round(time.time()-t0,2),end=" ",flush=True)
        sol = linprog(-np.r_[C,np.ones(h)],A,np.zeros(A.shape[0]),aeq,beq,
                      method=method,options={"primal_feasibility_tolerance":1e-8,
                               "dual_feasibility_tolerance":1e-9,
                               "ipm_optimality_tolerance":1e-10})
        if not sol.success:
            print(sol.message,flush=True)
            return None,sol,use,test
        heavy=R@sol.x[:n]
        bad=(~use)&poss&(heavy>3.e-9)
        print("max",-sol.fun,"vio",bad.sum(),round(heavy[bad].max(initial=0),8),round(time.time()-t0,2),flush=True)
        if sol.fun>early or stepsleft<=1 or step==rounds-1:
            neg = -sol.ineqlin.marginals
            w = np.zeros(len(rows))
            w[eq] = -sol.eqlin.marginals[:-1]
            count = idx.sum()
            w[idx] = np.maximum(0.,neg[:count])
            al = np.maximum(0.,neg[count:].reshape(-1,h))
            t = (np.stack(test)*al).sum(0)/np.maximum(al.sum(0),1e-10)
            prices = {k:round(float(z)*v.S) for k,z in zip(rows,w) if abs(z)*v.S>=.5}
            ps = {k:round(float(z)*v.S) for k,z in zip(prob,t.clip(1.e-8,1-1.e-8))}
            ps.update({name:round(x*v.S)for name,x in const.items()})
            proof = dict(rows=prices,prob=ps)
            if sol.fun>early:
                try:
                    peaks = v.verify(proof)
                    return proof,sol,use,test
                except AssertionError as error:
                    print("candidate failed",error,flush=True)
            if step==rounds-1 or stepsleft<=1:return None,sol,use,test
        for group in sources.values():
            ix=sorted((i for i in group if bad[i]),key=lambda j:-heavy[j])
            use[ix[:nkeep]]=True
        if step>0 or bad.sum()<9:
            a,b = (J@sol.x[:n] for J in H)
            tangent((b+1.e-16)/(a+b+2.e-16))
        if step>0 and (bad.sum()<10 or step>=10):stepsleft-=1
    return None,sol,use,test

def rename(name):
    # The earlier proof uses letters for these four conditional kernels.
    a=name.split('/')
    table=dict(B="01",H="02",T="0102",U="0201")
    if a[0] in table:
        a[0]=table[a[0]]
    if a[0] in ("u","e") and a[1] in ("star","law","split","odds"):
        a[2]=table.get(a[2],a[2])
    return '/'.join(a)

def generate(old):
    tbl=gather(v)
    const={rename(k):x/v.S for k,x in old["prob"].items()}
    start={rename(k) for k in old["rows"]}
    assert set(const).issubset(tbl[1])
    out,sol,used,tests=cutdriver(v,tbl,nkeep=5,start=start,const=const,
                                few=1,rounds=24,steps=10)
    if out is None:
        raise RuntimeError("No certificate found with this numerical setup")
    return out

if __name__=="__main__":
    prev=Path(__file__).resolve().parent.parent / "s68" / "prices.json"
    out=generate(json.loads(prev.read_bytes()))
    with open(sys.argv[1],"x",encoding="utf-8") as f:
        json.dump(out,f,sort_keys=True,separators=(",",":"))
        f.write("\n")
