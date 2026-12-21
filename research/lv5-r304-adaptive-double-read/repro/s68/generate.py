"""Rebuild a certificate with NumPy, SciPy and the exact kernel tables.
From the research directory, use python3 -B repro/s68/generate.py OUTPUT.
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

def entries(columns):
    rows = sorted({k for col in columns for k in col.rows})
    prob = sorted({k for col in columns for k,x,w in col.ent})
    rid = {k:i for i,k in enumerate(rows)}
    hx = {k:i for i,k in enumerate(prob)}
    n = len(columns)
    def matrix(items,r):
        i,j,a = zip(*items)
        return sp.csr_matrix((a,(i,j)),shape=(r,n))
    R = matrix(((rid[k],j,mid(x)) for j,col in enumerate(columns)
                for k,x in col.rows.items()),len(rows))
    H = [matrix(((hx[k],j,float(w)) for j,col in enumerate(columns)
                 for k,z,w in col.ent if z==x),len(prob)) for x in range(2)]
    return (rows,prob,R,H,np.array([mid(col.c) for col in columns]))

def generate(steps=8):
    columns = list(v.columns())
    rows,prob,R,H,C = entries(columns)
    n,h = len(columns),len(prob)
    R = R.tocsr()
    keep = [i for i,k in enumerate(rows) if k.startswith('e/') or R[i].max()>1.e-8]
    R = R[keep,:]
    rows = [rows[i] for i in keep]
    print("variables",n,"comparisons",len(rows),"codes",h,flush=True)
    eq = np.array([k.startswith("e/") for k in rows])
    aeq = sp.vstack([R[eq],sp.csr_matrix(np.ones((1,n)))],format="csr")
    aeq = sp.hstack([aeq,sp.csr_matrix((aeq.shape[0],h))],format="csr")
    beq = np.zeros(aeq.shape[0])
    beq[-1] = 1
    upper = [sp.hstack([R[~eq],sp.csr_matrix(((~eq).sum(),h))],format="csr")]
    test = []
    def tangent(p):
        p = np.broadcast_to(p,(h,)).clip(1.e-7,1-1.e-7)
        Ht = sp.diags(np.log(1-p))@H[0]+sp.diags(np.log(p))@H[1]
        upper.append(sp.hstack((Ht,sp.eye(h)),format="csr"))
        test.append(p)
    for p in [.02,.07,.10,.125,.15,.17,.19,.22,.29,.44,.63,.8]:
        tangent(p)
    for step in range(steps):
        A = sp.vstack(upper,format="csr")
        sol = linprog(-np.r_[C,np.ones(h)],A,np.zeros(A.shape[0]),aeq,beq,
                      method="highs-ipm",
                      options={"primal_feasibility_tolerance":1e-8,
                               "dual_feasibility_tolerance":1e-9,
                               "ipm_optimality_tolerance":1e-10})
        if not sol.success:
            raise RuntimeError(sol.message)
        print("LP",step,A.shape,-sol.fun,flush=True)
        # Convert all active tangent weights to a single code per context.
        # All output coefficients are subsequently checked by integers.
        if sol.fun>3.e-6 or step==steps-1:
            neg = -sol.ineqlin.marginals
            w = np.zeros(len(rows))
            w[eq] = -sol.eqlin.marginals[:-1]
            count = (~eq).sum()
            w[~eq] = np.maximum(0.,neg[:count])
            al = np.maximum(0.,neg[count:].reshape(-1,h))
            t = (np.stack(test)*al).sum(0)/np.maximum(al.sum(0),1e-10)
            prices = {k:round(float(z)*v.S) for k,z in zip(rows,w) if abs(z)*v.S>=.5}
            ps = {k:round(float(z)*v.S) for k,z in zip(prob,t.clip(1.e-8,1-1.e-8))}
            proof = dict(rows=prices,prob=ps)
            try:
                peaks = v.verify(proof)
                return proof
            except AssertionError as error:
                print("candidate failed",error,flush=True)
        a,b = (J@sol.x[:n] for J in H)
        tangent((b+1.e-16)/(a+b+2.e-16))
    raise RuntimeError("No certificate, try a different numerical setup")

if __name__=="__main__":
    ans = generate()
    with open(sys.argv[1],"x",encoding="utf-8") as f:
        json.dump(ans,f,sort_keys=True,separators=(",",":"))
        f.write("\n")
