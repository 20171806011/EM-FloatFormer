#!/usr/bin/env python3
"""Optional LP regeneration of paired_extra.tbl. Only this program requires NumPy/SciPy.
The verifier paired.py independently checks every inequality using integers.
"""
from pathlib import Path
import warnings
import numpy as np
import scipy.sparse as sparse
from scipy.optimize import linprog,OptimizeWarning
from paired_extra import records,extra_cases,SCALE,STRATS,COVERS,B,ceil,SPECIAL

def solve(code,l,t):
    n=len(SPECIAL[code][1])
    div=B**(n+2)
    target=np.array([[ceil(SCALE*a,div) for a in W] for X,Y,W in records(code,l,t)],dtype=np.int64)
    count=len(target)
    cover=np.zeros((16,48))
    for row,idx in zip(cover,COVERS):row[list(idx)]=1
    fixed=np.array([float(j<0) for j,t,w in STRATS])
    on=(1-fixed)/2
    balance=np.array([[float(j==k)*(1-2*t) for j,t,w in STRATS] for k in (0,1)])
    active=np.zeros((3,48))
    for k,(j,t,w) in enumerate(STRATS):
        if j==-1:
            a=w[0]^w[1];b=w[2]^w[3]
            active[:,k]=a,b,a*b
    activity=.35;cap=.01725
    limits=np.vstack([on*(1-cap)-fixed*cap,
                      active-fixed[None,:]*np.array([activity,activity,activity**2])[:,None]])
    objective=np.tile(fixed+1.404*on,count)
    rows=sparse.vstack([-sparse.kron(sparse.eye(count),cover),sparse.kron(np.ones((1,count)),limits)])
    rhs=np.r_[-target.ravel()/SCALE,np.zeros(len(limits))]
    eq=sparse.kron(np.ones((1,count)),balance)
    with warnings.catch_warnings():
        warnings.simplefilter('ignore',OptimizeWarning)
        sol=linprog(objective,rows,rhs,eq,[0.,0.],options={'threads':1,
                    'primal_feasibility_tolerance':1.e-10,'dual_feasibility_tolerance':1.e-10})
    assert sol.success
    result=np.ceil(SCALE*np.maximum(sol.x,0)).astype(np.int64).reshape((-1,48))
    # Top up any residual using constant unswitched outputs.
    for row,goal in zip(result,target):
        for k,idx in enumerate(COVERS):
            d=goal[k]-sum(row[i] for i in idx)
            if d>0:row[(k//2%2)*12+(k%2)*3]+=d
    for j in (0,1):
        ix=16+16*j
        d=result[:,ix:ix+8].sum()-result[:,ix+8:ix+16].sum()
        result[0,ix+(8 if d>0 else 0)]+=abs(d)
    return result
if __name__=='__main__':
    lines=[]
    for case in extra_cases():
        lines.append(' '.join(map(str,case)))
        lines.extend(' '.join(map(str,row)) for row in solve(*case))
    Path(__file__).with_name('paired_extra.tbl').write_text('\n'.join(lines)+'\n')

