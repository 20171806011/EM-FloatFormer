#!/usr/bin/env python3
"""Optional helper to recompute the nonnegative covering coefficients.
Only forest.py and its shipped JSON file are needed for verification.
Numerical optimization is for candidate selection and is not trusted.
"""
import ast
import json
from math import ceil
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog
import forest as cert

E=cert.E
def dual(A,b):
    # A has one row per candidate tensor. Return sparse covering weights.
    rates=(A/b).min(1)
    i=rates.argmax()
    if rates[i]>1.000005:
        return [[int(i),ceil(E*1.0000001/rates[i])]]
    sel=[int((b/A.max(0)).argmax())]
    for step in range(100):
        sol=linprog(np.ones(len(A)),A_ub=-A[:,sel].T,b_ub=-b[sel],
                    bounds=(0,None),method='highs',
                    options={'primal_feasibility_tolerance':1e-9})
        assert sol.success
        ratio=b/(sol.x@A)
        i=ratio.argmax()
        if ratio[i]<1.00000005 or i in sel:
            return [[j,ceil(R*E*1.0000001*ratio[i])]
                    for j,R in enumerate(sol.x) if R>0]
        sel.append(int(i))
    raise AssertionError('too many cuts')

def dump(U,out):
    m=len(U)
    V=np.array(U)/E
    for f in range(3):
        src=cert.terminal(f)
        assert any(all(a*E<=cert.endcap*b for a,b in zip(src,v)) for v in U)
    A=[None,V,np.einsum('ai,bj->abij',V,V).reshape(m*m,-1)]
    weights=[]
    peak=[0,0,0]
    for fs in cert.cases():
        k=sum(l for l,f in fs)
        rows=cert.array(fs)
        goals=np.array([[sum(v[j]*t for j,t in row) for row in rows] for v in U],dtype=float)/(E*E)
        for l,goal in enumerate(goals):
            if not k:
                peak[k]=max(peak[k],goal[0])
                assert peak[k]<=1
                continue
            wit=dual(A[k],goal)
            weights.append(wit)
            a=sum(v for _,v in wit)
            peak[k]=max(peak[k],a/E)
            assert a<=cert.maxmass,(fs,l,a/E)
        print(fs,peak,flush=True)
    Path(out).write_text(json.dumps(dict(U=U,weights=weights),separators=(',',':'))+'\n')
    cert.verify(out)
if __name__=="__main__":
    if len(sys.argv)>1:
        Y=np.array(ast.literal_eval(Path(sys.argv[1]).read_text().split('VALUES ')[1]))
        Y=np.vstack((Y,[np.array(cert.terminal(i))/E for i in range(3)]))
        U=np.rint(Y*(E-10**6)).astype(np.int64).tolist()
    else:
        U=json.loads(Path("forest.json").read_text())["U"]
    dump(U,'forest_new.json')

