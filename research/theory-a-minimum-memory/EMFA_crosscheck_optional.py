#!/usr/bin/env python3
"""可选独立算法交叉验证。需 NumPy 及自带 scipy.optimize.milp 的 SciPy。
该脚本以固定种子生成人工有理表。基本求解器及其余证书不依赖这两个包。
"""
from fractions import Fraction as F
import numpy as np
import scipy
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from EMFA_exact import solve

if not __debug__:
    raise RuntimeError("请保留断言。")

def check():
    rng=np.random.default_rng(354991)
    cnt=0
    print(f"NumPy {np.__version__} / SciPy {scipy.__version__}")
    for iteration in range(75):
        m=int(rng.integers(1,8))
        q=int(rng.integers(1,4))
        k=int(rng.integers(1,5))
        c=rng.integers(0,10,size=(m,q,k))
        D=int(rng.integers(0,5))
        r=solve([[[F(int(v),9) for v in col] for col in row] for row in c], F(D,9))
        masks=[]
        risk=c-c.min(axis=2,keepdims=True)
        for j in range(1,1<<m):
            active=[i for i in range(m) if (j>>i)&1]
            ok=True
            for a in range(q):
                cnt+=1
                feasible=linprog(np.zeros(k),risk[active,a,:],np.full(len(active),D),
                                 np.ones((1,k)),[1])
                assert feasible.status in (0,2), feasible.message
                if not feasible.success:
                    ok=False
                    break
            if ok:
                masks.append(j)
        mx={s for s in masks if not any(t!=s and t|s==t for t in masks)}
        assert mx=={sum(1<<j for j in z['X']) for z in r['maximal_sets']}
        A=np.array([[(j>>i)&1 for j in masks] for i in range(m)],dtype=float)
        lp=linprog(np.ones(A.shape[1]),-A,-np.ones(m))
        ip=milp(np.ones(A.shape[1]),integrality=1,bounds=Bounds(0,1),
                constraints=LinearConstraint(A,1,np.inf))
        assert lp.success and ip.success
        assert abs(lp.fun-float(r['T']))<1e-8
        assert abs(ip.fun-r['K'])<1e-8
    print('交叉比对通过。',iteration+1,'张人工表，共',cnt,'次逐子集线性可行性检查。')

if __name__=="__main__":
    check()
