"""Find proof witnesses with Clarabel. The verifier uses no optimizer.
Exploration dependencies: Numpy, Scipy and clarabel>=0.11. Tested on 0.11.1.
"""
from market import *
from pathlib import Path
import json,hashlib
# near-optimal searched point, rounded before witness generation
FOCUS=[.041324387,.301368102,0.,.929380064,1.562631633,1.723524265,0.]
REW=[.001882305,.000025645,0.,0.]
def native(x):
    if isinstance(x,dict):return {k:native(v) for k,v in x.items()}
    if isinstance(x,np.ndarray):return x.tolist()
    if isinstance(x,list) or isinstance(x,tuple):return [native(v) for v in x]
    return float(x)
def generate(ini,rewards,lower,filename,orders=None,show=True):
    res={'parameters':ini,'bonuses':rewards,'values':{}}
    for name in names[1:]:
        vals={}
        for m in cases(name):
            best=-1.e12;out=None
            order=(orders or {}).get((name,m),list(range(1 if name=='P' else 2)) if not name.startswith('mux') else [1,0,2])
            for tol,slv in [(5e-9,'qdldl'),(3e-8,'qdldl'),(2e-9,'faer'),(2e-10,'qdldl')]:
                try:o=Market(name,ini,rewards,1.,m,order=order).solve(tol,solver=slv)
                except Exception:continue
                val=o.v()
                if val>best:
                    best=val;out=dict(order=order,**native(o.witness()))
                if best>lower+1.e-9:break
            if show:print('focus',name,m,best,flush=True)
            assert best>lower, (name,m,best)
            vals[str(m)]=out
        res['values'][name]=vals
    with open(filename,"w") as f:json.dump(res,f,ensure_ascii=False,indent=None,separators=(',',':'))
    return res
if __name__=="__main__":
    generate(FOCUS,REW,.06378240,"focus.json",{("mux00",6):[1,2,0],("mux00",2):[1,2,0]})

