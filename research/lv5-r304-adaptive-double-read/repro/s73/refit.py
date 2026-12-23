"""R304 Supplement 73. Refit multipliers on the saved support (SciPy)."""
import json
import sys
from itertools import product
import numpy as np
from scipy.optimize import linprog
import verify as v

def refit(j, job, saved):
    F,w,k,mode,js,tables = job
    b = v.b
    original = [(i,t,h) for i,group in enumerate(tables)
                for t,terms in enumerate(group) for h,value in terms]
    # Use only the row descriptions, ignoring every saved multiplier.
    keys = [key for key,value in saved]
    def debit(key):
        if type(key)==int:
            i,t,h = original[key]
            if not t:
                return v.budget(job,i,h)
        return 0
    def row(x,g,z):
        args = (F,w,k,x,g,z)
        parts = [[(*args,b.zero)]] + [list(b.sub(F,w,k,s,x,g,z)) for s in js]
        def entry(key):
            if type(key)==int:
                i,t,h = original[key]
                return sum(b.field(*a,h,mode) if t else b.rewrite(*a,h)
                           for a in parts[i])
            return v.extra_row(*args,mode,b.freeze(key))
        upper = -b.wt(*args,-1,b.zero)
        return [entry(key)/upper for key in keys]
    A = np.array([row(*u) for u in product(b.word(len(F)),b.word(k+w),b.word(w))])
    cost = np.array([debit(key) for key in keys])
    scale = np.maximum(1.,np.max(abs(A),axis=0)/2)
    ans = linprog(np.r_[np.zeros(len(keys)),-1.0],
                  A_ub=np.c_[-(A/scale),np.ones(len(A))],b_ub=np.zeros(len(A)),
                  A_eq=np.r_[cost/scale,0.0][None,:],b_eq=[1.],
                  method="highs-ipm",options={"ipm_optimality_tolerance":1.e-11,
                      "primal_feasibility_tolerance":1.e-9,
                      "dual_feasibility_tolerance":1.e-9,"presolve":False})
    if not ans.success:
        raise ArithmeticError(ans.message)
    mul = ans.x[:-1]/scale
    mul = [int(round(1.e18*x/max(mul))) for x in mul]
    new = [(key,m) for key,m in zip(keys,mul) if m>0]
    print("refit",j,v.check(j,job,new))
    return new

def main(saved, output):
    jobs = v.tasks()
    new = {k:refit(int(k),jobs[int(k)],records) for k,records in saved.items()}
    v.main(new)
    if output:
        with open(output,"x",encoding="utf-8") as f:
            json.dump(new,f,separators=(",",":"))
            f.write("\n")

if __name__=="__main__":
    main(json.loads((v.HERE/"weights.json").read_bytes()),sys.argv[1] if len(sys.argv)>1 else None)
