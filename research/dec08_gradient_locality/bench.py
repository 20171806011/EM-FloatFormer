import ctypes as C
import json
import os
import platform
import random
import subprocess
from time import perf_counter_ns
import numpy as np
from threadpoolctl import threadpool_info

ptrf = np.ctypeslib.ndpointer(dtype=np.float32, flags="C_CONTIGUOUS")
ptri = np.ctypeslib.ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
lib = C.CDLL(os.path.abspath("edges.so"))
lib.selected_edges.argtypes = [ptrf,ptrf,ptri,ptri,C.c_size_t,C.c_size_t,ptrf]
lib.selected_edges.restype = None
blas = [x for x in threadpool_info() if x["user_api"]=="blas"]
assert blas and all(x["num_threads"] == 1 for x in blas), blas

def trace(W,U,Y):
    T,B,N = U.shape
    H = np.zeros((T+1,B,N),dtype=W.dtype)
    D = np.empty_like(U)
    for t in range(T):
        H[t+1] = np.tanh(H[t] @ W + U[t])
    A = np.zeros_like(H[0])
    for t in range(T-1,-1,-1):
        D[t] = (H[t+1]-Y[t]+A)*(1-H[t+1]**2)
        A = D[t] @ W.T
    return H[:-1].reshape(T*B,N),D.reshape(T*B,N),H[1:]

def finite_difference():
    rng=np.random.default_rng(601)
    N,T,B=4,5,3
    W=rng.normal(0,.17,(N,N))
    U,Y=(rng.normal(0,.2,(T,B,N)) for k in range(2))
    h,d,_=trace(W,U,Y)
    g=h.T@d
    def obj(W):
        return .5*np.sum((trace(W,U,Y)[2]-Y)**2)
    diffs=[]
    for i in range(N):
        for j in range(N):
            e=np.zeros((N,N)); e[i,j]=1e-5
            v=(obj(W+e)-obj(W-e))/(2e-5)
            diffs.append(abs(v-g[i,j]))
    assert max(diffs)<1e-8
    return max(diffs)

def measured(fns,seed):
    r=random.Random(seed)
    results={k:[] for k in fns}
    for f in fns.values(): f(); f()
    for _ in range(11):
        keys=list(fns); r.shuffle(keys)
        for k in keys:
            f=fns[k]
            start=perf_counter_ns()
            for _rep in range(8):
                output=f()
            stop=perf_counter_ns()
            assert np.isfinite(output[0])
            results[k].append((stop-start)/8000.)
    def summarize(vals):
        lo,mid,hi=np.quantile(vals,[.25,.5,.75])
        return dict(p25=float(lo),median=float(mid),p75=float(hi),raw=vals)
    return {
        "microseconds":{k:summarize(v) for k,v in results.items()},
        "ratio_to_dense":{k:summarize((np.array(v)/results["dense"]).tolist()) for k,v in results.items()}}

def run_case(N,denom,layout):
    rng=np.random.default_rng(20261208+N)
    W=(rng.standard_normal((N,N))/np.sqrt(N)*.55).astype(np.float32)
    U=(rng.standard_normal((32,32,N))*.3).astype(np.float32)
    Y=(rng.standard_normal(U.shape)*.2).astype(np.float32)
    R=N//denom
    if layout=="rows":
        inds=np.arange(R*N)
    else:
        inds=np.sort(rng.choice(N*N,R*N,replace=False))
    i=np.asarray(inds//N,dtype=np.int32); j=np.asarray(inds%N,dtype=np.int32)
    def dense(h,d):
        return (h.T @ d)[i,j]
    def rows(h,d):
        return (h[:,:R].T @ d).reshape(-1)
    def edge(h,d):
        hp,dp=np.ascontiguousarray(h.T),np.ascontiguousarray(d.T)
        out=np.empty(len(i),dtype=np.float32)
        lib.selected_edges(hp,dp,i,j,h.shape[0],len(i),out)
        return out
    methods={"dense":dense,"edge_c":edge}
    if layout=="rows": methods["rows_blas"]=rows
    h,d,_=trace(W,U,Y)
    hd,dd=h.astype(np.float64),d.astype(np.float64)
    ref=np.concatenate([np.sum(hd[:,i[k:k+128]]*dd[:,j[k:k+128]],axis=0) for k in range(0,len(i),128)])
    errors={}
    for k,f in methods.items():
        g=f(h,d)
        assert np.allclose(g,ref,rtol=3e-4,atol=2e-5),(N,denom,layout,k,float(np.max(abs(g-ref))))
        errors[k]=float(np.max(np.abs(g-ref)))
    def full(f):
        def step():
            hh,dd,_=trace(W,U,Y)
            return f(hh,dd)
        return step
    return dict(n=N,density=1/denom,layout=layout,gradients_kept=len(i),max_abs_error=errors,
                weight_only=measured({k:(lambda f=f:f(h,d)) for k,f in methods.items()},11+N+denom),
                full_forward_backward=measured({k:full(f) for k,f in methods.items()},23+N+denom))

with open("/proc/cpuinfo") as fp:
    model=next((line.split(":")[1].strip() for line in fp if line.startswith("model name")),"not reported")
out=dict(
    python=platform.python_version(),numpy=np.__version__,cpu=model,
    affinity=sorted(os.sched_getaffinity(0)),compiler=subprocess.check_output(["cc","--version"],text=True).splitlines()[0],
    blas=[{k:b[k] for k in ("internal_api","num_threads","version","architecture")} for b in blas],
    finite_difference_max_abs=finite_difference(),
    cases=[run_case(n,denom,kind) for n in (128,256) for denom in (16,4) for kind in ("rows","scattered")])
print(json.dumps(out,indent=2,sort_keys=True))
