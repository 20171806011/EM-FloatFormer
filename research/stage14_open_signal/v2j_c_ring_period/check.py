#!/usr/bin/env python3
"""Exact real-interval feasibility via integer eighths. No floating point."""
import os,sys,resource
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
cap=min([2_999_984_128]+[b for b in resource.getrlimit(resource.RLIMIT_AS)
                         if b != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS,(cap,cap))
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})

from collections import Counter
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
PRED="f0e2b40a73f48410c8916bc4f39a992eabfe0bc1096ae3b24d99d1ddef3159e2"
RAD=4   # one unit = 1/8
SCALES=(8,6)  # 1 and 3/4

def physics(n,s):
    return tuple(0 if i==0 else 2*s if i==n//2 else s for i in range(n))

def trajectory(n,next_label,entry):
    """Walk until the first *pair* repeat, not just the first label repeat."""
    z=entry
    phase=0
    seen=set()
    trace=[]
    while (phase,z) not in seen:
        seen.add((phase,z))
        trace.append((phase,z))
        phase=(phase+1)%n
        z=next_label[z]
    return trace

def intervals(trace,outputs):
    """For the best real readout, intersect all constraints per visited label."""
    result={}
    for x,z in trace:
        lo,hi=outputs[x]-RAD,outputs[x]+RAD
        if z in result:
            a,b=result[z]
            lo,hi=max(lo,a),min(hi,b)
        result[z]=(lo,hi)
    return result

def cycle_length(f,u):
    at={}
    while u not in at:
        at[u]=len(at)
        u=f[u]
    return at[u],len(at)-at[u]

def k_of(n):
    k=1
    while n%2==0:
        k*=2
        n//=2
    return k

def graph_and_machine():
    rows=[]
    for n in range(2,65,2):
        k=k_of(n)
        color=[x<n//2 for x in range(n)]
        expected={(x,x+n//2) for x in range(n//2)}
        hits=[]
        for s in SCALES:
            outputs=physics(n,s)
            conflicts=set()
            for x,y in combinations(range(n),2):
                gap=max(abs(outputs[(x+t)%n]-outputs[(y+t)%n]) for t in range(n))
                if gap>2*RAD:
                    conflicts.add((x,y))
            assert conflicts==expected and conflicts
            assert all(color[x]!=color[y] for x,y in conflicts)
            read=tuple(s//2 if z==0 else 3*s//2 if z==k//2 else s for z in range(k))
            advance=tuple((z+1)%k for z in range(k))
            worst=0
            for x in range(n):
                state,z=x,x%k
                for t in range(n):
                    assert z==state%k
                    worst=max(worst,abs(outputs[state]-read[z]))
                    state,z=(state+1)%n,advance[z]
                assert (state,z)==(x,x%k)
            assert worst==s//2 and worst<=RAD
            hits.append(worst)
        rows.append([n,k,len(expected),n*(n-1)//2,hits])
    return {"fields":["N","k","conflicts","pairs","worst_errors_eighths"],"rows":rows}

def inspect(n,f,u,details=False):
    trace=trajectory(n,f,u)
    looper,d=cycle_length(f,u)
    feasible=[]
    evidence=[]
    for s in SCALES:
        limits=intervals(trace,physics(n,s))
        feasible.append(all(lo<=hi for lo,hi in limits.values()))
        if details:
            evidence.append([[z,*interval] for z,interval in sorted(limits.items())])
    assert feasible[0]==feasible[1]==(d%k_of(n)==0),(n,f,u,trace,feasible)
    if details:
        return {"N":n,"transition":f,"start_label":u,"transient_length":looper,
                "cycle_length":d,"state_label_trace":trace,"intervals_eighths":evidence,
                "feasible":feasible[0]}
    return looper,d,feasible[0]

def tails():
    rows=[]
    for n in range(2,33,2):
        mask=[]
        for m in (0,1,2,5,9):
            bits=[]
            for d in range(1,65):
                f=tuple(range(1,m+d))+(m,)
                a,b,ok=inspect(n,f,0)
                assert (a,b)==(m,d)
                bits.append("1" if ok else "0")
            mask.append("".join(bits))
        assert len(set(mask))==1
        rows.append([n,mask[0]])
    return {"tail_lengths":[0,1,2,5,9],"cases_per_scale":16*5*64,
            "fields":["N","identical_feasibility_bitmap_d_1_to_64_for_all_tails"],
            "rows":rows}

def all_maps():
    rows=[]
    digest=sha256()
    total=0
    good=0
    for n in (2,4,6,8,10,12):
        for m in range(1,6):
            counts=Counter()
            trials=passes=0
            for f in product(range(m),repeat=m):
                for u in range(m):
                    a,b,ok=inspect(n,f,u)
                    digest.update(bytes([n,m,*f,u,a,b,ok]))
                    counts[a,b,ok]+=1
                    trials+=1
                    passes+=ok
            assert trials==m**(m+1)
            assert (passes>0)==(m>=k_of(n))
            total+=trials
            good+=passes
            rows.append([n,m,trials,passes,[[a,b,ok,c] for (a,b,ok),c in sorted(counts.items())]])
    assert total==100434
    return {"fields":["N","labels","trials","feasible","by_tail_cycle_feasible_count"],
            "rows":rows,"cases_per_scale":total,"feasible_per_scale":good,
            "trace_encoding":"per trial uint8 N,m,f[0:m],entry,tail,period,feasible in loop order",
            "trial_sha256":digest.hexdigest()}

def run():
    assert sha256((HERE/"prediction.json").read_bytes()).hexdigest()==PRED
    assert (HERE/"PRIOR.sha256").read_text()==PRED+"  prediction.json\n"
    cases=[(4,(1,0),0),(4,(1,2,3,1),0),(4,(1,2,3,0),0),
           (6,(1,2,1),0),(12,(1,2,3,4,1),0),(8,(1,2,3,4,0),0)]
    return {"prior":PRED,"scales_eighths":SCALES,"radius_eighths":RAD,
            "graph_and_realizer":graph_and_machine(),"tails":tails(),"all_maps":all_maps(),
            "examples":[inspect(n,f,u,True) for n,f,u in cases]}

if __name__=="__main__":
    result=run()
    payload=(json.dumps(result,sort_keys=True,indent=1)+"\n").encode()
    if sys.argv[1:]==["--emit"]:
        sys.stdout.buffer.write(payload)
    else:
        assert not sys.argv[1:]
        assert (HERE/"observed.json").read_bytes()==payload
        print("PASS: 32 even rings; all starts and all pairs; scales 1 and 3/4")
        print("PASS per scale: 5120 tail/cycle cases; 100434 rooted endofunctions")
