#!/usr/bin/env python3
"""Exact rational intervals and finite product trajectories. No external input."""
import os,sys,resource
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
cap=min([2_999_984_128]+[b for b in resource.getrlimit(resource.RLIMIT_AS)
                         if b != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS,(cap,cap))
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})

from collections import deque
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
FROZEN="0c732d3ab42c1df058cb60e7c62f12a56e911467d3435a85da951b17a48d3c56"
r=F(1,2)

def partitions(n):
    def rec(c):
        if len(c)==n:
            yield c
        else:
            for i in range(max(c)+2):
                yield from rec(c+(i,))
    return list(rec((0,)))

def paired_orbit(trans,outs,x,y):
    """Run the same symbols, checking every reachable ordered state pair once."""
    visited=set()
    todo=deque([(x,y)])
    gaps=[]
    while todo:
        u,v=todo.popleft()
        if (u,v) in visited:
            continue
        visited.add((u,v))
        for tr,out in zip(trans,outs):
            gaps.append(abs(out[u]-out[v]))
            todo.append((tr[u],tr[v]))
    return {"orbit":sorted(visited),"largest_gap":str(max(gaps)),
            "conflict":any(g>2*r for g in gaps)}

def signature(trans,outs):
    return {(x,y) for x,y in combinations(range(len(trans[0])),2)
            if paired_orbit(trans,outs,x,y)["conflict"]}

def partition_check(trans,outs,c,graph):
    """Compute color feasibility and the separate fixed-state quotient condition."""
    nc=max(c)+1
    classes=[[s for s,k in enumerate(c) if k==tag] for tag in range(nc)]
    congruent=True
    centers=[]
    failures=[]
    evidence=[]
    for tag,states in enumerate(classes):
        center=[]
        for a,(tr,out) in enumerate(zip(trans,outs)):
            lower=max(F(out[s])-r for s in states)
            upper=min(F(out[s])+r for s in states)
            center.append(None if lower>upper else (lower+upper)/2)
            tags=sorted({c[tr[s]] for s in states})
            if len(tags)>1:
                congruent=False
                failures.append([tag,a,tags])
            evidence.append({"tag":tag,"symbol":a,"lo":str(lower),"hi":str(upper),
                             "next_labels":tags})
        centers.append(center)
    output_ok=all(v is not None for row in centers for v in row)
    proper=all(c[x]!=c[y] for x,y in graph)
    online=congruent and output_ok
    if congruent:
        assert output_ok==proper
    if online:
        # Independent execution over all physical/encoded initial states.
        delta=[[tr[g[0]] for tr in trans] for g in classes]
        delta=[[c[next_state] for next_state in row] for row in delta]
        traces=simulate(trans,outs,c,delta,centers)
        assert all(c[s]==k for s,k in traces)
    return {"color_count":nc,"proper_full_trace_color":proper,
            "all_first_intervals_nonempty":output_ok,"fixed_transition":congruent,
            "online":online,"intervals":evidence,"splits":failures}

def simulate(trans,outs,encoder,delta,centers):
    todo=deque(enumerate(encoder))
    visited=set()
    while todo:
        s,k=todo.popleft()
        if (s,k) in visited:
            continue
        visited.add((s,k))
        for a,(tr,out) in enumerate(zip(trans,outs)):
            assert abs(F(out[s])-centers[k][a])<=r
            todo.append((tr[s],delta[k][a]))
    return sorted(visited)

def profile(trans,outs):
    n=len(trans[0])
    graph=signature(trans,outs)
    parts={"".join(str(v) for v in c):partition_check(trans,outs,c,graph) for c in partitions(n)}
    chi=min(row["color_count"] for row in parts.values() if row["proper_full_trace_color"])
    fixed=min(row["color_count"] for row in parts.values() if row["online"])
    assert chi<=fixed
    return graph,parts,chi,fixed

def example(scale):
    trans=[(2,1,0)]
    outs=[(0,scale,2*scale)]
    graph,parts,chi,fixed=profile(trans,outs)
    assert graph=={(0,2)} and (chi,fixed)==(2,3)
    assert {k for k,v in parts.items() if v["proper_full_trace_color"]}=={"001","011","012"}
    assert {k for k,v in parts.items() if v["online"]}=={"012"}
    assert {k for k,v in parts.items() if not v["fixed_transition"]}=={"001","011"}
    assert {k for k,v in parts.items() if not v["all_first_intervals_nonempty"]}=={"000","010"}
    reps=[[scale/2],[3*scale/2]]
    free=simulate(trans,outs,[0,0,1],[[1],[0]],reps)
    assert free==[(0,0),(1,0),(1,1),(2,1)]
    return {"scale":str(scale),"chi":chi,"min_quotient":fixed,"partitions":parts,
            "all_pairs":{"%d:%d"%(i,j):paired_orbit(trans,outs,i,j)
                         for i,j in combinations(range(3),2)},
            "non_quotient":{"centers":[str(z[0]) for z in reps],
                 "reachable_state_tag":free,"worst_error":str(scale/2)}}

def self_loops():
    vertices=tuple(range(4))
    pairs=list(combinations(vertices,2))
    checks=0
    for subset in product((False,True),repeat=len(pairs)):
        edges={e for e,present in zip(pairs,subset) if present}
        outs=[tuple(0 if x==u else 2 if x==v else 1 for x in vertices)
              for u,v in sorted(edges)] or [(1,1,1,1)]
        trans=[vertices]*len(outs)
        actual,rows,chi,fixed=profile(trans,outs)
        assert actual==edges and chi==fixed
        for c in partitions(4):
            row=rows["".join(str(v) for v in c)]
            assert row["online"]==all(c[i]!=c[j] for i,j in edges)
            assert row["fixed_transition"]
            checks+=1
    assert checks==64*15
    return {"graphs":64,"partitions_per_graph":15,"agreement_checks":checks}

def minimality_check():
    counts={}
    for n in (1,2,3):
        total=0
        for transition in product(range(n),repeat=n):
            for y in product((0,1,2),repeat=n):
                graph,rows,chi,fixed=profile([transition],[y])
                if n<=2:
                    assert chi==fixed
                # Feasibility of all congruences was checked independently by simulation.
                total+=1
        assert total==n**n*3**n
        counts[n]=total
    return counts

def run():
    assert sha256((ROOT/"prediction.json").read_bytes()).hexdigest()==FROZEN
    assert (ROOT/"PRIOR.sha256").read_text()==FROZEN+"  prediction.json\n"
    return {"prior":FROZEN,"example":example(F(1)),"strict_example":example(F(3,4)),
            "self_loop":self_loops(),"finite_unary_machine_counts":minimality_check()}

if __name__=="__main__":
    result=run()
    payload=(json.dumps(result,sort_keys=True,indent=2)+"\n").encode()
    if sys.argv[1:]==["--emit"]:
        sys.stdout.buffer.write(payload)
    else:
        assert not sys.argv[1:]
        assert (ROOT/"observed.json").read_bytes()==payload
        print("PASS: exact interval/transition check; full-word chi=2, quotient=3; two-tag emulator")
        print("PASS: 64 self-loop graphs x 15 partitions; unary controls 3 + 36 + 729")
