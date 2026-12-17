#!/usr/bin/env python3
"""Post-hoc C tolerance supplement. Explicit transition tables and state-pair BFS."""
import sys,os,resource
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
cap=min([2_999_984_128]+[x for x in resource.getrlimit(resource.RLIMIT_AS)
                         if x!=resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS,(cap,cap))
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
assert len(os.sched_getaffinity(0))==1

from collections import deque
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
FROZEN="49cbc79407fda3fcd12ebf291efb50934e3f9d30468f39c6ad2c0a460a623c4e"
def machine(N,m):
    """Two actions: rotate and merge. Each row is (next state, old-state emission)."""
    n=N-m+1
    assert 2<=n<=N
    P=[0]*n+list(range(1,m))
    assert len(P)==N and len(set(P))==m
    table=[]
    for i in range(N):
        if i<n:
            a=((i+1)%n,1)
            b=(0 if i==n-1 else i,0 if i==0 else 2 if i==n-1 else 1)
        else:
            a=b=(i,1)
        table.append((a,b))
    return P,table

def edges(P,table,pair):
    i,j=pair
    for act in range(2):
        (u,x),(v,y)=table[i][act],table[j][act]
        gap=abs(x-y)
        # Simultaneous no-boundary variant: (0,3,6) and threshold 4.
        assert (gap>1)==(3*gap>4) and 3*gap!=4
        if gap>1 or P[u]!=P[v]:
            yield act,None
        elif u!=v:
            yield act,(u,v) if u<v else (v,u)

def reverse_bfs(P,table):
    """No distance formula, no special labeling, all usable letters are considered."""
    rev={(i,j):[] for i,j in combinations(range(len(P)),2) if P[i]==P[j]}
    dist={}
    todo=deque()
    for src in rev:
        for _,dst in edges(P,table,src):
            if dst is None:
                if src not in dist:
                    dist[src]=1
                    todo.append(src)
            else:
                rev[dst].append(src)
    while todo:
        at=todo.popleft()
        for parent in rev[at]:
            if parent not in dist:
                dist[parent]=dist[at]+1
                todo.append(parent)
    return dist,len(rev)

def predicted(n,i,j):
    assert 0<=i<j<n
    d=j-i
    if 2*d==n:
        return n*(n-1)//2-i
    if 2*d>n:
        i,d=j,n-d
    return n*d-i

def follow_witness(P,table,origin,dist):
    cur=origin
    trace=[]
    while True:
        decrease=[(a,nxt) for a,nxt in edges(P,table,cur)
                  if (0 if nxt is None else dist[nxt])==dist[cur]-1]
        assert decrease
        a,nxt=decrease[0]
        score=tuple(table[q][a][1] for q in cur)
        trace.append([cur,"ab"[a],score,abs(score[0]-score[1])])
        if nxt is None:
            break
        cur=nxt
    assert len(trace)==dist[origin]
    assert all(t[-1]<=1 for t in trace[:-1]) and trace[-1][-1]>1
    return trace

def run_bfs():
    checks=plain=total=0
    sample,dist_hash={},{}
    for N in range(2,65):
        for m in range(1,N):
            n=N-m+1
            P,table=machine(N,m)
            d,capacity=reverse_bfs(P,table)
            assert len(d)==capacity==n*(n-1)//2
            assert set(d.values())==set(range(1,capacity+1))
            assert d[(0,n//2)]==capacity
            for pair,v in d.items():
                assert v==predicted(n,*pair)
            checks+=1
            total+=capacity
            if m==1:
                plain+=capacity
                lines=";".join("%d,%d:%d"%(i,j,d[i,j]) for i,j in sorted(d))
                dist_hash[n]=sha256(lines.encode()).hexdigest()
                path=follow_witness(P,table,(0,n//2),d)
                word="".join(t[1] for t in path)
                r=n//2
                expected=("a"*(n-1)+"b")*r if n%2 else (
                    "a"*(r-1)+"b"+("a"*(n-1)+"b")*(r-1))
                assert word==expected
                if n in (2,3,4,5,6,64):
                    sample[n]={"max":capacity,"shortest_word":word,
                               "path":path if n<=6 else [path[0],path[-1]]}
    assert (checks,plain,total)==(2016,43680,720720)
    return {"padded_N_m_pairs":checks,"unpadded_unordered_pairs":plain,
            "padded_unordered_pairs_including_m1":total,"samples":sample,
            "unpadded_bfs_distance_sha256":dist_hash}

def independent_cycle_product():
    out={}
    for r in range(2,17):
        s=r+1
        i=j=0
        visited=set()
        while (i,j) not in visited:
            visited.add((i,j))
            u=0 if i==r-1 else 1
            v=2 if j==s-1 else 1
            if abs(u-v)>1:
                break
            i,j=(i+1)%r,(j+1)%s
        assert (i,j)==(r-1,s-1) and len(visited)==r*s
        out[f"{r}x{s}"]=len(visited)
    return out

def retained_handle():
    results={}
    for order in ("AB","BA"):
        root=(0,0)
        slot=[None]
        retained=[]
        immediate=[]
        for q in order:
            slot[0]=(q,1)
            retained.append(slot)
            immediate.append(slot[0])
            assert root==(0,0) and slot[0]==(q,1)
        later=[slot[0] for slot in retained]
        assert immediate==[(q,1) for q in order]
        assert later[0]!=immediate[0] and later[1]==immediate[1]
        results[order]={"root":root,"at_handoff":immediate,"later":later}
    return results

def three_call():
    def transcript(word):
        return tuple(int(word[:i+1]=="ABA") for i in range(len(word)))
    clean=0
    for n in range(3):
        for letters in product("AB",repeat=n):
            assert not any(transcript("".join(letters)))
            clean+=1
    bad=["".join(w) for w in product("AB",repeat=3) if any(transcript("".join(w)))]
    assert bad==["ABA"] and clean==7
    return {"clean_histories_including_empty":clean,"faulty_triples":bad}

def main():
    if sys.argv[1:] not in ([],["--emit"]):
        raise SystemExit("usage: python3 -I -B -S tolerance.py [--emit]")
    data={"scope":"post-hoc supplement; not part of the original matrix",
          "prior_sha256":FROZEN,"bfs":run_bfs(),"separate_cycles":independent_cycle_product(),
          "retained":retained_handle(),"longer_history":three_call()}
    ref=(ROOT/"supplement_prediction.json").read_bytes()
    assert sha256(ref).hexdigest()==FROZEN
    assert (ROOT/"SUPPLEMENT_PRIOR.sha256").read_text()==FROZEN+"  supplement_prediction.json\n"
    q=json.loads(ref)["finite_checks"]
    assert q["distinct_unpadded_pairs"]==data["bfs"]["unpadded_unordered_pairs"]
    assert q["padded_pairs_N_m"]==data["bfs"]["padded_N_m_pairs"]
    assert q["within_fibre_pairs_across_all_padded"]==data["bfs"]["padded_unordered_pairs_including_m1"]
    assert q["separate_examples"]==len(data["separate_cycles"])
    encoded=(json.dumps(data,sort_keys=True,indent=2)+"\n").encode()
    if sys.argv[1:]:
        sys.stdout.buffer.write(encoded)
        return
    assert (ROOT/"tolerance_observed.json").read_bytes()==encoded
    names={"README.md","tolerance.py","supplement_prediction.json","SUPPLEMENT_PRIOR.sha256",
           "tolerance_observed.json"}
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        digest,name=line.split("  ",1)
        assert name in names
        names.remove(name)
        assert sha256((ROOT/name).read_bytes()).hexdigest()==digest
    assert not names
    print("PASS: 5/5 payload hashes, byte-identical tolerance_observed.json")
    print("2016 N,m systems; 43680 unpadded and 720720 including padded pairs; 15 disjoint cycles")
    print("N=3 shortest tolerated witness:",data["bfs"]["samples"][3])
    print("N=64 maximum:",data["bfs"]["samples"][64]["max"])

if __name__=="__main__":
    main()

