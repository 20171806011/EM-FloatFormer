#!/usr/bin/env python3
"""Direct BFS on two independent, explicit Mealy tables; no sorting or rank in BFS."""
import sys,os,resource
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
limit=min([2_999_984_128]+[a for a in resource.getrlimit(resource.RLIMIT_AS)
                         if a != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS,(limit,limit))
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
from collections import deque,Counter
from itertools import product
from hashlib import sha256
from pathlib import Path
from math import gcd
import json

ROOT=Path(__file__).resolve().parent
PRIOR="7577801a67b84d1f27abbdf6f538ae57050b5d793a4a5423ba7b9122643e3c15"
CONSTRUCTION="f73b02de0653fff1b6abaa4a7e5dfa87812865e7c9c30097bd860295720a72fd"

def tables(p,q):
    assert 2<=q<=p
    # Each row holds next on a, next on b, emission (same for both), projection.
    left=[(x+1 if x<q-1 else 0, x if x<q-1 else (x+1)%p,
           0 if x==p-1 else 1,0) for x in range(p)]
    right=[((y+1)%q,y,2 if y==0 else 1,0) for y in range(q)]
    return left,right

def bfs(left,right):
    def edges(pair):
        x,y=pair
        X,Y=left[x],right[y]
        for letter in (0,1):
            u,v=X[letter],Y[letter]
            gap=abs(X[2]-Y[2])
            assert (gap>1)==(3*gap>4) and 3*gap!=4
            yield None if gap>1 or left[u][3]!=right[v][3] else (u,v)
    origin=(0,0)
    dist={origin:0}
    paths={origin:1}
    queue=deque([origin])
    while queue:
        state=queue.popleft()
        if state is None:
            continue
        for nxt in edges(state):
            cand=dist[state]+1
            if nxt not in dist:
                dist[nxt]=cand
                paths[nxt]=paths[state]
                queue.append(nxt)
            elif cand==dist[nxt]:
                paths[nxt]+=paths[state]
    return dist,paths

def trace(left,right,word,start=(0,0)):
    history=[]
    x,y=start
    for index,c in enumerate(word,1):
        a="ab".index(c)
        u,v=left[x][a],right[y][a]
        gap=abs(left[x][2]-right[y][2])
        reject=gap>1 or left[u][3]!=right[v][3]
        history.append([index,[x,y],c,gap,reject])
        if reject:
            break
        x,y=u,v
    return history

def smallest():
    left,right=tables(2,2)
    assert [t[:2] for t in left]==[(1,0),(0,0)]
    assert [t[:2] for t in right]==[(1,0),(0,1)]
    counts={}
    first=[]
    for k in range(1,5):
        hits=[]
        for word in product("ab",repeat=k):
            w="".join(word)
            if trace(left,right,w)[-1][-1]:
                hits.append(w)
        counts[k]=len(hits)
        first.extend(hits)
    assert first==["abaa","abab"]
    ordered=["00","11","01","10"]
    dists=[]
    for s in ordered:
        start=tuple(map(int,s))
        dists.append(next(k for k in range(1,5) if any(
            trace(left,right,w,start)[-1][-1] for w in product("ab",repeat=k))))
    assert dists==[4,3,2,1]
    hist=Counter()
    for f,g in product(product(range(2),repeat=2),repeat=2):
        for u,v in product(range(2),repeat=2):
            seen=set()
            while (u,v) not in seen:
                seen.add((u,v))
                u,v=f[u],g[v]
            hist[len(seen)]+=1
    assert max(hist)==3 and sum(hist.values())==64
    return {"2x2_start_order":ordered,"shortest_remaining":dists,
            "failing_words_by_length":counts,"first":first,"abaa_trace":trace(left,right,"abaa"),
            "unary_distinct_pairs_histogram":dict(hist)}

def sweep():
    counts=Counter()
    total=0
    cases=0
    summary=sha256()
    examples=[]
    for p in range(2,65):
        for q in range(2,p+1):
            if gcd(p,q)==1:
                continue
            left,right=tables(p,q)
            dist,paths=bfs(left,right)
            assert dist[None]==p*q and paths[None]==2 and len(dist)==p*q+1
            assert set(dist.values())==set(range(p*q+1))
            for x in range(p):
                for y in range(q):
                    rank=p*((min(x,q-1)-y)%q)+x
                    assert dist[x,y]==rank and paths[x,y]==1
                    assert (rank==p*q-1)==(x==p-1 and y==0)
                    if rank<p*q-1:
                        steps=[dist[left[x][a],right[y][a]] for a in range(2)]
                        assert steps.count(rank+1)==1 and min(steps)<=rank
            block="a"*(q-1)+"b"*(p-q+1)
            candidate=block*(q-1)+block[:-1]+"a"
            checked=trace(left,right,candidate)
            assert len(checked)==p*q and checked[-1][-1]
            assert checked[-1][1]==[p-1,0]
            summary.update(f"{p}x{q}=".encode())
            for event in checked:
                summary.update(bytes(event[1]))
            if (p,q) in ((2,2),(6,4),(10,6),(64,2),(64,64)):
                examples.append({"p":p,"q":q,"gcd":gcd(p,q),"shortest":dist[None],
                                 "target":checked[-1][1],"shortest_word_count":paths[None]})
            counts[gcd(p,q)]+=1
            cases+=1
            total+=p*q
    return {"noncoprime_unordered_sizes":cases,"raw_product_pairs":total,
            "gcd_histogram":dict(counts),"witness_path_digest":summary.hexdigest(),"examples":examples}

def check():
    for name,h,manifest in (("prediction.json",PRIOR,"PRIOR.sha256"),
                            ("construction.json",CONSTRUCTION,"CONSTRUCTION.sha256")):
        assert sha256((ROOT/name).read_bytes()).hexdigest()==h
        assert (ROOT/manifest).read_text()==h+"  "+name+"\n"
    obj={"prior":PRIOR,"derivation":CONSTRUCTION,"small":smallest(),"bfs":sweep()}
    payload=(json.dumps(obj,indent=2,sort_keys=True)+"\n").encode()
    if sys.argv[1:]==["--emit"]:
        sys.stdout.buffer.write(payload)
        return
    assert not sys.argv[1:]
    assert (ROOT/"observed.json").read_bytes()==payload
    print("PASS: byte-identical exact result; 2x2 shortest words abaa, abab")
    print(obj["bfs"]["noncoprime_unordered_sizes"],"non-coprime sizes;",
          obj["bfs"]["raw_product_pairs"],"ordered product states")

if __name__=="__main__":
    check()
