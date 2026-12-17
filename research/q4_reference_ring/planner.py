"""Exact modular phase replay/reference planner. Not an instrument authenticator."""
import argparse
from functools import lru_cache
from itertools import combinations
import json

def cdist(a,b,p):
    d=(a-b)%p
    return min(d,p-d)

def arc(n,a,b):
    assert 0<=a<n and 0<=b<n and a!=b
    return tuple((a+i)%n for i in range((b-a)%n))

def seal_states(archive,p):
    n=len(archive); K=len(archive[0])
    assert n>=3 and p>=2 and K>=1
    assert all(len(r)==K and all(isinstance(x,int) and 0<=x<p for x in r) for r in archive)
    S=tuple(sum(r[k] for r in archive)%p for k in range(K))
    out={}
    for e in (range(n) if any(S) else [-1]):
        inc=[tuple((x-S[k]*(i==e))%p for k,x in enumerate(r)) for i,r in enumerate(archive)]
        pot=[(0,)*K]
        for r in inc:
            pot.append(tuple((a+b)%p for a,b in zip(pot[-1],r)))
        assert pot.pop()==(0,)*K
        out[e]=pot
    return S,out

def target_of(x,p,spec):
    if spec["kind"]=="all_differences":
        return tuple(tuple((a-b)%p for a,b in zip(v,x[0])) for v in x[1:])
    assert spec["kind"]=="contrast"
    a,b=spec["a"],spec["b"]; c=spec["coeff"]
    assert len(c)==len(x[0])
    return sum(w*(y-z) for w,y,z in zip(c,x[b],x[a]))%p

def outcomes(report,world,p):
    return (world[report["b"]][report["tone"]]-world[report["a"]][report["tone"]])%p

def radius(R):
    return R["eta_ticks"]

def preread(spec):
    p=spec["modulus"]; old=spec["archive"]; n=len(old)
    S,worlds=seal_states(old,p)
    jobs={int(e):target_of(x,p,spec["target"]) for e,x in worlds.items()}
    ids={R["id"] for R in spec["menu"]}
    assert len(ids)==len(spec["menu"])
    legal=[R for R in spec["menu"] if R.get("authenticated") is True and
                              R.get("session")==spec["target_session"] and R.get("acquisition")=="fresh"]
    for R in legal:
        assert R["a"] in range(n) and R["b"] in range(n) and R["a"]!=R["b"]
        assert R["tone"] in range(len(S))
        assert isinstance(R["cost"],int) and R["cost"]>0 and isinstance(radius(R),int) and radius(R)>=0
    response={R["id"]:{e:outcomes(R,w,p) for e,w in worlds.items()} for R in legal}
    informative=[(R["id"],R["cost"],frozenset(e for e in worlds if e in arc(n,R["a"],R["b"])))
                 for R in legal if cdist(S[R["tone"]],0,p)>2*radius(R)]
    @lru_cache(None)
    def tree(active):
        vals={jobs[e] for e in active}
        if len(vals)==1:return 0,{"answer":next(iter(vals))}
        best=None
        for name,cost,A in informative:
            l=active&A; r=active-A
            if not l or not r:continue
            c1,t1=tree(l);c2,t2=tree(r)
            if c1 is None or c2 is None:continue
            total=cost+max(c1,c2)
            if best is None or (total,name)<(best[0],best[1]["first"]):
                yes={response[name][e] for e in l}; no={response[name][e] for e in r}
                assert len(yes)==len(no)==1 and yes!=no
                best=total,{"first":name,"reported_half":[next(iter(yes)),next(iter(no))],"inside":t1,"outside":t2}
        return (None,None) if best is None else best
    active=frozenset(worlds); cost,T=tree(active)
    witness=None
    pairs=[(a,b) for a,b in combinations(worlds,2) if jobs[a]!=jobs[b]]
    COVERS=[sum(1<<i for i,(a,b) in enumerate(pairs) if (a in A)!=(b in A))
            for _,_,A in informative]
    goal=(1<<len(pairs))-1
    union=0
    for x in COVERS:union|=x
    if union!=goal:
        a,b=next(pair for i,pair in enumerate(pairs) if not union&(1<<i))
        witness={"bad_edges":(a,b),"phase_worlds":(worlds[a],worlds[b]),"different_targets":(jobs[a],jobs[b]),
                 "common_report_exists_for_every_allowed_probe":True}
        assert cost is None
    fixed=None
    whole_one=sorted(name for (name,cost,_),ms in zip(informative,COVERS) if cost==1 and ms==goal)
    if not pairs: fixed=(0,())
    elif whole_one: fixed=(1,(whole_one[0],))
    elif union==goal and len(informative)<=22:
        # Exact by a remaining-conflict dynamic program; not a heuristic
        # picking probes that happen to split a particular late receipt.
        @lru_cache(None)
        def cover(need):
            if not need:return 0,()
            pbit=need&-need
            ans=None
            for (name,cost,_),ms in zip(informative,COVERS):
                if not ms&pbit:continue
                h,ch=cover(need&~ms)
                cand=cost+h,tuple(sorted(ch+(name,)))
                if ans is None or cand<ans:ans=cand
            return ans
        fixed=cover(goal)
    adjs={}
    if "actual_returns" in spec:
        by_name={R["id"]:R for R in legal}
        actual=spec["actual_returns"]
        assert set(actual)<=set(by_name)
        for e in worlds:
            if all(cdist(actual[name],response[name][e],p)<=radius(by_name[name]) for name in actual):
                adjs[e]=jobs[e]
    status=("not_yet_read" if "actual_returns" not in spec else
            ("inconsistent_report" if not adjs else "resolved" if len(set(adjs.values()))==1 else "ambiguous"))
    return {"report_status":status,"closure_ticks":S,"world_count":len(worlds),"target_values":[v for v in sorted(set(jobs.values()))],
            "adaptive_cost":cost,"adaptive":T,"fixed":fixed,
            "fixed_skip_large_menu":len(informative)>22 and fixed is None and union==goal,"informative_count":len(informative),
            "untrusted_or_wrong_session_excluded":sorted(R["id"] for R in spec["menu"] if R not in legal),
            "no_plan_witness":witness,"compatible_after_reports":adjs if "actual_returns" in spec else None}

def new_edges(n,f):
    labels=max(1,n//(f+1))
    # f+1 complete rounds plus an extra run of the first colour
    c=list(range(labels))*(f+1) if labels>1 else [0]*n
    c +=[0]*(n-len(c))
    return [(c[i],i) for i in range(labels,n)]

def crosses(S,u,v):
    return bool((S>>u)&1)!=bool((S>>v)&1)

def universal_formula(n,f):
    return n-max(1,n//(f+1))

def ring_failcut(n,f,edges):
    for S in range(1,(1<<n)-1):
        cut=[i for i in range(n) if crosses(S,i,(i+1)%n)]
        if len(cut)<=2*f and not any(crosses(S,u,v) for u,v in edges):return S
    return None

def graph_cover(n,K,archives,already,menu,demands,f):
    """Exact weighted cover for finite declared menu; footprints are grouped.
    Each footprint is a tuple of (tone,chain a,chain b), once per record.
    Each demand is a vector of integer coefficients for one tone in R or T.
    """
    def crossing(A,k,S):
        return any(k==t and crosses(S,u,v) for t,u,v in A)
    missing=[]
    for k,coef in demands:
        assert 0<=k<K and len(coef)==n and sum(coef)==0
        for S in range(1,(1<<n)-1):
            if sum(w for i,w in enumerate(coef) if (S>>i)&1)==0:continue
            if any(crossing(A,k,S) for A in already):continue
            B=tuple(r for r,A in enumerate(archives) if crossing(A,k,S))
            if len(B)<=2*f:missing.append((k,S,B))
    goal=(1<<len(missing))-1
    cov=[sum(1<<i for i,(k,S,_) in enumerate(missing) if crossing(A,k,S)) for _,_,A in menu]
    U=0
    for m in cov:U|=m
    if goal!=U:
        kth=next(z for i,z in enumerate(missing) if not U&(1<<i))
        return {"unresolved_cut":kth}
    @lru_cache(None)
    def solve(U):
        if not U:return 0,()
        bit=U&-U; ans=None
        for (name,w,_),C in zip(menu,cov):
            if C&bit:
                a,b=solve(U&~C); cand=(w+a,tuple(sorted(b+(name,))))
                if ans is None or cand<ans:ans=cand
        return ans
    return {"minimum":solve(goal),"prescore_bad_cuts":len(missing)}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input")
    args=p.parse_args()
    with open(args.input,encoding="utf-8") as f:s=json.load(f)
    print(json.dumps(preread(s),sort_keys=True,indent=2))
