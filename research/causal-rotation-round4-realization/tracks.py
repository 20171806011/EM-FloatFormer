"""Exact public quotient traces and stationary time-track gluing.
Instances are exploratory finite calibrations, not a new holdout.
No package outside Python's standard library is needed.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json

# horizon, cos, sin, input alphabet, noise, tolerance
cases = {
    "Rplus": (4,F(4,5),F(3,5),(F(0),F(1)),F(35,1000),F(16,1000)),
    "Rminus": (4,F(-4,5),F(-3,5),(F(0),F(1)),F(35,1000),F(16,1000)),
    "original": (4,F(3,5),F(4,5),(F(0),F(1)),F(85,1000),F(75,1000)),
    "negated": (4,F(-3,5),F(-4,5),(F(0),F(1)),F(85,1000),F(75,1000)),
    "prior": (3,F(3,5),F(4,5),(F(0),F(1)),F(1,10),F(1,20)),
}

def tilted(spec):
    """Accumulate exact terminal-frame prefix contributions.
    A common suffix cancels, leaving prefix differences unchanged."""
    T,c,s,U,noise,tol = spec
    assert c*c+s*s==1 and noise>=0 and tol>=0
    v=[(F(1,T),F(0))]
    for _ in range(T-1):
        x,y=v[-1]; v.append((c*x-s*y,s*x+c*y))
    pts=(((F(0),F(0)),),)
    for a,b in reversed(v):
        pts+=(tuple((x+a*u,y+b*u) for x,y in pts[-1] for u in U),)
    return pts

def relation(spec):
    T,c,s,U,noise,tol=spec
    def fails(p,r):
        return sum(1<<(2*q+a) for q,a in product(range(2), repeat=2)
                   if abs(p[q]-r[q])>2*tol and abs(p[a]-r[a])<=2*noise)
    return [tuple(tuple(fails(p,r) for p in pts) for r in pts) for pts in tilted(spec)]

def choose(b):
    """Premise: all bad pairs already OR'd together. Return (probe_x,probe_y)."""
    if b&3==3 or b&12==12:
        return None
    return (int(bool(b&1)),int(bool(b&4)))

def public_traces(spec,W):
    """Canonical right-congruences of a time-layered prefix tree.
    A layer is the list of its nonempty cells (sets of word indices).
    arcs[t][m][u] is determined by those partitions, never guessed first.
    """
    T,_,_,U,_,_=spec
    bad=relation(spec)
    n=len(U)

    @lru_cache(None)
    def blocked(t,mask):
        if mask==0: return 0
        one=mask&-mask; i=one.bit_length()-1
        rest=mask^one; b=blocked(t,rest)
        while rest:
            z=rest&-rest
            b|=bad[t][i][z.bit_length()-1]; rest^=z
        return b

    def visit(layers,arcs):
        t=len(arcs)
        if t==T:
            yield layers,arcs,tuple(choose(blocked(T,m)) for m in layers[T])
            return
        units=tuple(sum(1<<(n*i+u) for i in range(n**t) if m>>i&1)
                    for m in layers[t] for u in range(n))
        def part(r,masks,ids):
            if r==len(units):
                row=tuple(ids[k:k+n] for k in range(0,len(ids),n))
                yield from visit(layers+(masks,),arcs+(row,))
                return
            for a in range(min(len(masks)+1,W)):
                arr=list(masks)
                if a==len(arr): arr.append(0)
                arr[a]|=units[r]
                if choose(blocked(t+1,arr[a])) is not None:
                    yield from part(r+1,tuple(arr),ids+(a,))
        yield from part(0,(),())
    yield from visit(((1,),),())

def graph(layers,arcs):
    dates=[]; bases=[]; rows=[]
    for t,layer in enumerate(layers):
        bases.append(len(dates)); dates.extend([t]*len(layer))
    for t,layer in enumerate(layers):
        for j in range(len(layer)):
            rows.append(tuple(bases[t+1]+w for w in arcs[t][j]) if t<len(arcs) else ())
    return tuple(dates),tuple(rows),tuple(bases)

def single_fold(x,y,rows):
    """Exact test for forcing only two typed vertices onto a common track."""
    level={(x,y)}
    while level:
        if len(level)!=len({i for i,j in level}) or len(level)!=len({j for i,j in level}):
            return False
        level={(a,b) for i,j in level for a,b in zip(rows[i],rows[j])}
    return True

def relaxation(dt,rows):
    N=len(dt)
    edges=[tuple(y for y in range(x+1,N) if dt[x]!=dt[y] and single_fold(x,y,rows))
           for x in range(N)]
    mates={}
    def aug(x,touched):
        for y in edges[x]:
            if y not in touched:
                touched.add(y)
                if y not in mates or aug(mates[y],touched):
                    mates[y]=x; return True
        return False
    return N-sum(aug(x,set()) for x in range(N))

def tracks(dt,rows,W):
    """Least equivalence closed under common letters and the desired merges.
    Reject any collision of two different vertices on one date."""
    N=len(dt)
    def close(parent,x,y):
        parent=list(parent); todo=[(x,y)]
        while todo:
            x,y=todo.pop()
            i,j=parent[x],parent[y]
            if i==j:continue
            A=[k for k in range(N) if parent[k]==i]
            B=[k for k in range(N) if parent[k]==j]
            if {dt[k] for k in A} & {dt[k] for k in B}:return None
            for a in A:
                for b in B:
                    todo.extend(zip(rows[a],rows[b]))
            for h in A+B: parent[h]=min(i,j)
        return tuple(parent)
    def solve(t,par):
        if t==N:
            names=sorted(set(par))
            return tuple(names.index(i) for i in par)
        if par[t]<t:return solve(t+1,par)
        occ=sorted(set(par[:t]))
        for prev in occ:
            same=close(par,t,prev)
            if same is not None:
                z=solve(t+1,same)
                if z is not None:return z
        if len(occ)<W:return solve(t+1,par)
        return None
    return solve(0,tuple(range(N)))

def as_table(trace,colors=None):
    layers,arcs,sensors=trace
    dt,rows,bases=graph(layers,arcs)
    W=max(map(len,layers)) if colors is None else 1+max(colors)
    ids=[[j if colors is None else colors[bases[t]+j] for j in range(len(layer))]
         for t,layer in enumerate(layers)]
    ns=len(arcs) if colors is None else 1
    u=len(rows[0]); tables=[[None]*W for _ in range(ns)]
    for t,lev in enumerate(arcs):
        for j,v in enumerate(lev):
            row=tuple(ids[t+1][k] for k in v)
            i=t if colors is None else 0
            z=ids[t][j]
            assert tables[i][z] in (None,row)
            tables[i][z]=row
    return {"initial":ids[0][0],"clock":"public" if colors is None else "stationary",
            "tables":[[r if r is not None else (0,)*u for r in A] for A in tables],
            "layers":ids,"peak":max(map(len,ids)),"union":len({i for A in ids for i in A}),
            "terminal_probes":{str(i):a for i,a in zip(ids[-1],sensors)}}

def explore(spec,cap=4):
    pub=aut=None; results={}
    for w in range(1,cap+1):
        census=Counter(); sample=None
        for tr in public_traces(spec,w):
            if pub is None:pub=as_table(tr)
            dt,rows,_=graph(*tr[:2])
            bound=relaxation(dt,rows)
            code=tracks(dt,rows,w) if bound<=w else None
            census[f"relax={bound},fit={int(code is not None)}"]+=1
            if bound<=w and code is None and sample is None:sample=as_table(tr)
            if code is not None and aut is None:aut=as_table(tr,code)
            if aut is not None and w==cap:break
        results[str(w)]={"traces":dict(census),"singleton_false_positive":sample,
                         "count_scope":"first fit" if aut is not None and w==cap else "exhaustive"}
        if aut is not None:break
    assert pub and aut
    return {"by_cap":results,"public":pub,"stationary":aut}


def single_example():
    spec=cases["Rplus"]
    samples=[]
    for tr in public_traces(spec,3):
        dt,rows,_=graph(*tr[:2])
        if len(dt)!=10 or rows[:5]!=((1,1),(2,3),(4,4),(5,6),(7,8)):continue
        if rows[5] not in ((8,7),(9,7)) or rows[6]!=(9,9):continue
        edges=[(x,y) for x in range(len(dt)) for y in range(x+1,len(dt))
               if dt[x]!=dt[y] and single_fold(x,y,rows)]
        W,c=next((w,z) for w in [3,4] if (z:=tracks(dt,rows,w)) is not None)
        # Independent check by plain synchronized lookup constraints,
        # with no relation-closure search and no maximal-matching pruning.
        from itertools import permutations
        counts=[]
        for w in [3,4]:
            injective=[list(permutations(range(w),len(l))) for l in tr[0]]
            # Fix the names of date 3 by global permutation.
            injective[3]=[(0,1,2)]
            seen=passed=0
            for assignment in product(*injective):
                seen+=1
                color=sum(assignment,())
                required={}
                ok=True
                for v,pair in enumerate(rows):
                    if not pair: continue
                    r=tuple(color[y] for y in pair)
                    if required.setdefault(color[v],r)!=r:ok=False;break
                passed+=int(ok)
            counts.append([w,seen,passed])
        assert next(w for w,_,n in counts if n)>0 and W==next(w for w,_,n in counts if n)
        samples.append(dict(rows=rows,dates=dt,edges=edges,matching_lower=relaxation(dt,rows),
                            width=W,colors=c,counts=counts,public=as_table(tr),aut=as_table(tr,c)))
    assert len(samples)==2
    A,B=samples
    assert A["dates"]==B["dates"] and A["edges"]==B["edges"]
    assert [A["width"],B["width"]]==[3,4] and A["matching_lower"]==B["matching_lower"]==3
    assert A["public"]["terminal_probes"]==B["public"]["terminal_probes"]
    assert all((i,j) in B["edges"] for i in range(10) for j in range(i+1,10)
               if A["colors"][i]==A["colors"][j])
    return samples

if __name__=="__main__":
    out={}
    for name,spec in cases.items():
        out[name]=explore(spec)
    out["two_traces"]=single_example()
    print(json.dumps(out,sort_keys=True,indent=2))
