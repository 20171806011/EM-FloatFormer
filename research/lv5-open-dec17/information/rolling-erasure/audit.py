#!/usr/bin/env python3
from itertools import product, combinations
from collections import defaultdict
from json import dumps

def windows(t,L):
    return list(range(max(1,t-L+1),t+1))

def deadline(i,L,C):
    return max((a for a in C if i<=a<i+L),default=0)

def groups(t,L,C):
    g=defaultdict(list)
    for i in range(1,t+1):
        d=deadline(i,L,C)
        if d>=t: g[d].append(i)
    return g

def add(S,x,i,L,Q,r):
    return tuple((S[j]+x*pow((i-1)%L,j,Q))%Q for j in range(r))

def trace(xs,L,Q,r,C):
    state={}
    lengths={}
    positions=defaultdict(list)
    for i,x in enumerate(xs,start=1):
        for v in list(state):
            if v<i:
                del state[v]
                del lengths[v]
                del positions[v]
        v=deadline(i,L,C)
        if v:
            k=lengths.get(v,0)
            lengths[v]=k+1
            positions[v].append(i)
            old=state.get(v,())
            if k<r and k+1<r:
                state[v]=old+(x,)
            elif k<r:
                S=(0,)*r
                for j,xx in zip(positions[v],old+(x,)):
                    S=add(S,xx,j,L,Q,r)
                state[v]=S
            else:
                state[v]=add(old,x,i,L,Q,r)
        gs=groups(i,L,C)
        assert {v:len(s) for v,s in state.items()}=={v:min(r,len(js)) for v,js in gs.items()}
        yield tuple(sorted(state.items()))

def restore(t,state,xs,L,Q,r,C,erased):
    side={i:xs[i-1] for i in windows(t,L) if i not in erased}
    out=side.copy()
    for v,S in state:
        js=groups(t,L,C)[v]
        if len(js)<r:
            out.update(zip(js,S))
            continue
        missing=[i for i in js if i not in side]
        residual=S
        for i in js:
            if i in side: residual=add(residual,-side[i],i,L,Q,r)
        options=[]
        for w in product(range(Q),repeat=len(missing)):
            cur=(0,)*r
            for j,x in zip(missing,w): cur=add(cur,x,j,L,Q,r)
            if cur==residual: options.append(w)
        assert len(options)==1
        out.update(zip(missing,options[0]))
    return tuple(out[i] for i in windows(t,L))

def test(L,Q,r,C):
    horizon=max(C)
    trials=0
    for word in product(range(Q),repeat=horizon):
        for t,state in enumerate(trace(word,L,Q,r,C),start=1):
            if t not in C: continue
            for n in range(min(r,len(windows(t,L)))+1):
                for erasure in combinations(windows(t,L),n):
                    assert restore(t,state,word,L,Q,r,C,erasure)==tuple(word[i-1] for i in windows(t,L))
                    trials+=1
    cubes=0
    widths=[]
    for t in range(1,horizon+1):
        pick=sum((js[:r] for js in groups(t,L,C).values()),[])
        reachable=set()
        for values in product(range(Q),repeat=len(pick)):
            word=[0]*t
            for i,x in zip(pick,values): word[i-1]=x
            S=list(trace(word,L,Q,r,C))[-1]
            reachable.add(S)
            cubes+=1
        assert len(reachable)==Q**len(pick)
        widths.append(len(pick))
    return {"latest_window_restorations":trials,"designated_cube_inputs":cubes,"exact_widths":widths}

if __name__=="__main__":
    # Same stored block parity and same new input, different next erased value.
    x,z=(0,0,0),(1,1,0)
    assert sum(x[:2])%2==sum(z[:2])%2 and x[2]==z[2] and x[1]!=z[1]
    result={"irregular_3_over_GF3":test(3,3,1,(2,3,6)),
        "period_2_rolling_4_over_GF5":test(4,5,2,(2,4)),
        "every_tick_3_over_GF3":test(3,3,1,(1,2,3,4,5,6)),
        "parity_update_collision":[list(x),list(z)]}
    assert result["period_2_rolling_4_over_GF5"]["exact_widths"]==[1,2,2,2]  # Both early positions survive the terminal alarm at 4.
    # Period 2, window 4, one erasure: full width in interior is 2, not 1 or 4.
    C=tuple(range(2,13,2))
    p=[sum(min(1,len(g)) for g in groups(t,4,C).values()) for t in range(4,11)]
    assert p==[2]*7
    result["period_2_window_4_one_erasure_interior_widths"]=p
    print(dumps(result,indent=2))
