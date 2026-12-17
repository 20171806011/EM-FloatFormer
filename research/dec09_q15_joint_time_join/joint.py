#!/usr/bin/env python3
"""Rational, constructive time compatibility only; no waveform or truth adjudication."""
import json
import sys
from fractions import Fraction as Q

def iv(a,b):
    a,b=Q(a),Q(b)
    if a>b: raise ValueError('reversed interval')
    return a,b

def normalize(doc):
    m,M=iv(*doc['relative_rate'])
    if m<=0: raise ValueError('the clock slope must stay positive')
    anchors=[(*iv(*a['record']),*iv(*a['truth'])) for a in doc['anchors']]
    E=[iv(*e['truth_interval']) for e in doc['events']]
    W=[(*iv(*w['window']),w['required']) for w in doc['windows']]
    for xs in (W,E):
        if any(xs[i][1]>=xs[i+1][0] for i in range(len(xs)-1)):
            raise ValueError('windows and events separately require strict separation/order')
    if not anchors or not W: raise ValueError('qualify at least one anchor and one window')
    if any(type(w[2]) is not bool for w in W): raise ValueError('required is Boolean')
    return m,M,anchors,W,E

def merge(xs):
    ans=[]
    for a,b in sorted(xs):
        if a>b: continue
        if ans and ans[-1][1]>=a:
            ans[-1]=(ans[-1][0], max(ans[-1][1],b))
        else:
            ans.append((a,b))
    return ans

def clamp(a,b,lo,hi):
    return (max(a,lo) if lo is not None else a,min(b,hi) if hi is not None else b)

def actions(anchors,W):
    # Anchor clips first at a tied knot; then a window's start before
    # its own end (only a point window has this tie). Different windows
    # cannot share a knot in the strictly-separated model.
    ops=[]
    for a,b,l,u in anchors:
        ops += [(a,0,'upper',u),(b,0,'lower',l)]
    for i,(a,b,_) in enumerate(W):
        ops += [(a,1,'start',i),(b,2,'end',i)]
    return sorted(ops)

def edges(state,action,W,E,forced):
    _,_,kind,x=action
    p,count,active=state
    if kind=='upper':
        yield state,None,x
    elif kind=='lower':
        yield state,x,None
    elif kind=='start':
        assert active==-2
        if not W[x][2] and (x not in forced or forced[x] is None):
            yield (p,count,-1),None,None
        for j in range(p+1,len(E)):
            if x not in forced or forced[x]==j:
                yield (j,count+1,j),None,E[j][1]
    else:
        assert active>=-1
        yield (p,count,-2), E[active][0] if active>=0 else None,None

def solve(m,M,anchors,W,E,forced=None,witness=True):
    forced={} if forced is None else forced
    ops=actions(anchors,W)
    t0=ops[0][0]
    a,b,l,u=anchors[0]
    init=(l+min(m*(t0-b),M*(t0-b)),u+max(m*(t0-a),M*(t0-a)))
    states={(-1,0,-2):[init]}
    t=t0
    snapshots=[]
    cap=2*len(anchors)+2*len(W)*len(E)+2
    peak=1
    for op in ops:
        nxt=op[0]
        gap=nxt-t
        if witness: snapshots.append((states,t,op))
        new={}
        for st,ranges in states.items():
            for ns,lo,hi in edges(st,op,W,E,forced):
                for a,b in ranges:
                    a,b=clamp(a+m*gap,b+M*gap,lo,hi)
                    if a<=b:
                        new.setdefault(ns,[]).append((a,b))
        states={st:merge(ranges) for st,ranges in new.items()}
        if not states:
            return None
        peak=max(peak,max(map(len,states.values())))
        assert peak<=cap
        t=nxt
    st=max(sorted(states),key=lambda s:s[1])
    count=st[1]
    if not witness: return count
    y=states[st][0][0]
    links=[None]*len(W)
    path={t:y}
    for old,tp,op in reversed(snapshots):
        gap=op[0]-tp
        if op[2]=='start' and st[2]>=0:
            links[op[3]]=st[2]
        choices=[]
        for p,ranges in old.items():
            for ns,lo,hi in edges(p,op,W,E,forced):
                if ns==st and (lo is None or lo<=y) and (hi is None or y<=hi):
                    for a,b in ranges:
                        lo0,hi0=clamp(a,b,y-M*gap,y-m*gap)
                        if lo0<=hi0:
                            choices.append((p,lo0))
        assert choices,'backpointer not realized'
        st,y=choices[0]
        path[tp]=y
    knots=sorted(path.items())
    hits=[]
    for i,j in enumerate(links):
        if j is None: continue
        a,b,_=W[i]
        ev=max(path[a],E[j][0])
        sub=[(t,y) for t,y in knots if a<=t<=b]
        x0=next((t for t,y in sub if y==ev),None)
        if x0 is None:
            (a0,ya),(b0,yb)=next((v1,v2) for v1,v2 in zip(sub,sub[1:]) if v1[1]<ev<v2[1])
            x0=a0+(b0-a0)*(ev-ya)/(yb-ya)
        hits.append((i,j,x0,ev))
    check_witness(m,M,anchors,W,E,forced,knots,links,hits)
    return {'count':count,'assignment':links,'clock_knots':knots,
            'hit_times':hits,'peak_components_per_state':peak}

def eval_clock(knots,x):
    for a,y in knots:
        if a==x: return y
    for (a,y),(b,z) in zip(knots,knots[1:]):
        if a<x<b:
            return y+(z-y)*(x-a)/(b-a)
    raise ValueError('target outside witness domain')

def check_witness(m,M,anchors,W,E,forced,knots,assignment,hits):
    assert [a for a,y in knots]==sorted({op[0] for op in actions(anchors,W)})
    assert all(m*(b-a)<=z-y<=M*(b-a) for (a,y),(b,z) in zip(knots,knots[1:]))
    for a,b,l,u in anchors:
        assert max(l,eval_clock(knots,a))<=min(u,eval_clock(knots,b))
    assert len(assignment)==len(W) and all(j is not None or not w[2] for j,w in zip(assignment,W))
    assert all(assignment[i]==j for i,j in forced.items())
    ids=[j for j in assignment if j is not None]
    assert ids==sorted(set(ids)) and all(0<=j<len(E) for j in ids)
    by_win={i:(j,x,y) for i,j,x,y in hits}
    assert len(hits)==len(by_win)==len(ids)
    assert sorted(by_win)==[i for i,j in enumerate(assignment) if j is not None]
    for i,(j,x,y) in by_win.items():
        assert assignment[i]==j and W[i][0]<=x<=W[i][1]
        assert E[j][0]<=y<=E[j][1] and eval_clock(knots,x)==y

def support(m,M,anchors,W,E,only_maximum=False):
    opt=solve(m,M,anchors,W,E,witness=False)
    if opt is None: return None
    out=[]
    for i,(_,_,required) in enumerate(W):
        values=list(range(len(E)))+([] if required else [None])
        row=[]
        for j in values:
            obj=solve(m,M,anchors,W,E,{i:j},witness=False)
            if obj is not None and (not only_maximum or obj==opt):
                row.append(j)
        out.append(row)
    return out

def run(doc):
    if doc.get('clock_and_receipts_eligible') is not True:
        return {'status':'blocked_unverified_clock_or_receipt'}
    panel=normalize(doc)
    ans=solve(*panel)
    if ans is None:
        return {'status':'no_common_time_join'}
    names=[e.get('event_id',str(i)) for i,e in enumerate(doc['events'])]
    if len(names)!=len(set(names)): raise ValueError('duplicate event ID')
    label=lambda j: None if j is None else names[j]
    ans['joint_support']=[[label(j) for j in js] for js in support(*panel)]
    ans['assignment']=[label(j) for j in ans['assignment']]
    ans['hit_times']=[{'window_index':i,'event_id':label(j),'record_time':x,'truth_time':y}
                      for i,j,x,y in ans['hit_times']]
    ans['status']='compatible_time_join_not_event_truth'
    return ans

if __name__=='__main__':
    if len(sys.argv)!=2: raise SystemExit('usage: joint.py receipt.json')
    with open(sys.argv[1],encoding='utf-8') as f:
        print(json.dumps(run(json.load(f)),indent=2,sort_keys=True,default=str))
