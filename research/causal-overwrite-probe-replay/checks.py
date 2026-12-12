"""Independent integer checks. Bits of X are physical slots; no scope for hidden probes."""
from functools import lru_cache
from itertools import product
from collections import Counter
import json

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def slots(X):
    while X:
        b=X&-X
        yield b.bit_length()-1
        X^=b


def write(X,i,b):
    return (X&~(1<<i))|(b<<i)


def tree_optimum(d,own):
    """For r=0 and <=2 labels the summary of every raw X is forced by OR.
    Search all adaptive pre-read trees, including early termination. The
    unknown old bit is NOT an input to the root. States and edits are fixed
    before the minimax recursion; the candidates contain all compatible X."""
    full=(1<<d)-1
    raw=range(1<<d)
    allvec=(1<<len(raw))-1
    ones=[sum(1<<x for x in raw if x>>j&1) for j in range(d)]
    worst=states=0
    for i,b in product(range(d),range(2)):
        yes=sum(1<<x for x in raw if write(x,i,b))
        @lru_cache(None)
        def depth(C,unread):
            # A mixed leaf is impossible. For a pure leaf enforce own
            # precisely if some actual 1-to-0 input still needs this read.
            owes=own and b==0 and unread>>i&1 and C&ones[i]
            if not C:return 0
            if not owes and (not C&yes or not C&~yes):return 0
            assert unread
            return 1+min(max(depth(C&ones[j],unread^(1<<j)),
                             depth(C&~ones[j],unread^(1<<j))) for j in slots(unread))
        worst=max(worst,depth(1,full),depth(allvec-1,full))
        states+=depth.cache_info().currsize
    assert worst==max(0,d-1+int(own))
    return dict(d=d,compulsory_on_clear=own,minimum_depth=worst,subproblems=states)


def blocks(d,r,t):
    """A stand-alone early-stop version of the block counter.
    For stress tests the branch order may depend on the visible label and edit.
    It always reads i first, even though only true clears are constrained."""
    k=max(0,d-r)
    m=(k+t-1)//t
    masks=tuple(((1<<min(t,k-s))-1)<<s for s in range(0,k,t))
    suffix=((1<<d)-1)^((1<<k)-1)
    def label(X):
        return sum(int(bool(X&a)) for a in masks)
    def edit(u,X,i,b):
        if i>=k:
            return u,[i]
        group=masks[i//t]
        tr=[i]
        old=X>>i&1
        if old==b:return u,tr
        others=sorted(slots(group&~(1<<i)),reverse=bool((u+i+b)%2))
        for j in others:
            tr.append(j)
            if X>>j&1:return u,tr
        return u+b-old,tr
    def answer(u,X):
        tr=[]
        if u:return True,tr
        for j in slots(suffix):
            tr.append(j)
            if X>>j&1:return True,tr
        return False,tr
    assert len(masks)==m
    return m,label,edit,answer


def install(d,r,t):
    m,label,edit,answer=blocks(d,r,t)
    stats=Counter()
    names=set()
    for X in range(1<<d):
        z=label(X);names.add(z)
        y,q=answer(z,X)
        assert y==bool(X) and len(q)<=r
        stats['terminal_tests']+=1
        for i,b in product(range(d),range(2)):
            Y=write(X,i,b)
            w,tr=edit(z,X,i,b)
            assert len(tr)<=t and len(set(tr))==len(tr)
            assert w==label(Y)
            if X>>i&1 and not b:assert i in tr
            if not X>>i&1 and b:assert z<=w
            stats['edits']+=1
            if len(tr)<t:stats['stopped_before_cap']+=1
            if len(tr)>1:stats['multiread_edits']+=1
    assert names==set(range(m+1))
    assert max(0,d-r)<=m*t
    if m:assert (m-1)*t<d-r
    return stats


def submasks(mask):
    m=mask
    while True:
        yield m
        if not m:break
        m=(m-1)&mask


def replay_prefix(d,r,t,stress):
    """Use only actual read addresses of every clear from a greedy prefix.
    Test all extra supports outside its guard, including injections into
    the same name off the reachable invariant; those probes still agree."""
    m,label,base,answer=blocks(d,r,t)
    full=(1<<d)-1
    h=t-1+2*int(stress)
    def edit(u,X,i,b):
        v,tr=base(u,X,i,b)
        if stress:
            # Charge a repeated probe and a value-dependent, possibly external
            # address. Both answers may be discarded. The selector only uses
            # exposed fields plus the response to its paid first read.
            assert tr[0]==i
            old=X>>i&1
            tr+= [i,(u+2*i+old+b+1)%d]
        return v,[(a,X>>a&1) for a in tr]
    def clear(u,X,order):
        trace=[]
        for i in order:
            assert X>>i&1
            u,tr=edit(u,X,i,0)
            assert len(tr)<=t+2*int(stress)
            assert any(a==i for a,_ in tr)
            trace.append((u,tr))
            X=write(X,i,0)
        v,q=answer(u,X)
        return (trace,u,v,[(a,X>>a&1) for a in q],X)
    oldnames=set()
    X=forbidden=0
    stats=Counter()
    while True:
        n=X.bit_count()
        u=label(X)
        assert u not in oldnames and len(oldnames)==n
        oldnames.add(u)
        order=sorted(slots(X),reverse=bool(n%2))
        tr,z,v,q,Y=clear(u,X,order)
        assert z==0 and not v and not Y
        loads=[i for _,row in tr for i,_ in row]+[i for i,_ in q]
        footprint=sum(1<<i for i in set(loads))&~X
        assert footprint.bit_count()<=n*h+r
        stats['clear_paths']+=1
        stats['reads_with_repeats']+=len(loads)
        stats['distinct_raw_addresses']+=len(set(loads))
        stats['distinct_external_addresses']+=footprint.bit_count()
        mask=full&~(X|footprint)
        for H in submasks(mask):
            obs=clear(u,X|H,order)
            assert obs==(tr,z,v,q,H)
            if H:assert label(X|H)!=u
            stats['replay_supports']+=1
        forbidden|=footprint|X
        assert forbidden.bit_count()<=n+(n+1)*r+h*n*(n+1)//2
        if forbidden==full:
            assert n<=m
            if not stress:assert n==m
            break
        i=next(slots(full&~forbidden))
        w,_=edit(u,X,i,1)
        X=write(X,i,1)
        assert w==label(X)
    assert 2*(d+1)<=2*(m+1)*(r+1)+(m+1)*m*h
    return stats


def alternating():
    """All reachable pairs, including no-op updates on the same raw vector."""
    reached={(0,0)}
    todo=list(reached)
    up=set()
    for u,X in todo:
        assert bool(u)==bool(X)
        for i,b in product(range(2),range(2)):
            # The two old bits are paid reads in the formal machine.
            Y=write(X,i,b)
            w=(2 if u==1 else 1) if Y else 0
            if b and not X>>i&1:up.add((u,w))
            if (w,Y) not in reached:
                reached.add((w,Y));todo.append((w,Y))
    assert (1,2) in up and (2,1) in up
    return dict(states=sorted(reached),strict_insertions=sorted(up))


def arithmetic():
    cells=0
    for d in range(65):
        for r in range(d+2):
            for h in range(10):
                W=1
                while d>=sum(1+i*h+r for i in range(W)):W+=1
                assert 2*(d+1)<=2*W*(1+r)+W*(W-1)*h
                v=W-1
                assert 2*(d+1)>2*v*(1+r)+v*(v-1)*h
                cells+=1
    return cells


if __name__=='__main__':
    build=Counter()
    paths=[Counter(),Counter()]
    cases=0
    for d in range(9):
        for r in range(d+2):
            for t in range(1,d+2):
                cases+=1
                build.update(install(d,r,t))
                for s in range(2):
                    paths[s].update(replay_prefix(d,r,t,s))
    print(json.dumps(dict(
        exact_no_terminal_two_labels=[tree_optimum(d,own)
            for d in range(8) for own in [False,True]],
        block_parameter_cells=cases,block_checks=dict(build),
        ordinary_prefix_paths=dict(paths[0]),repeated_external_stress=dict(paths[1]),
        alternating=alternating(),arithmetic_cells=arithmetic()),indent=2,sort_keys=True))
