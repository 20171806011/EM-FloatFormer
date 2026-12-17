#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from collections import Counter
from json import dumps

def last(i,L,C):
    return max((a for a in C if i<=a<i+L),default=0)

def widths(t,L,r,C):
    g=Counter(last(i,L,C) for i in range(max(1,t-L+1),t+1))
    return sum(min(r,n) for a,n in g.items() if a>=t)

def target(L,P,r):
    m,s=divmod(L,P)
    return m*min(r,P)+min(r,s)

def calendars():
    equal=terminal=arbitrary=0
    for P,L in product(range(1,7),range(1,11)):
        C=tuple(range(P,7*P+3*L+1,P))
        T=C[-1]
        for r in range(1,L+1):
            w=target(L,P,r)
            assert max(widths(t,L,r,C) for t in range(1,T+1))==w
            equal+=1
            for t in range(T-L+1,T+1):
                assert widths(t,L,r,C)<=w
                terminal+=1
    for gaps in product(range(1,4),repeat=7):
        C=[1]
        for g in gaps: C.append(C[-1]+g)
        for v in C[:-1]:
            for L in range(1,min(v,C[-1]-v)+1):
                for r in range(1,L+1):
                    assert widths(v,L,r,C)>=target(L,3,r)
                    arbitrary+=1
    return equal,terminal,arbitrary

def monitor(word,P,cap):
    S=F(1)
    paid=[]
    active=True
    latch=None
    release=None
    why=None
    for t,z in enumerate(word,start=1):
        if latch is None and active:
            paid.append(t)
            S*=F(3,2) if z else F(1,2)
            if S>=2 or len(paid)==cap:
                latch=t
                why="high" if S>=2 else "cap"
            elif S<=F(1,2):
                active=False
        if t%P==0:
            if latch is not None:
                release=t
                break
            active=True
            S=F(1)
    if latch is not None:
        assert all(t<=latch for t in paid)
        assert release == P*((latch+P-1)//P)
        assert release%P==0 and release>=latch
    assert len(paid)<=cap
    return latch,release,why,paid

def finite_monitor():
    counts=Counter()
    for word in product((0,1),repeat=12):
        latch,a,why,paid=monitor(word,4,5)
        counts[why or "none"]+=1
        if latch is not None and latch<a: counts["rounded"]+=1
        if why=="cap" and latch<a: counts["rounded_cap"]+=1
    assert counts["rounded_cap"]>0
    word=[0]*12
    word[8:10]=[1,1]
    latch,a,why,paid=monitor(word,4,5)
    tau=5
    assert (latch,a,why,paid)==(10,12,"high",[1,5,9,10])
    assert tau<=a<=tau+8-1 and tau<a-4+1
    assert last(tau,4,(4,8,12))==8<a
    return dict(counts),{"change_tick":tau,"latch_tick":latch,"release_tick":a,
                         "latest_window":[a-3,a],"expired_bad_record":tau}

if __name__=="__main__":
    f,t,a=calendars()
    ctrl,c=finite_monitor()
    print(dumps({"periodic_formula_instances":f,"terminal_width_checks":t,
       "irregular_calendar_lower_checks":a,"rational_monitor_traces":4096,
       "rational_control_counts":ctrl,"timely_release_but_expired":c},indent=2))
