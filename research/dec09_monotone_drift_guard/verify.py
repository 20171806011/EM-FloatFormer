#!/usr/bin/env python3
"""Independent exact discrete drift/receipt oracle. No RF or model runs."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product


def possible_paths(length, L):
    for inc in product(range(L+1), repeat=length):
        xs=[0]
        for k in inc:
            xs.append(xs[-1]+k)
        yield tuple(xs)


def fits(path, history):
    return all(a<=path[t]<=b for t,a,b in history)


def pair_check(history, L):
    return all(a-b <= L*max(t-s,0)
               for t,a,_ in history for s,_,b in history)


def extremes(history, L, t):
    return (max(a-L*max(s-t,0) for s,a,_ in history),
            min(b+L*max(t-s,0) for s,_,b in history))


def complete_prefix(allpaths, history, s0, value):
    return next(p[:s0+1] for p in allpaths if p[s0]==value and fits(p,history))


def hard_pair(allpaths, history, L, T, tau, gamma):
    s0=max(t for t,_,_ in history)
    A,U0=extremes(history,L,s0)
    safe=lambda x: min(U0+L*(x-s0),tau)
    stale=lambda x: max(safe(x),tau+gamma-L*(T-x))
    assert A<=safe(s0)<=stale(s0)<=U0
    u=complete_prefix(allpaths,history,s0,safe(s0))+tuple(safe(t) for t in range(s0+1,T+1))
    v=complete_prefix(allpaths,history,s0,stale(s0))+tuple(stale(t) for t in range(s0+1,T+1))
    assert u[T]==tau and v[T]==tau+gamma
    for path in (u,v):
        assert fits(path,history)
        assert all(0<=d1-d0<=L for d0,d1 in zip(path,path[1:]))
    for t in range(s0,T+1):
        assert v[t]-u[t]==max(0,gamma-L*(T-t))
    return u,v


def history_atlas():
    histories=valid=guard_checks=equalities=common_pairs=0
    for T,L,s0 in ((4,1,2),(5,1,3),(4,2,2),(5,2,3),(3,0,1)):
        paths=tuple(possible_paths(T,L))
        for (a,b),(c,d) in product(combinations_with_replacement(range(L+2),2),
                                  combinations_with_replacement(range(L*s0+2),2)):
            hist=((0,0,0),(1,a,b),(s0,c,d))
            histories+=1
            live=[p for p in paths if fits(p,hist)]
            assert bool(live)==pair_check(hist,L)
            if not live:
                continue
            valid+=1
            for t in range(T+1):
                species={p[t] for p in live}
                l,h=extremes(hist,L,t)
                assert species==set(range(l,h+1))
                if t>=s0:
                    assert (l,h)==(max(a for _,a,_ in hist),
                                    L*t+min(b-L*s for s,_,b in hist))

            choices=tuple(product(range(s0,T+1),range(3)))
            for tau,gamma in product(range(L*T+1),range(1,L*T+1)):
                safe=[p for p in live if p[T]<=tau]
                stale=[p for p in live if p[T]>=tau+gamma]
                A,U=extremes(hist,L,T)
                assert bool(safe and stale)==(A<=tau and tau+gamma<=U)
                if not safe or not stale:
                    continue
                w0,w1=hard_pair(paths,hist,L,T,tau,gamma)
                common_pairs+=1
                for probe,e in choices:
                    safe_reports={p[probe]+k for p in safe for k in range(-e,e+1)}
                    stale_reports={p[probe]+k for p in stale for k in range(-e,e+1)}
                    delay=L*(T-probe)
                    qualified=delay+2*e<gamma
                    guard_checks+=1
                    assert qualified==safe_reports.isdisjoint(stale_reports)
                    if qualified:
                        sep=2*tau+gamma-delay
                        assert all(2*z<sep for z in safe_reports)
                        assert all(2*z>sep for z in stale_reports)
                    else:
                        # One pair works for every unqualified menu item, not a
                        # different counterexample chosen after seeing the policy.
                        z=max(w0[probe],w1[probe]-e)
                        assert abs(w0[probe]-z)<=e and abs(w1[probe]-z)<=e
                        if delay+2*e==gamma:
                            equalities+=1
                            assert z==tau+e
    print(f"{histories} fixed interval histories, {valid} realizable; verified all realized integer states")
    print(f"{guard_checks} direct forecast-guard comparisons, {equalities} exact boundary ties, {common_pairs} common safe/stale pairs")


def rational_examples():
    L,T,tau,gamma,e=F(1,50),100,F(3,5),F(1,5),F(1,40)
    hist=((0,F(0),F(0)),(70,F(3,10),F(3,5)))
    assert extremes(hist,L,T)==(F(3,10),F(6,5))
    s0=70
    umax=extremes(hist,L,s0)[1]
    safe=lambda s:min(umax+L*(s-s0),tau)
    stale=lambda s:max(safe(s),tau+gamma-L*(T-s))
    tie=F(185,2)
    assert L*(T-tie)+2*e==gamma
    assert safe(tie)+e==stale(tie)-e==F(5,8)
    s=94
    q=tau+(gamma-L*(T-s))/2
    assert safe(s)+e==F(5,8)<q==F(16,25)<stale(s)-e==F(131,200)
    print("rational Hz: planned t=100, certificate deadline needs s>92.5; overlap z=0.625 at equality")
    print("at 94 seconds a bit against 0.640 Hz has a 0.625 vs 0.655 Hz strict report gap")

    d0=lambda t:min(L*t,tau)
    d1=lambda t:max(d0(t),min(tau+gamma,tau+gamma-L*(80-t)))
    for h in (d0,d1):
        assert all(lo<=h(t)<=hi for t,lo,hi in hist)
        assert all(0<=h(t+1)-h(t)<=L for t in range(T))
    for t in range(80,101):
        assert d0(t)==tau and d1(t)==tau+gamma
        assert d0(t)+gamma/2==d1(t)-gamma/2
    b=F(17,100)
    eta0,etas=F(-2,100),F(1,100)
    rel=(safe(94)+b+etas)-(0+b+eta0)
    assert rel-safe(94)==etas-eta0
    print("unknown new-lineage offset aliases safe and stale at all 21 tested times, including t=100; matched differential cancels it")


def cache_shapes():
    m=255
    seen=set()
    for a in range(m+1):
        for b in range(a,m+1):
            # Two simultaneous radius-M reports have exactly [a,b] as intersection.
            hist=((0,0,0),(m,a,a+2*m),(m,b-2*m,b))
            l,u=extremes(hist,1,m+1)
            assert (l,u)==(a,b+1)
            # Number of stale decisions and first safe decision encode both ends.
            sig=(sum(q<l for q in range(m+3)),next(q for q in range(m+3) if u<=q))
            assert sig not in seen
            seen.add(sig)
    assert len(seen)==(m+1)*(m+2)//2==32896
    print(f"all prospective tolerance signatures: {len(seen)} exact states; {(len(seen)-1).bit_length()} bits at M={m}")


if __name__=="__main__":
    history_atlas()
    rational_examples()
    cache_shapes()

