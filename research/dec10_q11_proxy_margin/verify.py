#!/usr/bin/env python3
"""Exact rational interval/foil audit; not a host or physical data run."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
import json


def distance(p,q):
    # L1 on the *authenticated numeric proxy lane only*. Other contextual
    # fields are fixed before admission into this same-context certificate.
    return sum((abs(a-b) for a,b in zip(p,q)),Q(0))


def envelopes(proxies,lo,hi,cap):
    compatible = all(lo[i]-hi[j] <= cap*distance(p,q)
                     for i,p in enumerate(proxies) for j,q in enumerate(proxies))
    fit = lambda x:max(lo[i]-cap*distance(x,p) for i,p in enumerate(proxies))
    if compatible:
        assert all(lo[i]<=fit(x)<=hi[i] for i,x in enumerate(proxies))
    return compatible,fit


def finite_difference_feasible(proxies,lo,hi,cap):
    # Completely different algorithm: a feasible potential for ordinary
    # difference constraints. No pair witness or envelope is used here.
    n=len(proxies)
    edges=[]
    for i,p in enumerate(proxies):
        edges.append((n,i,hi[i]))        # potential[i] <= potential[anchor]+hi[i]
        edges.append((i,n,-lo[i]))      # potential[anchor] <= potential[i]-lo[i]
        for j,q in enumerate(proxies):
            if i!=j:
                edges.append((i,j,cap*distance(p,q)))
    u=[Q(0)]*(n+1)
    for _ in range(n+1):
        moved=False
        for src,dst,weight in edges:
            if u[src]+weight<u[dst]:
                u[dst]=u[src]+weight
                moved=True
        if not moved:
            scores=[v-u[-1] for v in u[:-1]]
            assert all(a<=b<=c for a,b,c in zip(lo,scores,hi))
            assert all(abs(scores[i]-scores[j])<=cap*distance(p,q)
                       for i,p in enumerate(proxies) for j,q in enumerate(proxies))
            return True
    return False


def exact_radius(proxies,taps,L):
    return max(Q(0),max((taps[i]-taps[j]-L*distance(p,q))/2
                        for i,p in enumerate(proxies) for j,q in enumerate(proxies)))


def exhaustive_numeric():
    points=tuple((Q(i,8),) for i in range(3))
    values=(Q(-3,4),Q(-1,2),Q(-1,4))
    widths=(Q(0),Q(1,16),Q(1,8))
    caps=(Q(0),Q(1),Q(2),Q(4))
    panels=compatible=radius_tests=extension_pairs=0
    for proxies,taps,L in product(combinations_with_replacement(points,3),
                                 product(values,repeat=3),caps):
        eps=exact_radius(proxies,taps,L)
        low=[x-eps for x in taps]
        high=[x+eps for x in taps]
        assert finite_difference_feasible(proxies,low,high,L)
        if eps>0:
            a=eps-Fraction_small
            assert a>=0
            assert not finite_difference_feasible(proxies,[x-a for x in taps],[x+a for x in taps],L)
        radius_tests+=1
        for ws in product(widths,repeat=3):
            lo=[x-w for x,w in zip(taps,ws)]
            hi=[x+w for x,w in zip(taps,ws)]
            typ,fit=envelopes(proxies,lo,hi,L)
            assert finite_difference_feasible(proxies,lo,hi,L)==typ
            panels+=1
            if typ:
                compatible+=1
                # Pseudo-/metric allows tied proxies at different legal rows.
                t=points+((Q(1,32),),(Q(3,16),),(Q(3,8),))
                for p,q in product(t,repeat=2):
                    assert abs(fit(p)-fit(q))<=L*distance(p,q)
                    extension_pairs+=1
    return panels,compatible,radius_tests,extension_pairs


Fraction_small = Q(1,1024)


def raw_fixture():
    common_context=("registered shadow task bytes","same canonical full status",
                    "same format/clock/seed/reset","same fixed permitted read mask")
    def source(p,n):
        a=1+n
        return (a,Q(0)),(Q(3,5)*a,Q(4,5)*a*p)
    def physical_phasor(pair):
        (a,b),(c,d)=pair
        assert b==0 and a>0
        return c/a,d/a
    def typed(p,n,keep_signed):
        x,y=physical_phasor(source(p,n))
        return (common_context,n,x,y if keep_signed else abs(y))
    def proxy(packet):
        ctx,n,x,_=packet
        return ctx,n,x
    def score(packet):
        _,_,_,y=packet
        return Q(-1,2)+Q(5,16)*y
    def label(s):
        return int(s>=0)
    anchors=((-1,Q(0)),(1,Q(1,8)))
    close=[typed(p,n,True) for p,n in anchors]
    assert close[0]!=close[1] and proxy(close[0])!=proxy(close[1])
    assert close[0][0]==close[1][0] and close[0][2]==close[1][2]
    raw=[score(o) for o in close]
    assert raw==[Q(-3,4),Q(-1,4)] and [label(t) for t in raw]==[0,0]
    # Under a new lawful acquisition prescription one could hold amplitude
    # too, *not* a surgery on the previous typed samples or a real recording.
    anchor=Q(1,16)
    signed=tuple(typed(p,anchor,True) for p in (-1,1))
    erased=tuple(typed(p,anchor,False) for p in (-1,1))
    assert proxy(signed[0])==proxy(signed[1])
    assert signed[0]!=signed[1] and score(signed[0])!=score(signed[1])
    assert erased[0]==erased[1] and score(erased[0])==score(erased[1])
    assert label(score(signed[0]))==label(score(signed[1]))
    loc=(Q(0),Q(1,8))
    L=Q(2)
    delta=abs(loc[0]-loc[1])
    l_range=lambda eta:(raw[1]-raw[0]-2*eta)/delta
    foil=[Q(-5,8)+2*x for x in loc]
    steep=[Q(-3,4)+4*x for x in loc]
    assert steep==raw and max(abs(x-y) for x,y in zip(raw,foil))==Q(1,8)
    assert l_range(Q(1,16))==3 and l_range(Q(1,8))==2
    assert exact_radius(tuple((i,) for i in loc),raw,L)==Q(1,8)
    near={
        "typed_proxy_distance":str(delta),
        "taps":list(map(str,raw)), "published_outputs":[0,0],
        "named_proxy_cap":str(L), "unbounded_foil_fits_taps":True,
        "bounded_foil_error_minimum":str(Q(1,8)),
        "min_compatible_proxy_slope_eta_1_over_16":str(l_range(Q(1,16))),
        "min_compatible_proxy_slope_eta_1_over_8":str(l_range(Q(1,8))),
        "closed_boundary_proxy_outputs":list(map(str,foil))}
    match={"matched_all_registered_proxies":True,
           "signed_renderer_payloads_equal":False,
           "signed_renderer_taps_equal":False,
           "threshold_parser_labels_equal":True,
           "unsigned_renderer_full_payloads_equal":True,
           "unsigned_renderer_taps_equal":True}
    return near,match


def main():
    a,b,c,d=exhaustive_numeric()
    near,match=raw_fixture()
    print(json.dumps({"finite_interval_panels":a,
                      "feasible_panels":b,
                      "minimum_uniform_error_certificates":c,
                      "extended_metric_pair_tests":d,
                      "fixture_near_match":near,
                      "fixture_same_proxy_projection_controls":match},
                      indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
