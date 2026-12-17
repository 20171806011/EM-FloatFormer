#!/usr/bin/env python3
"""Exact rational characterization checks for the three interfaces; no RF or host."""
from fractions import Fraction as F
from itertools import product
from json import dumps

SIGN=list(product((-1,1),repeat=3))
alpha,beta,R,eta=F(1,8),F(1,4),F(1,4),F(1,16)


def dot(p,q): return sum(x*y for x,y in zip(p,q,strict=True))
def n2(p): return dot(p,p)
def neg(p): return tuple(-x for x in p)
def goal(theta,x,y,z): return alpha*x*y+beta*z+z*(theta[0]*x+theta[1]*y)
def risk(theta,f):
    return sum((goal(theta,*xyz)-f(*xyz))**2 for xyz in SIGN)/8


def walsh_fixtures():
    h=F(1,8)
    cases=tuple(product((-h,0,h),repeat=2))
    for th in cases:
        a,b=th
        assert risk(th,lambda x,y,z:alpha*x*y)==beta**2+n2(th)
        assert risk(th,lambda x,y,z:beta*z+a*x*z)==alpha**2+b**2
        assert risk(th,lambda x,y,z:beta*z)==alpha**2+n2(th)
        for c,d,e,g in product((-h,0,h),repeat=4):
            f=lambda x,y,z: c+d*x+e*y+g*z
            assert risk(th,f)==alpha**2+n2(th)+c*c+d*d+e*e+(beta-g)**2
        for c,d in cases:
            assert risk(th,lambda x,y,z:goal((c,d),x,y,z))==(a-c)**2+(b-d)**2
        arbitrary=dict(zip(SIGN,[F(k,13)-F(1,7) for k in range(8)],strict=True))
        f=lambda x,y,z: arbitrary[(x,y,z)]
        assert (risk(th,f)+risk(neg(th),f))/2==risk((0,0),f)+n2(th)
    return {"controlled_theta_cases":len(cases),"affine_functions_per_theta":3**4,
            "independent_sign_combinations":len(SIGN),
            "worst_case_energy_without_ports":{
                "affine_and_without_FRESH":alpha**2+beta**2+R**2,
                "curved_without_FRESH":beta**2+R**2,
                "affine_with_FRESH":alpha**2+R**2,
                "curved_with_FRESH_no_feedback_or_one":R**2,
                "curved_with_FRESH_two_feedback":min(R**2,2*eta**2)}}


def directions():
    D=[(F(1),F(0)),(F(0),F(1)),(F(-1),F(0)),(F(0),F(-1)),
       (F(3,5),F(4,5)),(F(4,5),F(-3,5)),(F(-5,13),F(12,13))]
    checked=0
    for a,b in product(D,repeat=2):
        assert n2(a)==n2(b)==1
        if dot(a,b)<0: b=neg(b)
        d=2+2*dot(a,b)
        w0=(a[1]+b[1],-a[0]-b[0])
        assert n2(w0)==d
        assert dot(a,w0)==-dot(b,w0)
        for radius,eps in product((F(0),F(1,4),F(1)),repeat=2):
            ray_n2=min(radius**2,2*eps**2)
            for probe in (a,b):
                assert F(1,2)>=dot(probe,w0)**2/d
                assert ray_n2*dot(probe,w0)**2/d<=eps**2
            checked+=1
    th=(eta,eta)
    assert n2(th)==2*eta**2<R**2
    assert [dot(p,th) for p in ((1,0),(0,1))]==[eta,eta]
    return {"exact_direction_pairs":len(D)**2,"radius_noise_cases":checked,
            "orthogonal_common_zero_theta_plus":th,"opposite_reports_errors_at_plus":neg(th),
            "risk_floor_two_probes":n2(th)}


def gain(th,p,h):
    r=th[0]+h*th[1]
    q=p[0]+h*p[1]
    return r**2-(r-q)**2


def patch():
    low=F(1,8); hi=F(1,5); d=F(3,20)
    assert hi**2+d**2==R**2
    ex={}
    for name,s,rad2 in (("positive_weak",low,R**2),("exact_boundary",F(1),F(2))):
        assert 2*s*s<=rad2
        bad=[]
        for p in product((-s,0,s),repeat=2):
            if p==(0,0): continue
            candidates=[gain((s,-h*s),p,h) for h in (-1,1)]
            assert any(g<0 for g in candidates)
            bad.append(min(candidates))
        ex[name]={"axis_lower":s,"radius_squared":rad2,
                  "nonzero_test_patches_fail_some_group":len(bad),"mean_gain_floor":s*s}
    rect=[(F(x,20),F(y,20)) for x in range(4,6) for y in range(-5,6)
          if F(x*x+y*y,400)<=R*R]
    g=hi-d
    check=[gain(t,(g,0),h) for t,h in product(rect,(-1,1))]
    assert min(check)==g*g
    assert min(gain(th,(g,0),h) for th,h in product([(hi,-d),(hi,d)],(-1,1)))==g*g
    ex["strong"]={"axis_lower":hi,"radius":R,"aperture":d,"per_group_gain_floor":g*g,
                  "model_coordinate_grid_cases":len(rect),"mean_gain_floor":hi**2}
    return ex


print(dumps({"fixture_parameters":{"a":alpha,"b":beta,"R":R,"eta":eta},
             "readout":walsh_fixtures(),"calibration":directions(),"release":patch()},
            indent=2,sort_keys=True,default=str))
