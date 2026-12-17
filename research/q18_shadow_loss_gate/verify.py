#!/usr/bin/env python3
"""Exact rational scope/gating comparison for a shadow squared-loss scalar."""
from fractions import Fraction as F
from itertools import combinations
import json
import sys


def square_image(x, y, d):
    """Direct endpoint oracle for the attainable (r-d)^2 image."""
    assert x <= y
    a,b=(x-d)**2,(y-d)**2
    return (F(0) if x<=d<=y else min(a,b),max(a,b))


def bands(l,u,d):
    return {'E':square_image(F(0),F(0),d), 'D':square_image(l,u,d), 'T':square_image(-u,-l,d)}


def gap(aa,bb):
    a,b=sorted((aa,bb))
    return max(F(0),b[0]-a[1])


def score(l,u,d):
    p=bands(l,u,d)
    return (min(gap(p[k],p[j]) for k,j in combinations(p,2)),
            min(gap(p['T'],p[k]) for k in ('E','D')))


def clipmin(*x):
    return max(F(0),min(x))


def auth_formula(l,u,d):
    assert d>=0
    return clipmin(l*l+2*d*l,4*d*l,(l+u)*(2*d+l-u))


def low(l,u,d):
    return clipmin(l*(l-2*d),(l+u)*(2*d+l-u))


def high(l,u,d):
    return clipmin(l*(2*d-l),u*(2*d-u))


def tri_formula(l,u,d):
    d=abs(d)
    if 2*d<=l:
        return low(l,u,d)
    if 2*d>=u:
        return high(l,u,d)
    return F(0)


def plan(l,u,D):
    assert 0<l<=u and D>=0
    x=min(D,l/2,u*u/(2*(2*l+u)))
    lo,hi=low(l,u,x),high(l,u,D)
    opt=x if lo>=hi else D
    return {'tri_offset':opt,'tri_gap':max(lo,hi),'safe_offset':D,'safe_gap':auth_formula(l,u,D)}


def compatible(l,u,d,eta,obs):
    return [k for k,(x,y) in sorted(bands(l,u,d).items()) if x-eta<=obs<=y+eta]


def decision(l,u,d,eta,obs):
    worlds=compatible(l,u,d,eta,obs)
    return {'compatible': worlds, 'write_odd_slope':l if worlds==['T'] else F(0),
            'disposition':('REJECT_INCONSISTENT_RECEIPT' if not worlds else
                'WRITE_SHARED' if worlds==['T'] else 'NO_CERTIFIED_SHARED_WRITE')}


def json_f(a):
    if isinstance(a,F):
        return str(a) if a.denominator!=1 else a.numerator
    raise TypeError(a)


def self_test():
    n=0
    nplan=0
    nov=0
    vals=[F(i,6) for i in range(61)]
    for l in (F(1,4),F(1,2),F(1),F(3,2),F(2),F(3)):
        for u in (l,l*F(5,4),l*F(3,2),l*2,l*3,l*5):
            for D in [F(i,8) for i in range(41)]:
                opt=plan(l,u,D)
                assert score(l,u,opt['tri_offset'])[0]==opt['tri_gap']
                assert score(l,u,D)[1]==opt['safe_gap']
                nplan+=1
                for d in {v for v in vals if v<=D}|{D,opt['tri_offset']}:
                    p=score(l,u,d)
                    neg=score(l,u,-d)
                    assert p==(tri_formula(l,u,d),auth_formula(l,u,d))
                    assert neg[0]==p[0] and neg[1]<=p[1]
                    assert p[0]<=opt['tri_gap'] and p[1]<=opt['safe_gap']
                    n+=1
                for off in (D,opt['tri_offset'],-D):
                    ims=bands(l,u,off)
                    for j,k in combinations(ims,2):
                        a,b=sorted((ims[j],ims[k]))
                        eta=gap(a,b)/2
                        for e in {eta,eta+F(1,8),max(F(0),eta-F(1,8))}:
                            lo,hi=max(a[0]-e,b[0]-e),min(a[1]+e,b[1]+e)
                            assert (lo<=hi)==(gap(a,b)<=2*e)
                            if lo<=hi:
                                assert j in compatible(l,u,off,e,lo)
                                assert k in compatible(l,u,off,e,lo)
                            nov+=1
    assert plan(F(1),F(1),F(1,2))=={'tri_offset':F(1,6),'tri_gap':F(2,3),'safe_offset':F(1,2),'safe_gap':F(2)}
    assert decision(F(1),F(1),F(1,2),F(1),F(5,4))['compatible']==['D','E','T']
    assert compatible(F(1),F(1),F(1,6),F(1,3),F(13,36))==['D','E']
    assert plan(F(1),F(2),F(3,4))['tri_gap']==0
    assert decision(F(1),F(2),F(3,4),F(3,4),F(37,16))['compatible']==['D','T']
    assert decision(F(1),F(2),F(3,4),F(7,10),F(37,16))['disposition']=='REJECT_INCONSISTENT_RECEIPT'
    return {'calibrated_amplitude_cap_cases':nplan,'signed_offset_geometry_comparisons':n,
        'closed_interval_overlap_cross_checks':nov,
        'point_amplitude':{'plan':plan(F(1),F(1),F(1,2)),
          'bands_at_authorization_offset':bands(F(1),F(1),F(1,2)),
          'bands_at_diagnostic_offset':bands(F(1),F(1),F(1,6)),
          'auth_boundary_q_5_over_4':decision(F(1),F(1),F(1,2),F(1),F(5,4))},
        'factor_two_old_amplitude_interval':{'plan':plan(F(1),F(2),F(3,4)),
          'bands_at_authorization_offset':bands(F(1),F(2),F(3,4)),
          'auth_boundary_q_37_over_16':decision(F(1),F(2),F(3,4),F(3,4),F(37,16)),
          'safe_unique_q_4_at_eta_7_over_10':decision(F(1),F(2),F(3,4),F(7,10),F(4))}}


if __name__=='__main__':
    if len(sys.argv)==1:
        r=self_test()
    else:
        l,u,D,eta,obs=map(F,sys.argv[1:])
        assert eta>=0
        o=plan(l,u,D)
        r={'plan':o,'score_error_bound':eta,'tri_complete':2*eta<o['tri_gap'],
           'authorization_complete':2*eta<o['safe_gap'],
           'bands':bands(l,u,o['safe_offset']),
           'choice_given_actual_scalar':decision(l,u,o['safe_offset'],eta,obs)}
    print(json.dumps(r,default=json_f,indent=2,sort_keys=True))
