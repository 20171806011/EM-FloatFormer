"""Conditional, post-stop reference support bounds; exact dyadic arithmetic.
This is not a re-registration. It neither fits an estimator nor accepts a pair.
"""
from pathlib import Path
import sys
import json
import math
import itertools
from fractions import Fraction
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
from run import read_inputs,extract,ROWS,require


def scale(values):
    rationals=[float(x).as_integer_ratio() for row in values for x in row]
    S=max(q for _,q in rationals)
    require(all(S%q==0 for _,q in rationals),'not dyadic')
    v=[n*(S//q) for n,q in rationals]
    return S,list(zip(v[::2],v[1::2]))


def sq(x):
    return x[0]*x[0]+x[1]*x[1]


def sub(x,y):
    return (x[0]-y[0],x[1]-y[1])


def circles(points):
    # Center in scaled units: (x/q,y/q). Squared radius r2/q^2.
    for a,b in points:
        yield a,b,1,0
    for a,b in itertools.combinations(points,2):
        yield a[0]+b[0],a[1]+b[1],2,sq(sub(a,b))
    for a,b,c in itertools.combinations(points,3):
        u,v=sub(b,a),sub(c,a)
        q=2*(u[0]*v[1]-u[1]*v[0])
        if not q:
            continue
        h=sq(u)*v[1]-sq(v)*u[1]
        j=u[0]*sq(v)-v[0]*sq(u)
        yield q*a[0]+h,q*a[1]+j,q,h*h+j*j


def disk_limits(values,limits_cm):
    S,xy=scale(values)
    best={r:0 for r in limits_cm}
    for x,y,q,w in circles(sorted(set(xy))):
        valid=[r for r in best if 10000*w <= (S*q*r)**2]
        if valid:
            k=sum((q*a-x)**2+(q*b-y)**2 <= w for a,b in xy)
            for r in valid:
                best[r]=max(best[r],k)
    return {str(r):dict(max_compatible=k,minimum_not_compatible=len(xy)-k)
            for r,k in best.items()}


def kinematics(values,seconds,errors_cm):
    # Directed downward rounding of distance and speed to micro-units.
    S,xy=scale(values)
    U=10**6
    lengths=[math.isqrt(U*U*sq(sub(x,y)))//S for x,y in zip(xy,xy[1:])]
    elapsed=[abs(Fraction(float(x))-Fraction(float(y)))
             for x,y in zip(seconds,seconds[1:])]
    require(min(elapsed)>0,'duplicate time')
    out={}
    for e in errors_cm:
        lower=[max(0,d-2*e*10000) for d in lengths]
        out[str(e)]={'path_at_least_micrometers':sum(lower),
                     'peak_speed_at_least_micrometers_per_second':
                         max(int(d/t) for d,t in zip(lower,elapsed))}
    return out


def support(base):
    read_inputs(base)
    l,t,s=map(np.array,zip(*(extract(base,i,'ref') for i in ROWS)))
    plateau=next(i for i,v in enumerate(t) if not np.array_equal(v,t[0]))
    require(plateau==37 and np.all(np.diff(s)<0),'input changed')
    # Synthetic sanity: exact tangent, repeated visits, triangle whose
    # three pairwise distances are <=2 m but circumradius exceeds 1 m.
    test=np.array([[0,0],[0,0],[2,0],[1,1.5]])
    require([v['max_compatible'] for v in disk_limits(test,[0,100,110]).values()]==[2,3,4],
            'disk coverage')
    return dict(status='POST_STOP_CONDITIONAL_SUPPORT_ONLY',
        file_prefix_count=plateau,
        initial_both_same_xyz_and_xy_count=next(i for i in range(plateau)
            if not np.array_equal(l[i],l[0])),
        fresh_budget_cm=disk_limits(l[:plateau],[0,10,25,35,50,100]),
        lidar_position_error_cm=kinematics(l[:plateau],s[:plateau],[0,5,10,25]))


if __name__=='__main__':
    print(json.dumps(support(Path(sys.argv[1]).resolve(strict=True)),allow_nan=False,
                     indent=2,sort_keys=True))

