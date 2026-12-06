"""Exact rational synthetic P1 test for late temperature/flux questions."""
import json
import math
from fractions import Fraction as F


def stiffness(w,n):
    d=[n*(b-a) for a,b in zip(w,w[1:])]
    return [-d[0]]+[a-b for a,b in zip(d,d[1:])]+[d[-1]]


def sample(n,a):
    h=F(1,n)
    x=[i*h for i in range(n+1)]
    w=[2+t-t*t/2 for t in x]
    f=[h/2]+[h]*(n-1)+[h/2]
    kw=stiffness(w,n)
    assert kw[1:-1]==f[1:-1]
    assert f[-1]-kw[-1]==0  # reference reaction equals analytic flux
    cache=w.copy(); cache[-2]+=a*h
    kc=stiffness(cache,n)
    e=[b-c for b,c in zip(cache,w)]
    r=[b-c for b,c in zip(f,kc)]
    assert min(w+cache)>=2
    assert max(map(abs,e))==a*h
    assert r[-1]==a and sum(t*q for t,q in zip(x[1:-1],r[1:-1]))==-a
    assert sum(t*q for t,q in zip(x,r))==0
    en=sum((u-v)**2*n for u,v in zip(e,e[1:]))
    assert en==2*a*a*h
    return dict(grid=n, max_temperature_error_bound=float(a*h/2),
        weak_residual_dual_norm=round(math.sqrt(float(en)),9),
        wall_reaction_error_without_interior_correction=str(r[-1]),
        wall_reaction_error_with_interior_correction="0")


def loads():
    # f=2 on one half, and zero on the other half, endpoint difference 1/2.
    vals=[]
    for l,r in [(F(0),F(1,2)),(F(1,2),F(1))]:
        total=2*(r-l)
        moment=r*r-l*l
        vals.append(dict(total=str(total),moment=str(moment),right_outward_flux=str(moment-F(1,2))))
    assert vals[0]["total"]==vals[1]["total"] and vals[0]["right_outward_flux"]!=vals[1]["right_outward_flux"]
    return vals


def run():
    rows=[sample(n,F(1,4)) for n in (8,32,128,512,2048)]
    checked=0
    for n in range(3,81):
        for amp in (F(1,7),F(1,4),F(3,5)):
            sample(n,amp);checked+=1
    return dict(mesh_sweep=rows,exact_additional_checks=checked,equal_total_source_witness=loads())


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
