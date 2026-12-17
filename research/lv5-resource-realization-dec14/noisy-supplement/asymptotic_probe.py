"""Floating-only convergence diagnostic; core exact rational checks are separate."""
import json
import math


def integral(a, b, z, cells=8192):
    u = [(a+(b-a)*(i+.5)/cells) for i in range(cells)]
    return math.fsum(math.erf(z/(2*math.sqrt(2*x*(1-x)))) for x in u)/cells


def finite(a, b, n, t, r):
    grid=[a+(b-a)*(i+.5)/n for i in range(n)]
    logs=[(math.log(p), math.log1p(-p)) for p in grid]
    masses=[]
    for s in range(t+1):
        lp=math.lgamma(t+1)-math.lgamma(s+1)-math.lgamma(t-s+1)-math.log(n)
        w=sorted((s*u+(t-s)*v for u,v in logs),reverse=True)
        masses.append(math.fsum(math.exp(lp+z) for z in w[:r]))
    return math.fsum(masses)


if __name__=="__main__":
    a,b=.2,.8
    rows=[]
    for n,t,r in [(80,100,16),(240,400,24),(800,1600,40)]:
        z=(b-a)*r*math.sqrt(t)/n
        v=finite(a,b,n,t,r)
        lim=integral(a,b,z)
        rows.append(dict(n=n,t=t,r=r,lambda_scaled=round(z,9),
                         finite=round(v,12),gaussian=round(lim,12),
                         abs_difference=round(abs(v-lim),12)))
    print(json.dumps(rows,sort_keys=True,indent=2))
