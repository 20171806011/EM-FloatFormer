"""Synthetic invariance and deterministic error-bound checks; stdlib only."""
import cmath
import json
import math
import random


def unit(x):
    return x/abs(x)


def signature(x,y):
    if len(x)!=len(y) or len(x)<2 or any(abs(z)==0 for z in (*x,*y)):
        raise ValueError("need two equal nonzero tone vectors (length >= 2)")
    l=[math.log(abs(b))-math.log(abs(a)) for a,b in zip(x,y)]
    u=[unit(b)*unit(a).conjugate() for a,b in zip(x,y)]
    return ([b-a for a,b in zip(l,l[1:])],
            [u[j]*u[j+2]*u[j+1].conjugate()**2 for j in range(len(x)-2)])


def recover(v):
    """Canonical representative with first amplitude 1 and first phases 0."""
    d,q=v
    m=[1.]
    u=[1+0j,1+0j]
    for v in d: m.append(m[-1]*math.exp(v))
    step=1+0j
    for w in q:
        step=unit(step*w)
        u.append(unit(u[-1]*step))
    return [a*b for a,b in zip(m,u)]


def product_score(x,y):
    a=y[0]*y[2]*x[1]**2
    b=y[1]**2*x[0]*x[2]
    return abs(a-b)/(abs(a)+abs(b))


def check():
    flat=[1+0j]*3
    symmetric=[1-1j,2+0j,1+1j]
    tilt=[1+0j,2+0j,4+0j]
    assert product_score(flat,symmetric)==1/3 and product_score(flat,tilt)==0
    for y in [symmetric,tilt]:
        d,q=signature(flat,y)
        assert abs(q[0]-1)<1e-14 and max(map(abs,d))>.3
    assert all(abs(a-math.log(2))<1e-14 for a in signature(flat,tilt)[0])

    eps=.06; ncheck=5000
    lbound=-4*math.log1p(-eps); cbound=8*math.asin(eps)
    rng=random.Random(649113)
    maxerr=dict(nuisance=0.,representative=0.,amplitude_bound_fraction=0.,phase_bound_fraction=0.)
    pol=lambda r: cmath.rect(r,rng.uniform(-math.pi,math.pi))
    for _ in range(ncheck):
        n=rng.randrange(3,18)
        x=[pol(rng.uniform(.4,2)) for _ in range(n)]
        y=[pol(rng.uniform(.4,2)) for _ in range(n)]
        c=[pol(rng.uniform(.3,3)) for _ in range(n)]
        a,b=pol(rng.uniform(.3,3)),pol(rng.uniform(.3,3))
        ux,uy=pol(1),pol(1)
        vx=[a*ux**j*r*t for j,(r,t) in enumerate(zip(c,x))]
        vy=[b*uy**j*r*t for j,(r,t) in enumerate(zip(c,y))]
        d,p=signature(x,y)
        dd,pp=signature(vx,vy)
        er=max(abs(j-k) for j,k in zip(d+p,dd+pp))
        rr=recover((d,p))
        z=[b/a for a,b in zip(x,y)]
        first=unit(z[0]); step=unit(z[1])*first.conjugate()
        true=[v/(abs(z[0])*first*step**j) for j,v in enumerate(z)]
        ee=max(abs(a-b)/max(1,abs(b)) for a,b in zip(rr,true))
        xx=[v*(1+pol(rng.uniform(0,eps))) for v in x]
        yy=[v*(1+pol(rng.uniform(0,eps))) for v in y]
        dn,pn=signature(xx,yy)
        ea=max(abs(j-k) for j,k in zip(d,dn))/lbound
        ep=max(abs(cmath.phase(j*k.conjugate())) for j,k in zip(p,pn))/cbound
        for k,v in zip(maxerr,(er,ee,ea,ep)): maxerr[k]=max(maxerr[k],v)
        assert er < 1e-11 and ee < 1e-11 and ea <= 1 and ep <= 1
    return dict(cases=ncheck, relative_noise=eps, identity_checks="<1e-11",
                amplitude_bound_fraction=round(maxerr["amplitude_bound_fraction"],6),
                phase_bound_fraction=round(maxerr["phase_bound_fraction"],6),
                exact_examples=dict(symmetric="1/3", amplitude_tilt="0 for cross-product, log(2) per adjacent ratio"))


if __name__=="__main__":
    print(json.dumps(check(),indent=2))
