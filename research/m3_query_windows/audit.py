"""Deterministic guard-event replay of the unchanged eight-field codec."""
from itertools import product
from pathlib import Path
import os
import sys

base = Path(os.environ.get("M3_BASE", Path(__file__).resolve().parents[1] / "dec08_m3_triple"))
sys.path.insert(0,str(base))
from verify_codec import Codec, R, ONE, TWO, ZERO, floor, inverse_f


def run(exponent):
    c = Codec(exponent)
    rho=c.r/(4*c.H)
    ell=TWO.ln()
    centers=(ZERO,c.sigma,ONE)
    queries=[]
    for t0 in centers:
        queries.extend(t0+rho*R(i)/4 for i in range(-4,5) if ZERO<=t0+rho*R(i)/4<=ONE)
    assert 2*rho<c.sigma and len(queries)==19
    states=[(min(ell,ell*R(i)/6),min(ell,ell*R(j)/5),R(k)/4)
            for i,j,k in product(range(7),range(6),range(5))]
    # Parent codec's structured geometry, including one memory word
    # shared by many distinct states; unlike independent sample points.
    i=floor(R("0.4")/c.H)
    j=floor(R("0.3")/c.H)
    au,_,slope=c.anchor(i)
    collision=[]
    for l,p,w in product(range(c.K),repeat=3):
        zz=c.delta/4+c.fine/3+c.delta*(w+c.sigma*p)
        uu=c.g/4+c.fine/3+c.g*l+zz
        vv=c.b/4+c.coarse/3+c.b*p+zz
        for wrap in (0,3):
            collision.append((inverse_f(au+uu),(vv+wrap*c.T)/slope,j*c.H+zz))
    assert len({c.encode(*x) for x in collision})==1
    states+=collision
    maxe=ZERO
    for s,v,z in states:
        assert ZERO<=s<=ell and ZERO<=v<=ell and ZERO<=z<=ONE
        u=s+s.exp()
        word=c.encode(s,v,z)
        anchor=c.anchor(word[0])[0]
        assert ZERO<=u-anchor<c.H
        for q in queries:
            idx=min(range(3),key=lambda i: (abs(q-centers[i]),i))
            for g in (-c.B,ZERO,c.B):
                actions=[]
                def observe(a):
                    actions.append(a)
                    return v-a*s+g
                center=c.decode(word,idx,observe)
                val=max(R(-3),min(ONE,center-(q-centers[idx])*anchor))
                err=abs(val-(z-q*u))/c.r
                assert err<=R(17)/64,(word,q,g,err)
                assert actions==[(ZERO,c.d,ONE)[idx]]
                maxe=max(maxe,err)
    n=len(states)*len(queries)*3
    print(f"r=2^-{exponent}, K={c.K}, states={len(states)}, same-word states={len(collision)}, "
          f"window queries={len(queries)}, checks={n}, max abs error/r={maxe:.12f}")
    return n


if __name__=="__main__":
    total=sum(run(k) for k in (88,96))
    print(f"{total} deterministic one-read checks; not a Gaussian integral test")
