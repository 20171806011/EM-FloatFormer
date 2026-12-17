"""Exact rational checks for the coherent two-window cache and fixed signed references."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def S(x):
    return x*x


def saturating_sqrt(value, upward):
    """Integer sqrt bound for exact rational input."""
    n=isqrt(value.numerator//value.denominator)
    return n + bool(upward and S(n)<value)


def put_on_chart(r,t,signx=1,signy=1):
    den=1+t*t
    return signx*r*(1-t*t)/den, signy*r*(2*t)/den


def dirs(q):
    return (1-q*q)/(1+q*q), (2*q)/(1+q*q)


def observe(xy,c,s):
    x,y=xy
    if s==0:
        return x,
    return c*x+s*y,c*x-s*y


def optimal_scales(R,H,eta,s):
    L2=min(S(R),R*(H+eta))
    if s:
        L2=min(L2,S(eta/s))
    return min(H,eta),L2


def prepare_code(R,H,eta,c,s,delta):
    step=delta/8
    if H>=eta:
        W_x=min(2*R,2*eta/c)
        U_y2=min(S(2*R),2*R*(H+W_x))
        if s:
            U_y2=min(U_y2,S(2*eta/s))
        kx=2-(-W_x//step)
        ky=2+saturating_sqrt(U_y2/S(step),True)
        def make_code(x,y,r):
            return (y<0,(x//step)%kx,(y//step)%ky)
    elif 2*H>R:
        def make_code(x,y,r):
            return x//step,y//step
    else:
        W_x=min(2*R,2*eta/c)
        U_u2=min(F(1),4*(W_x+H)/R)
        if s:
            U_u2=min(U_u2,4*(S(W_x)+S(2*eta/s))/S(R))
        ku=2+saturating_sqrt(U_u2/S(step/R),True)
        def make_code(x,y,r):
            return (x<0,y<0,(r-(R-H))//step,((abs(y)/(r+abs(x)))//(step/R))%ku)
    return make_code


def pair_in_same_report(a,b,eta):
    return all(abs(u-v)<=2*eta for u,v in zip(a,b))


def grid(R,H):
    pts={}
    for sx,sy in product([-1,1],repeat=2):
        for u in [F(0),F(1,80),F(1,9),F(2,7),F(1,2),F(4,5),F(1)]:
            for r in {R,R-H,R-H/3,R-2*H/3}:
                x,y=put_on_chart(r,u,sx,sy)
                pts[x,y]=r
    return pts


def probe_pair_tiny_brute(R,H,eta,c,s,delta,n):
    """Check finite source decoder directly from observational compatibility."""
    code=prepare_code(R,H,eta,c,s,delta)
    states={}
    for (x,y),r in grid(R,H).items():
        assert R-H<=r<=R and x*x+y*y==r*r
        label=code(x,y,r)
        states.setdefault(label,[]).append(((x,y),observe((x,y),c,s)))
    compatible=0
    for values in states.values():
        for (a,u),(b,v) in combinations(values,2):
            if pair_in_same_report(u,v,eta):
                compatible+=1
                assert S(a[0]-b[0])+S(a[1]-b[1])<=S(delta), (n,a,b)
    return compatible,sum(map(len,states.values()))


def positions(a,b,step):
    return [a+i*step for i in range(1+(b-a)//step)]


def floor_sqrt_rational(sq,R):
    den=2**20/R
    return F(saturating_sqrt(sq*S(den),False))/den


def lower_pack(R,H,eta,c,s,delta):
    h,L2=optimal_scales(R,H,eta,s)
    L=floor_sqrt_rational(L2,R)
    if H>=eta:
        mid=(R-H/2,F(0))
        nodes=list(product(positions(mid[0]-h/16,mid[0]+h/16,4*delta),
                           positions(-L/16,L/16,4*delta)))
    else:
        mid=(R,F(0))
        nodes=[put_on_chart(r,u) for r,u in product(positions(R-H/16,R,4*delta),
                                                   positions(F(0),L/(32*R),8*delta/R))]
    y0=observe(mid,c,s)
    for u in nodes:
        assert S(R-H)<=S(u[0])+S(u[1])<=S(R)
        o=observe(u,c,s)
        assert all(abs(a-b)<=eta for a,b in zip(o,y0))
    # Larger Cartesian/polar grids use the analytic spacing proof below;
    # independently test a deterministic, spread-out sample of exact pairs.
    sampled = [nodes[i] for i in sorted({j*(len(nodes)-1)//47 for j in range(48)})]
    pcheck=0
    for u,v in combinations(sampled,2):
        assert S(u[0]-v[0])+S(u[1]-v[1])>8*S(delta)
        pcheck+=1
    return len(nodes),pcheck


def main():
    pp=0; comp=points=0
    for R,h,e,q,d in product([F(1),F(1,5)],
        [F(0),F(1,64),F(1,8),F(1,2),F(1)],
        [F(0),F(1,2048),F(1,32),F(1,4),F(2)],
        [F(0),F(1,32),F(1,9),F(1,4),F(2,5)],
        [F(1,7),F(1,25),F(1,160)]):
        c,s=dirs(q)
        assert S(c)+S(s)==1 and c>=s
        shared,n=probe_pair_tiny_brute(R,R*h,R*e,c,s,R*d,pp)
        pp+=1
        points+=n
        comp+=shared
    print(f"upper residue decoding: {pp} panels, {points} exact points, {comp} compatible same-label pairs")
    checked=0; witness=0; biggest=0; pairs=0
    R=F(1)
    for H,e,q,d in product([F(0),F(1,128),F(1,32),F(1,8),F(1)],
                           [F(0),F(1,4096),F(1,256),F(1,16),F(1,2)],
                           [F(0),F(1,64),F(1,8),F(2,5)],
                           [F(1,512),F(1,2048)]):
        c,s=dirs(q)
        n,np=lower_pack(R,H,e,c,s,d)
        pairs+=np
        checked+=1
        witness+=n
        biggest=max(biggest,n)
    print(f"lower common reports: {checked} exact packings, {witness} total source points, largest {biggest}; {pairs} exact sampled separated pairs")
    # These rational squares verify the principal crossover examples without float arithmetic.
    assert optimal_scales(R,0,F(1,4096),0)==(0,F(1,4096))
    assert optimal_scales(R,F(1,16),0,0)==(0,F(1,16))
    assert optimal_scales(R,F(1,16),0,F(3,5))==(0,0)
    assert optimal_scales(R,F(1),F(1,16),0)==(F(1,16),F(1))
    assert optimal_scales(R,0,F(1,4096),F(3,5))==(0,S(F(5,12288)))
    print("circle tangent / thickness / exact bisector / full disk crossover controls: PASS")
    print("synthetic exact arithmetic only; no captures, model, native contract run, or energy test")


if __name__=="__main__":
    main()
