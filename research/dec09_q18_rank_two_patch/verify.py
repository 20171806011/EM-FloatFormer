"""Exact rational certificate checks for a synthetic four-mode patch frontier."""
from fractions import Fraction as F
from itertools import product
from random import Random


def det(a):
    return a[0]*a[3]-a[1]*a[2]


def adj(a):
    return a[3], -a[1], -a[2], a[0]


def mul(a,b):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))
                 for i,j in product(range(2), repeat=2))


def scaled(a,s):
    return tuple(s*x for x in a)


def inverse(a):
    return scaled(adj(a),1/det(a))


def adj_abs(b):
    return b[3], b[1], b[2], b[0]


def ratio(a,b,s):
    x,y,z,w = (min(j,s*k) for j,k in zip(a,adj_abs(b)))
    return (x*w+y*z)/s


def exact_solver(a,b):
    # Solve the squared common multiplier. Actual witness A and B each
    # equal sqrt(lambda) times the returned rational coefficient matrices.
    limits=adj_abs(b)
    s=max({x/y for x,y in zip(a,limits)}, key=lambda s:ratio(a,b,s))
    lam=1/ratio(a,b,s)
    w=list(min(x,s*y) for x,y in zip(a,limits))
    w[2] = -w[2]
    return lam,s,w,scaled(inverse(w),1/lam)


def region_bounds(a,b):
    """Independent polynomial enumeration of the 16 possible cap-active patterns."""
    limits=adj_abs(b)
    for mode in product([0,1],repeat=4):
        pivot=[x/y for x,y in zip(a,limits)]
        lower = max((p for m,p in zip(mode,pivot) if not m),default=F(0))
        upper = min((p for m,p in zip(mode,pivot) if m),default=None)
        if upper is not None and lower > upper:
            continue
        c=[F(0)]*3
        entries=[l if m else u for m,u,l in zip(mode,a,limits)]
        c[mode[0]+mode[3]] += entries[0]*entries[3]
        c[mode[1]+mode[2]] += entries[1]*entries[2]
        for s in {lower, upper}:
            if s and s>0:
                yield c[0]/s+c[1]+c[2]*s


def exact_witness(a,b,lam,s,z,w):
    assert lam*det(z)==s
    assert scaled(mul(w,z),lam)==scaled(mul(z,w),lam)==(1,0,0,1)
    assert all(abs(x)<=y for x,y in zip(z,a))
    assert all(abs(x)<=y for x,y in zip(w,b))


def solve_general():
    tested=0
    for caps in product([F(1,2),F(1),F(2)],repeat=8):
        a,b=caps[:4],caps[4:]
        lam,s,z,w=exact_solver(a,b)
        exact_witness(a,b,lam,s,z,w)
        assert 1/lam==max(region_bounds(a,b))
        tested+=1
    print(f"directed exact-zero geometries: {tested} exhaustive profiles and attained inverse certificates")

    rng=Random(18042)
    for _ in range(1024):
        a,b=[[F(rng.randint(1,51),rng.randint(1,37)) for _ in range(4)] for _ in range(2)]
        lam,s,z,w=exact_solver(a,b)
        exact_witness(a,b,lam,s,z,w)
        assert 1/lam==max(region_bounds(a,b))
        for step in [F(1,7),F(1,2),F(2),F(11,4)]:
            assert ratio(a,b,s*step)<=1/lam
    print("directed rational heterogeneity: 1024 region checks and attained inverse certificates")


def two_arms(a,b):
    return [a,b,b,a], [b,a,a,b]


def check_controls():
    same=exact_solver([F(1)]*4,[F(1)]*4)[0]
    assert same==F(1,2)
    a,b=F(19,10),F(1,10)
    c,d=two_arms(a,b)
    lam,s,z,w=exact_solver(c,d)
    assert lam==F(950,181)
    exact_witness(c,d,lam,s,z,w)
    assert F(1,2)/(b*b)==50
    eps=F(1,100); t=F(1)
    assert t*eps<1
    lhs=1-t*t*eps*eps
    rhs=2*t*t*a*b+eps*t**3*(a*a+b*b)
    assert lhs==F(9999,10000), lhs
    assert rhs==F(2081,5000), rhs
    assert lhs>rhs
    assert 1/eps**2 == 10_000
    assert 1/(2+eps)**2 == F(10000,40401)
    for n in range(2,514):
        b=F(1,n); a=2-b
        c,d=two_arms(a,b)
        lam,s,z,w=exact_solver(c,d)
        assert lam==a/(b*(a*a+b*b))
        assert F(1,2)/(b*b)/lam==(a*a+b*b)/(2*a*b)
        # Universal exact finite witness for spectra/row sums of old caps.
        assert sum(c[:2])==sum(c[2:])==sum(d[:2])==sum(d[2:])==2
        exact_witness(c,d,lam,s,z,w)
    print("zero within-group: balanced rank two = 1/2; directed rank two = 950/181; same-block symmetric rank two = 50")
    print("positive within-group: same rank one = 10000, same rank three = 10000/40401; balanced rank two <= 1/2, directed excludes 1")
    print(f"balanced/directed and symmetry frontiers: 512 exact analytic instances; exclusion {lhs}>{rhs}")
    print("synthetic exact arithmetic only; no trained patch, RF acquisition, or energy run")


if __name__=="__main__":
    solve_general()
    check_controls()
