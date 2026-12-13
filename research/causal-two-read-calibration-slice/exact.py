"""Independent exact replay of three finite tables and the k=11/12 transition."""
import hashlib
import itertools
import json
from bisect import bisect_right
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")
half, u, v = Q(1, 2), Q(2, 5), Q(3, 5)
a = (2-Q(1, 2**27))/5
b = 1-a
mu = Q(1, 8192000000)
nu = mu/64
A = lambda x: 1000*x*(x-v)*(x-1)
B = lambda x: 1000*x*(x-u)*(x-1)
d = A(b)/B(b)
tau = (u-a)/(mu*(A(a)+B(a)))
theta = tau + Q(1, 2**80)
assert d == Q(1, 2**27+1)
assert tau == Q(14757395258967641292800, 58028440134135733192491)

def f(t, x):
    r = (1+d)*tau-d*t
    assert 0 <= t <= 1 and 0 < r < 1
    return x + mu*(t*A(x)+r*B(x))

def width(k):
    return nu/2**k

def cutoff(k):
    return Q(9, 64)*(Q(1, 5) + width(k)**2/480)

def orbit(x):
    cuts = set()
    while x not in cuts and x:
        cuts.add(x)
        x = (2*x) % 1
    return cuts

def conditional(q, cell, T, flip):
    """Question revealed last; analytically sum y=+/-1 to cancel square roots."""
    val = p_sum = 0
    # U, H, S independent signs, I uniform in 0,1,2.  Both z branches.
    for U, H, S, z, I in itertools.product((-1,1), (-1,1), (-1,1), (-1,1), range(3)):
        j = cell + ((cell % 2 == 1) != (z == 1))
        sign = 1 if j % 2 else -1
        assert sign == z
        c = half + (1+q[j])/8
        rho2 = 16+9*c*c
        zp = (1+Q(z*(8*U+32*H), 64))/2
        assert Q(3,16) <= zp <= Q(13,16)
        # E[Y | T,I,S,H,j] = S * g / (64*rho); b_j=(4,3*sign*c)/rho.
        # flip=-1 is a deliberately wrong second action, not a new decoder.
        g = (16 + flip*18*H*sign*T*c) if I == 0 else Q(0)
        assert g*g <= 100*rho2   # 27/64 <= p_y <= 37/64
        loss0 = (U-Q(8*sign,64))**2
        # E||3 S e_I - Y rho e0/64||^2.  The y cross term is zero for I!=0.
        loss1 = 9+rho2/4096-6*S*S*g/4096
        val += zp*(loss0+loss1)/48
        p_sum += zp/24
    assert p_sum == 1
    return val

def controller(t, x, q, M, k):
    # Cells use left-inclusive endpoints.  x=1 is a limiting history only.
    orbits = [orbit(x), orbit(b)]
    cuts = sorted(set.union(*orbits))
    assert all((2*r)%1 in [0]+cuts for r in cuts)
    assert len(cuts)+1 == M
    edges = [0, *cuts, 1]
    rows = []
    conditional_risk = {(i,T,s):conditional(q,i,T,s) for i in range(3)
                        for T in (-1,1) for s in (-1,1)}
    costs, wrong = [], []
    labels = set()
    for lo,hi in zip(edges,edges[1:]):
        i = bisect_right([x,b],lo)
        assert hi <= [x,b,1][i]
        table = []
        for bit in (0,1):
            j = bisect_right(cuts, (lo+bit)*half)
            assert edges[j] <= (lo+bit)*half < (hi+bit)*half <= edges[j+1]
            table.append(j)
        mids = [i+(i%2 != z) for z in (0,1)]
        rows.append((table,mids))
        labels.update(2*j+y for j in mids for y in (0,1))
        for at in (lo,hi):
            lam = half+f(t,at)/4
            assert half <= lam <= Q(3,4)
            star = 5-(80+9*lam*lam)/8192
            for flip,out in ((1,costs),(-1,wrong)):
                r = sum((1+T*lam)*conditional_risk[i,T,flip]/2 for T in (-1,1))
                E = 8192*(r-star)
                oracle = Q(9,2)*sum((lam-flip*(half+(1+q[j])/8))**2 for j in mids)
                assert E == oracle
                out.append(E)
    assert labels == set(range(8))
    reached = {0}
    for _ in range(M):
        reached.update({j for i in reached for j in rows[i][0]})
    assert len(reached) == M
    assert min(wrong) > Q(9,4)
    assert max(costs) <= cutoff(k)
    if t==tau:
        assert max(costs)==Q(9,320)
    else:
        assert max(costs)>cutoff(k+1)
    # Convexity in lambda makes these endpoint comparisons uniform over histories.
    record = [list(map(str,cuts)),rows,list(map(str,q))]
    return dict(M=M, K=4, L=len(labels), all_states_reachable=True,
        orbit_sizes=[len(o) for o in orbits], intersection=len(set.intersection(*orbits)),
        table_sha256=hashlib.sha256(json.dumps(record,separators=(',',':')).encode()).hexdigest(),
        endpoint_rows=len(costs), exact_max=str(max(costs)),
        exact_min_wrong_direction=str(min(wrong)), floor_attained=t==tau,
        final_passing_level=None if t==tau else k)

assert all(f(t,b)==v for t in (0,tau,theta,1)) and f(tau,a)==u
assert all(f(tau,r)+f(tau,1-r)==1 for r in [0,a,b,Q(2,9)])
assert f(theta,a)-u > width(12)**2/96
q = [Q(n,5) for n in (-4,-2,2,4)]
e = 2*(f(theta,a)-u)
q11 = [r+e*n/4 for r,n in zip(q,[5,-1,-1,1])]
x12 = a-(1-2*a)/(2**105-2)
assert 2**105*x12%1 == 2*x12
tables = [controller(tau,a,q,54,11),controller(theta,a,q11,54,11),controller(theta,x12,q,133,13)]

# Gradient rows in (u0,u1,u2,u3,e1,e2), L0,R0,L1,R1,L2,R2.
grad = [(1,3,0,0,0,0),(-3,-1,0,0,4,0),(0,-1,3,0,-2,0),
        (0,-3,1,0,0,2),(0,0,1,3,0,-4),(0,0,-3,-1,0,0)]
for s,w in [(1,[9,3,0,8,1,3]),(-1,[3,1,8,0,3,9])]:
    assert sum(w)==24 and min(w)>=0
    assert [sum(p*r for p,r in zip(w,col)) for col in zip(*grad)]==[0]*4+[12*s]*2

# Independent rational bounds for the written refinement of the lower bound.
dist = lambda r:min(r%1,1-r%1)
assert min(map(dist,orbit(a)|orbit(b)))==Q(3,16)
small = Q(1,10**11)
assert A(b)-d*B(b)==0
assert 47+32000*small < A(a)-d*B(a) < 49-32000*small
assert 2**26*(5*small+Q(1,2**27))<Q(3,5)
assert 2**25*(5*small+Q(1,2**27))<Q(3,10)
assert Q(3,16)-small*2**26 > Q(181,1000)
delta = width(12)
eta = (delta/3+delta**2/2+abs(f(theta,a)-u))*Q(32,31)
assert 2**50*eta < Q(181,1000)
assert abs(f(theta,a)-u)>delta**2/96
assert Q(47,8192000000*2**80)>delta**2/96
assert (Q(49,8192000000*2**80)+delta**2/96)*Q(32,31)*2**104 < Q(181,1000)
# Rational root obstruction (coefficient order constant to cubic).
r=(1+d)*tau-d*theta
poly = [-u,1+1000*mu*(theta*v+r*u),-1000*mu*((1+v)*theta+(1+u)*r),1000*mu*(theta+r)]
from math import lcm
D=lcm(*(c.denominator for c in poly))
coeff=[int(c*D) for c in poly]
assert [i%7 for i in coeff]==[4,0,1,3]
assert [(p,q) for p in range(7) for q in range(7)
        if sum(c*p**i*q**(3-i) for i,c in enumerate(coeff))%7==0]==[(0,0)]
assert D*nu<2**166
print(json.dumps(dict(tau=str(tau),theta=str(theta),alpha=str(a),beta=str(b),x12=str(x12),
    first_unaffordable_level=12,tables=tables,dual_weights_checked=2,
    written_k12_interval=[103,133],finite_field_pairs_checked=49,D=D,
    cubic_coefficients=coeff),indent=2,sort_keys=True))
