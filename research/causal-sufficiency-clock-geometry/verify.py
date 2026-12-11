"""Exact finite stress tests for the delayed-read Jordan model. No floats."""
from itertools import product
from math import lcm
from random import Random


def iterate(v, j, d):
    # Direct torus dynamics; deliberately does not use the proof's polynomial.
    x, y, z = v
    for _ in range(j):
        x, y, z = 2*(x+y) % d, 2*(y+z) % d, 2*z % d
    return x, y, z


def centered(t, d):
    return (t + d // 2) % d - d // 2


def run(x, y, z, j, h, p, r, q, noise, d):
    assert d % (q*p) == d % r == 0
    bx = x*r//d
    msg = (y*q//d + z*p*q//d) % q
    xhat = bx*(d//r)
    if j < h:
        zhat = (z + noise) % d
        yhat = ((msg - zhat*p*q//d) % q) * (d//q)
    else:
        yhat = (y + noise) % d
        zhat = ((msg - yhat*q//d) % q) * (d//(p*q))
    actual = iterate((x, y, z), j, d)
    pred = iterate((xhat, yhat, zhat), j, d)
    error = max(abs(centered(u-v, d)) for u,v in zip(actual, pred))
    return error, (xhat-x, centered(yhat-y, d),
                   centered(zhat-z, d if j<h else d//p)), actual, pred


def boundary_grid():
    # All quarter-bin offsets, both signs of perturbation and modular seams.
    cnt = zero_cross = 0
    for h, q in product(range(1,6), (3,4,5)):
        p, r = 2**h, 5
        d = 4*p*q*r
        for x, y, z in product((0, d-1), range(0,d,d//(4*q)), range(0,d,d//(4*p*q))):
            for j in {0,h-1,h,h+1}:
                u = d//(q*p) if j<h else d//q
                for noise in (-u, -u//2, 0, u//2, u):
                    err, (dx,dy,dz), truth, pred = run(x,y,z,j,h,p,r,q,noise,d)
                    assert abs(dx) < d//r
                    assert abs(dy) <= (2 if j<h else 1)*d//q
                    assert abs(dz) <= (1 if j<h else 2)*d//(p*q)
                    # The period removed from dz must be completely invisible.
                    residual = iterate((dx,dy,dz), j,d)
                    assert all((a-b-c)%d==0 for a,b,c in zip(pred,truth,residual))
                    coord = z if j<h else y
                    zero_cross += int(not 0 <= coord+noise < d)
                    cnt += 1
    return cnt, zero_cross


def ceildiv(u,v):
    return (u+v-1)//v


def params(n, a, b):
    # eps=a/b, 2**(-n) <= eps < 2**(1-n)
    h = 1
    while h*2**h < n*n:
        h += 1
    p = 2**h
    r, q = ceildiv(8*b, a), ceildiv(16*h*b, a)
    assert h <= n and n*n <= h*p < 4*n*n
    assert q*p*a <= 68*n*n*b and q*a <= 17*n*b
    d = 4*lcm(r,q*p,128*n*n*b)
    return h,p,r,q,d


def stressed():
    rng = Random(318341)
    cases = 0
    for n in (8,9,10,12,16,17,21,24,31,32,47,60,128):
        for a,b in ((1,2**n), (3,2**(n+1)), (7,2**(n+2))):
            h,p,r,q,d = params(n,a,b)
            dates = set(range(n+1)) if n <= 32 else {0,h-1,h,h+1,n//2,n-1,n}
            def edge(k):
                return (rng.randrange(k)* (d//k)+rng.choice((-1,0,1))) % d
            for _ in range(32):
                x,y,z = edge(r),edge(q),edge(q*p)
                for j in dates:
                    u = a*d//(128*b*(n*n if j<h else n))
                    for noise in [-u, -1, 0, 1, u]:
                        err, _, _, _ = run(x,y,z,j,h,p,r,q,noise,d)
                        assert b*err <= a*d*2**j, (n,h,j,err)
                        cases += 1
    return cases


def mutant():
    # One extra factor of two in P or dropping the cycle one date too soon
    # makes the two indistinguishable inputs antipodal at the release date.
    n = 12
    h,p,r,q,d = params(n, 1, 2**n)
    for bad_p, bad_h in ((p*2,h),(p,h-1)):
        assert d % (bad_p*q) == 0
        z = d//bad_p
        err, _, _, _ = run(0,0,z,bad_h,bad_h,bad_p,r,q,0,d)
        assert 2*err == d and 2**n * err > d*2**bad_h
    return n,h,p


def date_certificate():
    # All date assignments. Check the constants without floating point.
    cnt = 0
    for n in range(65536, 65536+2048):
        k, t = (n.bit_length()-1)//16, n//4
        for a,b,c in product(range(2), repeat=3):
            if a==b:
                f,j = 0,k
            elif a==c:
                f,j = 0,t
            else:
                assert b==c
                f,j = k,t
            assert (64**f)*k <= j-f
            assert 3+2*j < n  # no-wrap margin 4 eps 4^j < 1/2
            cnt += 1
    for e in range(16, 2049):
        n = 2**e
        k, t = e//16, n//4
        assert 64**k * k <= t-k and 3+2*t < n
    return cnt


def small_slices():
    # Exhaust the raw lifted differences of a tiny universal grid at f=0
    # and f=1, testing the 8*eps/t and 8*eps/(t-f) bounds independently.
    checked = 0
    d = 16384
    for f,j in ((0,1),(0,3),(1,3),(1,4)):
        eps = 4 # in grid units
        assert 4*eps*4**j < d//2
        # The coordinate at date f is unwrapped; A^f v must be small.
        for fixed in (1,2):
            for u,v in product(range(-48,49), repeat=2):
                vec = (u,0,v) if fixed==1 else (u,v,0)
                now = iterate(vec,f,d)
                end = iterate(vec,j,d)
                if max(abs(centered(t,d)) for t in now) > 4*eps*2**f:
                    continue
                if max(abs(centered(t,d)) for t in end) > 2*eps*2**j:
                    continue
                assert abs(v)*(j-f) <= 8*eps
                if v==0:
                    assert abs(u) <= 4*eps
                checked += 1
    return checked




def outliers():
    cases = 0
    # Noise much greater than a bin. The guarantee here is linear in
    # |noise| (for the second-moment extension), not a worst-case epsilon.
    for n in (9,12,16,24,32,47):
        h,p,r,q,d = params(n,1,2**n)
        for x,y,z in ((d-1,1,d-1),(0,0,0),(1,d-1,d//2),(d//5,d//9,d//17)):
            for j in (0,h-1,h,n):
                unit = d//(q*p) if j<h else d//q
                for k in (-12345,-15,-2,2,3,46890):
                    for noise in (k*unit + 1,k*unit - d):
                        err,_,_,_= run(x,y,z,j,h,p,r,q,noise,d)
                        scale = 5*n*n if j<h else 2*n
                        assert err <= (d//(4*2**n) + scale*abs(noise))*2**j
                        cases += 1
    return cases


def four_states():
    # Finite independent optimum. Grid unit 1/128. Feasibility checks the
    # full intersection of closed circular target arcs per report fiber.
    # Endpoints are integral, so a nonempty intersection contains a grid point.
    states = [(0,y,z) for y in (0,1) for z in (0,64)]
    def permits(cell, j, sensor):
        classes = {}
        for i in cell:
            obs = states[i][sensor] if sensor else 0
            classes.setdefault(obs, []).append(iterate(states[i],j,128))
        for vs in classes.values():
            for xs in zip(*vs):
                if not any(all(abs(centered(a-x,128)) <= 2**j for x in xs)
                           for a in range(128)):
                    return False
        return True
    def solve(policy):
        good = {}
        for mask in range(1,16):
            cell = [i for i in range(4) if mask>>i & 1]
            if policy == "fixed":
                good[mask] = any(all(permits(cell,j,i) for j in range(8)) for i in (1,2))
            else:
                actions = (1,2) if policy == "late" else (0,)
                good[mask] = all(any(permits(cell,j,i) for i in actions) for j in range(8))
        dp = [0]
        for m in range(1,16):
            dp.append(1+min(dp[m ^ s] for s in range(1,m+1) if s&m==s and good[s]))
        return dp[-1]
    counts = tuple(solve(t) for t in ("none","fixed","late"))
    assert counts == (4,2,1)
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    print("mutants rejected (early switch; extra residue factor), n,h,P:",mutant())
    print("coarse/fine grid trials, including reported-coordinate seam crossings:",boundary_grid())
    print("large-grid exact integer trials with endpoint noise:",stressed())
    print("three-date two-action assignments; plus powers 2^16 through 2^2048:",date_certificate())
    print("small-slice accepted differences checked:",small_slices())
    print("large sensor-outlier path inequalities:",outliers())
    print("four-state minimum cache alphabet (none, fixed, late):",four_states())
