from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, isqrt, prod


def d2(a, b, x, y):
    return (a-x)**2+(b-y)**2


def distances(a,b,r,h,branch):
    return sorted((d2(a,b,branch*r,h),d2(a,b,-branch*r,-h)))


axial_checks = 0
for a, r, h in product(range(-8, 9), range(0,8), range(1,9)):
    assert distances(a,0,r,h,1) == distances(a,0,r,h,-1)
    assert distances(0,a,r,h,1) == distances(0,a,r,h,-1)
    assert distances(a,2,r,h,1) == distances(a,2,r,-h,-1)
    assert F(4,h*h+r*r) > F(4,h*h+(r+1)**2)
    axial_checks += 4


def cardinal(t, xi, xs):
    return prod((t-xj)**2 for xj in xs if xj != xi)


def wturn(t, xs):
    u = [cardinal(t,xi,xs) for xi in xs]
    assert all(w>=0 for w in u) and sum(u)>0
    return sum(w*abs(xi)**3 for w,xi in zip(u,xs))/sum(u)


grid = [F(i,4) for i in range(-4,5)]
rep_mesh = [F(i,6) for i in range(-6,7)]
time_checks = 0
for m in range(8):
    for internal in combinations(grid[1:-1],m):
        xs = [F(-1),*internal,F(1)]
        for x in xs:
            assert wturn(x,xs) == abs(x)**3
            P = prod(x-xi for xi in xs if xi != 0)
            radicand = x*x+F(1,100)*P**2
            assert radicand > 0
            assert x**4*radicand == x**6
            time_checks += 1
        for x in rep_mesh:
            assert 0<=wturn(x,xs)<=1
            time_checks += 1


def sqrt_bounds(q):
    assert q >= 0
    D = 10**22
    k = isqrt(q.numerator * D * D // q.denominator)
    lo,hi = F(k,D),F(k+1,D)
    assert lo*lo <= q < hi*hi
    return lo,hi


def cosine_series(x,m):
    return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(m+1))


def powerbounds(r2s,k):
    r,s = map(sqrt_bounds,r2s)
    lo,hi = k*max(0,s[0]-r[1]), k*(s[1]-r[0])
    assert 0<=lo<=hi<=1
    c_lo,c_hi = cosine_series(hi,7),cosine_series(lo,8)
    assert c_lo>0
    return (
        1/r2s[0]+1/r2s[1]+2*c_lo/(r[1]*s[1]),
        1/r2s[0]+1/r2s[1]+2*c_hi/(r[0]*s[0])
    )


def audit_margin(a,b,r,h,k,far):
    parallel, anti = distances(a,b,r,h,1), distances(a,b,r,h,-1)
    s = a*a+b*b+r*r+h*h
    u,v = 2*a*r,2*b*h
    assert parallel == sorted((s-(u+v),s+(u+v)))
    assert anti == sorted((s-(u-v),s+(u-v)))
    if far:
        if not (k*k*s>=32 and 4*parallel[0]*parallel[1]>=s*s and
                k*(sqrt_bounds(parallel[1])[1]-sqrt_bounds(parallel[0])[0])<=1):
            return False
    else:
        assert k*k*parallel[1]<=1
    I,J = powerbounds(parallel,k),powerbounds(anti,k)
    if far:
        assert J[0]-I[1] >= 24*abs(u*v)/s**3
    else:
        assert I[0]-J[1] >= 4*abs(u*v)/s**3
    return True


near = sum(audit_margin(a,b,r,h,F(1,20),False)
           for a,b,r,h in product(map(F,(1,2,4)),map(F,(1,2,5)),
                                  (F(1,10),F(2,10),F(4,10)),(F(1,10),F(3,10),F(4,10))))
far = sum(audit_margin(a,b,r,h,k,True)
          for a,b,r,h,k in product(map(F,(5,10,12)),map(F,(5,10,12)),
                                   (F(1,100),F(2,100),F(4,100)),
                                   (F(1,100),F(2,100),F(4,100)),map(F,(10,12))))
assert near == 81 and far > 0
a,b,r,h,k = F(10),F(12),F(1,100),F(1,100),F(10)
a_lo,a_hi = powerbounds(distances(a,b,r,h,1),k)
b_lo,b_hi = powerbounds(distances(a,b,r,h,-1),k)
def print_interval(lo,hi,ndig=10):
    scale = 10**ndig
    low_i = lo*scale//1
    high_i = -(-hi*scale//1)
    def as_decimal(m):
        return f"{m//scale}.{m%scale:0{ndig}d}"
    return f"[{as_decimal(low_i)},{as_decimal(high_i)}]"
print(f"axial distance-pair/known-radius tests={axial_checks}")
print(f"analytic interpolation identity and normalized weight cases={time_checks}")
print(f"certified rational annulus power margin tests: near={near}, far={far}")
print("far fixture pass vs return powers:", print_interval(a_lo,a_hi),print_interval(b_lo,b_hi))
print("all controls synthetic; no RF observations or model calls")
