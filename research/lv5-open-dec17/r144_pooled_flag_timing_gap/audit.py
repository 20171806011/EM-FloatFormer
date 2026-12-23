from fractions import Fraction as F
from itertools import combinations,product
import json

def lnsmall(x,n=26):
    z=(x-1)/(x+1)
    a=2*sum(z**(2*k+1)/F(2*k+1) for k in range(n))
    return a,a+2*z**(2*n+1)/((2*n+1)*(1-z*z))
l2,u2=lnsmall(F(2))
def log2bounds(x):
    k=0
    while x<1: x*=2;k-=1
    while x>=2: x/=2;k+=1
    a,b=lnsmall(x)
    return k+a/u2,k+b/l2
def r(d):
    a,b=log2bounds(d); c,e=log2bounds(1-d)
    return 1+d*a+(1-d)*c,1+d*b+(1-d)*e
def add(x,y,scale=F(1,2)):
    return scale*x[0]+y[0],scale*x[1]+y[1]
def fmt(iv):
    assert iv[1]-iv[0]<F(1,10**18)
    return round(float(sum(iv)/2),10)
early=add(r(F(1,10)),r(F(1,4)))
lower=r(F(1,8))
split=add(lower,r(F(9,40)))
assert early[1]< F(4543,10000)<lower[0] and lower[1]<split[0]
lo,hi=F(1,10),F(7,40)
for _ in range(64):
    x=(lo+hi)/2; y=F(7,20)-x
    lhs,rhs=r(x),r(y)
    if lhs[0]>2*rhs[1]: lo=x
    elif lhs[1]<2*rhs[0]: hi=x
    else: break
assert hi-lo<F(1,10**12)
sharp=(r(hi)[0],r(lo)[1])
lo2,hi2=F(1,8),F(1,4)
for _ in range(64):
    y=(lo2+hi2)/2
    x=y*y/(y*y+(1-y)**2)
    rx,ry=r(x),r(y)
    if rx[0]>2*ry[1]: hi2=y
    elif rx[1]<2*ry[0]: lo2=y
    else: break
z=(lo2+hi2)/2
dcrit=(z+z*z/(z*z+(1-z)**2))/2
assert F(83,1000)<dcrit<F(85,1000)
x,y=F(1999,20000),F(4999,20000)
assert r(x)[1]<F(5312,10000) and r(y)[1]<F(18882,100000)
n=200000
a_n,b_n=106300,37790
assert a_n-n*r(x)[1]>60 and b_n-n*r(y)[1]>26
assert F(2**26,n+1)>11 and F(65,24)>F(27,10) and F(27,10)**11>20000
assert (x+y)/2+F(1,20000)==F(7,40)
finite_rate=F(a_n+2*b_n,2*n)
assert finite_rate<lower[0]
# Reproduce the late proof's artificial conditioned-mask estimator on an
# arbitrary finite Boolean controller: invert exact order-specific parity
# predictions with actual/subsampled mask. Use fixed M created before mask.
m,k=4,2; masks=list(combinations(range(m),k))
good=bad=genie=0
for A,B in product(range(1<<m),repeat=2):
    M=(A^B)&3
    def trial(i,G):
        if i in G:
            shift=G.index(i)
            return ((M>>shift)&1)^((B>>i)&1)
        return (M&1)^((B>>G[0])&1)
    for G in masks:
        for i in range(m):
            e=(trial(i,G)!=(A>>i&1))
            if i in G: good+=e
            else: bad+=e
    for i in range(m):
        for G in masks:
            if i in G: genie+=(trial(i,G)!=(A>>i&1))
assert good==genie
norm=(1<<(2*m))*len(masks)
xem=F(good,k*norm); yem=F(bad,(m-k)*norm)
assert F(good+bad,m*norm)==F(k,m)*xem+(1-F(k,m))*yem
print(json.dumps({'half_mask_D_7_40_early':fmt(early),'simple_late_lower':fmt(lower),
   'sharp_scalar_late_lower':fmt(sharp),'scalar_crossover_x':round(float((lo+hi)/2),10),
   'proof_gap_begins_above_D_halfmask':round(float(dcrit),10),
   'finite_m':400000,'finite_rate_exists':str(finite_rate),'finite_large_code_installed':False,
   'genie_simulation_good_error':str(xem),'genie_test_bad_error':str(yem)},indent=2))
