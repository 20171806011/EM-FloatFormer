from fractions import Fraction as F
from itertools import product, combinations
from math import floor


def geodesic(x,y):
    delta=(x-y)%1
    return min(delta,1-delta)


def interval_circle_distance(A,B):
    # Closest line-interval distances over all relevant integer copies.
    a,b=A
    c,d=B
    others = range(floor(a-d)-2, floor(b-c)+3)
    return min(max(F(0),a-(d+k),(c+k)-b) for k in others)


def physical_support(theta,rho,beta):
    a,b=sorted((theta*(1-rho),theta*(1+rho)))
    return ((-beta,beta),(a-beta,b+beta),(-b-beta,-a+beta))


def support_dist(theta,rho,beta):
    return min(interval_circle_distance(A,B)
               for A,B in combinations(physical_support(theta,rho,beta),2))


def claimed_dist(theta,rho,beta):
    m=geodesic(theta,0)
    return max(0,min(m-rho*abs(theta),min(2*m,1-2*m)-2*rho*abs(theta))-2*beta)


interval_checks=0
for rho,beta in product((F(0),F(1,10),F(1,4),F(1,3),F(1,2),F(3,4),F(9,10)),
                        (F(0),F(1,120),F(1,50),F(1,10),F(1,3),F(1,2))):
    optimal=1/(3+rho)
    expected=max(0,(1-rho)/(3+rho)-2*beta)
    assert support_dist(optimal,rho,beta)==expected
    for theta in {F(i,120) for i in range(-180,181)}|{optimal,-optimal}:
        actual=support_dist(theta,rho,beta)
        assert actual==claimed_dist(theta,rho,beta)
        assert actual<=expected
        interval_checks+=1

grid_checks=0
for M,d,rho,beta in product((4,8,12,24,36,72),(1,2,3),
                            (F(0),F(1,8),F(1,3),F(1,2)),
                            (F(0),F(1,120),F(1,30))):
    # Require the entire possible effective frequency band to fit Nyquist.
    choices={F(2*d*k,M) for k in range(1,M//2) if (1+rho)*F(k,M)<=F(1,2)}
    best=max(support_dist(t,rho,beta) for t in choices)
    assert best==max(claimed_dist(t,rho,beta) for t in choices)
    grid_checks+=len(choices)
assert support_dist(F(1,3),F(0),F(0))==F(1,3)
assert support_dist(F(1,2),F(0),F(0))==0

weyl_checks=0
for M,k,n,d,phase in product((4,6,8,12,18,24,36),range(-4,5),
                              range(-4,5),range(-3,4),range(-2,3)):
    p1=(k*(n+d)+phase)%M
    p2=(k*n+phase)%M
    assert (p1-p2)%M==(k*d)%M
    # Exact one-word gauge substitution.
    for gauge in (0,F(1,2),M-1):
        assert (gauge+p1)%M==(gauge+k*d+p2)%M
    weyl_checks+=1


def frame(n):
    assert -2<=n<=4
    return 1 if n in (1,3) else 0


def acted(n,k,d,mode):
    amplitude=frame(n+d)
    index = n+d if mode=="M_then_S" else n
    return (amplitude,(k*index)%12 if amplitude else None)


assert all(acted(0, k,1,"M_then_S")== (1,k%12) for k in (-2,2))
assert all(acted(0, k,1,"S_then_M")== (1,0) for k in (-2,2))
for wrong in (-2,-1,0,2):
    assert all(acted(0, k, wrong,mode)==(0,None)
               for k,mode in product((-2,2),("M_then_S","S_then_M")))
for k in (-2,2):
    p,q=acted(1,k,0,"S_then_M"),acted(3,k,0,"S_then_M")
    assert (q[1]-p[1])%12==(2*k)%12 and p[0]==q[0]==1


def qnorm2(z):
    # Encode a+ i b sqrt(3) with exact rationals a,b.
    a,b=z
    return a*a+3*b*b


def sub(a,b):
    return a[0]-b[0],a[1]-b[1]


mid = (F(3,4),F(1,4))
assert qnorm2(sub(mid,(F(1),F(0))))==F(1,4)
assert qnorm2(sub(mid,(F(1,2),F(1,2))))==F(1,4)
print(f"guarded modulation/shift and one-word gauge checks={weyl_checks}")
print(f"rational wrapped phase-arc checks={interval_checks}; hardware-grid checks={grid_checks}")
print("ideal per-lane protected margin: 1/3 turn relative; raw-complex error radius <1/2")
print("unit sign at opposite relative sectors: half-turn aliases, thirds separate")
r=F(1,3)
choices=[F(2*k,12) for k in range(1,6) if (1+r)*F(k,12)<=F(1,2)]
print(f"uncertainty rho=1/3: continuous gap={support_dist(1/(3+r),r,0)} turn, "
      f"M=12 d=1 best permitted gap={max(support_dist(t,r,0) for t in choices)} turn")
