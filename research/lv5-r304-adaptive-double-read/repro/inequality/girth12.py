"""Integer/rational checks for girth12.md. Python >= 3.10, standard library."""
from fractions import Fraction as Q
from math import comb, factorial
assert __debug__
q0,q1=(Q(452635694307432+i,10**15) for i in (-1000,1000))
r0,r1=(Q(283617917258345+i,10**15) for i in (-100,100))
B0,B1=1+q0*r0,1+q1*r1
P0=1+q0*q0+2*q0*r0*r0
assert B1**2 < (1-Q('0.00174'))**2*P0
p=Q('.287369')
assert q1*(1-r0)/B0<p
c0=(1-q1+q0*r0)/B1
c1=q0*r0/B1
eta=r1/(1-q1+q0*r0)
assert 0<eta<1 and c0>q1*r1/B0
p0=q0*(1-r1)/B1
A=(1-eta**4)*c0
L,S,D=map(Q,['.05045','.00753','.04030'])
def lower_neg_log(x):
    assert 0<x<1
    return sum(x**k/k for k in range(1,8))
assert lower_neg_log(A*((c0+c1)*c1+p0*c1**2))>L
assert lower_neg_log(A*c1**2)>S
assert lower_neg_log(A*c0*c1)>D
assert 0<S<D<L and S+D<L
C=4*L-2*S-D
M=L-3*S/4
assert C==Q('.14644') and M==Q('.0448025')
# At p <= 0.287369, 3p exp(M) is below the chosen endpoint.
def exp_hi(x):
    assert 0<x<1
    return sum(x**k/factorial(k) for k in range(10))+2*x**10/factorial(10)
b=Q('.90162')
a=Q('.7745')
x=Q('0.6')
assert 2*p<a<3*p<3*p*exp_hi(M)<b<1 and a*a<x
def integrate(lo,hi,fun):
    n=2048
    h=(hi-lo)/n
    scale=10**15
    val=0
    for i in range(n):
        z=fun(lo+h*i,lo+h*(i+1))
        assert z>0
        val += (z.numerator*scale+z.denominator-1)//z.denominator
    return val*h/scale
I1=C/M*integrate(3*p,b,lambda u,v:v**11/(3-2*v*v))
def cost(u,v):
    assert u>2*p and 1-v*v+p*u>0
    return p*v**11*(1/u+1/(u-2*p))/(1-v*v+p*u)
I2=integrate(a,3*p,cost)
assert I1<Q('.02275') and I2<Q('.02752') and I1+I2<L
print('integral upper sums < 0.02275 and 0.02752, total < L = 0.05045')

# Bivariate degree <= (6,6) on [0,1] x [-1,1].
# T[j][m] = coefficient of t^m in cos(j arccos(t)).
T=[[1]+[0]*6,[0,1]+[0]*5]
for j in range(2,7):
    T.append([2*([0]+T[j-1])[k]-T[j-2][k] for k in range(7)])
coef=[None,-4110,-2262,-874,297,1339]
K=Q('0.00419')
F=[[Q(0) for j in range(7)] for i in range(7)]
for d,e,c in [(0,0,1),(1,1,-2*x),(2,0,x*x)]:
    F[d][e]+=K*c
    for j in range(1,6):
        for m in range(j+1):
            F[d+j-1][e+m]-=c*Q(coef[j],10**6)*T[j][m]
for m in range(7):
    F[5][m]-=x**6*T[6][m]/12
    F[6][m]+=x**7*T[5][m]/12
from math import lcm
den=lcm(*(v.denominator for row in F for v in row))
G=[[int(v*den) for v in row] for row in F]
def transform(poly,i,n):
    # p(s) -> n^6 (1+y)^6 p((i+(i+1)y)/(n(1+y))).
    out=[0]*7
    for j,v in enumerate(poly):
        if not v:continue
        for b in range(j+1):
            t=v*n**(6-j)*comb(j,b)*i**(j-b)*(i+1)**b
            for c in range(7-j):
                out[b+c]+=t*comb(6-j,c)
    return out
nr,nt=4,16
count=0
for i in range(nr):
    H=list(zip(*(transform(col,i,nr) for col in zip(*G))))
    for j in range(-nt,nt):
        for row in H:
            f=transform(row,j,nt)
            assert min(f)>=0,(i,j,min(f))
            count+=len(f)
assert K*3*p*p/x<Q('.001731')
print('verified',count,'nonnegative coefficients for the spectral polynomial')
print('girth >= 12, log excess/N < .001731 < .00174 < log(sqrt(P)/B)')
