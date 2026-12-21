"""Arithmetic for the external-cycle theorem. Standard library, Python 3.10+."""
from fractions import Fraction as F
from math import factorial
if not __debug__:raise RuntimeError("Assertions required")
def Q(s):return F(str(s))
q0=Q(".452635694307431");q1=Q(".452635694307433")
r0=Q(".283617917258344");r1=Q(".283617917258345")
B0=1+q0*r0;B1=1+q1*r1
P0=1+q0**2+2*q0*r0**2;P1=1+q1**2+2*q1*r1**2
rho=Q('.1137')
v0=Q('.212');v1=Q('.00349')
pu=Q(".287369");pd=Q(".32577")
du=Q(".001749")
a0=q0*(1-r1);a1=q1*(1-r0)
b0=r0*a0;b1=r1*a1
assert B1**2 < (1-du)**2*P0
assert q1*(1-r0)<pu*B0
assert (1+r1)*a1<pd*P0
assert q0*r0>=rho*B1 and B0-q1>=rho*B1
assert 1-q1*(1-r0)+q0*r0*r0>=rho*P1
assert q0**2-b1+q0*r0**2>=rho*P1
assert 1-2*a1-r1*r1>v0*P1
assert q0*q0*(1-r1*r1)-2*b1>v1*P1
assert r0*r0+a0>=r1 and (q0*r0)**2+b0>=q1*q1*r1
assert r1*(1+q1)**2<P0 and r1**2*(1+q1**2)+2*q1<P0
alpha=rho*v0;beta=rho*v1
k=12;cost=Q(".000014");aux=Q(".00012")
group=1-(1-alpha)**k-(1-beta)**k+(1-alpha-beta)**k
extra=6*(k-1)
wD=cost/beta;wT=cost/(rho*alpha);wG=k*cost/group
assert 0<wT<wD and 2*wD<wG
budget=4*wG+extra*wT+4*aux/alpha
assert 0<budget<1
loss=(4*k+extra)*cost+4*aux
lossU=(k+extra//2)*cost
assert 0<lossU<loss<1
z=2*pd/(1-loss);u=3*pu/(1-lossU)
assert 0<z<u<1
g=20
r=z/u
pU=1/(3-2*u*u)
pM=1/(2-z*z)
assert r*(g+1)<g
assert max(g*r**(g-1),r*g/(g-1))<Q(".8")
assert Q(".8")/(2-u*u)<pU<1
s=(z/2)**g
assert s<g*aux
A=du-pU*u**g/g
C=cost-pM*z**g*2/g-2*s/(g*aux-s)
print("budget, group, walk factors",*(float(a) for a in (budget,group,z,u)))
print("girth, U, B",g,float(A),float(C))
assert A>Q(".000026") and C>Q(".00000125")

# Quantitative comparison with the single-read dual point.
qA=Q(".448655379350730");rA=Q(".289204199620689")
PA=max((1+qA*rA)**2,1+qA*qA+2*qA*rA*rA)
assert ((1+qA)**2/PA)**50*(qA*rA)**13<1
assert q0*r0*sum(F(25,12)**i/factorial(i) for i in range(20))>1
assert Q(".0667869787")-Q(".13")/1000>Q(".0666544532")
