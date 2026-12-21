"""Fresh state enumeration, polynomial identities, and two IVT certificates.
No third-party library, floating-point comparisons or imports from the proposal.
"""
from iv import *
from collections import Counter
from itertools import product
from math import isqrt
I=Interval
ln2=I(2).log()
def box(x,w):
    return span(Q(x)-Q(w),Q(x)+Q(w))
def point(x):return I.raw(x,x)
d=box('.11002786443835955126181170433498946','1e-34')
b=box('.06237927333824287177366802862640413','1e-34')
assert h(point(d.lo))<ln2/2<h(point(d.hi))
assert h(point(b.lo))+h(point(b.lo+d.hi))<ln2<h(point(b.hi))+h(point(b.hi+d.lo))
a=d+b
slope=((1-a)/a).log()+((1-b)/b).log()
assert slope<I('4.3') and d<I('.111') and I('.1724')<a<I('.1725') and I('.062')<b<I('.063')
print('d',d.show(33),'b',b.show(33),'a',a.show(33))
print('sum of endpoint entropy slopes in nats',slope.show(27))
def law(m,f):
    T=Counter()
    for cfg in product((0,1),repeat=2*m):
        x,y=cfg[:m],cfg[m:]
        err=sum(a!=t for a,t in zip(cfg,f(y)+f(x)))
        T[sum(cfg),err]+=1
    return T
P=law(1,lambda x:x)
O=law(1,lambda x:(0,))
A=law(2,lambda y:(int(all(y)),)*2)
assert P=={(0,0):1,(2,0):1,(1,2):2}
assert O=={(0,0):1,(1,1):2,(2,2):1}
assert A=={(0,0):1,(1,1):4,(2,2):4,(2,4):2,(3,3):4,(4,0):1}
def mul(*polys):
    ans={(0,0):1}
    for poly in polys:
        t=Counter()
        for (i,j),u in ans.items():
            for (k,l),v in poly.items(): t[i+k,j+l]+=u*v
        ans=t
    return ans
def diff(A,B):
    p=Counter(A)
    p.subtract(B)
    return p
J={(2,2):2,(1,0):1,(1,1):1,(1,2):-1,(1,3):-1,(0,1):-2}
assert diff(A,mul(P,P))==mul({(1,1):2,(1,0):-2},J)
assert diff(P,O)==mul({(1,0):1,(1,1):-1},{(1,0):1,(1,1):1,(0,1):-2})
print('polynomials and both factorizations verified')
def sqrt(x):
    assert x>0
    return I.raw(isqrt(x.lo*S),isqrt(x.hi*S)+1)
def moments(L,m,q,r):
    z=t=u=I(0)
    for (i,j),v in L.items():
        s=q**i*r**j*v
        z+=s;t+=s*i;u+=s*j
    D=t/(2*m*z)
    e=u/(2*m*z)
    H=(z.log()/m-2*D*q.log()-2*e*r.log())/ln2
    return (D,e,H,z)
def root(k,r):
    if k==1:q=2*r/(1+r)
    else:
        z=(1-r)*(1+r)**2
        q=4*r/(z+sqrt(z*z+16*r**3))
    dp,ep,hp,zp=moments(P,1,q,r)
    da,ea,ha,za=moments(O if k==1 else A,k,q,r)
    gap=dp-ep-da+ea
    assert gap>0
    w=(dp-ep-d)/gap
    assert 0<w<1
    g=ep+w*(ea-ep)
    eq=(ln2-zp.log()+2*d*q.log())/(-2*(q*r).log())
    return hp+w*(ha-hp)-1,q,w,g,eq,zp
G=[]
for k,r0 in enumerate(['.2892041996206883040119325949824540','.2836179172583445630474547924398654'],1):
    R=box(r0,'1e-31')
    fL,fH=[root(k,point(u))[0] for u in [R.lo,R.hi]]
    assert fL<0<fH
    _,q,w,g,eq,zp=root(k,R)
    assert q<1 and q>0 and min(g.hi,eq.hi)>=max(g.lo,eq.lo)
    if k==2:
        assert I('.452635694306432')<q<I('.452635694308432')
        assert I('.283617917258245')<R<I('.283617917258445')
    print('k',k,'signs at endpoints',fL.show(34),fH.show(34))
    print('  r',R.show(30),'q',q.show(29))
    print('  fraction of',('constant' if k==1 else 'AND'),'=',w.show(27))
    print('  P',zp.show(27),'regret',g.show(26),'dual',eq.show(27))
    G.append(g)
assert G[0]>I('.066786978769610016640873')
assert G[0]<I('.066786978769610016640874')
assert I('.066654452597741451924038')<G[1]<I('.066654452597741451924039')
print('one-probe minus paired two-probe, percentage points',((G[0]-G[1])*100).show(23))
for k,s,t,w in [(1,'.448655379350730','.289204199620689','.14247942'),(2,'.452635694307432','.283617917258345','.204070')]:
    dp,ep,hp,zp=moments(P,1,I(s),I(t))
    da,ea,ha,za=moments(O if k==1 else A,k,I(s),I(t))
    H=hp+I(w)*(ha-hp);D=dp+I(w)*(da-dp);E=ep+I(w)*(ea-ep)
    assert H>1
    print('rounded feasible construction',k,'H',H.show(17),'D0',D.show(17),'Dk',E.show(17))

