"""Five rewrites, remaining mass and attached-controller bounds for a shared negative input."""
from fractions import Fraction as F
from itertools import product
if not __debug__:raise RuntimeError('assertions required')
Q,q=map(F,('.452635694306432','.452635694308432'))
R,r=map(F,('.283617917258245','.283617917258445'))
c,C=map(F,('1.1303531785','1.1303531790'))
assert c*c<1+Q**2+2*Q*R**2<1+q*q+2*q*r*r<C*C
def U(x,g):return q**x*r**(x^g)/c
def V(x,g):return Q**x*R**(x^g)/C
def L(x,b,h):
    a,w=x&1,x>>1;d,z=b&1,b>>1
    return U(d,a)*U(z,w)*sum(U(t,h)*U(a,d*(1-t))*U(w,z*(1-t))for t in (0,1))
def A(x,b,k):
    a,w=x&1,x>>1;d,z=b&1,b>>1
    return sum(F(n,10**6)*V(d,g)*V(z,j)*V(a,f)*V(w,l)
        for n,g,j,f,l in [(32939,0,k,0,0),(11056,a,k,d*(1-z),0),
            (4340,k,a,z*(1-d),0),(21630,k,w,0,z*(1-d)),(25462,k,w,0,z)])
P=[[553030,20383,17414,667],[22022,112863,925,4062],[24564,308,108704,3791],[1500,4412,3991,22904]]
D=[[0,0,0,0],[8184,-8184,191,-191],[7917,307,-7917,-307],[1968,0,0,-1968]]
e=F('.06');gaps=[]
for x,b,k,u,h in product(range(4),range(4),range(2),range(2),range(2)):
    if k*u or h<k*(1-(x&1))+u or (x==0 and h!=k+u):continue
    gaps.append(A(x,b,k)+F(P[b][x]+u*D[b][x],10**6)-L(x,b,h))
print('min gap',float(min(gaps)))
assert min(gaps)>0
L0,L1=(1+q*r)/c,(q+r)/c
for b in range(4):
    p,d=P[b],D[b]
    assert min(p)>0 and min(a+w for a,w in zip(p,d))>0
    assert sum(d)==0 and sum(map(abs,d))<=2*e*sum(p)
    for i in range(2):
        if b>>i&1:
            for neg in (0,1):
                assert sum((p[x]+max(d[x],0))*(L0,L1)[((x>>i)&1)^neg] for x in range(4))<sum(p)
        else:assert sum(d[x]for x in range(4)if x>>i&1)==0
eta=F(32939+11056+4340+21630+25462,10**6)
m=[F(sum(p),10**6)for p in P]
cost=eta*F('1.0075')+m[0]+sum(m[1:])/(1-3*e*e/(2*(1-3*e)))
direct=sum(L(0,b,1)+sum(max(L(x,b,h) for h in (0,1))for x in range(1,4))for b in range(4))
print('direct and cost',float(direct),float(cost))
assert max(cost,direct)<F('.9998')
aa=(1+q*r*r)/c
bb=F('.50609')
assert max(aa*L0**2*L1+bb*L1**2*L0,aa*L1**3+bb*L0**3)<F('.813')
for t in [1,2]:
    val=0
    for b in range(4):
        h=(b^((1<<t)-1)).bit_count()
        val+=q**b.bit_count()*(r if h==1 else r**2+(1-R**2)*q**(h==2)/c)/c**2
    assert val<F('.744')
Z=eta*F('1.0075')+sum(m)
tv=F(sum(sum(map(abs,d)) for d in D),2*10**6)
p=F('.018701');z=F('.01990')
print('Z,V,p',float(Z),float(tv),float(tv/Z))
assert tv<=p*Z and p*(1+z)**3<z
print('averaged',float(Z/(1-3*z*z/(2*(1-3*z)))))
assert Z/(1-3*z*z/(2*(1-3*z)))<F('.998314')
print('PASS')
