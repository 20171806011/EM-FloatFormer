from fractions import Fraction as F
from itertools import product
from math import comb
if not __debug__:raise RuntimeError('assertions required')
Q,q=map(F,('.452635694306432','.452635694308432'))
R,r=map(F,('.283617917258245','.283617917258445'))
c=F('1.1303531785')
assert c*c<1+Q**2+2*Q*R**2
A=(1+q*r*r)/c
B=(q+r*r)/c
L=(1+q*r)/c
M=(q+r)/c
l=F('.97');h=F('1.04')
assert 0<M<L<1 and A>B and 1+Q*R*R>(q+r*r)*h*h
assert (A*l**32+q*B*h**32)/c<F(".969")
assert (q*A+B*h*h)/c<F('.82')
def cap(k,j):
    d=abs(k-2*j)
    if d==0:return r**j
    P=F(1) if 2*j<k else q
    V=A if 2*j<k else B*h*h
    return r**min(j,k-j)*(r**(d-1)*V+(1-r**(d-1))*P/c)
for k in range(2,5):
    for m in range(k+1):
        z=sum(comb(k-m,i)*comb(m,j)*q**(i+j)*cap(k,m+i-j)
              for i in range(k-m+1) for j in range(m+1))/c**k
        assert z<F('.97')
assert 1+Q**2+2*Q*R**2>(1+q*r)**2 and A>B*h*h and A*L**5+B*h*h*M**5<F('.97')
assert 1+Q*R**2>r*(1+q) and Q+R**2>r*(1+q)
assert r*(1+q)/(Q+R**2)<F('.774') and M<F('.774')
assert max(F('.774')+q*r**2,F('.774')*r+q*r)/(1+Q*R**2)<l
D=10**8
def ceil(x):return -(-D*x//1)
def bound(i,active):
    a,b,m=[(1,1,c),(1,r,1+Q*R**2),(r,1,Q+R**2)][i]
    if i==1:
        b/=l
        if active:a/=l
    return tuple(ceil(z/m) for z in [a,a*r,q*r*b,q*b])
def rev(t):
    a,b,x,y=t
    return b,a,y,x
def mul(v,w):
    a,b,x,y=v
    e,f,z,t=w
    return a*e+b*z,a*f+b*t,x*e+y*z,x*f+y*t
def tr(v):return v[0]+v[3]
mat=[[p for i in range(3) for p in (bound(i,e),rev(bound(i,e)))]for e in (False,True)]
def path(word,closed):
    last=word[-1] if closed else 4
    v=(1,0,0,1)
    for i in word:
        v=mul(v,mat[last in (1,4)][i])
        last=i
    return v
for i,j in product(range(6),repeat=2):
    if i==j==0:continue
    bonus=h*h if i==j==4 else h if {i,j}=={1,5} else 1
    assert tr(path([i,j],True))<bonus*D**2
for d in (3,4):
    f=max(sum(z*z for z in path(w,False)) for w in product(range(6),repeat=d))
    t=max(tr(path(w,True)) for w in product(range(6),repeat=d))
    assert f<D**(2*d) and t<D**d
    print('length',d,'F-squared',float(F(f,D**(2*d))),'trace',float(F(t,D**d)))
p0=((1+Q*R*R)/(1+q*q+2*q*r*r),Q*(Q+R*R)/(1+q*q+2*q*r*r))
def W(x,z):return q**x*r**(x^z)/c
def ceilroot(v,n):
    b=2*D
    a=0
    while b-a>1:
        t=(a+b)//2
        if F(t,D)**n<v:a=t
        else:b=t
    assert F(b,D)**n>=v
    return F(b,D)
def pow16(w,t):return ceilroot(w**16/t,15)
def norm(w):return ceilroot(sum(pow16(w[i],p0[i]) for i in range(2))**15,16)
U,V=[norm([W(i,b)for i in (0,1)])for b in (0,1)]
L0,L1=[ceilroot(1/p0[i],16)for i in (0,1)]
assert V<U<1 and L0>q*L1
assert (U**4+q*V**4)/c<1 and (L0*L**4+q*L1*M**4)/c<1
for k in range(4):
    for b in range(k+1):
        xval=yval=0
        for u in product((0,1), repeat=k):
            d=sum(bit^(j<b)for j,bit in enumerate(u))
            P=q**sum(u)/c**k
            E=P*r**d,P*r**(k-d)
            J=[[E[y]*W(y,g)for y in (0,1)]for g in (0,1)]
            if (k,b)==(1,0):
                x=u[0]
                base=[Q**(x+y)*R**(2*(x^y))/(1+q*q+2*q*r*r)for y in (0,1)]
                assert sum(J[1-x])<p0[x]
                assert sum(pow16(J[1-x][y],base[y])for y in (0,1))<p0[x]
                continue
            xval+=pow16(max(map(sum,J)),p0[0]**(k-sum(u))*p0[1]**sum(u))
            yval+=max(map(norm,J))
        if (k,b)!=(1,0):
            print(k,b,float(xval),float(yval))
            assert xval<1 and yval<1
print('PASS')
