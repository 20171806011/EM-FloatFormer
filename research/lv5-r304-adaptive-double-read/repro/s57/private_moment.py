"""Private negative inputs and two adaptive reverse queries. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
if not __debug__:raise RuntimeError('enable assertions')
ql,q=map(Q,('.452635694306432','.452635694308432'))
rl,r=map(Q,('.283617917258245','.283617917258445'))
c,ch=map(Q,('1.1303531785','1.1303531790'))
assert c**2<1+ql**2+2*ql*rl**2<1+q**2+2*q*r**2<ch**2
A,B=Q('.11377026'),Q('.61478232')
assert A<ql*rl/(1+ql*rl)<q/(q+rl)<B
S=10**14
def top(x):return Q(-(-S*x//1),S)
@lru_cache(None)
def rt(t,d):
    a,b=0,4*S
    while b-a>1:
        v=(a+b)//2
        if v**d*t.denominator<t.numerator*S**d:a=v
        else:b=v
    v=Q(b,S)
    assert v**d>=t>=0
    return v
pi=Q('.27614')
lam=Q('.04068')
C=Q('1.00951')
def onebit(t,k):
    L=rt((1-t)**9/(1-pi),8)+rt(t**9/pi,8)
    R=C*(1-lam+lam*c*((1-t)if k==0 else t/q))
    assert L**8<R**9
    print("norm gap x 10^10",(R**9-L**8)*10**10//1)
t=q/(1+q)
assert A<t<B
for x,k in ((A,0),(t,0),(t,1),(B,1)):onebit(x,k)

def local(x,b,h):
    return sum(q**(x+b+u)*r**((x^(b*(1-u)))+(b^x)+(u^h)) for u in (0,1))/c**3
for b in (0,1):
    # when x=1 the guess h=0 always gives a larger weight
    low=sum(ql**(1+b+u)*rl**((1^(b*(1-u)))+(b^1)+u)for u in (0,1))/ch**3
    assert low>local(1,b,1)
a0,a1=map(Q,('.78128810','.03662102'))
weights=(a0,a1)
M=tuple(tuple(top(local(0,b,z)/weights[b])for z in (0,1))for b in (0,1))
nu=a1/(a0+a1)
assert all(M[i][0]<=1 for i in range(2))
R=Q('1.00715')
T=sum(local(1,b,0)for b in (0,1))
assert T+(a0+a1)*R<Q('.99924')
print('unit bound x 10^10',-(-(T+(a0+a1)*R)*10**10//1))

def bit(m,i):return m>>i&1
@lru_cache(None)
def gates(d):
    n=1<<d
    v=[tuple(bit(i,j)for i in range(n))for j in range(d)]
    choices=[(0,)*n,(1,)*n]+v+[tuple(1-a for a in x)for x in v]
    D=set(choices)
    for u,x,y in product(v,choices,choices):
        D.add(tuple(y[i]if u[i]else x[i]for i in range(n)))
    return sorted(sum(a<<i for i,a in enumerate(w))for w in D)
def elim(x,y):
    return rt(max((1-p)*x**3+p*y**3 for p in (A,B)),3)
@lru_cache(None)
def J(d,m,p):
    assert m in gates(d)
    v=[]
    for b in (0,1):
        w=[M[b][bit(m,t)]for t in range(1<<d)]
        for _ in range(d):w=[elim(x,y)for x,y in zip(w[::2],w[1::2])]
        v.append(w[0])
    return top((1-nu)*v[0]**p+nu*v[1]**p)
def show(y,n):return float(rt(y,n))
assert [len(gates(d))for d in range(4)]==[2,4,16,62]
for d in range(4):
    w=max(J(d,m,1)for m in gates(d))
    print('no retained input',d,show(w,1))
    assert w<R
for d in (0,1):
    W=max(J(d,m,9)for m in gates(d))
    print('at least two retained',d,show(W,9))
    assert W<=1
assert C**3<R**4

# One retained input. A nonessential last variable cannot incur a fee.
for d in range(3):
    H=[]
    for m in gates(d+1):
        a,b=divmod(m,1<<(1<<d))
        if a!=b:H.append((J(d,b,9),J(d,a,9)))
    for k in range(4,33):
        w=max((1-pi)*x**k+pi*y**k for x,y in H)
        assert C**9*w<R**(9*k)
        if k==4:print('one retained',d,k,show(C**9*w,9*k))
    w=max(max(x,y)for x,y in H)
    print('tail',d,show(C**9*w**33,9*33))
    assert C**9*w**33<R**(9*33)
print('PASS')
