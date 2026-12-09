from fractions import Fraction as F
from itertools import combinations, product


def add(a,b):
    return a[0]+b[0],a[1]+b[1]
def sub(a,b):
    return a[0]-b[0],a[1]-b[1]
def mul(a,b):
    return a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def mr(a,b):
    return a[0]*b,a[1]*b
def sign(a):
    x,y=a
    sx=(x>0)-(x<0)
    sy=(y>0)-(y<0)
    if not sx or not sy or sx==sy: return sx or sy
    return sx if x*x>2*y*y else sy


def units():
    out={(-F(1),F(0))}
    for n,d in product(range(-25,26),range(1,26)):
        t=F(n,d)
        out.add(((1-t*t)/(1+t*t),2*t/(1+t*t)))
    return sorted(out)


def one_read_collision(axes):
    root=(F(0),F(1,2))
    zero=(F(0),F(0))
    count=0
    for u in axes:
        assert sum(x*x for x in u)==1
        s=min((+1,-1),key=lambda s:abs(u[0]+s*u[1]))
        y=(root,mr(root,s))
        t=add(mr(y[0],u[0]),mr(y[1],u[1]))
        # A coordinate-axis predecessor matches the *exact* projected report.
        j=0 if abs(u[0])>=abs(u[1]) else 1
        q=[zero,zero]
        q[j]=mr(t,1/u[j])
        assert add(mr(q[0],u[0]),mr(q[1],u[1]))==t
        assert sign(sub((F(1),F(0)),add(mul(q[0],q[0]),mul(q[1],q[1]))))>=0
        assert add(mul(y[0],y[0]),mul(y[1],y[1]))==(F(1),F(0))
        assert mul(y[0],y[1])==(F(s,2),F(0)) and mul(q[0],q[1])==zero
        count+=1
    print("arbitrary-axis lower witness construction on",count,"rational unit axes, exact Q(√2) collision")


def upper_and_circle(axes):
    d=80
    points=[(F(i,d),F(j,d)) for i,j in product(range(-d,d+1),repeat=2) if i*i+j*j<=d*d]
    for a,b in points:
        q=a*b
        s2=(a+b)**2/2
        center=(3*s2-1)/4
        assert abs(center-q)<=(1-s2)/4<=F(1,4)
        for v in (-1,1):
            p_plus=(a+v*b)**2/2
            p_minus=(a-v*b)**2/2
            assert (p_plus-p_minus)/2==v*q
    assert max(abs((3*(a+b)**2/2-1)/4-a*b) for a,b in points)==F(1,4)
    for a,b in axes:
        assert (a+b)**2/2-F(1,2)==a*b
    print("diagonal midpoint and signed hybrid:",len(points),"disk points; fixed power:",len(axes),"unit-circle points")


def hidden_old_and_affine():
    n=3
    states=list(product((-1,1),repeat=n))
    ncase=0
    for labels in product(range(4),repeat=len(states)):
        i,k=next((i,k) for i,k in combinations(range(len(states)),2) if labels[i]==labels[k])
        j=next(j for j in range(n) if states[i][j]!=states[k][j])
        assert abs(F(states[i][j],2)-F(states[k][j],2))==1
        ncase+=1
    # At ± eigenpoints the target is even; affine predictions in each
    # pair sum to 2c. q,m below are exact possible offsets from c;
    # every such pair forces at least the constant-prediction error.
    aff=0
    for c,q,m in product((F(i,4) for i in range(-10,11)),repeat=3):
        e=max(abs(c+q-F(1,2)),abs(c-q-F(1,2)),abs(c+m+F(1,2)),abs(c-m+F(1,2)))
        assert e>=max(abs(c-F(1,2)),abs(c+F(1,2)))>=F(1,2)
        aff+=1
    print("arbitrary four-label old encoders on three signs:",ncase,"; affine corner controls:",aff)


def noise():
    eta=F(1,16)
    assert F(3,2)*eta+eta**2<F(1,8)
    tests=0
    for x,y in product(range(-15,16),repeat=2):
        if x*x+y*y>225: continue
        a,b=F(x,15),F(y,15)
        for e,f in product((-eta,F(0),eta),repeat=2):
            val=(a+e)*(b+f)-a*b
            assert val==a*f+e*b+e*f and abs(val)<=F(3,2)*eta+eta**2
            tests+=1
    print("bounded noise rational controls:",tests,"; explicit tolerance 1/8 and per-read radius 1/16")
    print("one common synthetic target, no physical capture, host behavior or Stage10 qualification")


if __name__=="__main__":
    bank=units()
    one_read_collision(bank)
    upper_and_circle(bank)
    hidden_old_and_affine()
    noise()
