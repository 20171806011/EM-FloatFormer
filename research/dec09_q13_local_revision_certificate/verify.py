from fractions import Fraction as F
from itertools import combinations, product


def clip(cap,z,r,g):
    a,b=cap
    a,b=max(a,z+g-r),min(b,z+g+r)
    return range(a,b+1) if a<=b else range(0)


def sign(v):
    return (v>0)-(v<0)


def exact_certificate(values):
    s={sign(v) for v in values}
    if not s: return "invalid"
    if s=={1}: return "+"
    if s=={-1}: return "-"
    return "?"


def guard(c1,c2,z1,z2,r1,r2,g):
    l1,u1=c1
    l2,u2=c2
    if not(l1-z1-r1<=g<=u1-z1+r1 and l2-z2-r2<=g<=u2-z2+r2):
        return "invalid"
    if l1>u2 or g<l1-z2-r2 or g>u2-z1+r1 or z1-z2>r1+r2: return "+"
    if l2>u1 or g<l2-z1-r1 or g>u1-z2+r2 or z2-z1>r1+r2: return "-"
    return "?"


def small_cases():
    caps=[(a,b) for a in range(-2,3) for b in range(a,3)]
    total=nest=no_equal=0
    for c1,c2,z1,z2,r1,r2 in product(caps,caps,range(-1,2),range(-1,2),range(3),range(3)):
        seen=set()
        for g in range(-5,6):
            c=exact_certificate(a-b for a,b in product(clip(c1,z1,r1,g),clip(c2,z2,r2,g)))
            assert c==guard(c1,c2,z1,z2,r1,r2,g)
            seen.add(c)
            total+=1
        if {"+","-"}<=seen:
            assert (c1[0]<c2[0] and c2[1]<c1[1]) or (c2[0]<c1[0] and c1[1]<c2[1])
            nest+=1
        if c1==c2 and abs(z1-z2)<=r1+r2:
            assert not {"+","-"}&seen
            no_equal+=1
    print("guard vs exact bounded truth cells:",total,"; both strict signs require nesting in",nest,"settings; equal-cap nulls:",no_equal)


def old_x_feasible(x,y,t,r1,r2):
    # Re-express gain as t+g. Intersect its independent allowable intervals.
    left=max(t,x-r1,y-r2)
    right=min(t+6,x+r1,y+r2)
    return left<=right


def fixture():
    samples=0
    for X,Y in product(range(301),range(100,201)):
        x,y=F(X,100),F(Y,100)
        assert old_x_feasible(x,y,-1,F(1,10),1)==old_x_feasible(x,y,-3,F(1,10),1)==(abs(x-y)<=F(11,10))
        samples+=1
    expected = [("++",(24,26,15,20)),("--",(4,6,10,15))]
    for t,(want,limits) in zip((-10,-30),expected):
        x,y=clip((0,30),t,1,35),clip((10,20),t,10,35)
        assert (min(x),max(x),min(y),max(y))==limits
        a=exact_certificate(u-15 for u in x)
        b=exact_certificate(u-v for u,v in product(x,y))
        assert a+b==want
    assert guard((0,30),(10,20),-10,-10,1,10,15)!="invalid"
    assert guard((0,30),(10,20),-30,-30,1,10,15)=="invalid"
    print("same old joint-support check:",samples,"; common gain 3.5 gives (+,+) vs (-,-); gain 1.5 valid vs inconsistent")


def family():
    q=0
    for n in range(2,57):
        t=[-2+F(i,n-1) for i in range(n)]
        rx=F(1,4*n)
        for a,b in combinations(t,2):
            g=F(3,2)-(a+b)/2
            aa,bb=a+g,b+g
            assert 1<=aa<bb<=2 and 0<=g<=6
            assert 0<=aa-rx<=aa+rx<F(3,2)<bb-rx<=bb+rx<=3
            assert max(1,aa-1)<=min(2,aa+1) and max(1,bb-1)<=min(2,bb+1)
            q+=1
    print("common-offset cache clique: sealed threshold conflicts",q,"; n=2..56 exact gains")
    print("synthetic mathematical replay only; no physical source or host scores")


if __name__=="__main__":
    small_cases()
    fixture()
    family()
