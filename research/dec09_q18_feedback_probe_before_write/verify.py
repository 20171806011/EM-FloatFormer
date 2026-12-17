from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations, product


def r(e,w):
    return (F(1),F(13,8))[e!=w]


def writes():
    G=F(3,4)
    budget={1:F(3,8),2:F(9,16),3:F(3,4)}
    grid=tuple(F(k,8) for k in range(-16,24))
    p=list(product(grid,repeat=3))
    tested=0
    for k in (1,2,3):
        for ss in combinations(range(3),k):
            ss=set(ss)
            good=[]
            for q in p:
                if all(2*r(e,w)*q[e]-q[e]**2>=G
                       for e,w in product(range(3),ss)):
                    good.append(sum(x*x for x in q))
                tested+=1
            target=tuple(F(1,2) if e in ss else F(1,4) for e in range(3))
            assert all(2*r(e,w)*target[e]-target[e]**2>=G for e,w in product(range(3),ss))
            assert min(good)==sum(x*x for x in target)==budget[k]
    print("all 7 nonempty compatible cells: exact write envelopes 3/8,9/16,3/4;",tested,"grid candidates")


def add(a,b):
    return a[0]+b[0],a[1]+b[1]
def neg(a):
    return -a[0],-a[1]
def half(a):
    return a[0]/2,a[1]/2
def sgn(a):
    x,y=a
    sx=(x>0)-(x<0)
    sy=(y>0)-(y<0)
    if not sx or not sy or sx==sy: return sx or sy
    return sx if x*x>2*y*y else sy
def cmp(a,b):
    return sgn(add(a,neg(b)))


def worst_cell(centers,rad):
    bounds=[(add(c,neg(rad)),add(c,rad)) for c in centers]
    vertices=sorted({q for pair in bounds for q in pair},key=cmp_to_key(cmp))
    candidates=vertices+[half(add(a,b)) for a,b in zip(vertices,vertices[1:])]
    return max(sum(cmp(a,x)<=0 and cmp(x,b)<=0 for a,b in bounds) for x in candidates)


def tubes():
    # All numbers in field-amplitude unit τ. Pair entries are a + b √2.
    delta=F(5,8)
    cross=[(F(0),-delta/2),(F(0),F(0)),(F(0),delta/2)]
    same=[(F(0),F(0))]*3
    solo=[(F(1),F(0)),(F(13,8),F(0)),(F(13,8),F(0))]
    at=F(3,8)
    assert worst_cell(cross,(at,F(0)))==2
    assert worst_cell(same,(F(0),F(0)))==worst_cell(solo,(at,F(0)))==3
    assert worst_cell(solo,(F(0),F(0)))==2
    for tag,rad,expected in [
        ("exact", (F(0),F(0)),1),
        ("narrow threshold", (F(0),delta/4),2),
        ("wide threshold", (F(0),delta/2),3),
    ]:
        assert worst_cell(cross,rad)==expected
    for n in range(97):
        rad=F(n,96)
        expect=1 if 8*rad*rad<delta*delta else (2 if 2*rad*rad<delta*delta else 3)
        assert worst_cell(cross,(rad,F(0)))==expect
    print("100 crossed interval suites, exact irrational thresholds included; eta=3/8 gives crossed 2 vs solo 3")


def unit_bank():
    unit=set()
    for a,b in product(range(-4,5),repeat=2):
        x,y=F(a,3),F(b,3)
        n=1+x*x+y*y
        unit.add((2*x/n,2*y/n,(1-x*x-y*y)/n))
    return unit|{(F(0),F(0),F(-1))}


def geometry():
    U=unit_bank()
    coords=[(0,1),(0,2),(1,2)]
    delta=F(5,8)
    count=0
    for u,v in product(U,repeat=2):
        assert sum(z*z for z in u)==sum(z*z for z in v)==1
        A=[u[i]*v[j]+u[j]*v[i] for i,j in coords]
        values=sorted(sum(r(e,w)*A[e] for e in range(3)) for w in range(3))
        assert (values[2]-values[0])**2<=2*delta**2
        assert 2*min(values[2]-values[1],values[1]-values[0])**2<=delta**2
        count+=1
    assert F(1,4)+2*F(13,8)*F(1,8)<1
    assert 2*(1+2*F(13,8))/3==F(17,6)
    print("exact signed unit input/analyzer checks:",count,"; strict passive-cap and equal-sum control")
    print("synthetic modal transfer only; no physical acquisition or model weight write")


if __name__=="__main__":
    writes()
    tubes()
    geometry()
