from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations, product


def unit(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)


def abscissas(n=64):
    return sorted((x,w) for w,x in (unit(F(k,n)) for k in range(-n+1,n)))


def stab(samples,r):
    intervals=sorted((x+r/w,x-r/w) for x,w in samples)
    centers=[]
    for hi,lo in intervals:
        if not centers or centers[-1]<lo:
            centers.append(hi)
    return centers


def sampled_cover(samples):
    # Exact minimax on a finite grid only, via rational interval stabbing.
    cuts={F(0)}
    for (a,w),(b,v) in combinations(samples,2):
        cuts.add((b-a)/(1/w+1/v))
    cuts=sorted(cuts)
    synopsis=[]
    for k in (1,2,4,8,16,32):
        left,right=0,len(cuts)-1
        while left<right:
            m=(left+right)//2
            if len(stab(samples,cuts[m]))<=k: right=m
            else: left=m+1
        opt=cuts[left]
        assert len(stab(samples,opt))<=k
        assert left>0 and len(stab(samples,cuts[left-1]))>k
        pts=stab(samples,opt)
        assert max(w*min(abs(x-c) for c in pts) for x,w in samples)==opt
        synopsis.append((k,(k*opt*10**6).__floor__()))
    print("exact weighted interval grid:",len(samples),"points;",len(cuts),"candidate radii; floor(1e6 K R_grid):",synopsis)


def axis_for(z,G):
    def zz(t):
        return G*unit(t)[1]
    lo,hi=F(-1),F(1)
    for _ in range(27):
        m=(lo+hi)/2
        if zz(m)<=z: lo=m
        else: hi=m
    a,b=unit(lo)
    assert abs(G*b-z)<=G*F(4,2**27)
    assert a*a+b*b==1 and a>=0
    return a,b


def construction(samples):
    count=0
    best={}
    for K,G in product((1,2,4,8,16,32,64),(F(2),F(8),F(32),F(128))):
        z=[F(2*i+1-K,K) for i in range(K)]
        axes=[axis_for(c,G) for c in z]
        actual=[G*b for a,b in axes]
        assert all(abs(c)<=1 for c in actual)
        cuts=[(a+b)/2 for a,b in zip(z,z[1:])]
        errors=[]
        for x,w in samples:
            # Comparisons only; no switch index enters the affine decoder.
            a,b=axes[bisect_right(cuts,x)]
            for y in (-w,w):
                read=a*x+b*y
                actual_output=G*read-G*x
                error=abs(actual_output-x*y)
                assert error<=F(1,K)+1/G+G*F(4,2**27)
                errors.append(error)
                count+=1
        if K==8:
            best[G.numerator]=(max(errors)*10**6).__floor__()
    print("two physical projections, exact rational switching:",count,"endpoint controls; K=8 sampled errors ×1e6 floors:",best)


def two_states(samples):
    errors=[]
    for x,w in samples:
        a,b=F(4,5),F(3 if x>=0 else -3,5)
        assert a*a+b*b==1
        for y in (-w,w):
            read=a*x+b*y
            out=(5*read-4*x)/9
            errors.append(abs(out-x*y))
    assert max(errors)==F(1,3)
    print("two fixed unit switch directions, one sign comparison, affine error 1/3 on",len(errors),"controls")


def gain_obstruction():
    pts=(F(-3,4),F(-1,2),F(-1,4),F(1,4),F(1,2),F(3,4))
    axes=[unit(F(j,8)) for j in range(-8,9)]
    cnt=0
    for K,G,c,alpha in product((1,3,7),(F(0),F(1,4),F(1),F(4),F(16)),
                                (F(-2,3),F(-1,10),F(0),F(1,7),F(2)),
                                (F(-9),F(-1),F(0),F(1),F(9))):
        axes1=axes[4:4+K]
        E=F(0)
        vals={}
        for x in pts:
            # These ±1/2 inner endpoints are legal at all six abscissas.
            best,a,b=min((max(abs(c+alpha*x+G*(a*x+b*y)-x*y) for y in (-F(1,2),F(1,2))),a,b)
                         for a,b in axes1)
            E=max(E,best)
            A,B=G*a,G*b
            r0=c+x*alpha+x*A
            p=x**4+(c+x*alpha)**2-G*G*x*x
            assert p==x*x*(x*x-B*B)+r0*r0-2*r0*x*A
            vals[x]=p
        q=[(vals[x]+vals[-x])/2 for x in (F(1,4),F(1,2),F(3,4))]
        assert 5*q[0]-8*q[1]+3*q[2]==F(15,32)
        assert E>=F(3,512)/(1+G)
        cnt+=len(pts)
    print("six-point gain-obstruction rational checks:",cnt)
    print("noiseless synthetic math only; no model, capture, gain/energy measurement")


if __name__=="__main__":
    points=abscissas()
    sampled_cover(points)
    construction(points)
    two_states(points)
    gain_obstruction()
