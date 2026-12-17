from bisect import bisect_right
from fractions import Fraction as F
from itertools import product


def unit(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def approximate_axes(centers,g):
    axes=[]
    for z in centers:
        lo,hi=F(-1),F(1)
        for _ in range(25):
            mid=(lo+hi)/2
            if g*unit(mid)[1]<=z:
                lo=mid
            else:
                hi=mid
        a,b=unit(lo)
        assert a*a+b*b==1
        assert abs(g*b-z)<=g*F(4,2**25)
        assert abs(g*b)<=1
        axes.append((a,b))
    return axes


def compensation():
    grid=[(x,s*w) for w,x in (unit(F(j,16)) for j in range(-16,17)) for s in (-1,1)]
    nc=nb=amp=0
    changes=0
    for K,g,eta in product((2,4,8,16),(F(2),F(8),F(32)),(F(1,16),F(1,64),F(1,256))):
        centers=[F(2*i+1-K,K) for i in range(K)]
        axes=approximate_axes(centers,g)
        cuts=[(z+z2)/2 for z,z2 in zip(centers,centers[1:])]
        angular=g*F(4,2**25)
        for x,y in grid:
            truth=x*y
            ideal=bisect_right(cuts,x)
            a,b=axes[ideal]
            r=a*x+b*y
            pure=g*(r-x)
            worst=max(abs(g*(r+e-x)-truth) for e in (-eta,eta))
            assert worst==abs(pure-truth)+g*eta
            amp+=1
            for e1 in (-eta,F(0),eta):
                xx=x+e1
                i=bisect_right(cuts,xx)
                z=centers[i]
                rail=max(-F(1),min(F(1),xx))
                assert abs(z-rail)<=F(1,K) and abs(z-x)<=F(1,K)+eta
                a,b=axes[i]
                for e2 in (-eta,F(0),eta):
                    out=g*(a*x+b*y+e2-xx)
                    assert out==g*((a-1)*x+b*y+e2-e1)
                    lim=F(1,K)+eta+1/g+angular+g*abs(e2-e1)
                    assert abs(out-truth)<=lim
                    if e1==e2:
                        assert out==g*((a-1)*x+b*y)
                        nc+=1
                        changes+=i!=ideal
                    nb+=1
    print("coherent compensated report endpoints:",nb,"separate-box cases;",nc,"shared cases, including",changes,"changed switches")
    print("exact separate additive amplification checks:",amp)


def common_pairs():
    axes={unit(F(j,k)) for k in range(1,18) for j in range(-17,18)}
    axes.add((-F(1),F(0)))
    checked=0
    cases=[0,0]
    for eta,(a,b) in product((F(1,256),F(1,64),F(1,16),F(1,4)),axes):
        assert a*a+b*b==1
        if b==0:
            p=((F(1,2),-F(1,2),F(0)),(F(1,2),F(1,2),F(0)))
        else:
            k=(1-a)/b
            h=eta if k==0 else min(eta,1/(4*abs(k)))
            ystar=F(1,4) if k>=0 else -F(1,4)
            p=tuple((F(1,2)+sgn*h,ystar+sgn*k*h,-sgn*h) for sgn in (-1,1))
            cases[h!=eta]+=1
        records=[]
        target=[]
        for x,y,e in p:
            assert x*x+y*y<=1 and abs(e)<=eta
            records.append((x+e,a*x+b*y+e))
            target.append(x*y)
        assert records[0]==records[1] and abs(target[1]-target[0])>=eta/2
        checked+=1
    print("shared-offset indistinguishable pairs:",checked,"rational axis/eta controls; unsaturated and saturated shifts:",cases)


def route_flip():
    x,e,y=-F(1,32),F(1,16),F(1,2)
    def run(offset):
        first=x+offset
        a,b=F(4,5),F(3 if first>=0 else -3,5)
        second=a*x+b*y+offset
        return F(5,9)*(second-first)
    assert run(e)-run(0)==F(1,3)
    print("common offset cancels inside either branch; explicit threshold-crossing output difference: 1/3")
    print("synthetic deterministic receipts only; no RF, host or energy result")


if __name__=="__main__":
    compensation()
    common_pairs()
    route_flip()
