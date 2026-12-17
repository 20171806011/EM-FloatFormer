"""Rational arithmetic only. Finite rejection tests, not a proof about almost every line."""
from bisect import bisect_right
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
u,v,half = Q(2,5),Q(3,5),Q(1,2)
mu = Q(1,8192000000)
nu = mu/64
A = lambda x: 1000*x*(x-v)*(x-1)
B = lambda x: 1000*x*(x-u)*(x-1)
f = lambda t,c,x: x+mu*(t*A(x)+(t+c)*B(x))

def orbit(x):
    points=set()
    while x and x not in points:
        points.add(x)
        x=2*x%1
    return points

def masks(r):
    D=[(2**i-2**j,2**i+2**j) for i,j in product(range(r),repeat=2)]
    return [{Q(n,d) for pair in D if (d:=pair[h])>0 for n in range(d+1)} for h in (0,1)]

def collisions():
    # No assumption y=1-x. Compare the geometric near-collision test with actual forward closures.
    total=cheap=nonmirror=plusonly=0
    for r in range(1,8):
        minus,plus=masks(r)
        assert len(minus|plus)<=2*r*r*(2**r+1)
        for a,b in product(range(1,16),range(17,32)):
            x,y=Q(a,32),Q(b,32)
            total+=1
            M=1+len(orbit(x)|orbit(y))
            if M>=2*r:continue
            cheap+=1
            nonmirror+=x+y!=1
            w=(x+1-y)/2
            d=abs(x-w)
            assert d==abs(1-y-w)
            possible=lambda P:any(abs(z-w)<=d for z in P)
            assert possible(minus|plus)
            plusonly+=not possible(minus)
    # A nonidentity rational example: the first 28 shifts never self-collide.
    x=Q(53687091,2**27+1)
    y=1-x
    t=(u-x)/(mu*(A(x)+B(x)))
    assert 0<t<1 and f(t,0,x)==u and f(t,0,y)==v
    assert 2**27*x%1==y
    assert all(((2**i-2**j)*x).denominator>1 for i in range(28) for j in range(i))
    assert len(orbit(x))==len(orbit(y))==len(orbit(x)|orbit(y))==54
    return dict(total=total,cheap=cheap,asymmetric_cheap=nonmirror,only_sum=plusonly,
                plus_essential=dict(t=str(t),x=str(x),y=str(y),M_witness=55,r=28,
                                    first_cross=27,orbit=54))

def compile_table(t,k):
    j=k+48
    delta=nu/2**k
    D=2**j
    lo,hi=0,D
    while hi-lo>1:
        mid=(hi+lo)//2
        if f(t,0,Q(mid,D))<=u:lo=mid
        else:hi=mid
    x=Q(lo,D)
    y=1-x
    assert f(t,0,x)<=u<f(t,0,Q(hi,D))
    assert x<y and f(t,0,y)==1-f(t,0,x)
    e=2*(f(t,0,x)-u)
    assert abs(e)<=delta/128
    slots=[Q(n,5)+a*e/2 for n,a in zip((-4,-2,2,4),(3,-1,1,-3))]
    cuts=sorted(orbit(x)|orbit(y))
    M=len(cuts)+1
    assert M<=2*k+97 and all((2*z)%1 in [0]+cuts for z in cuts)
    rows=[]
    edges=[0,*cuts,1]
    for l,h in zip(edges,edges[1:]):
        i=bisect_right([x,y],l)
        assert h<=[x,y,1][i]
        nxt=[]
        for bit in (0,1):
            a=bisect_right(cuts,(l+bit)*half)
            assert edges[a]<=(l+bit)*half<(h+bit)*half<=edges[a+1]
            nxt.append(a)
        mids=[i+(i%2!=z) for z in (0,1)]
        assert [m%2 for m in mids]==[0,1]
        rows.append((nxt,mids))
    reached={0}
    for _ in range(M):
        reached.update({j for i in reached for j in rows[i][0]})
    assert len(reached)==M
    # No parameter c is an argument to this compiler.
    certificate=json.dumps([str(t),k,str(x),list(map(str,cuts)),rows,list(map(str,slots))],
                            separators=(',',':')).encode()
    return x,y,e,slots,delta,M,sha256(certificate).hexdigest()

def check(t,k):
    x,y,e,q,delta,M,digest=compile_table(t,k)
    ratios=[]
    for scale in [0,1024,-1024,2**28,-2**28]:
        c=scale*delta**2
        assert 0<t+c<1
        a,b=[2*f(t,c,z)-1 for z in [x,y]]
        roots=[-1,a,b,1]
        values=[]
        for i in range(3):
            for j in [i,i+1]:
                point=roots[j]
                loss=((point-q[i])**2+(point-q[i+1])**2)/2
                lam=half+f(t,c,[0,x,y,1][j])/4
                cost=Q(9,2)*sum((lam-(half+(1+q[p])/8))**2 for p in (i,i+1))
                assert cost==Q(9,64)*loss
                values.append(loss)
        r,s=a+Q(1,5)-e,b-Q(1,5)+e
        base=Q(1,5)+Q(5,4)*e**2
        assert values==[base,base+(Q(4,5)+e)*r+r*r,base+(-u+2*e)*r+r*r,
                        base+(u-2*e)*s+s*s,base+(-Q(4,5)-e)*s+s*s,base]
        ratio=(max(values)-Q(1,5))*480/delta**2
        if abs(scale)<=1024:
            assert abs(r)<=delta**2/4000 and abs(s)<=delta**2/4000
            assert 0<=ratio<=1
        else:
            assert ratio>1  # This table fails. Does NOT exclude re-optimizing.
        ratios.append(ratio)
    return M,digest,ratios

ts=[Q(1,8),Q(1,3),Q(1,2),Q(5,8),Q(7,9)]
ks=[0,1,5,12,31,80,120]
results=[(str(t),k,*check(t,k)) for t,k in product(ts,ks)]
good=max(max(s[:3]) for _,_,_,_,s in results)
bad=min(min(s[3:]) for _,_,_,_,s in results)
record=dict(collision_audit=collisions(),
  calibrations=list(map(str,ts)),levels=ks,
  base_tables=len(results),tested_offsets_in_delta_squared=[0,1024,-1024,2**28,-2**28],
  passes=3*len(results),expected_out_of_window_failures=2*len(results),
  lens_endpoints=30*len(results),
  upper_round_1e6_in_window_slack_use=(good*10**6).__ceil__(),
  lower_round_1e6_outside_slack_use=(bad*10**6).__floor__(),
  rolling_table_hash=sha256(''.join(z[3] for z in results).encode()).hexdigest(),
  sample=[dict(t=t,k=k,names=M,digest=digest,slack_ratios=list(map(str,ratios)))
          for t,k,M,digest,ratios in results if t=='1/3' and k==5])
print(json.dumps(record,sort_keys=True,indent=2))
