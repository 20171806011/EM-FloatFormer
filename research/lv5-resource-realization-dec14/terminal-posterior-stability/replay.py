"""Exact finite independent checks; standard library only. No fitted thresholds."""
from fractions import Fraction as F
from itertools import combinations
import json

def bayes_distance(x, d):
    # Absolute value of a linear functional over the two-budget hinge polytope.
    # Every one-support vertex and every two-support vertex meeting both budgets.
    vals = [abs(v)/max(t,1-t) for t,v in zip(x,d)]
    for i,j in combinations(range(len(x)),2):
        u,v = x[i],x[j]
        if u<F(1,2)<v:
            vals.append(abs((2*v-1)*d[i]+(1-2*u)*d[j])/(v-u))
    return max(vals)

def audit(x,a,b):
    assert x==sorted(set(x)) and 0<=x[0]<x[-1]<=1
    assert sum(a)==sum(b)==1 and min(a+b)>=0
    def dot(u,v):return sum(x*y for x,y in zip(u,v))
    pi=dot(x,a); m=max(pi,1-pi)
    assert pi==dot(x,b)
    f=g=W=E=F(0); d=[]
    for i,t in enumerate(x):
        if i:
            width=t-x[i-1];g+=width*f;W+=width*abs(f);E+=width*f*f
        d.append(g);f+=a[i]-b[i]
    assert f==g==0 and E==dot(d,b)-dot(d,a)
    # Independent direct call-transform checks, including the interior knots.
    for i in sorted({0,1,len(x)//2,len(x)-2,len(x)-1}):
        assert d[i]==sum(max(t-x[i],0)*(u-v) for t,u,v in zip(x,a,b))
    H=max(map(abs,d));osc=max(d)-min(d);L=x[-1]-x[0]
    D=bayes_distance(x,d)
    assert W*W<=L*E<=L*osc<=2*L*H and H<=D<=2*H<=W
    assert W*W<=2*L*m*D
    if min(d)==0 or max(d)==0:assert W*W<=L*m*D
    # W+(2sqrt(2)-2)H <= sqrt(2LH); remove both radicals exactly.
    A=W-2*H; R=2*L*H-A*A-8*H*H
    assert A>=0 and R>=0 and R*R>=32*A*A*H*H
    return W,H,D,pi

def zig(n,r,L):
    # Interior-to-end length ratio r=2 gives equal speed, r->sqrt(2)
    # approaches equality of the finite correction at any fixed n.
    width=L/(2+(n-1)*r)
    H=width/(2+2*(n-1)/r)
    x=[(1-L)/2]
    v=[]
    for i,z in enumerate([width]+[width*r]*(n-1)+[width]):
        x.append(x[-1]+z)
        v.append((-1)**i*H*(1 if i in (0,n) else 2)/z)
    jumps=[u-t for u,t in zip(v+[0],[0]+v)]
    a=[max(j,0) for j in jumps];b=[max(-j,0) for j in jumps]
    w,h,d,p=audit(x,a,b)
    assert p==F(1,2) and h==H and w==2*n*h
    if r==2:assert w==L/(n+1) and h==L/(2*n*(n+1))
    if n!=2:assert d==2*h
    return [n,str(r),str(w),str(h),str(d)]

def ordered(n,L):
    x=[(1-L)/2+L*i/(2*n) for i in range(2*n+1)]
    a=[F(1,n) if i%2 else 0 for i in range(len(x))]
    b=[0 if i%2 else F(1 if i in (0,2*n) else 2,2*n) for i in range(len(x))]
    w,h,d,p=audit(x,a,b)
    assert p==F(1,2) and w==L/(2*n) and h==L/(4*n*n)
    assert w*w==L*h and d==2*h

def main():
    L=F(3,5)
    z=[zig(n,r,L) for n in range(1,25) for r in [F(2),F(7,5),F(99,70),F(1393,985)]]
    for n in range(1,25):ordered(n,L)
    # Same shape off center; arbitrary prior (not the centered meter example).
    for k in range(1,12):
        a=[F(k,12),0,F(12-k,12)]
        x=[F(1,10),F(7,10)-F(k,20),F(7,10)]
        audit(x,a,[0,1,0])
    print(json.dumps(dict(zigzag=len(z),ordered=24,off_center=11,
        example_columns=['interior_flips','length_ratio','W','H','D'],
        examples=[z[i] for i in (0,4,8,21,48,91,95)]),indent=2,sort_keys=True))
if __name__=='__main__':main()
