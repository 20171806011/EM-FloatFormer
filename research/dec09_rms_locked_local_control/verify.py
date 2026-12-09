"""Exact algebra and finite dyadic RMS control; no native code or models."""
from fractions import Fraction as F
import math
import random
import struct

N=8192
A=(1024,1536)
B=(4608,5120)
Q=2**-8

def normal(v):
    return sum(x*x for x in v)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def house(x,u,v):
    d=tuple(a-b for a,b in zip(u,v))
    return tuple(F(a)-2*F(dot(x,d),normal(d))*b for a,b in zip(x,d))

def trace_householder():
    g=random.Random(66014)
    checks=0
    # Two disjoint nontrivial IQ directions, equal norm (squared 5), and
    # two protected coordinates outside those windows.
    p=(1,2,0,0,0,0)
    q=(0,0,-2,1,0,0)
    for lo in range(1,10):
        for hi in range(lo+1,12):
            u=tuple(hi*x+lo*y for x,y in zip(p,q))
            v=tuple(lo*x+hi*y for x,y in zip(p,q))
            assert house(u,u,v)==v
            evec=[]
            for i in range(len(u)):
                evec.append(house(tuple(int(j==i) for j in range(len(u))),u,v))
            assert all(dot(x,y)==(i==j) for i,x in enumerate(evec) for j,y in enumerate(evec))
            for _ in range(12):
                e=tuple(g.randint(-8,8) for _ in u)
                x=tuple(a+b for a,b in zip(u,e))
                y=house(x,u,v)
                reflected_e=house(e,u,v)
                assert y==tuple(a+b for a,b in zip(v,reflected_e))
                assert normal(x)==normal(y) and x[-2:]==y[-2:]
                assert house(y,u,v)==x
                checks+=1
    return checks

def unequal_cleanup():
    c=0
    for na in range(1,11):
        for nb in range(1,11):
            for hi in range(2,8):
                for lo in range(1,hi):
                    e0=na*hi**2+nb*lo**2
                    e1=na*lo**2+nb*hi**2
                    assert e0-e1==(na-nb)*(hi**2-lo**2)
                    assert (e0==e1)==(na==nb)
                    assert F(e0,e1)*e1==e0
                    c+=1
    return c

def swap_blocks(xs):
    a,b=A
    c,d=B
    assert b-a==d-c
    return xs[:a]+xs[c:d]+xs[b:c]+xs[a:b]+xs[d:]

def fp32(a):
    return struct.unpack(">f",struct.pack(">f",a))[0]

def total_add(seq):
    value=0.0
    for z in seq:
        value=fp32(value+z)
    return value

def total_tree(seq):
    seq=list(seq)
    while len(seq)>1:
        assert len(seq)%2==0
        seq=[fp32(seq[j]+seq[j+1]) for j in range(0,len(seq),2)]
    return seq[0]

def inspect_dyadic():
    g=random.Random(81203)
    lo=F(1000)
    high=-lo
    for _ in range(24):
        clean=[(0,0)]*N
        for (start,end),amp in ((A,12),(B,4)):
            for n in range(start,end):
                clean[n]=((amp,0),(0,amp),(-amp,0),(0,-amp))[(n-start)%4]
        e=[(g.randint(-2,2),g.randint(-2,2)) for _ in range(N)]
        x=[(p+a,q+b) for (p,q),(a,b) in zip(clean,e)]
        y=swap_blocks(x)
        e1=swap_blocks(e)
        clean1=swap_blocks(clean)
        assert y==[(p+a,q+b) for (p,q),(a,b) in zip(clean1,e1)]
        assert all(x[n]==y[n] and e[n]==e1[n] for n in range(N)
                   if not (A[0]<=n<A[1] or B[0]<=n<B[1]))
        assert normal([p for z in x for p in z])==normal([p for z in y for p in z])
        power=lambda w,iv: F(sum(a*a+b*b for a,b in w[iv[0]:iv[1]]),iv[1]-iv[0])
        x_a,x_b=power(x,A),power(x,B)
        y_a,y_b=power(y,A),power(y,B)
        assert x_a==y_b and x_b==y_a and x_a>x_b
        lo=min(lo,x_a-x_b); high=max(high,x_a-x_b)
        def terms(w):
            return [fp32(fp32((a*Q)**2)+fp32((b*Q)**2)) for a,b in w]
        px,py=terms(x),terms(y)
        assert max(abs(p) for z in x for p in z)<=14
        true=sum(a*a+b*b for a,b in x)*Q*Q
        assert true<2**24*Q*Q
        vals=[total_add(px),total_add(py),total_tree(px),total_tree(py),total_add(reversed(py))]
        order=list(px);g.shuffle(order);vals.append(total_add(order))
        assert all(z==true for z in vals)
        serialized={struct.pack(">f",fp32(math.sqrt(z/N))) for z in vals}
        assert len(serialized)==1
    return lo,high

def inspect_support():
    def hit_index(samples):
        return any(any(a<=j<b for a,b in (A,B)) for j in samples)
    def overlap(a,b,c,d):
        return max(a,c)<min(b,d)
    answer=[]
    for L in (64,256,1024):
        H=L//4
        frames=1+(N-L)//H
        bins=[]
        for j in range(8):
            t0=j*frames//8
            t1=min(frames,max(t0+1, (j+1)*frames//8))
            tl0=min(t0,max(0,frames-2))
            tl1=min(max(tl0+1,t1-1),frames-1)
            used=set(range(t0,t1)) | {i+d for i in range(tl0,tl1) for d in (0,1)}
            brute=any(hit_index(range(i*H,i*H+L)) for i in used)
            fast=any(overlap(i*H,i*H+L,a,b) for i in used for a,b in (A,B))
            assert brute==fast
            if brute: bins.append(j)
        answer.append((L,tuple(bins)))
    return answer

if __name__=="__main__":
    print("Exact rational involution, old/outside identity, new marginal covariance geometry:",trace_householder())
    print("Exact clean-energy swap/blind mismatch and squared-gain identities:",unequal_cleanup())
    lo,hi=inspect_dyadic()
    print("24 complete dyadic 8192-sample twins; equal FP32 page RMS in six reduction orders.")
    print("True observed local mean-square values exchanged; source gap range in tick-square units:",lo,hi)
    print("Possible affected spectral bins in the modeled frontend, zero-based:",inspect_support())
