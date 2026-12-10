"""No data input. Exact rational enclosures, not floating-point comparisons."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
import json

S=list(range(1,10))+list(range(-8,0))
L=[1,2,-1]+list(range(3,10))+list(range(-8,-2))+[1,-2,-1]

def walk(path):
    bits=set(); c=Counter(); peak=0
    for move in path:
        i=abs(move); assert 1<=i<=9 and (i==1 or i-1 in bits)
        before=len(bits); assert (move>0)==(i not in bits)
        if move>0: bits.add(i)
        else: bits.remove(i)
        peak=max(peak,len(bits))
        c[F(before+len(bits),2)]+=1
    assert bits=={9}
    return c,peak

K=10**15
def root(x):
    x=F(x); n=isqrt(x.numerator*K*K//x.denominator)
    a,b=F(n,K),F(n+1,K)
    assert a*a<=x<b*b
    return a,b

def e_t(c,r,horizon=False):
    el=eh=tl=th=F(0)
    tail=9*r if horizon else F(0)
    for m,n in c.items():
        p=m+r*(9-m)-tail; l,h=root(p); assert l>0
        el+=2*n*l;eh+=2*n*h;tl+=n/h;th+=n/l
    return (el+12*tail,eh+12*tail),(tl,th)

def display(z):
    scale=10**9
    return [f'{k//scale}.{k%scale:09d}' if k>=0 else '-'+f'{abs(k)//scale}.{abs(k)%scale:09d}'
            for k in [z[0]*scale//1,-((-z[1]*scale)//1)]]
def gap(a,b):return (a[0]-b[1],a[1]-b[0])
def sign(z): assert z[0]>0 or z[1]<0; return 1 if z[0]>0 else -1
def main():
    s,ps=walk(S);l,pl=walk(L)
    d={m:l[m]-s[m] for m in s|l if s[m]!=l[m]}
    assert d=={F(3,2):2,F(5,2):2,F(17,2):-2}
    out={"steps":[len(S),len(L)],"peaks":[ps,pl],"histogram_difference":{str(m):v for m,v in sorted(d.items())}}
    poly=lambda r:7-314*r-17*r*r
    # use bisection with rational sign for root bracket
    a,b=F(0),F(1,10)
    for i in range(60):
        t=(a+b)/2
        if poly(t)>0:a=t
        else:b=t
    assert poly(a)>0 and poly(b)<0
    out["rho_star"]=display((a,b))
    for r,h in [(F(0),False),(F(22,1000),False),(F(23,1000),False),(F(1,40),False),(F(1,40),True)]:
        es,ts=e_t(s,r,h);el,tl=e_t(l,r,h)
        assert max(ts[1],tl[1])<12
        diff=gap(el,es)
        assert sign(diff)==(-1 if h or poly(r)>0 else 1)
        vals={"E17":display(es),"E19":display(el),"T17":display(ts),"T19":display(tl),"E19_minus_E17":display(diff)}
        if not r:
            vals["per_move_crossover"]=display((-diff[1]/2,-diff[0]/2))
        out[str(r)+("_fixed_horizon" if h else "_at_delivery")]=vals
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=="__main__":main()
