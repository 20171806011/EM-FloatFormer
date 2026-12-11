"""Exact fixtures with values (a+b*sqrt(5))/2. No floating point."""
from fractions import Fraction as F
from math import isqrt
import json

def sgn(x):
    a,b=x
    if not b: return (a>0)-(a<0)
    if not a: return (b>0)-(b<0)
    if (a>0)==(b>0): return 1 if a>0 else -1
    k=a*a-5*b*b
    return ((k>0)-(k<0)) * (1 if a>0 else -1)

def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def scale(i,x):return (i*x[0],i*x[1])
def le(x,y):return sgn(sub(x,y))<=0
def q2(x):return (2*x,0)
def abs2(x):return scale(-1,x) if sgn(x)<0 else x

def first_escape(d,e):
    edge=q2(2*e); lo,hi=0,1
    while le(scale(hi,d),edge):hi*=2
    while hi-lo>1:
        j=(lo+hi)//2
        if le(scale(j,d),edge):lo=j
        else:hi=j
    return hi

def main():
    dists=[]
    for p in range(1,10001):
        q=(isqrt(5*p*p)-p+1)//2
        z=(-p-2*q,p)
        d=abs2(z);dists.append(d)
        assert 0<=q<=p and q*q+p*q-p*p!=0
        assert le(q2(F(1,3*p)),d) and le(d,q2(F(1,2)))
    count=0
    for d in dists[:256]:
        for den in (7,8,11,16,31,67,128,256,511,1024):
            e=F(1,den)
            j=first_escape(d,e)
            assert le(scale(j-1,d),q2(2*e))
            assert le(scale(j,d),sub(q2(2*e),scale(-1,d)))
            assert sgn(sub(scale(j,d),q2(2*e)))>0
            assert sgn(sub(q2(1-2*e),scale(j,d)))>0
            count+=1
    previous,p=0,1; pairs=[]
    for _ in range(42):
        q=previous
        assert le(scale(p,abs2((-p-2*q,p))),q2(1))
        if p>1: assert p<=2*previous
        pairs.append((q,p));previous,p=p,p+previous
    checks=0
    for den in (7,13,32,80,129,1024,4096):
        e=F(1,den)
        for T in (0,1,8,64,513,8192,2**18,2**24,2**30):
            q,p=next((q,p) for q,p in pairs if p>=den and p*p>=2*T*den)
            assert F(1,2*p)+F(T,p*p)<=e
            slope=(-p-2*q,p)
            error=abs2(scale(F(T,p),slope))
            assert le(error,q2(F(T,p*p)))
            checks+=1
    print(json.dumps({'nearest_integer_fixtures':len(dists),
                      'cycle_escape_fixtures':count,'Fibonacci_fixtures':len(pairs),
                      'construction_budget_fixtures':checks},indent=2,sort_keys=True))
if __name__=='__main__': main()
