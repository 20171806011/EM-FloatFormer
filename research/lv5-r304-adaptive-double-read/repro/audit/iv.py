"""Tiny independent enclosure library, integer and Fraction operations only.
A value [lo/S, hi/S] is stored. All nontrivial operations round outwards.
No binary floating-point values enter any test.
"""
from fractions import Fraction as Q
from functools import lru_cache
S=10**42
def up(a,b):
    return -((-a)//b)
def mul_lo(a,b):
    return a*b//S
def mul_hi(a,b):
    return up(a*b,S)
@lru_cache(None)
def log1to2(n,m):
    assert m<=n<=2*m
    zl=(n-m)*S//(n+m)
    zh=up((n-m)*S,n+m)
    al,ah=mul_lo(zl,zl),mul_hi(zh,zh)
    pl,ph=zl,zh
    l=h=0
    # 2 atanh z, after z^119 the remainder is below one unit.
    for i in range(1,120,2):
        l+=2*pl//i
        h+=up(2*ph,i)
        pl,ph=mul_lo(pl,al),mul_hi(ph,ah)
    assert 18*S < 8*121*3**121
    return l,h+1
LN2=log1to2(2,1)
@lru_cache(None)
def ilog(n):
    assert n>0
    e=n.bit_length()-S.bit_length()
    a,b=n<<max(0,-e),S<<max(0,e)
    if a<b:
        a*=2
        e-=1
    l,h=log1to2(a,b)
    return l+min(e*LN2[0],e*LN2[1]),h+max(e*LN2[0],e*LN2[1])
@lru_cache(None)
def iexp(n):
    if n<0:
        l,h=iexp(-n)
        return S*S//h,up(S*S,l)
    # halve until x<=1/2, compute positive expansion through degree 44,
    # bound the tail by 2 x^45 / 45! and undo the halving.
    b=1
    while 2*n>b*S: b*=2
    l=h=u=v=S
    fact=1
    for i in range(1,45):
        fact*=i
        u=u*n//(i*b*S)
        v=up(v*n,i*b*S)
        l+=u
        h+=v
    assert 2*S < 2**45*45*fact
    h+=1
    while b>1:
        l=mul_lo(l,l);h=mul_hi(h,h)
        b//=2
    return l,h
def atom(x):
    return x if isinstance(x,Interval) else Interval(x)
class Interval:
    __slots__=('lo','hi')
    def __init__(self,x):
        assert isinstance(x,(str,int,Q))
        x=Q(x)
        self.lo=S*x.numerator//x.denominator
        self.hi=up(S*x.numerator,x.denominator)
    @staticmethod
    def raw(l,h):
        assert l<=h
        a=Interval.__new__(Interval)
        a.lo=l;a.hi=h
        return a
    def __neg__(self): return Interval.raw(-self.hi,-self.lo)
    def __add__(self,x):
        x=atom(x)
        return Interval.raw(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __sub__(self,x): return self+(-atom(x))
    def __rsub__(self,x): return atom(x)+(-self)
    def __mul__(self,x):
        x=atom(x)
        vs=(self.lo*x.lo,self.hi*x.lo,self.lo*x.hi,self.hi*x.hi)
        return Interval.raw(min(vs)//S,up(max(vs),S))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=atom(x)
        assert x.lo>0 or x.hi<0
        return self*Interval.raw(S*S//x.hi,up(S*S,x.lo))
    def __rtruediv__(self,x):
        return atom(x)/self
    def __pow__(self,m):
        assert isinstance(m,int) and m>=0
        if m==0:return Interval(1)
        if m==1:return self
        u=self**(m//2)
        return u*u*(self if m%2 else 1)
    def log(self):
        assert self.lo>0
        return Interval.raw(ilog(self.lo)[0],ilog(self.hi)[1])
    def exp(self):
        return Interval.raw(iexp(self.lo)[0],iexp(self.hi)[1])
    def pluspart(self):
        return Interval.raw(max(self.lo,0),max(self.hi,0))
    def power(self,exponent):
        assert self.lo>=0 and exponent.lo>0
        if self.hi==0: return Interval(0)
        r=(Interval.raw(max(1,self.lo),self.hi).log()*exponent).exp()
        if self.lo==0:r.lo=0
        return r
    def show(self,digits=15):
        p=10**digits
        def fmt(u):
            return ("-" if u<0 else "")+str(abs(u)//p)+"."+str(abs(u)%p).zfill(digits)
        return "["+fmt(self.lo*p//S)+", "+fmt(up(self.hi*p,S))+"]"
    def __repr__(self): return self.show()
    def __lt__(self,x): return self.hi < atom(x).lo
    def __gt__(self,x): return self.lo > atom(x).hi
    def __le__(self,x): return self.hi <= atom(x).lo
    def __ge__(self,x): return self.lo >= atom(x).hi
def lower_min(terms):
    terms=list(terms)
    return Interval.raw(min(x.lo for x in terms),min(x.hi for x in terms))
def span(a,b): return Interval.raw(atom(a).lo,atom(b).hi)
def h(x):
    return -x*x.log()-(1-x)*(1-x).log()
def logsum(xs):
    return sum(x.exp() for x in xs).log()
def soft(x):
    return (1+x.exp()).log()
if not __debug__: raise RuntimeError("Do not disable assertions.")

