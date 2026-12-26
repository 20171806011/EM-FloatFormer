"""R304-L rigorous constants and adaptive depth <= 4. Python 3.10+, stdlib only.
Run from the R304-L directory. No floating point decisions in the proofs.
"""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from math import comb
from functools import lru_cache
from pathlib import Path
import json

getcontext().prec = 60
def dec(x):
    return D(x.numerator)/D(x.denominator)

# Rational box arithmetic. Functions used here stay strictly away from poles.
class I:
    __slots__ = ('l','u')
    def __init__(self,lo,hi=None):
        self.l=F(lo); self.u=self.l if hi is None else F(hi)
        assert self.l<=self.u
    def __add__(self,o):
        o=box(o);return I(self.l+o.l,self.u+o.u)
    __radd__=__add__
    def __neg__(self):return I(-self.u,-self.l)
    def __sub__(self,o):return self+-box(o)
    def __rsub__(self,o):return box(o)+-self
    def __mul__(self,o):
        o=box(o);s=[x*y for x in (self.l,self.u) for y in (o.l,o.u)]
        return I(min(s),max(s))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=box(o);assert o.l>0
        return self*I(1/o.u,1/o.l)
    def __rtruediv__(self,o):return box(o)/self
    def __pow__(self,n):
        assert n>=0 and int(n)==n
        z=I(1)
        for _ in range(n):z*=self
        return z
    def __str__(self):
        # outward rounded to 18 decimals
        z=10**18
        return f'[{D((self.l*z).__floor__())/z}, {D((self.u*z).__ceil__())/z}]'
def box(q):return q if isinstance(q,I) else I(q)

def log_12(x):
    # x in [1,2]. 2*atanh series, geometric remainder.
    assert 1<=x<=2
    z=(x-1)/(x+1); z2=z*z; s=F(0);u=z; N=38
    for i in range(N):
        s+=2*u/(2*i+1);u*=z2
    return I(s,s+2*u/(2*N+1)/(1-z2))
ln2=log_12(F(2))
def ln(x):
    x=F(x);assert x>0
    k=0
    while x<1:x*=2;k-=1
    while x>2:x/=2;k+=1
    return log_12(x)+k*ln2

def entropy(x):return (-x*ln(x)-(1-x)*ln(1-x))/ln2
def en(x):
    assert 0<x.l<=x.u<F(1,2)
    return I(entropy(x.l).l,entropy(x.u).u)

def root_boxes():
    d=I('0.11002786443835955','0.11002786443835956')
    b=I('0.06237927333824286','0.06237927333824289')
    assert entropy(d.l).u<F(1,2)<entropy(d.u).l
    assert (entropy(b.l)+entropy(b.l+d.u)).u<1
    assert (entropy(b.u)+entropy(b.u+d.l)).l>1
    a=b+d
    return a,b,d
a,b,d=root_boxes()
c=1-2*b; theta=d/c; v=a*(1-a); w=b*(1-b); observed=2*b*(1-a)
def sqrti(x):
    from math import isqrt
    z=10**25
    return I(F(isqrt((x.l*z*z).__floor__()),z),F(isqrt((x.u*z*z).__floor__())+1,z))

def constants():
    print('d',d,'b',b,'a',a,'theta',theta)
    R=en(a)-2*theta-(1-2*theta)*en(b)
    assert R.l>0
    print('active probability',2*theta,'inner rate bits',R)
    print('copy candidate D',2*w,'active copy D',observed,'active copy gap',observed-b)
    assert (observed-b).l>F('0.04087000') and (observed-b).u<F('0.04087001')
    assert (2*w-observed).l>F('0.01372')
    rho=sqrti((v-w)/v)
    u=a/(1-a); z=(1-rho)/(u*(1+rho*u)); M=rho*(1-z*u)
    assert (z*u).u<1
    # e-b >= d + (c-2*(1+z)*d) q - 2*M*sqrt(v*q*(1-q))
    h=c-2*(1+z)*d
    spectral=d+(h-sqrti(h*h+4*M*M*v))/2
    print('rho',rho,'z',z,'M',M,'coarse spectral gap',spectral)
    assert spectral.l>F('.01081')
    # Strengthen by e-b >= c*abs(q-theta). The quadratic bound
    # is decreasing at q0, where the linear bound takes over.
    q0=F('0.138420')
    def spec(q):return d+h*q-2*M*sqrti(v*q*(1-q))
    assert (h-M*sqrti(v)*(1-2*q0)/sqrti(box(q0*(1-q0)))).u<0
    print('q0',q0,'spec',spec(q0),'linear',c*q0-d)
    assert min(spec(q0).l,(c*q0-d).l)>F('.01112')
    # Anchor for integer tree verification.
    assert max(abs(a.l-F(AA,Z)),abs(a.u-F(AA,Z)),abs(b.l-F(BB,Z)),
               abs(b.u-F(BB,Z)),abs(theta.l-F(TT,Z)),abs(theta.u-F(TT,Z)))<F(1,10**14)

# Uniform rational approximations to the channel and prior.
Z=10**16
AA=1724071377766024
BB=623792733382429
TT=1257114411349643
W=10**8
def combine(u,vv):
    """Merge descending lists by common quantile; both input denominators
    in both variables are the same. Output denominators pick up a factor Z.
    The masses are integers even when there are ties.
    """
    i=j=0;left=u[0][1];right=vv[0][1];out={}
    while i<len(u) and j<len(vv):
        p=min(left,right); x=u[i][0];y=vv[j][0]
        e=(Z-BB)*x+BB*y; f=BB*x+(Z-BB)*y
        out[e]=out.get(e,0)+p*(Z-TT)
        out[f]=out.get(f,0)+p*TT
        left-=p;right-=p
        if not left:
            i+=1
            if i<len(u):left=u[i][1]
        if not right:
            j+=1
            if j<len(vv):right=vv[j][1]
    assert i==len(u) and j==len(vv)
    return tuple(sorted(out.items(),reverse=True))

@lru_cache(maxsize=20000)
def upper(vec):
    if len(vec)==1:return ((vec[0],1),)
    k=len(vec)//2
    return combine(upper(vec[:k]),upper(vec[k:]))

def top(vec,m):
    s=upper(vec); Dm=Z**m; r=AA*(Z**(m-1))
    assert sum(p for _,p in s)==Dm
    assert 0<=s[-1][0]<=s[0][0]<=W*Dm
    total=0
    for val,p in s:
        d=min(p,r);total+=d*val;r-=d
        if not r:break
    assert r==0
    return total # denominator W*Z**(2*m)
def selector(s):
    h=len(s)//2
    if not h:return False
    return s=='0'*h+'1'*h or (selector(s[:h]) and selector(s[h:]))

def check_depth(m,cert):
    n=2**m; dens=Z**m
    p=[AA**(j.bit_count())*(Z-AA)**(m-j.bit_count()) for j in range(n)]
    assert sum(p)==dens
    tally=[0,0,0,0]
    eqcount=[0]+[comb(m-1,i-1) for i in range(1,m+1)]
    rigid={} if m<4 else json.loads(Path('records/depth4-rigidity.json').read_text())
    trigger=set();worst=None;min_q=None
    narrow=[];ties=[];rs=set()
    for j in range(1<<n):
        s=format(j,'0%db'%n); f=tuple(map(int,s))
        q=sum(x*y for x,y in zip(p,f)); diff=q-AA*Z**(m-1)
        if not diff:
            count=[sum(f[j] for j in range(n) if j.bit_count()==i) for i in range(m+1)]
            assert count==eqcount
            tally[0]+=1
            if selector(s):
                ties.append(s);continue
        if diff: assert abs(diff)*10**9>dens
        if diff>0:tally[1]+=1;continue
        if diff:min_q=abs(diff) if min_q is None else min(min_q,abs(diff))
        def audit(wt):
            assert len(wt)==n and all(y*W<=x<=W and isinstance(x,int) for y,x in zip(f,wt))
            # numerator for a+q-2*top+2*b*E_pi(w-f)-2*b*(1-a)
            # with common denominator W * dens^2.
            D=W*dens**2
            num=(AA*Z**(m-1)+q)*W*dens-2*top(wt,m)
            num+=2*BB*sum(z*(x-W*y) for z,x,y in zip(p,wt,f))*Z**(m-1)
            num-=2*BB*(Z-AA)*W*Z**(2*m-2)
            return num,D
        num,den=audit(tuple(W*y for y in f))
        if diff==0:
            if num*10**9<=den:
                assert s in rigid,s
                rs.add(s)
                num,den=audit(tuple(rigid[s]))
            assert num*10**9>den,(s,num)
            narrow.append(F(num,den));continue
        if num*10**9<=den:
            assert s in cert,s
            trigger.add(s)
            num,den=audit(tuple(cert[s]))
            assert num*10**9>den,(s,num)
            tally[3]+=1
        else:tally[2]+=1
        worst=num if worst is None else min(num,worst)
    assert sum(tally)==1<<n and trigger==set(cert)
    print('depth',m,'q=a, q>a, raw, lifted =',tally,
          'min certified excess for q<a',dec(F(worst,W*dens**2)),
          'min positive a-q',dec(F(min_q,dens)))
    assert set(rigid)==rs
    print('  q=a selectors',len(ties),'strict nonselectors',len(narrow),'lifted',len(rs),
          'min strict excess',dec(min(narrow)) if narrow else '-')
    assert len(ties)==[0,1,2,5,26][m]
    if m==4:assert len(trigger)==len(rs)==38
if __name__=='__main__':
    constants()
    for k in range(1,5):
        witness={} if k<4 else json.loads(Path('records/depth4-witness.json').read_text())
        check_depth(k,witness)
    print('PASS')

