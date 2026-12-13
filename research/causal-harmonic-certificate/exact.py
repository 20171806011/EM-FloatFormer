"""Integer/rational certificate checks. No samples, random seeds or floating-point decisions."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
import json
from math import ceil, floor, gcd

def check(x, why="invariant"):
    if not x: raise AssertionError(why)

@dataclass(frozen=True)
class I:
    l:F
    h:F
    def __post_init__(self):check(self.l<=self.h)
    def __neg__(self): return I(-self.h,-self.l)
    def __add__(self,v):
        v=iv(v)
        return I(self.l+v.l,self.h+v.h)
    __radd__=__add__
    def __sub__(self,v):return self+-iv(v)
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        v=iv(v)
        t=[s*u for s in [self.l,self.h] for u in [v.l,v.h]]
        return I(min(t),max(t))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=iv(v); check(v.l>0)
        return self*I(1/v.h,1/v.l)
    def __pow__(self,k):
        check(k==2)
        return I(0 if self.l<=0<=self.h else min(self.l**2,self.h**2),
            max(self.l**2,self.h**2))
    def out(self,n=33):
        return I(F(floor(self.l*10**n),10**n),F(ceil(self.h*10**n),10**n))
    def show(self,n=15):
        def fmt(x):
            y=int(abs(x)*10**n)
            return ('-' if x<0 else '')+str(y//10**n)+'.'+str(y%10**n).zfill(n)
        v=self.out(n)
        return [fmt(v.l),fmt(v.h)]

def iv(x):return x if isinstance(x,I) else I(F(x),F(x))

def atan_inv(q):
    # Partial sums through terms 29 and 30 (zero based).
    x=sum((-1)**k*F(1,(2*k+1)*q**(2*k+1)) for k in range(30))
    return I(x,x+F(1,61*q**61))

PI=(16*atan_inv(5)-4*atan_inv(239)).out()
check(3<PI.l<PI.h<F(22,7) and PI.h-PI.l <= F(2,10**33))

@cache
def sin(q): # sin(q*pi), in this script only 0 <= q <= 1/2
    check(0<=q<=F(1,2))
    if q==0:return iv(0)
    if q==F(1,6):return iv(F(1,2))
    if q==F(1,2):return iv(1)
    x=PI.l*q
    z=t=x
    for j in range(1,18):
        t=-t*x*x/((2*j)*(2*j+1))
        z+=t
    pad=q*(PI.h-PI.l)
    # Alternating series at lower rational, plus Lipschitz variation.
    return I(z-pad,z-t*x*x/(36*37)+pad).out()

@cache
def ss(q):
    if q==F(1,4):return iv(F(1,2))
    if q==F(1,3):return iv(F(3,4))
    return (sin(q)**2).out()

def cmp(v,c):
    if v.h<=c:return True
    if v.l>c:return False
    raise ArithmeticError((v,c))

@cache
def threshold(coefs,eps):
    # min L: sum sin²(pi * c/L) <= eps, in the monotonic regime
    def test(v):return sum(ss(c/v) for c in coefs)
    lo=ceil(2*max(coefs))
    check(not cmp(test(lo),eps))
    hi=lo*2
    while not cmp(test(hi),eps):
        lo,hi=hi,hi*2
    while hi-lo>1:
        mid=(lo+hi)//2
        if cmp(test(mid),eps):hi=mid
        else:lo=mid
    check(test(lo).l>eps>=test(hi).h)
    return hi

def level(A,B,h,eps):
    # A*x+B*y=h in units of pi; minimize the convex trigonometric sum.
    lo=max(F(),(h-F(B,6))/A)
    hi=min(F(1,6),F(h,A))
    if lo>hi:return False,0,"box"
    def y(x):return (h-A*x)/B
    for it in range(128):
        if (ss(lo)+ss(y(hi))).l>eps:return False,it,"excluded"
        u=(lo+hi)/2
        if (ss(u)+ss(y(u))).h<=eps:return True,it,"witness"
        der=B*sin(2*u)-A*sin(2*y(u))
        if der.h<0:lo=u
        elif der.l>0:hi=u
        elif A==B and u==y(u) or lo==hi:
            return cmp(ss(u)+ss(y(u)),eps),it,"minimum"
        else:raise ArithmeticError(('derivative unresolved',A,B,h,eps))
    raise ArithmeticError('undecided level')

@cache
def radius(A,B,eps):
    if A<B:return radius(B,A,eps)
    k,l=0,1+(A+B)//6
    while l-k>1:
        h=(l+k)//2
        if level(A,B,h,eps)[0]:k=h
        else:l=h
    a,b=level(A,B,k,eps),level(A,B,l,eps)
    check(a[0] and not b[0])
    return {'K':l,'K-1':list(a),'excluded':list(b)}

def record(m,n,eps):
    check(gcd(m,n)==1 and 0<eps<=F(1,4))
    p=threshold((F(1),),eps);w=threshold((F(1,2),),eps)
    out={'m':m,'n':n,'eps':str(eps),'P':p,'W':w}
    for name,flag in [('J',1),('C',2)]:
        g=gcd(m,flag)
        b=threshold((F(m,g),F(n,g)),eps)
        sep=threshold((F(1),),eps/2)*threshold((F(1,flag),),eps/2)
        sh=radius(flag*n//g,flag*m//g,eps)
        lower=ceil(F(b,sh['K']))
        upper=min(b,sep)
        check(max(p,w)<=upper and lower<=upper)
        # Also valid: P and W are necessary individually.
        out[name]={'g':g,'sheet':sh,'arcs':b,'torus':sep,
                   'bound':[max(p,w,lower),upper]}
    return out

def partitions(n):
    if n==0:
        yield ()
        return
    for p in partitions(n-1):
        for c in range(max(p,default=-1)+2):
            yield p+(c,)

def eight(m,n,k,full=False):
    check(n%2==1 and m==n*k+1 and m%2==0)
    # q0 realizes beta=k/m turns with alpha=0.
    q0=F((k*pow(n,-1,m))%m,m)
    vals=[F(1,n),-F(1,n),q0,-q0]
    actual=[((x*m)%1,(x*n)%1) for z in [0,F(1,2)] for p in vals for x in [(p+z)%1]]
    best=[(F(1,n),0),(-F(1,n),0),(0,F(k,m)),(0,-F(k,m))]
    expect=[(a%1,(b+z)%1) for z in [0,F(1,2)] for a,b in best]
    check(actual==expect and len(set(actual))==8)
    a,b=F(2,n),F(2*k,m)
    check(0<b<a<=F(1,6))
    r=sin(a); eps=ss(a); w=ss(b)
    u,s=2*ss(a/2),2*ss(b/2)
    d2=(2*sin(a/2)-r)**2
    D=eps-w
    check(d2.h<D.l and D.h<(s**2).l and s.l>0)
    x=1-eps/(2*s)
    xb=(s**2-D)/(2*s)
    check(0<x.l<=xb.h and xb.l<=x.h and x.h<s.l/2)
    check((r*u).h<(s-x).l and u.h<eps.l and r.h<F(1,2))
    h=(u+s)/2
    check(h.h<w.l and w.h<eps.l)
    E=eps+x**2; infl=u**2/4
    check(eps.h<E.l and E.h<F(1,2) and (x**2).h<infl.l)
    ret={'m':m,'n':n,'k':k,'q0_turns':str(q0),'epsilon':eps.show(),
        'certificate_radius_slack':(D-d2).show(23),
        'slope_deficit':x.show(),'J_two':E.show(),'J_two_minus_C_one':(x**2).show(),
        'allowed_inflation':infl.show(),'sharpness_ratio':(x**2/infl).show(),
        'quadratic_coefficient':(x**2/(eps**2)).show()}
    if full:
        # Exhaust every deterministic partition, ignoring label permutations.
        # This verifies the combinatorial branch of the proof, not a grid of q.
        avoid=[0]*9; allsplit=[0]*9; tally=[0]*9
        for p in partitions(8):
            L=1+max(p); tally[L]+=1
            s0,s1=set(p[:4]),set(p[4:])
            if s0.isdisjoint(s1):
                avoid[L]+=1
                if min(len(s0),len(s1))>1:allsplit[L]+=1
                if L<4:check(min(len(s0),len(s1))==1)
        check(sum(tally)==4140 and not any(allsplit[:4]) and allsplit[4]>0)
        # Distances and labels at fixed P,W,C,J. Bits ceil(log_2 M) are separate.
        zero=iv(0)
        ret['risks']={name:[z.show() for z in arr] for name,arr in {
            'P':[eps,u/2,zero],'W':[w,s/2,zero],'C':[eps,h,h,zero],
            'J':[1+eps,E,E,h,h,h,h,zero]}.items()}
        ret['turns']=[[str(u),str(v)] for u,v in actual]
        ret['partition_counts']={'all':tally[1:],'no_cross':avoid[1:],
                                 'split_both_no_cross':allsplit[1:]}
    return ret

def main():
    demo=[record(m,n,F(1,z)) for m,n,z in
        [(6,5,100),(5,6,100),(6,5,4),(5,6,4),(1,1,4),(7,12,36),
         (11,12,100),(45,44,100),(200,199,100),(10007,10009,100),(400,401,10000)]]
    for case in demo[:2]:
        check((case['P'],case['W'])==(32,16))
        for t in ['C','J']:check(case[t]['sheet']['K']==1)
    check(demo[0]['C']['bound'][1] < demo[1]['C']['bound'][0])
    check(demo[0]['J']['bound']==demo[1]['J']['bound'])
    check(demo[4]['P']==6 and demo[4]['W']==3)
    check(2*threshold((F(1,2),),F(1,4))==threshold((F(1),),F(1,4)))
    compact=[]
    for z in [4,25,100]:
        rows=[record(m,n,F(1,z)) for m in range(1,19) for n in range(1,19) if gcd(m,n)==1]
        compact.append({'eps':str(F(1,z)),'pairs':len(rows),
            'single_sheet_counts':{t:sum(r[t]['sheet']['K']==1 for r in rows) for t in ['C','J']},
            'K_max':{t:max(r[t]['sheet']['K'] for r in rows) for t in ['C','J']}})
    seq=[]
    for n in (13,15,33,65,127,257,513):
        k=2*(n**3//64)+1
        seq.append(eight(n*k+1,n,k))
    print(json.dumps({'pi':PI.show(33),'full_circle':demo,'sweep':compact,
        'eight':eight(40,13,3,True),'sharpness':seq},sort_keys=True,indent=2))
if __name__=="__main__":
    main()
