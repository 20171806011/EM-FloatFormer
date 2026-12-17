"""Exact upper witness, exact restricted envelope and minimax checks.
Python >=3.10 standard library. No floating-point evaluation."""
from fractions import Fraction as F
from itertools import product
import json

S=(-1,1)
SCALE=10976
LOWER=F(287134870,10**8)
UPPER=F(287134871,10**8)
L=-F(7469695328,10**10)
P=F(3,7)+L/5488

def need(flag,label):
    if not flag:raise ValueError(label)

def polynomial(bits):
    # Form by adding contributions of each root, not by the verifier's
    # moment parametrization. Entries are (r0,r1,r2,d0,d1).
    a,b,c,d,e=-6*391,0,-18,-6*294,0
    for digit,(s,i) in zip(bits,product(S,range(-3,4)),strict=True):
        need(digit in '01',bits)
        if digit=='0':continue
        v=7+2*i
        a+=196+3*v*v
        b+=6*s*v
        c+=3
        d+=42*v
        e+=42*s
    return (a,b,c,d,e)

ALL={''.join(v):polynomial(v) for v in product('01',repeat=14)}
REP={v:k for k,v in ALL.items()}
def area(z,l,r):
    a,b,c=z[:3]
    return (r-l)*(a+b*(l+r)/2+c*(l*l+l*r+r*r)/3)
def span(z,l,r):
    a,b,c=z[:3]
    return a+b*l+c*l*l,a+b*(l+r)/2+c*l*r,a+b*r+c*r*r
def mag(z,l,r,h=24):
    co=span(z,l,r)
    # Jensen and the Bernstein triangle sandwich the integral exactly.
    lo=(r-l)*abs(sum(co))/3
    hi=(r-l)*sum(map(abs,co))/3
    if h<=0 or lo==hi:return lo,hi
    m=(l+r)/2
    p,q=mag(z,l,m,h-1)
    v,w=mag(z,m,r,h-1)
    return p+v,q+w

def envelope():
    e=list(map(F,'0 1/6 1/5 1/4 1/3 3/7 1/2 4/7 2/3 3/4 1'.split()))
    coeff=[(0,24),(24,-120),(24,-120),(-24,72),(-24,72),
           (48,-96),(48,-96),(48,-72),(48,-72),(24,-24)]
    areas=[]; detail=[]; clipped=0
    for a,b,(u,v) in zip(e,e[1:],coeff):
        z=(u,v,0,0,0); value=area(z,a,b)
        need(z in REP and (u+v*a)*(u+v*b)>=0,z)
        areas.append(value)
        detail.append([str(a),str(b),u,v,REP[z],str(value)])
        if value<0:u,v=-u,-v
        # For the fixed 5/7 test the variable-sign signed difference
        # never changes the dominance of the comparator.
        need(max(u+v*a,u+v*b)<=7 and 7 < 4*(391-294),z)
        for mask,(c,d,g,j,k) in ALL.items():
            l,r=a,b
            # Check max(|r_D|,|d_D|) >= u+vy. The only open interval
            # remaining after |d_D| is the intersection of two half-lines.
            for sign in S:
                w=sign*j-u;m=v-sign*k
                if m>0:l=max(l,F(w,m))
                elif m<0:r=min(r,F(w,m))
                elif w>=0:l=r
            if l>=r:continue
            clipped+=1
            ok=False
            for sign in S:
                A,B,C=sign*c-u,sign*d-v,sign*g
                if min(A+B*x+C*x*x for x in (l,r))<0:continue
                if C>0 and 2*C*l < -B < 2*C*r and 4*A*C<B*B:continue
                ok=True
            need(ok,(mask,a,b,u,v,l,r))
    moment=sum(areas)
    need(moment==F(113,98) and sum(map(abs,areas))==F(103,35),'envelope')
    # Switch the final affine mask on [1-sqrt(z),1].
    z=moment/24
    need(0<z<F(1,16),'root')
    rev=REP[(-24,24,0,0,0)]
    return dict(masks=len(ALL),piece_pairs=len(ALL)*10,distinct_polynomials=len(REP),
      quadratic_remainders=clipped,records=detail,final_swap_length_squared=str(z),
      final_swap_mask=rev,scaled_absolute_integral=str(sum(map(abs,areas))),
      delta=str(sum(map(abs,areas))/SCALE),symmetric=str(F(2,7)))

def signed_cost(z,Q,lam=L):
    # Q = endpoint sign (+1 or -1) or its interior counterpart, t=±1/3.
    a,b,c,d,e=z
    return a+Q*d-(F(391,392)+F(3,4)*Q)*lam,b+Q*e,c-F(3,392)*lam

def physical(rows):
    # Independently integrate all four original tilt masses by root
    # antiderivatives, then enumerate all original (h,c,T,V,z,b,q) events.
    sums={}
    for tau in (-F(3,4),-F(1,4),F(1,4),F(3,4)):
        def prim(t):return (t+t**3+2*tau*t*t)/4
        mass=F(0)
        for a,b,bits in rows:
            for bit,(s,i) in zip(bits,product(S,range(-3,4)),strict=True):
                if bit=='1':
                    l=(7+2*i+s*a)/14
                    r=(7+2*i+s*b)/14
                    mass+=s*(prim(r)-prim(l))
        need(0<mass<(1+tau)/2,mass)
        sums[tau]=mass
    hist={};paths=0;access=[set(),set(),set()]
    for h,c in product(S,repeat=2):
        full=loss=F(0)
        for T,V,z,b,q in product(S,repeat=5):
            e=(0 if h>0 else 1) if h==c else 2
            ch=1 if e==0 else -1 if e==1 else b
            hh=ch if e!=2 else -ch
            j=0 if ch*z<0 else 1 if hh*z>0 else 2
            act=-1 if j==0 else 1
            s=V*(F(1,2)+F(c*act*T,4))
            old=F(1,4)*(1+F(z*T,2))/2*(1+F(3*b*c,4))/2
            sign=(1+q*s)/2
            high=sign if j==1 or (j==0 and q==1) else 0 if j==2 else sums[q*s]
            for u,w in [(1,high),(-1,sign-high)]:
                if not w:continue
                term={(1,1):0,(1,-1):1,(-1,1):3,(-1,-1):2}[u,q]
                for n,(f,t) in enumerate(((0,e),(e,j),(j,term))):
                    need(0<=t<4 and (f^t).bit_count()<=1,(n,f,t))
                    access[n].add(t)
                p=old*w
                need(p>0,p)
                full+=p
                loss+=p*(abs(h*T-u)+4*abs(V-q))/10
                paths+=1
        need(full==1 and loss==F(33,140),(h,c,full,loss))
        hist[str((h,c))]=str(loss)
    need([len(x) for x in access]==[3,3,4],access)
    return dict(physical_words=[sorted(x) for x in access],per_state=hist,
                traffic=paths,tilted_event_masses={str(k):str(v) for k,v in sums.items()})

def free():
    a=F(0);start=[];moment=F(0)
    with open('writer.txt',encoding='ascii') as source:
        for line in source:
            t,bits=line.split()
            b=F(int(t),10**12)
            need(a<b<=1,bits)
            start.append((a,b,bits))
            moment+=area(ALL[bits],a,b)
            a=b
    need(a==1 and len(start)==25 and 0<abs(moment)<F(1,10**8),'repair')
    # On a short interval of the fifth piece the alternative changes r
    # by a constant ±24, d by zero. This restores the risk constraint exactly.
    a,b,bits=start[4]
    need(ALL[bits]==(0,-24,0,0,0),'repair origin')
    c=F(1,10);end=c+abs(moment)/24
    need(a<c<end<b,'repair bounds')
    alt=REP[(24 if moment<0 else -24,-24,0,0,0)]
    final=start[:4]+[(a,c,bits),(c,end,alt),(end,b,bits)]+start[5:]
    need(sum(area(ALL[m],a,b) for a,b,m in final)==0,'repaired risk')
    need(0<P<1,'lut')
    masses=physical(final); result={}
    for tag in map(F,['-1','-1/3','1/3','1']):
        lo=hi=F(0)
        for a,b,m in final:
            l,h=mag(signed_cost(ALL[m],tag),a,b)
            lo+=l;hi+=h
        tau=tag*F(3,4)
        marginal=F(masses['tilted_event_masses'][str(tau)])
        exact_signed=sum(area(signed_cost(ALL[m],tag),a,b) for a,b,m in final)
        need(exact_signed/SCALE==marginal-P*(1+tau)/2,('tilt',tau))
        need(0<=lo<=hi<UPPER,(tau,lo,hi))
        step=10**12
        result[str(tau)]=[int(lo*step),-((-hi*step)//1)]
    return dict(denominator=10**12,scaled_TV_outward=result,
       p=str(P),lam=str(L),uncorrected=str(moment),correction=[str(c),str(end),alt],
       physical=masses,claimed_scaled_upper=str(UPPER),L=str(LOWER/SCALE),U=str(UPPER/SCALE))

if __name__=='__main__':
    print(json.dumps(dict(matched=envelope(),free=free()),indent=2,sort_keys=True))

