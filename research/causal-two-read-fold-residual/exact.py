"""Independent rational checks for the fourteen-branch audit, stdlib only."""
from fractions import Fraction as F
from itertools import product
from math import comb
from collections import Counter
from functools import lru_cache
import json

def check(condition, witness):
    if not condition:
        raise ValueError(witness)

def show(x):
    return str(F(x))

signs=(-1,1)
tilts=tuple(F(w,4) for w in (-3,-1,1,3))
branches=tuple((i,e) for i in range(7) for e in signs)
coin=F(5,7)
one=(F(1),)
two_mask=sum(1<<i for i,(j,e) in enumerate(branches) if j in (1,5))
five_mask=(1<<14)-1-two_mask
bits=lambda c:format(c,'014b')

def enumerate_branches():
    # At each y=k/4, t=(4*(2i+1)+e*k)/56.  Clear the common
    # denominators in f_s and evaluate the raw densities directly.
    probes={}
    for v,k in product((-3,-1,1,3),(1,2,3)):
        u=tuple(4*(2*i+1)+e*k for i,e in branches)
        probes[v,k]=tuple(56**2+3*a*a+56*v*a for a in u)
        for t,n in zip(u,probes[v,k]):
            check(n>0 and F(n,4*56**2)==density(F(v,4),F(t,56)),('raw',v,k,t))
    singles={v:[] for v in (-3,-1,1,3)}
    for mask in range(1<<14):
        count=mask.bit_count()
        # y^2 of the raw residual is a nonzero constant times count-14p.
        diffs=tuple(14*((mask>>i)&1)-count for i in range(14))
        for v in singles:
            if all(sum(x*z for x,z in zip(diffs,probes[v,k]))==0 for k in (1,2,3)):
                singles[v].append(mask)
    shared=sorted(set.intersection(*(set(row) for row in singles.values())))
    check(shared==sorted((0,two_mask,five_mask,(1<<14)-1)),shared)
    pairs=[(m,n) for m,n in product(shared,repeat=2) if m.bit_count()+n.bit_count()==20]
    check(pairs==[(five_mask,five_mask)],pairs)
    # An entire cell (cell 2 of 7) alone can carry a 1/7 coin under one tilt only.
    ex=3<<2
    check([v for v,row in singles.items() if ex in row]==[-3],ex)
    ex_fail=through(density_poly(F(3,4)),mask=ex,p=F(1,7))
    check(ex_fail==(F(-3,49),),ex_fail)
    for c in shared:
        for i in range(7):
            check((c>>(2*i))%2==(c>>(2*i+1))%2,c)
    return dict(masks=1<<14,three_points=['1/4','1/2','3/4'],
                masks_by_effective_tilt={show(F(v,4)):len(row) for v,row in singles.items()},
                shared=[dict(mask=bits(m),p=show(F(m.bit_count(),14))) for m in shared],
                both_signs_risk_optimal=[[bits(x),bits(y)] for x,y in pairs],
                one_tilt_only=dict(mask=bits(ex),p='1/7',pass_at='-3/4',signed_error_at_3_over_4=show(ex_fail[0])))

def trim(p):
    v=list(map(F,p))
    while len(v)>1 and not v[-1]:
        v.pop()
    return tuple(v)

def add(*polys):
    a=[F(0)]*max(map(len,polys))
    for p in polys:
        for i,x in enumerate(p):
            a[i]+=x
    return trim(a)

def scale(a,p):
    return trim(F(a)*x for x in p)

def mul(*polys):
    p=one
    for q in polys:
        a=[F(0)]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(q):
                a[i+j]+=x*y
        p=trim(a)
    return p

def monomial(d):
    return (F(0),)*d+one

def integral(p,l=0,r=1):
    return sum(x*F(F(r)**(k+1)-F(l)**(k+1),k+1) for k,x in enumerate(p))

A=(F(1,2),F(0),F(3,2))
B=(F(0),F(2))
def density_poly(s):
    return scale(F(1,2),add(A,scale(s,B)))

def density(s,x):
    return (1+3*x*x+4*s*x)/4

@lru_cache(maxsize=None)
def mono_through(d,mask,p):
    # sum over the actual preimages, keeping both orientations; no parity
    # or moment cancellation is assumed in this polynomial expansion.
    return trim(sum(F(((mask>>i)&1)-p,14)*F(comb(d,k)*e**k*(2*j+1)**(d-k),14**d)
                    for i,(j,e) in enumerate(branches)) for k in range(d+1))

def through(P,mask=five_mask,p=coin):
    return add(*(scale(a,mono_through(d,mask,p)) for d,a in enumerate(P)))

def gate(P):
    return sum(integral(P,F(i,7),F(i+1,7)) for i in (0,2,3,4,6))

def exact_risk():
    check(integral(A)==integral(B)==1 and gate(A)==gate(B)==coin,'norm')
    check(F(3,8)*integral(add(B,scale(-1,A)),F(1,3),1)==F(1,36),'reverse')
    for s in tilts:
        check(integral(density_poly(s))==(1+s)/2,s)
    results={}
    trials=0
    # Three old states: h=c use h,c; the merged state uses -pilot,pilot.
    # Four corners, or the fifth label (-1/7,-1); hard-four comparator
    # instead stores only h, uses the pilot and emits u=q in the middle row.
    for mode in ('analog4','hard5','hard4'):
        table={}
        for h,c in product(signs,repeat=2):
            loss=total=F(0)
            for z0,v,z,b,q in product(signs,repeat=5):
                hh,cc=(h,b) if mode=='hard4' else ((h,c) if h==c else (-b,b))
                action=cc*z
                s=v*(F(1,2)+F(c*action*z0,4))
                prob=F(1,4)*(1+F(z*z0,2))/2*(1+F(3*b*c,4))/2
                law=density_poly(q*s)
                mass=integral(law)
                if action==1:
                    events=((hh*z,mass),)
                elif mode=='analog4':
                    gm=gate(law)
                    events=((1,gm),(-1,mass-gm))
                elif mode=='hard5':
                    events=((1 if q==1 else F(-1,7),mass),)
                else:
                    events=((q,mass),)
                for u,a in events:
                    total+=prob*a
                    loss+=prob*a*(abs(h*z0-u)+4*abs(v-q))/10
                    trials+=1
            check(total==1,(mode,h,c,total))
            check(loss==(F(19,80) if mode=='hard4' else F(33,140)),(mode,h,c,loss))
            table[f'{h},{c}']=show(loss)
        results[mode]=table
    return dict(states=results,weighted_events=trials,reverse_deficiency='1/36')

def words():
    # The folded Bernoulli probability is (2-cos pi*y)/4.
    # For constant branch residuals compute all ordered-word masses from the
    # normalized even moments of cos pi*y; there is no floating quadrature.
    counts={}
    for T in range(9):
        mt=[]
        for i in range(T+1):
            poly=mul(*([(F(1,2),F(-1,4))]*i+[(F(1,2),F(1,4))]*(T-i)))
            prob=sum(a*F(comb(j,j//2),2**j) for j,a in enumerate(poly) if not j%2)
            check(prob>0,(T,i))
            mt.append(prob)
        check(sum(comb(T,i)*w for i,w in enumerate(mt))==1,T)
        counts[T]=[mt[word.bit_count()] for word in range(1<<T)]
    checked=0
    for s in tilts:
        for mode,m,V in (('fold',0,0),('one',1,0),('two',2,F(9,16807)),('square',1,F(18,16807))):
            signed=[]
            for q in signs:
                for ws in product(signs,repeat=m):
                    L=density_poly(q*s)
                    for e in ws:
                        L=mul(L,(F(1,2),F(0),F(e,4)) if mode=='square' else (F(1,2),F(q*e,4)))
                    raw=through(L)
                    check(len(raw)==1 and raw[0]==gate(L)-coin*integral(L),(mode,s,q,ws,raw))
                    signed.append(raw[0])
            for T,law in counts.items():
                # Complementary label errors cancel the 1/2 in TV.
                tv=sum(abs(w*err) for w in law for err in signed)
                check(tv==V,(mode,s,T,tv))
                checked+=len(law)*len(signed)
    return dict(fold_T=list(counts),signed_atoms_before_complement=checked,
                joint_tv={'fold':'0','plus_one_linear':'0','plus_two_linear':'9/16807',
                          'plus_one_square':'18/16807'})

def polynomial():
    C=F(24,16807)
    samples=[]
    for d in range(35):
        H=through(monomial(d))
        check(integral(H)==gate(monomial(d))-coin*integral(monomial(d)),d)
        check(not any(H[1::2]),('odd',d))
        if d<4:
            check(H==(0,),d)
        elif d%2==0:
            check(len(H)==d-3 and H[-1]==F(comb(d,4),14**(d-4))*C,('pivot',d,H))
    for d in range(2,33):
        m=(d-2)//2
        U=through(mul(A,monomial(d)))
        V=through(mul(B,monomial(d)))
        pivot=V[-1] if d%2 else U[-1]
        predicted=(2 if d%2 else F(3,2))*F(comb(2*m+4,4),14**(2*m))*C
        check(predicted==pivot and len(U)<=2*m+1 and len(V)<=2*m+1,(d,U,V))
        if d%2==0:
            check(V==(0,) if m==0 else len(V)<2*m+1,(d,V))
        if d<8 or d==32:
            samples.append(dict(degree=d,fold_limit=m,pivot=show(pivot),row='B' if d%2 else 'A'))
    z=(-F(1,2),F(1))
    delayed=add((F(1,2),),mul(z,z,z,z),scale(-F(1,2),mul(z,z,z)),scale(-F(397,1029),mul(z,z)))
    C0=F(135,1647086)
    for s,q in product(tilts,signs):
        err=through(mul(delayed,density_poly(q*s)))
        check(err==(-C0/3,0,C0) and integral(err)==0,(s,q,err))
    # Integral y² cos(pi*y) = -2/pi² is the written integration step.
    coeff=8*C0/2
    check(coeff==F(270,823543),coeff)
    return dict(checked_monomial_through=34,checked_basis_through=32,pivots=samples,
                first_missed_moment=show(C),delayed_amplitude_power_coeffs=list(map(show,delayed)),
                delayed_signed_fiber=list(map(show,err)),delayed_T0='0',delayed_T1_pi_squared_times_tv=show(coeff))

def switches():
    def bound(D,n):
        return n if not D else 2*n+1+bound(D-1,2*n+1)
    for T in range(513):
        check(8*bound(4,2*T+2)+7==736*T+1071,T)
    return dict(checked_T=513, examples=[dict(T=T,min_two=max(5,(T+1)//3),max_two=736*T+1071)
        for T in (0,11,14,100,1000)])

if __name__=='__main__':
    result=dict(classification=enumerate_branches(),risks=exact_risk(),physical_words=words(),
                polynomial=polynomial(),finite_cost=switches())
    print(json.dumps(result,sort_keys=True,indent=2))

