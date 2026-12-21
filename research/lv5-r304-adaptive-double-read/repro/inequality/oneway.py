#!/usr/bin/env python3
"""R304. Independent integer enclosure of two explicit one-sided relaxations.

No third-party dependencies. No floating-point decision.  The q,r rectangle is
an input from the candidate-root certificate.  See one_way.md for the reduction.
"""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from itertools import product

assert __debug__
H=10**15
qlo,qhi=(F(452635694307432+i,H) for i in (-1000,1000))
rlo,rhi=(F(283617917258345+i,H) for i in (-100,100))
def P(q,r): return 1+q*q+2*q*r*r
def B(q,r): return 1+q*r
Plo,Phi=P(qlo,rlo),P(qhi,rhi)
Bhi=B(qhi,rhi)
# Tail cutoff, common to both families.  Once b=v_0 is revealed the private
# sites are copies at b=0, zero outputs at b=1.  The core totals are B/P,qB/P.
N=352
c=Bhi*Bhi/Plo
assert c<1 and Bhi*(1+qhi*c**N)<Plo

# scale for rounding.  Keeping it large also certifies the selected policy on
# every individual binomial row, including the exponentially unlikely ones.
D=10**155
D2=D*D
def round_out(x,up):
    a=x.numerator*D
    b=x.denominator
    return (a+b-1)//b if up else a//b

def init(up):
    q,r,p=(qhi,rhi,Plo) if up else (qlo,rlo,Phi)
    def leaf(x,b,copy):
        g=x*copy
        return round_out(q**x*sum(q**v*r**((x^(v*(1-b)))+(v^g)) for v in (0,1))/p,up)
    def core(j,x,b,g):
        if j==1:
            a=q**(x+b)*r**(x+(g^b))
        else:
            a=0
            for v in (0,1):
                y=(b*v)+2*(1-b)*v
                w=b+2*v
                a+=q**(x.bit_count()+w.bit_count())*r**((x^y).bit_count()+(g^w).bit_count())
        return round_out(a/p**j,up)
    leaves=[[leaf(x,b,i) for x in (0,1)] for i,b in product(range(2),repeat=2)]
    cores={j:[[(core(j,x,0,g),core(j,x,1,g)) for g in range(1<<j)] for x in range(1<<j)]
           for j in (1,2)}
    return leaves,cores

def advance(rows,leaves,up):
    inc=(D-1) if up else 0
    return [[(x*a+y*b+inc)//D for x,y in zip(row+[0],[0]+row)]
            for row,(a,b) in zip(rows,leaves)]

def maxscore(rows,core):
    # row tuple ordering is A_0,I_0,A_1,I_1.
    return sum(max(max(a*c0+b*d0,a*c1+b*d1) for a,b in xs)
               for c0,d0,c1,d1 in zip(*rows) for xs in core)

def policy(j,tau,low,high,Clo,Chi):
    # The legal forward map may use two probes.  This reverse map *is not*
    # restricted to two probes.  It is a counterexample only to the relaxation.
    for t,(L,U) in enumerate(zip(zip(*low),zip(*high))):
        for x,(lo,hi) in enumerate(zip(Clo[j],Chi[j])):
            low_count=(t+(x>>1)-(x&1) if j==2 else t)<tau
            g=(int(low_count) if j==1 else (1+2*(x&1) if low_count else x&2))
            i=0 if low_count else 1
            value=lo[g][0]*L[2*i]+lo[g][1]*L[2*i+1]
            for h,(a,b) in enumerate(hi):
                for k in (0,1):
                    if g==h and (t==0 or i==k): continue
                    assert value>a*U[2*k]+b*U[2*k+1],(j,tau,t,x,g,i,h,k)

def logs(v,up):
    # Called only for v/D^2>1.  2*atanh(z), truncation after z^5.
    assert v>D2
    z=F(v-D2,v+D2)
    w=2*z*(1+z*z/3+z**4/5)
    return w+(2*z**7/(7*(1-z*z)) if up else 0)

def display(a,b):
    # Decimal only for printing an outwardly rounded 10-digit interval.
    with localcontext() as ctx:
        ctx.prec=25
        x=int(a*10**10)
        # Use rational ceil without conversion to decimal until presentation.
        y=-((-b*10**10)//1)
        return f"[{Decimal(x)/Decimal(10**10):.10f},{Decimal(y)/Decimal(10**10):.10f}]"

def main():
    LL,CL=init(False)
    LH,CH=init(True)
    low,high=[[D] for _ in LL],[[D] for _ in LH]
    data={1:{},2:{}}
    witnesses={1:{55:7,105:14,147:20},2:{55:7,106:14,141:19}}
    for n in range(N):
        for j in (1,2):
            m=n+j
            l=maxscore(low,CL[j])
            h=maxscore(high,CH[j])
            assert 0<l<=h
            assert l>D2 or h<D2,(j,m)
            data[j][m]=l,h
            if m in witnesses[j]:
                policy(j,witnesses[j][m],low,high,CL,CH)
        low=advance(low,LL,False)
        high=advance(high,LH,True)
    for j in (1,2):
        d=data[j]
        pos={m for m,(l,h) in d.items() if l>D2}
        first,last=min(pos),max(pos)
        maxz,maxrate=((147,105) if j==1 else (141,106))
        assert first==55 and last==(302 if j==1 else 304)
        assert d[maxz][0]>max(v[1] for m,v in d.items() if m!=maxz)
        assert logs(d[maxrate][0],False)/maxrate>max(
            logs(d[m][1],True)/m for m in pos if m!=maxrate)
        print(f"family j={j}  first m={first}, last m={last}, "
              f"max Z/P^m at {maxz}, max normalized log at {maxrate}")
        print("interior nonviolations",sorted(set(range(first,last+1))-pos))
        for m,tau in witnesses[j].items():
            a,b=d[m]
            print(f"  m={m} tau={tau}  Z/P^m in",display(F(a,D2),F(b,D2)),
                  " ln(Z/P^m)/m in",display(logs(a,False)/m,logs(b,True)/m))
    print("PASS (G unrestricted, not the legal two-probe problem)")

if __name__=="__main__": main()
