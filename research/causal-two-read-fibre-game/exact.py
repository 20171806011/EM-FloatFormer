"""Independent algebra and full-joint finite prefixes; all arithmetic exact."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json, runpy

def check(b,w):
    if not b: raise ValueError(w)

def sharp():
    examples=[]
    tested=0
    for m in range(2,11):
        d=F(1,2*m+1)
        p=(1-d)/m
        check(0<d<p,(d,p))
        w=[[p+d*(i==s) for i in range(m)] for s in range(m)]
        check(all(sum(row)==1 and min(row)>0 for row in w),w)
        costs=[]
        for bitset in range(1<<m):
            row=[abs(sum(law[i] for i in range(m) if (bitset>>i)&1)-p) for law in w]
            check(max(row)>=d and sum(row)>=d,row)
            costs.append(row)
            tested+=1
        check(min(map(max,costs))==d,m)
        check(all(sum(costs[1<<i][s] for i in range(m))/m==d/m for s in range(m)),m)
        examples.append([m,str(p),str(d),str(d/m)])
    # Physical feature atoms, plus an optional nonatomic remainder.
    packs=[]
    for m,aa in [(2,()),(2,(F(3,5),)),(2,(F(1,3),)*3),
                 (2,(F(1,3),F(1,3))),(3,(F(1,4),)*4),(3,(F(2,5),F(1,5)))]:
        best=None
        for bins in product(range(m),repeat=len(aa)):
            loads=[sum(a for i,a in enumerate(aa) if bins[i]==k) for k in range(m)]
            x=max(F(1,m),max(loads))
            check(sum(x-z for z in loads)>=1-sum(aa),(bins,aa))
            if best is None or x<best:best=x
        packs.append([m,list(map(str,aa)),str(best)])
    check([p[-1] for p in packs]==['1/2','3/5','2/3','1/2','1/2','2/5'],packs)
    return dict(masks=tested,columns='m, p, delta, V for atomless features',
                examples=examples,atom_cases_m_masses_ratio=packs)

signs=(-1,1)
tilts=[F(i,4) for i in (-3,-1,1,3)]
modes={1:(72,9,7,24),-1:(28,52,15,17)}
slopes={1:(F(220,3),8,8,F(68,3)),-1:(29,51,16,16)}
move=(-1,1,1,-1)
masks=range(16)
A=3  # branches 1 and 2
B=5  # branches 1 and 3
C=3
p=F(5,7)

def prob(q,s,y,i):
    return (modes[q][i]+move[i]*(2*y-1)/8+q*s*slopes[q][i])/224

def mass(q,s,y,mask):
    return sum(prob(q,s,y,i) for i in range(4) if (mask>>i)&1)

def branch_results():
    sel=[]
    for y in [F(0),F(1,2),F(1)]:
        for s,q in product(tilts,signs):
            check(mass(q,s,y,15)==(1+q*s)/2,(s,q,y))
            check(min(prob(q,s,y,i) for i in range(4))>=F(7,8*224),(q,s,y))
    for a,b in product(masks,repeat=2):
        rows=[]
        for y in (F(0),F(1)):
            x=224*(mass(1,F(0),y,a)+mass(-1,F(0),y,b))-160
            rows.append(x)
            actual={s:abs(mass(1,s,y,a)-p*(1+s)/2)+abs(mass(-1,s,y,b)-p*(1-s)/2)
                    for s in tilts}
            check(max(actual.values())>=F(1,112),(a,b,y,actual))
            if (a,b) in [(A,C),(B,C)]:
                sign=1 if a==A else -1
                check(x==sign,x)
                check(all(224*actual[s]==1+sign*F(4,3)*s for s in tilts),actual)
        if (a,b) not in [(A,C),(B,C)]:
            # Affine in y: this certifies the entire interval via the two endpoints.
            check(min(rows)>=F(5,2) or max(rows)<=-F(5,2),(a,b,rows))
        else:sel.append([a,b,str(rows[0])])
    # Every h,c: raw priors, two first signs, second sign, physical branch, both y halves.
    losses={}
    events=0
    for h,c in product(signs,repeat=2):
        risk=den=F(0)
        for Z,V,z,b,q in product(signs,repeat=5):
            lead=F(1,4)*(1+F(z*Z,2))/2*(1+F(3*b*c,4))/2
            hh,cc=(h,c) if h==c else (-b,b)
            action=cc*z
            s=V*(F(1,2)+F(c*action*Z,4))
            for i in range(4):
                for k in range(2):
                    # Density is affine on each half, so midpoint is exact here.
                    y=F(2*k+1,4)
                    law=lead*prob(q,s,y,i)/2
                    test=C if q==-1 else (A if k==0 else B)
                    u=hh*z if action==1 else 2*((test>>i)&1)-1
                    den+=law
                    risk+=law*(abs(h*Z-u)+4*abs(V-q))/10
                    events+=1
        check(den==1 and risk==F(33,140),(h,c,risk,den))
        losses[f'{h},{c}']=str(risk)
    return dict(mask_pairs=256,exceptional=sel,physical_events=events,native_risk=losses)

def prefix_checks():
    # Audit probability 1/4+y/2. Given the successful subset its signed
    # residual is constant on each half, so the exact likelihood integral is elementary.
    curves=[]
    n=0
    for T in range(13):
        values=[]
        for s in tilts:
            err=F(0)
            for j in range(T+1):
                def trial(l,r):
                    return 2*sum((-1)**i*comb(T-j,i)*
                                 (r**(j+i+1)-l**(j+i+1))/(j+i+1)
                                 for i in range(T-j+1))
                low=trial(F(1,4),F(1,2))
                high=trial(F(1,2),F(3,4))
                check(low>0 and high>0,(T,j))
                for q in signs:
                    e0=mass(q,s,F(1,4),A if q==1 else C)-p*(1+s*q)/2
                    e1=mass(q,s,F(3,4),B if q==1 else C)-p*(1+s*q)/2
                    err+=comb(T,j)*abs(e0*low+e1*high)
                    n+=comb(T,j)
            values.append(err)
        check(max(values)==values[0]==values[-1]==F(1,224),(T,values))
        if T in (0,1,2,6,12):curves.append([T]+list(map(str,values)))
    return dict(lengths='0..12',distinct_ordered_joint_cells_before_label_complement=n,
                columns='T, s=-3/4,-1/4,1/4,3/4',examples=curves)

if __name__=='__main__':
    old=runpy.run_path(str(Path(__file__).with_name('frozen.py')))
    print(json.dumps(dict(simple=sharp(),four=branch_results(),prefix=prefix_checks(),
        earlier_physical_model=old['old_checks']()),indent=2,sort_keys=True))

