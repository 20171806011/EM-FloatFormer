"""Arbitrary-precision integer checker of the continuum lower bound.
NO optimizer or float arithmetic. Earlier finite-mask upper script is separate."""
from fractions import Fraction as F
import json

D=H=1<<18           # lambda and y integer scales
T=10**8             # theta, nu and target scales
UNIT=392*D*H*H       # residual scale
TOTAL=3*UNIT*T*H     # integrated score scale
TARGET=287134870     # 10^8 times the target lower bound
CAP=9*UNIT*T
def need(flag,x):
    if not flag:raise ValueError(x)

def coefficients(mask):
    # Derive r,d for the two audit endpoints from centred moments directly.
    w=[(i%7-3,2*(i//7)-1) for i in range(14) if mask>>i&1]
    m=len(w)-6
    l=sum(i for i,v in w)
    h=sum(v for i,v in w)
    j=sum(i*v for i,v in w)
    b=sum(i*i-4 for i,v in w)
    return 391*m+84*l+12*b,42*h+12*j,3*m,294*m+84*l,42*h

def basis(a,b,c,u,v):
    # Degree-two Bernstein coefficients on [u/H,v/H], times H^2.
    # All linear coefficients are even integers.
    z=a*H*H;d=(b//2)*H
    return z+2*d*u+c*u*u,z+d*(u+v)+c*u*v,z+2*d*v+c*v*v
def dist(r):return max(0,min(r),-max(r))
def regions():
    masks=sorted({coefficients(i) for i in range(16384)})
    need(all(b%2==0 and e%2==0 for a,b,c,d,e in masks), 'basis parity')
    grid=[]
    for l in range(0,H,H//32):
        h=l+H//32; keep=[]
        for z in masks:
            a,b,c,d,e=z
            rho=max(dist(basis(a,b,c,l,h)),dist(basis(d,e,0,l,h)))
            if rho < 64*H*H:keep.append((rho,z))
        grid.append((l,h,sorted(keep)))
    return grid

def verify_band(left,right,theta,nu,grid):
    beta=T-theta
    gap=2*min(theta,beta)-abs(nu)
    need(4*gap>=T and 0<theta<T,('positivity',theta,nu))
    # If lower norm * gap >= 9 + 2 max |lambda| then score >= 9.
    cap_cut=((9*D+2*max(abs(left),abs(right)))*T*H*H)
    max_cell=max(1,(right-left)//64)
    stats=[0,0,0]
    def bound(u,v,items):
        stats[0]+=1;stats[1]+=len(items)
        pre=basis(391,0,3,u,v)
        co=[t+294*H*H for t in pre];cn=[t-294*H*H for t in pre]
        # Coefficients of each lambda contribution on the rectangle.
        pp=[[t*a for t in co] for a in (left,right)]
        pn=[[t*a for t in cn] for a in (left,right)]
        low=[[CAP]*3,[CAP]*3]
        full=[3*CAP]*2
        upper=CAP
        keep=[]
        for z in items:
            a,b,c,d,e=z
            r=[t*(392*D) for t in basis(a,b,c,u,v)]
            s=[t*(392*D) for t in basis(d,e,0,u,v)]
            p=[r[i]+s[i] for i in range(3)]
            q=[r[i]-s[i] for i in range(3)]
            # Each term is affine in lambda; evaluate its two endpoint
            # triples, hence the full rectangle Bernstein coefficient range.
            x=[[p[i]-pp[k][i] for i in range(3)] for k in range(2)]
            y=[[q[i]-pn[k][i] for i in range(3)] for k in range(2)]
            cr=[nu*t for t in r]
            floor=theta*dist(x[0]+x[1])+beta*dist(y[0]+y[1])+min(cr)
            if floor>=upper:continue
            keep.append(z)
            # Fixed signs on the WHOLE rectangle, not chosen separately
            # at the two endpoints. Any signs work, midpoint ones are tight.
            sx=theta if sum(x[0]+x[1])+x[0][1]+x[1][1]>=0 else -theta
            sy=beta if sum(y[0]+y[1])+y[0][1]+y[1][1]>=0 else -beta
            top=0
            for k in range(2):
                gross=0
                for i in range(3):
                    xp=x[k][i];yp=y[k][i]
                    val=theta*abs(xp)+beta*abs(yp)+cr[i]
                    gross+=val
                    top=max(top,val)
                    low[k][i]=min(low[k][i],sx*xp+sy*yp+cr[i])
                full[k]=min(full[k],gross)
            upper=min(upper,top)
        # Lower at both endpoints and on every interpolation between them.
        # full is only a heuristically sharp stopping rule, never a lower bound.
        lb=[sum(t) for t in low]
        if v-u<=max_cell or lb==full:
            stats[2]+=1
            return lb[0]*(v-u),lb[1]*(v-u)
        mid=(u+v)//2
        p,q=bound(u,mid,keep)
        r,s=bound(mid,v,keep)
        return p+r,q+s
    lower0=lower1=0
    for l,h,keep in grid:
        # rho is a lower bound for max(|r|,|d|) on the whole y-cell, times H^2.
        items=[z for rho,z in keep if rho*gap*D<cap_cut]
        u,v=bound(l,h,items)
        lower0+=u;lower1+=v
    low=min(lower0,lower1)
    need(low*T>=TARGET*TOTAL,(left,right,F(low,TOTAL),'unclosed'))
    return lower0,lower1,stats

def main():
    grid=regions()
    rows=[]
    must=-3*D
    with open('bands.txt',encoding='ascii') as reader:
        for line in reader:
            a,b,t,n=map(int,line.split())
            need(a==must and a<b<=3*D,'coverage')
            u,v,stats=verify_band(a,b,t,n,grid)
            rows.append([a,b,t,n,u,v,*stats])
            must=b
    need(must==3*D and len(rows)==54,'coverage')
    lowest=min(min(r[4:6]) for r in rows)
    return dict(lambda_denominator=D,price_denominator=T,area_denominator=TOTAL,
        lower_scaled=str(F(TARGET,T)),least_scaled=str(F(lowest,TOTAL)),
        lower_TV=str(F(TARGET,T*10976)),boxes=sum(x[-3] for x in rows),
        mask_boxes=sum(x[-2] for x in rows),leaves=sum(x[-1] for x in rows),
        columns='left right theta nu area_left area_right boxes mask_boxes leaves',
        certificates=rows)
if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))

