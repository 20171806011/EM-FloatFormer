"""Independent exact finite geometry and continuous Gaussian quadrature.
The latter is a diagnostic, not a proof of the uniform risk bound.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import exp, pi, sqrt, cos
from random import Random

def clipped_boxes():
    rng=Random(821)
    n_pairs=0; n_bags=0
    for scale in (1,2,4):
        r=F(3,200)*scale; radius=3*r; delta_max=4*r; asc=0
        cells=defaultdict(list)
        for i,h0 in enumerate([1,7,16,29,8,23,3,19]):
            h=F(h0,200)
            dq=F(rng.randint(1,40),400)
            if dq<=delta_max:
                for k in range(9):
                    q=F(1,20)+k*dq
                    for pi_ in (F(1,10),F(1,5),F(7,10)):
                        cells[rng.randrange(6)].append((asc,q,pi_*min(h,r)*dq))
            asc+=h
        cap=(2*radius+r)*(2*radius+delta_max)
        for arr in cells.values():
            mass=sum(j[2] for j in arr)
            total=F(0)
            for j,k,l in arr:
                near=F(0)
                for sj,qj,wj in arr:
                    d=(j-sj)**2+(k-qj)**2
                    total+=l*wj*d
                    if d<=radius**2: near+=wj
                    n_pairs+=1
                assert near<=cap
            assert mass<=cap+total/(mass*radius**2)
            n_bags+=1
    print(f"Exact clipped weighted geometry: {n_bags} messages, {n_pairs} ordered pairs, all capacity inequalities pass.")

def quadrature(n):
    # Two old branches map to one message; predicted lines cross inside
    # the common positive-density V window at t=0.
    sigma=0.022; h=0.016; J=(0.125,0.25)
    s=(.07,.39); ds=tuple(1+exp(x) for x in s); y0=.175
    q=(.11,.11+(ds[0]-ds[1])*y0)
    vals=[]
    for t in (0.0,.125,1.0):
        lo=J[0]-t*(max(s)+h)-7.5*sigma; hi=J[1]-t*min(s)+7.5*sigma
        rows=[]
        for i in range(2):
            row=[]; nss=n//2; nvs=n
            for k,j in product(range(nss),range(nvs)):
                a=s[i]+h*(k+.5)/nss; v=J[0]+(J[1]-J[0])*(j+.5)/nvs
                tag=(1+.4*cos((v-.6*a)/sigma))/2
                rawweight=exp(a+v)*tag
                row.append((v-t*a,q[i]+ds[i]*v-t*(a+exp(a)),rawweight))
            rows.append(row)
        value=0.; trueprob=0.; transmitted=[0.,0.]
        for yi in range(5*n):
            y=lo+(hi-lo)*(yi+.5)/(5*n)
            masses=[]; mu=[]
            for i,row in enumerate(rows):
                mass=first=0.
                for pos,target,w in row:
                    k=w*exp(-.5*((y-pos)/sigma)**2)
                    mass+=k; first+=k*target
                masses.append(mass); mu.append(first/mass)
                transmitted[i]+=mass
            trueprob+=sum(masses)
            value+=masses[0]*masses[1]/sum(masses)*(mu[0]-mu[1])**2
        vals.append(value/trueprob)
    return vals

if __name__=="__main__":
    clipped_boxes()
    a=quadrature(24); b=quadrature(48)
    assert all(x>0 for x in b)
    convergence=max(abs(x-y) for x,y in zip(a,b))
    assert convergence<3e-6
    print("Physical 2-branch Gaussian quadrature: passing through the same prediction at one y does not cancel the risk.")
    for t,x in zip((0.,.125,1.),b):
        print(f"t={t:5.3f}  extra actual risk of merged message {x:.10f}")
    print(f"Grid doubling max change {convergence:.3e}. No rate inferred from these samples.")
