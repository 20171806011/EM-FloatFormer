#!/usr/bin/env python3
"""Finite FFT counterexample search for the written coefficient-uniform tail lemma.
This is not a Plancherel proof or a Gaussian-risk estimate. The analytical
converse, including all Fourier tails, is in UNIVERSAL_DEGREE.md.
"""
import argparse,json,math,platform,time
import numpy as np
from numpy.polynomial import Chebyshev as Ch

def cdf6(t):
    t=np.asarray(t);out=np.zeros(t.shape);out[t>=6]=1
    mid=(t>0)&(t<6);u=t[mid];flip=u>3;v=np.where(flip,6-u,u)
    w=np.zeros(v.shape)
    for k in range(4):w+=(-1)**k*math.comb(6,k)*np.maximum(v-k,0)**6/math.factorial(6)
    out[mid]=np.where(flip,1-w,w)
    return out

def eta(x):
    u=np.abs(x);out=np.zeros(u.shape);out[u<=.25]=1
    middle=(u>.25)&(u<.5)
    out[middle]=1-cdf6(24*u[middle]-6)
    return out

def run(power):
    n=2**power;domain=16.;dx=domain/n;x=-domain/2+dx*np.arange(n);L=np.log(2.)
    freq=2*np.pi*np.fft.fftfreq(n,d=dx);df=2*np.pi/domain
    families=[('constant',[1000.]),('linear_boundary_plus',[1000.,L/4]),('linear_boundary_minus',[1000.,-L/4])]
    for d in [1,2,4,8,16]:
        for scale in [.01,.1,1.]:
            co=[0.]*(d+1);co[d]=scale;co[0]=1000.
            families.append((f'chebyshev-{d}-{scale}',co))
    rng=np.random.default_rng(2026112908)
    for d in [4,8,16]:families.append((f'random-{d}',[1000.]+rng.uniform(-.1,.1,d).tolist()))
    rows=[]
    for name,coeff in families:
        q=Ch(coeff,domain=[-L,L]);qp=q.deriv();qpp=qp.deriv()
        E=(np.abs(x)<=L)&(np.abs(qp(x))<=.25);count=int(np.sum(E));d=max(1,len(coeff)-1)
        components=int(np.sum(E&~np.roll(E,1)))
        variation=float(dx*np.sum(np.abs(qpp(x[E])))) if count else 0.
        values=q(x[E])
        for R in [64.,256.,1024.]:
            F=np.zeros(n,dtype=np.complex128);F[E]=np.exp(1j*R*values)
            raw=np.fft.fft(F);hat=dx*raw;total=df*np.sum(np.abs(hat)**2)
            norm=2*np.pi*dx*count
            assert abs(total-norm)<=1e-10*max(1,norm)
            high=np.abs(freq)>=R/2;tail=float(df*np.sum(np.abs(hat[high])**2))
            low=np.fft.ifft(eta(freq/R)*raw);defect=np.abs(F-low)
            l1=float(dx*np.sum(defect));l2=float(dx*np.sum(defect**2))
            assert tail<=2*np.pi*l2+1e-10
            rows.append(dict(family=name,degree=d,R=R,grid_power=power,E_grid_points=count,
                sampled_components=components,sampled_derivative_variation=variation,
                offband_tail=tail,R_tail_over_d=R*tail/d,R_defect_l1_over_d=R*l1/d,
                defect_l2_squared=l2,grid_l2_mass=float(norm/(2*np.pi))))
    return rows

def main():
    p=argparse.ArgumentParser();p.add_argument('--powers',type=int,nargs='+',default=[18,19]);a=p.parse_args()
    started=time.monotonic();rows=[]
    for power in a.powers:rows+=run(power)
    print(json.dumps(dict(status='DIAGNOSTIC_COMPLETED',python=platform.python_version(),numpy=np.__version__,
        rows=rows,max_R_tail_over_d=max(x['R_tail_over_d'] for x in rows),
        scope='Finite FFT search, truncated frequency grid and sampled low-slope sets. No uniform theorem, certified Fourier integral, Gaussian risk or exponent is inferred from these numbers.',
        elapsed_seconds=time.monotonic()-started),indent=2))
if __name__=='__main__':main()
