#!/usr/bin/env python3
"""Construction check for {0,tau,1}; no conclusion about a fourth query."""
import json,math,random,sys
rng=random.Random(2026112904)
L=math.log(2)
def F(s):return s+math.exp(s)

def prepare(x,y,z,r,sigma,tau):
    s,v=math.log1p(x),math.log1p(y)
    h=min(L,math.sqrt(sigma/4));s0=h*math.floor(s/h)
    c=1+math.exp(s0)
    wmin=-3*L
    wq=wmin+(math.floor((z-c*v-wmin)/sigma)+.5)*sigma
    U=math.sqrt(2*math.log(128/r**2))
    H=4*(sigma+r)+12*sigma*U
    KA=math.ceil(4*H/((1-tau)*r));KB=math.ceil(4*H/(tau*r))
    da,db=H/KA,H/KB
    ja=math.floor(((1-tau)*z)/da)
    jb=math.floor((tau*(z-F(s)))/db)
    ra,rb=ja%KA,jb%KB
    return s,v,z,s0,c,wq,U,H,KA,KB,da*ra,db*rb,(ja-ra)//KA,(jb-rb)//KB

def read(enc,r,sigma,tau,which,n):
    s,v,z,s0,c,wq,U,H,KA,KB,A0,B0,na,nb=enc
    if which==0:
        t=0;origin=A0/(1-tau);period=H/(1-tau);true_n=na
    elif which==1:
        t=tau;origin=A0+B0;period=H;true_n=na+nb
    else:
        t=1;origin=B0/tau;period=H/tau;true_n=nb
    y=v-t*s+sigma*n
    coarse=wq+c*y+t*(c*s0-F(s0))
    selected=round((coarse-origin)/period)
    if abs(n)<=U:assert selected==true_n
    estimate=min(1,max(-F(L),origin+period*selected))
    error=estimate-(z-t*F(s))
    if abs(n)<=U:assert abs(error)<=r/4+3e-12
    return error

rows=[]
for k in (12,20,28):
    r=2.0**(-k);sigma=math.sqrt(r)
    for tau in (.001,math.sqrt(2)-1,.5,.999):
        mse=[0.0]*3
        N=2000
        for _ in range(N):
            enc=prepare(rng.random(),rng.random(),rng.random(),r,sigma,tau)
            for j in range(3):
                e=read(enc,r,sigma,tau,j,rng.gauss(0,1))
                mse[j]+=e*e/N
        boundaries=0
        for x in (0,1):
            for y in (0,1):
                for z in (0,1):
                    enc=prepare(x,y,z,r,sigma,tau)
                    for j in range(3):
                        for n in (-enc[6],0,enc[6]):
                            read(enc,r,sigma,tau,j,n);boundaries+=1
        assert max(mse)<r*r
        rows.append(dict(r=r,sigma=sigma,tau=tau,samples=N,boundary_checks=boundaries,
                         KA=enc[8],KB=enc[9],max_empirical_mse_over_r2=max(mse)/r**2))
print(json.dumps(dict(python=sys.version,seed=2026112904,rows=rows,
    scope='finite three-query numerical check; real irrationality and exact identities are in Lean'),indent=2))
