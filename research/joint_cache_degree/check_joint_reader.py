#!/usr/bin/env python3
"""New finite cache, then query, then ONE observation, then RAW centered polynomial.
All Gaussian Hermite energies are included. Exact rational degree certificates
are separate from finite-source MP risk diagnostics. No output clipping.
"""
import argparse,hashlib,json,math,platform,sys,time
from pathlib import Path
from dataclasses import dataclass
from fractions import Fraction as F
import mpmath as mp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'polynomial_address_degree'))
from check_reader import Reader as OldPolynomial,World,target,digest

def certificate(bits,tau_bits,block_bits):
    assert bits%2==tau_bits%2==0 and 0<=block_bits<=tau_bits//2
    r=F(1,2**bits);sigma=F(1,2**(bits//2));tau=F(1,2**tau_bits);B=F(1,2**block_bits)
    assert sigma<=tau
    h=F(1,2**(tau_bits//2+1));M=B/4+tau/4+h
    u0=math.isqrt(7+2*bits);u1=math.isqrt(2*(7+2*bits))+1
    Hbar=4*(tau+r)+12*sigma*u1;Hlo=4*(tau+r)+12*sigma*u0
    assert Hbar<=1
    J=1
    while 2*Hbar*(2*J+1)*F(1,2**J)>r/16:J+=1
    omega=math.ceil(24*J/Hlo);A0=math.ceil(1+2*Hbar*J)
    denominator=math.lcm(M.denominator,sigma.denominator)
    A=int(M*denominator);S=int(sigma*denominator)
    x0,x1=1,A;fact=1;denpower=1;freqpower=1
    for n in range(1,200000):
        even=A*x1+(2*n-1)*S*S*x0
        odd=A*even+2*n*S*S*x1
        x0,x1=even,odd
        fact*=n;denpower*=denominator**2;freqpower*=omega**2
        if n%16:continue
        lhs=256*A0*A0*(2**bits)**2*freqpower*even
        rhs=denpower*fact*fact
        if lhs<=rhs:
            return dict(bits=bits,tau_bits=tau_bits,block_bits=block_bits,M_bound=str(M),
                J=J,n=n,degree=n-1,omega_integer=omega,A0=A0,H_upper=str(Hbar),
                mean_integer=A,noise_integer=S,common_denominator=denominator,
                lhs_sha256=digest(lhs),rhs_sha256=digest(rhs),lhs_bits=lhs.bit_length(),rhs_bits=rhs.bit_length(),
                inequality='256 A0^2 rden^2 Omega^(2n) moment_integer_(2n) <= common_denominator^(2n) (n!)^2')
    raise RuntimeError('degree certificate search limit')

class Public:
    def __init__(self,bits,tau_bits,block_bits):
        self.cert=certificate(bits,tau_bits,block_bits)
        self.r=mp.mpf(2)**(-bits);self.sigma=mp.sqrt(self.r);self.tau=mp.mpf(2)**(-tau_bits)
        self.B=mp.mpf(2)**(-block_bits);self.L=mp.log(2);self.h=mp.sqrt(self.tau/4)
        self.U=mp.sqrt(2*mp.log(128/self.r**2));self.H=4*(self.tau+self.r)+12*self.sigma*self.U
        self.K=int(mp.ceil(8*self.H/self.r));self.delta=self.H/self.K
        self.J=self.cert['J'];self.n=self.cert['n']
        self.rho=[mp.mpf(math.comb(2*self.J,self.J+k))/math.comb(2*self.J,self.J) for k in range(1,self.J+1)]

@dataclass(frozen=True)
class Message:
    anchor:int
    w_index:int
    residue_a:int
    residue_b:int
    block:int

def encode(s,v,z,C):
    anchor=int(mp.floor(s/C.h));c=1+mp.exp(C.h*anchor)
    wi=int(mp.floor((z-c*v+3*C.L)/C.tau))
    ja=int(mp.floor(z/(2*C.delta)));jb=int(mp.floor((z-s-mp.exp(s))/(2*C.delta)))
    return Message(anchor,wi,ja%C.K,jb%C.K,int(mp.floor(z/C.B)))

class Reader(OldPolynomial):
    def __init__(self,M,t,C):
        self.t=t;self.C=C;self.s0=C.h*M.anchor;self.c=1+mp.exp(self.s0)
        wq=-3*C.L+(M.w_index+mp.mpf('.5'))*C.tau
        zc=(M.block+mp.mpf('.5'))*C.B
        self.center=(zc-wq)/self.c-t*self.s0
        original_A=wq+t*(self.c*self.s0-self.s0-mp.exp(self.s0))
        self.A=original_A+self.c*self.center
        aq=C.delta*M.residue_a;bq=C.delta*M.residue_b
        if t==0:self.R=2*aq;self.P=2*C.H
        elif t==mp.mpf('.5'):self.R=aq+bq;self.P=C.H
        elif t==1:self.R=2*bq;self.P=2*C.H
        else:raise ValueError('three queries only')
        self.terms=[]
        for k,rho in enumerate(C.rho,1):
            amp=self.P*((-1)**(k+1))*rho/(mp.pi*k)
            lam=2*mp.pi*k*self.c/self.P
            phase=mp.exp(2j*mp.pi*k*(self.A-self.R)/self.P)
            self.terms.append((amp,lam,phase))
        assert max(l for _,l,_ in self.terms)<=C.cert['omega_integer']
    def __call__(self,y):return super().__call__(y-self.center)
    def full_gaussian_risk(self,mu,T):return super().full_gaussian_risk(mu-self.center,T)

def main():
    p=argparse.ArgumentParser();p.add_argument('--dps',type=int,default=500)
    p.add_argument('--cert-only',action='store_true');p.add_argument('--case',type=int,default=None)
    args=p.parse_args();mp.mp.dps=args.dps;start=time.monotonic()
    configs=[(16,8,0),(16,4,0),(16,4,2)]
    if args.cert_only:
        print(json.dumps([certificate(*cfg) for cfg in configs],indent=2));return
    rows=[];certs=[];calls=0;number=-1
    for cfg in configs:
        C=Public(*cfg);certs.append(C.cert)
        for xyz in [('0','0','0'),('.8','.6','.4'),('1','1','1')]:
            s,v,z=mp.log1p(mp.mpf(xyz[0])),mp.log1p(mp.mpf(xyz[1])),mp.mpf(xyz[2]);M=encode(s,v,z,C)
            for t in map(mp.mpf,['0','.5','1']):
                number+=1
                if args.case is not None and number!=args.case:continue
                reader=Reader(M,t,C);mu=v-t*s;T=target(s,z,t)
                assert abs(mu-reader.center)<=mp.mpf(C.cert['M_bound'])
                risk,bias,peak,energies=reader.full_gaussian_risk(mu,T)
                assert risk/C.r**2<mp.mpf(21)/64
                reads=[]
                for Z in [mp.mpf(0),C.U,-C.U]:
                    world=World(s,v,z,C);answer=reader(world.observe(t,Z));calls+=world.calls
                    assert world.calls==1
                    reads.append(dict(Z=mp.nstr(Z,20),error_over_r=mp.nstr((answer-T)/C.r,25)))
                row=dict(case=number,config=cfg,source=xyz,query=str(t),message=M.__dict__,
                    degree=C.n-1,center=mp.nstr(reader.center,25),mean_minus_center=mp.nstr(mu-reader.center,25),
                    full_gaussian_risk_over_r2=mp.nstr(risk/C.r**2,40),all_hermite_terms=energies,one_read_runs=reads)
                rows.append(row);print(json.dumps({k:row[k] for k in ['case','config','degree','full_gaussian_risk_over_r2']}),file=sys.stderr,flush=True)
    print(json.dumps(dict(status='PASS',python=platform.python_version(),mpmath=mp.__version__,dps=args.dps,
        certificates=certs,source_query_cases=len(rows),actual_observation_calls=calls,elapsed_seconds=time.monotonic()-start,
        scope='Finite-source high-precision diagnostics; entire Gaussian risk with ALL Hermite energies, no cutoff. Uniform written risk and counted family exponents are separate proofs.',rows=rows),indent=2))
if __name__=='__main__':main()
