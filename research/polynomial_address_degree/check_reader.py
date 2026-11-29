#!/usr/bin/env python3
"""Unchanged finite cache -> one observation -> RAW polynomial.
Conditional risk sums every Hermite coefficient of that polynomial: full Gaussian,
not a finite noise window or Monte Carlo. MP arithmetic is numerical evidence.
The degree certificate itself is an exact integer inequality.
"""
import argparse,hashlib,json,math,platform,sys,time
from dataclasses import dataclass
from fractions import Fraction as F
import mpmath as mp

def digest(n):return hashlib.sha256(n.to_bytes(max(1,(n.bit_length()+7)//8),'big')).hexdigest()
def degree_certificate(bits,J):
    assert bits%2==0
    D=2**bits; sig=F(1,2**(bits//2));r=F(1,D)
    u0=math.isqrt(7+2*bits);u1=math.isqrt(2*(7+2*bits))+1
    Hbar=4*(sig+r)+12*sig*u1
    # pi<4 and U>=sqrt(7+2bits)>=u0: exact public frequency upper bound.
    omega=math.ceil(F(2*J,1)/(sig*u0));A0=math.ceil(1+2*Hbar*J)
    a0=a1=1;fact=1;dp=1;op=1
    for n in range(1,200000):
        even=D*a1+(2*n-1)*a0
        odd=even+2*n*a1
        a0,a1=even,odd
        fact*=n;dp*=D;op*=omega*omega
        if n%32:continue
        lhs=256*A0*A0*D*D*op*even;rhs=dp*fact*fact
        if lhs<=rhs:
            return n,dict(bits=bits,J=J,omega_integer=omega,A0=A0,n=n,degree=n-1,
                inequality='256 A0^2 D^2 Omega^(2n) a_(2n) <= D^n (n!)^2',
                lhs_sha256=digest(lhs),rhs_sha256=digest(rhs),lhs_bits=lhs.bit_length(),rhs_bits=rhs.bit_length(),
                upper_risk_bound_over_r2='21/64',H_upper=str(Hbar),U_lower=u0,U_upper=u1)
    raise RuntimeError('degree search limit')

@dataclass(frozen=True)
class Message:
    anchor:int
    w_index:int
    residue_a:int
    residue_b:int

class Public:
    def __init__(self,bits):
        self.bits=bits;self.r=mp.mpf(2)**(-bits);self.sigma=mp.sqrt(self.r);self.L=mp.log(2)
        self.h=min(self.L,mp.sqrt(self.sigma/4));self.U=mp.sqrt(2*mp.log(128/self.r**2))
        self.H=4*(self.sigma+self.r)+12*self.sigma*self.U
        self.K=int(mp.ceil(8*self.H/self.r));self.delta=self.H/self.K
        sig=F(1,2**(bits//2));u1=math.isqrt(2*(7+2*bits))+1
        self.Hbar=4*(sig+F(1,2**bits))+12*sig*u1
        assert self.Hbar<=1
        J=1
        while 2*self.Hbar*(2*J+1)*F(1,2**J)>F(1,16*2**bits):J+=1
        self.J=J;self.n,self.cert=degree_certificate(bits,J)
        self.rho=[mp.mpf(math.comb(2*J,J+k))/math.comb(2*J,J) for k in range(1,J+1)]

def target(s,z,t):return z-t*(s+mp.exp(s))
def encode(s,v,z,C):
    anchor=int(mp.floor(s/C.h));s0=C.h*anchor;c=1+mp.exp(s0)
    wi=int(mp.floor((z-c*v+3*C.L)/C.sigma))
    ja=int(mp.floor((z/2)/C.delta));jb=int(mp.floor(((z-s-mp.exp(s))/2)/C.delta))
    return Message(anchor,wi,ja%C.K,jb%C.K)

class Reader:
    def __init__(self,M,t,C):
        self.t=t;self.C=C;self.s0=C.h*M.anchor;self.c=1+mp.exp(self.s0)
        wq=-3*C.L+(M.w_index+mp.mpf('.5'))*C.sigma
        self.A=wq+t*(self.c*self.s0-self.s0-mp.exp(self.s0))
        aq=C.delta*M.residue_a;bq=C.delta*M.residue_b
        if t==0:self.R=2*aq;self.P=2*C.H
        elif t==1:self.R=2*bq;self.P=2*C.H
        elif t==mp.mpf('.5'):self.R=aq+bq;self.P=C.H
        else:raise ValueError('three queries only')
        self.terms=[]
        for k,rho in enumerate(C.rho,1):
            amp=self.P*((-1)**(k+1))*rho/(mp.pi*k)
            lam=2*mp.pi*k*self.c/self.P
            phase=mp.exp(2j*mp.pi*k*(self.A-self.R)/self.P)
            self.terms.append((amp,lam,phase))
        assert max(l for _,l,_ in self.terms)<C.cert['omega_integer']
    def __call__(self,y):
        # All branches and coefficients were fixed in __init__, BEFORE y.
        answer=self.A+self.c*y;n=self.C.n
        for amp,lam,phase in self.terms:
            x=1j*lam*y
            v=mp.mpc(1)
            for j in range(n-1,0,-1):v=1+x*v/j
            answer-=amp*mp.im(phase*v)
        return answer
    def trig_reference(self,y):
        return self.A+self.c*y-sum(a*mp.im(ph*mp.exp(1j*l*y)) for a,l,ph in self.terms)
    def full_gaussian_risk(self,mu,T):
        """Exact finite Hermite identity evaluated with high precision.
        h_j = E[d^j p(mu+sigma Z)/dZ^j]/j!, risk=sum j! h_j^2.
        E Taylor_l(i lambda Y) is computed from ALL shifted moments up to l.
        No Gaussian-tail cutoff is introduced anywhere in this calculation.
        """
        C=self.C;n=C.n;mom=[mp.mpf(1),mp.mpf(mu)]
        for k in range(1,n-1):mom.append(mu*mom[-1]+k*C.sigma**2*mom[-2])
        h=[mp.mpf(0) for _ in range(n)];h[0]=self.A+self.c*mu-T;h[1]=self.c*C.sigma
        for amp,lam,phase in self.terms:
            power=mp.mpc(1);partial=mp.mpc(0);sums=[]
            for k in range(n):
                partial+=power*mom[k];sums.append(partial);power*=1j*lam/(k+1)
            fac=mp.mpc(1)
            for j in range(n):
                h[j]-=amp*mp.im(phase*fac*sums[n-1-j])
                fac*=1j*lam*C.sigma/(j+1)
        factorial=mp.mpf(1);energy=[]
        for j,hj in enumerate(h):
            if j:factorial*=j
            energy.append(factorial*hj*hj)
        return mp.fsum(energy),h[0],max(energy),len(energy)

class World:
    def __init__(self,s,v,z,C):self.s,self.v,self.z,self.C=s,v,z,C;self.calls=0
    def observe(self,a,Z):
        self.calls+=1
        return self.v-a*self.s+self.C.sigma*Z

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--bits',type=int,default=14);ap.add_argument('--dps',type=int,default=900)
    ap.add_argument('--sources',type=int,default=3);ap.add_argument('--case',type=int,default=None);args=ap.parse_args();mp.mp.dps=args.dps
    started=time.monotonic();C=Public(args.bits)
    print('Exact degree certificate: '+json.dumps(C.cert),file=sys.stderr,flush=True)
    points=[('0','0','0'),('.8','.6','.4'),('1','1','1')][:args.sources]
    rows=[];calls=0;case_number=-1
    for xs,ys,zs in points:
        s,v,z=mp.log1p(mp.mpf(xs)),mp.log1p(mp.mpf(ys)),mp.mpf(zs)
        M=encode(s,v,z,C)
        for t in [mp.mpf(0),mp.mpf('.5'),mp.mpf(1)]:
            case_number+=1
            if args.case is not None and case_number!=args.case:continue
            reader=Reader(M,t,C);mu=v-t*s;T=target(s,z,t)
            risk,bias,peak,count=reader.full_gaussian_risk(mu,T)
            assert risk/C.r**2<mp.mpf(21)/64
            worlds=[]
            for Z in [mp.mpf(0),C.U,-C.U]:
                world=World(s,v,z,C);answer=reader(world.observe(reader.t,Z));calls+=world.calls
                assert world.calls==1
                worlds.append({'Z':mp.nstr(Z,18),'error_over_r':mp.nstr((answer-T)/C.r,24)})
            row={'source_xyz':[xs,ys,zs],'query':str(t),'degree':C.n-1,'cache_indices':M.__dict__,
                'full_gaussian_mse_over_r2':mp.nstr(risk/C.r**2,40),'mean_bias_over_r':mp.nstr(bias/C.r,30),
                'hermite_terms_included':count,'all_terms_nonnegative':True,'one_read_runs':worlds}
            rows.append(row);print(json.dumps({'finished':len(rows),'risk_over_r2':row['full_gaussian_mse_over_r2']}),file=sys.stderr,flush=True)
    print(json.dumps({'status':'PASS','python':platform.python_version(),'mpmath':mp.__version__,'dps':args.dps,
        'baseline':'e835381d3d012ca1179c471c65778d40841b7f26','cache':'unchanged tau=1/2 tangent plus two signed-floor residues',
        'bits_precision':args.bits,'H':mp.nstr(C.H,40),'J':C.J,'degree_certificate':C.cert,
        'source_query_cases':len(rows),'actual_observation_calls':calls,'conditional_risk':'complete Gaussian via finite polynomial Hermite energies; NO cutoff or Monte Carlo',
        'scope':'MP numerical diagnostics at finite source points. Uniform source/all-scale guarantee is the separate written proof; no finite-precision coefficient storage guarantee.',
        'elapsed_seconds':time.monotonic()-started,'rows':rows},indent=2))
if __name__=='__main__':main()
