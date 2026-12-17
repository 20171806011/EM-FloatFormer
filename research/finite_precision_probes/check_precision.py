#!/usr/bin/env python3
"""Same finite cache -> query -> dyadic physical-Y coefficients -> ONE read.
Complete Gaussian risk uses ALL normalized Hermite energies of the final
raw polynomial. The separate fixed-word evaluator has an explicit range flag.
Numerics are diagnostics, not interval certificates or an asymptotic proof.
"""
import argparse,hashlib,json,math,platform,sys,time
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy.fft import dct
import scipy
import mpmath as mp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'polynomial_address_degree'))
from check_reader import Public as OldPublic,Reader as OldReader,World,encode,target,digest

def ceil_log2_integer(x):return (x-1).bit_length()

def certificate(C,bits):
    rden=2**bits;omega=C.cert['omega_integer'];A0=C.cert['A0'];K=8
    n=2
    while math.log(128*n*A0*rden)+n*math.log(K*omega)>math.lgamma(n+1):n*=2
    lhs=128*n*A0*rden*(K*omega)**n;rhs=math.factorial(n)
    assert lhs<=rhs
    # 1+sigma*sqrt(4d)<=4, checked without floating arithmetic.
    assert 4*(n-1)<=9*rden
    b=ceil_log2_integer(128*n*rden)
    # P(|Y|>8)<=2*2^(-floor(49/(2r))), since e>=2.
    tail_exp=49*rden//2
    tail_lhs=2*(32*(65*n+16)*rden)**4
    assert tail_lhs<=2**tail_exp
    assert 9*2*(64*rden*rden)<=2**tail_exp
    F=ceil_log2_integer(128*66*n**3*rden)
    I=ceil_log2_integer(128*n*n)+2
    W=32*math.ceil((F+I+1)/32)
    return dict(bits=bits,n=n,degree_cap=n-1,coefficient_fraction_bits=b,coefficient_signed_bits=b+8,
        frequency_upper=omega,amplitude_upper=A0,interpolation_lhs_sha256=digest(lhs),
        interpolation_rhs_sha256=digest(rhs),interpolation_lhs_bits=lhs.bit_length(),
        interpolation_rhs_bits=rhs.bit_length(),moment_check=[4*(n-1),9*rden],
        gaussian_tail_power2_exponent=tail_exp,tail_lhs_bits=tail_lhs.bit_length(),
        machine_fraction_bits=F,machine_integer_allowance=I,machine_word_bits=W,
        machine_product_bits=2*W,raw_uniform_risk_over_r2='21/64',
        engineering_uniform_risk_over_r2='21/32 + 1/8192 + 1/64 < 1')

class Reader:
    """Contains only M,t,public constants and generated dyadic coefficients."""
    def __init__(self,M,t,C,cert):
        ref=OldReader(M,t,C);self.t=t;self.cert=cert;self.C=C
        n=cert['n'];nodes=8*np.cos(np.pi*(np.arange(n)+.5)/n)
        f=float(ref.A)+float(ref.c)*nodes
        for amp,lam,ph in ref.terms:
            f-=float(amp)*np.sin(float(lam)*nodes+float(mp.arg(ph)))
        a=dct(f,type=2)/n;a[0]/=2
        b=cert['coefficient_fraction_bits'];scale=2**b
        integers=np.rint(a*scale).astype(np.int64)
        last=int(np.flatnonzero(integers)[-1]) if np.any(integers) else 0
        self.full_size=n;self.q=integers[:last+1].tolist();self.coeff=np.ldexp(np.asarray(self.q,dtype=np.longdouble),-b)
        self.unrounded=a;self.ref=ref
        assert max(abs(x) for x in self.q)<65*scale
        self.coefficient_hash=hashlib.sha256(json.dumps(self.q,separators=(',',':')).encode()).hexdigest()
    def __call__(self,y):
        # Mathematical raw polynomial evaluator, no branch on y.
        x=mp.mpf(y)/8;b=self.cert['coefficient_fraction_bits'];a=mp.mpf(0);c=mp.mpf(0)
        for q in reversed(self.q[1:]):a,c=mp.mpf(q)/2**b+2*x*a-c,a
        return mp.mpf(self.q[0])/2**b+x*a-c
    def risk(self,mu,T,high_precision=False,unrounded=False):
        """T_j((mu+sigma Z)/8) in ORTHONORMAL probabilists' Hermite basis.
        Multiplication by Z sends e_k to sqrt(k+1)e_(k+1)+sqrt(k)e_(k-1).
        Every coefficient through the true degree is included; no noise cutoff.
        """
        d=(self.full_size if unrounded else len(self.q))-1;b=self.cert['coefficient_fraction_bits']
        coefficients=np.asarray(self.unrounded,dtype=np.longdouble) if unrounded else self.coeff
        if high_precision:
            assert not unrounded
            mm=mp.mpf(mu)/8;ss=self.C.sigma/8;sq=[mp.sqrt(j) for j in range(d+2)]
            old=[mp.mpf(1)]+[mp.mpf(0)]*d;cur=[mm,ss]+[mp.mpf(0)]*max(0,d-1)
            out=[mp.mpf(self.q[0])/2**b]+[mp.mpf(0)]*d
            for k in range(1,d+1):
                ck=mp.mpf(self.q[k])/2**b
                for j in range(k+1):out[j]+=ck*cur[j]
                if k<d:
                    new=[mp.mpf(0)]*(d+1)
                    for j in range(k+2):
                        new[j]=2*mm*cur[j]-old[j]
                        if j:new[j]+=2*ss*sq[j]*cur[j-1]
                        if j<d:new[j]+=2*ss*sq[j+1]*cur[j+1]
                    old,cur=cur,new
            out[0]-=T;energies=[x*x for x in out]
            return mp.fsum(energies),out[0],len(energies)
        mm=np.longdouble(str(mu))/8;ss=np.longdouble(str(self.C.sigma))/8
        sq=np.sqrt(np.arange(d+2,dtype=np.longdouble));old=np.zeros(d+1,dtype=np.longdouble);old[0]=1
        cur=np.zeros(d+1,dtype=np.longdouble);cur[0]=mm
        if d:cur[1]=ss
        out=coefficients[0]*old
        for k in range(1,d+1):
            out[:k+1]+=coefficients[k]*cur[:k+1]
            if k<d:
                new=np.zeros(d+1,dtype=np.longdouble)
                new[:k+2]=2*mm*cur[:k+2]-old[:k+2]
                new[1:k+2]+=2*ss*sq[1:k+2]*cur[:k+1]
                new[:k+1]+=2*ss*sq[1:k+2]*cur[1:k+2]
                old,cur=cur,new
        out[0]-=np.longdouble(str(T));return np.sum(out*out),out[0],d+1
    def machine(self,y):
        F=self.cert['machine_fraction_bits'];W=self.cert['machine_word_bits'];b=self.cert['coefficient_fraction_bits']
        # Analog front-end contract: ONE sample, range flag and dyadic ADC value.
        if abs(y)>8:return dict(value=mp.mpf(0),integer=0,flag='OUT_OF_RANGE',max_intermediate_bits=0,max_product_bits=0)
        X=int(mp.floor(mp.mpf(y)/8*2**F+mp.mpf('.5')))
        assert abs(X)<=2**F
        peak=product_peak=0
        def fit(v,w):
            nonlocal peak,product_peak
            if w==W:peak=max(peak,abs(v).bit_length())
            else:product_peak=max(product_peak,abs(v).bit_length())
            assert -(2**(w-1))<=v<2**(w-1),(v.bit_length(),w)
            return v
        def mul_round(a,c):
            v=fit(a*c,2*W)
            return fit((v+2**(F-1))>>F,W)
        a=c=0
        for q in reversed(self.q[1:]):
            cq=fit(q<<(F-b),W)
            product=mul_round(fit(2*X,W),a)
            nxt=fit(fit(cq+product,W)-c,W)
            a,c=nxt,a;peak=max(peak,abs(a).bit_length())
        cq=fit(self.q[0]<<(F-b),W)
        ans=fit(fit(cq+mul_round(X,a),W)-c,W)
        return dict(value=mp.mpf(ans)/2**F,integer=ans,flag='CENTRAL',max_intermediate_bits=max(peak,abs(ans).bit_length()),max_product_bits=product_peak)

def mp_fft(a):
    """Radix-two complex FFT; used only for an independent high-precision audit."""
    a=list(a);N=len(a);j=0
    for i in range(1,N):
        bit=N>>1
        while j&bit:j^=bit;bit>>=1
        j^=bit
        if i<j:a[i],a[j]=a[j],a[i]
    length=2
    while length<=N:
        root=mp.exp(-2j*mp.pi/length)
        for base in range(0,N,length):
            w=mp.mpc(1)
            for k in range(length//2):
                u=a[base+k];v=w*a[base+k+length//2]
                a[base+k]=u+v;a[base+k+length//2]=u-v;w*=root
        length*=2
    return a

def audit_coefficients(reader):
    n=reader.full_size;ref=reader.ref;values=[]
    for k in range(n):
        y=8*mp.cos(mp.pi*(mp.mpf(k)+mp.mpf('.5'))/n)
        values.append(ref.trig_reference(y))
    ft=mp_fft(values+values[::-1]);eta=mp.mpf(2)**(-reader.cert['coefficient_fraction_bits'])
    maxerr=mp.mpf(0);maxdct=mp.mpf(0);full=reader.q+[0]*(n-len(reader.q))
    for k in range(n):
        exact=mp.re(ft[k]*mp.exp(-1j*mp.pi*k/(2*n)))/n
        if k==0:exact/=2
        maxerr=max(maxerr,abs(full[k]*eta-exact));maxdct=max(maxdct,abs(mp.mpf(float(reader.unrounded[k]))-exact))
    assert maxerr<=eta
    return dict(dps=mp.mp.dps,all_coefficients=n,max_quant_error_over_grid=mp.nstr(maxerr/eta,30),
        max_fast_dct_error=mp.nstr(maxdct,30),scope='Independent MP FFT comparison of EVERY coefficient; numerical, not interval-certified transcendental evaluation.')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--bits',type=int,default=14);ap.add_argument('--case',type=int)
    ap.add_argument('--dps',type=int,default=80);ap.add_argument('--cert-only',action='store_true')
    ap.add_argument('--unrounded-risk',action='store_true');ap.add_argument('--audit-coefficients',action='store_true');ap.add_argument('--mp-risk',action='store_true')
    a=ap.parse_args();mp.mp.dps=a.dps;start=time.monotonic();C=OldPublic(a.bits);cert=certificate(C,a.bits)
    if a.cert_only:print(json.dumps(cert,indent=2));return
    rows=[];count=-1;calls=0
    for xyz in [('0','0','0'),('.8','.6','.4'),('1','1','1')]:
        s,v,z=mp.log1p(mp.mpf(xyz[0])),mp.log1p(mp.mpf(xyz[1])),mp.mpf(xyz[2]);M=encode(s,v,z,C)
        for t in map(mp.mpf,['0','.5','1']):
            count+=1
            if a.case is not None and count!=a.case:continue
            P=Reader(M,t,C,cert);mu=v-t*s;T=target(s,z,t)
            risk,bias,energies=P.risk(mu,T,a.mp_risk);rr=mp.mpf(str(risk))/C.r**2
            assert rr<mp.mpf(21)/64
            tests=[]
            for Z in [mp.mpf(0),C.U,-C.U]:
                world=World(s,v,z,C);y=world.observe(t,Z);calls+=world.calls;assert world.calls==1
                raw=P(y);mach=P.machine(y);delta=abs(mach['value']-raw)
                assert delta<=C.r/128
                tests.append(dict(Z=mp.nstr(Z,16),raw_error_over_r=mp.nstr((raw-T)/C.r,22),
                    machine_difference_over_r=mp.nstr(delta/C.r,22),flag=mach['flag'],max_intermediate_bits=mach['max_intermediate_bits'],max_product_bits=mach['max_product_bits']))
            extremes=[]
            for y in map(mp.mpf,['-9','-8','0','8','9']):
                m=P.machine(y)
                if abs(y)<=8:assert abs(m['value']-P(y))<=C.r/128
                else:assert m['flag']=='OUT_OF_RANGE' and m['integer']==0
                extremes.append(dict(y=str(y),flag=m['flag'],max_intermediate_bits=m['max_intermediate_bits'],max_product_bits=m['max_product_bits']))
            row=dict(case=count,source=xyz,query=str(t),message=M.__dict__,degree=len(P.q)-1,
                coefficient_fraction_bits=cert['coefficient_fraction_bits'],coefficient_hash=P.coefficient_hash,
                full_gaussian_risk_over_r2=mp.nstr(rr,32),hermite_energies=energies,one_read_tests=tests,
                machine_extreme_tests=extremes,omitted_polynomial_energies=0)
            if a.audit_coefficients:row['coefficient_audit']=audit_coefficients(P)
            if a.unrounded_risk:
                ur,ub,un=P.risk(mu,T,unrounded=True)
                row['unrounded_full_gaussian_risk_over_r2']=mp.nstr(mp.mpf(str(ur))/C.r**2,32)
                row['unrounded_hermite_energies']=un
            rows.append(row);print(json.dumps({k:row[k] for k in ['case','degree','full_gaussian_risk_over_r2']}),file=sys.stderr,flush=True)
    print(json.dumps(dict(status='PASS',python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__,mpmath=mp.__version__,
        arithmetic='mpmath' if a.mp_risk else 'numpy longdouble',dps=mp.mp.dps,certificate=cert,rows=rows,actual_observation_calls=calls,
        elapsed_seconds=time.monotonic()-start,
        scope='Finite-point full Gaussian normalized-Hermite identity. All polynomial energies included; no noise cutoff. Floating/MP diagnostics are not interval risk certificates. Engineering fallback is explicitly a different reader.'),indent=2))
if __name__=='__main__':main()
