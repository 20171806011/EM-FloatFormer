#!/usr/bin/env python3
"""CPU diagnostics: rational guard/slope audits, plus the original I/O path."""
from decimal import Decimal as D, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def smoothstep(x):
    if x <= 0:
        return 0*x
    if x >= 1:
        return 1+0*x
    return x*x*(3-2*x)


def p_base(x, H, base):
    phase = (x-base)/H
    n = int(phase//1)
    if phase < n:  # Decimal // truncates toward zero
        n -= 1
    wave = n + smoothstep(4*(phase-n)-3*H/H/2)
    return base + H*wave


def sat(x):
    v = abs(x)
    if v >= 5:
        y = v*0+Q(9,2) if isinstance(v,Q) else D("4.5")
    elif v <= 4:
        y = v
    else:
        w=v-4
        y=4+w-w*w/2
    return -y if x<0 else y


def p_deriv(x, H, base):
    phase = (x-base)/H
    n = phase//1
    u = 4*(phase-n)-Q(3,2)
    return 24*u*(1-u) if 0<u<1 else Q(0)


def exact_tests():
    slope_n = shift_n = res_n = 0
    for H in (Q(1),Q(3,8),Q(1,16),Q(3,73)):
        for base in (Q(-1,7),Q(0),Q(2,7)):
            mesh=[base+H*Q(i,64) for i in range(-96,97)]
            vals=[p_base(x,H,base) for x in mesh]
            deriv=[p_deriv(x,H,base) for x in mesh]
            for x,z,v,w,dx,dz in zip(mesh,mesh[1:],vals,vals[1:],deriv,deriv[1:]):
                assert 0 <= w-v <= 6*(z-x)
                assert abs(dz-dx) <= 96/H*(z-x)
                slope_n += 1
            for shift in range(-5,6):
                p = base+H*shift
                for err in range(-16,17):  # original good radius H/4
                    x=p+H*Q(err,64)
                    for support in range(-8,9):  # all mollifier shifts in [-H/8,H/8]
                        assert p_base(x-H*Q(support,64),H,base)==p
                        shift_n += 1
            for _j in range(-384,385):
                t=Q(_j,96)
                assert -Q(9,2) <= sat(t) <= Q(9,2)
                if abs(t)<=Q(7,2):
                    for d in (Q(-1,4),Q(0),Q(1,4)):
                        assert sat(t-d)==t-d
    for K, Qgrid in product(range(1,11),range(1,10)):
        for jz,ju in product(range(-23,24,3),repeat=2):
            for p in range(Qgrid+1):
                rg=(Qgrid*(jz%K)-p*(ju%(Qgrid*K)))%(Qgrid*K)
                assert (Qgrid*jz-p*ju-rg)%(Qgrid*K)==0
                res_n+=1
    return slope_n,shift_n,res_n


def de(x):
    return D(x.numerator)/D(x.denominator) if isinstance(x,Q) else D(x)


def floor(x):
    return int(x.to_integral_value(rounding=ROUND_FLOOR))


def ceil(x):
    return int(x.to_integral_value(rounding=ROUND_CEILING))


def full_protocol_diagnostic():
    count = corners = 0
    margin = D(1)
    for j,u,q in product((6,8,10), (0,1,2), (1,2,3,5)):
        r=D(2)**(-4*j)
        sigma = D(2)**(-2*j)
        nominal_tau=D(2)**(-(2*j, 3*j//2, j)[u])
        # Integer U is a certified upper guard: log(2)<1.
        U = D(isqrt(2*(9+8*j))+1)
        tau = max(nominal_tau,sigma*U)
        h=(tau/4).sqrt()
        Delta=r/4
        period_count=ceil((4*(tau+r)+12*sigma*U)/Delta)
        H=Delta*period_count
        assert 4*tau<=H<=21*tau
        L=D(2).ln()
        sgrid=[D(0),h*D("0.49"),h*D("1.01"),D("0.17"),L-D("0.0001"),L]
        vgrid=[D(0),D("0.19"),L-D("0.0001"),L]
        zgrid=[D(0),D("0.007"),D("0.5"),D("0.9999"),D(1)]
        for s,v,z,p in product(sgrid,vgrid,zgrid,range(q+1)):
            t=D(p)/q
            F=s+s.exp()
            s0=floor(s/h)*h
            c=1+s0.exp()
            W=z-c*v
            Wq=(D(floor(W/tau))+D("0.5"))*tau
            jz=floor(z/Delta)
            ju=floor(F/Delta)
            R=(q*(jz%period_count)-p*(ju%(q*period_count)))%(q*period_count)
            lattice=Delta*D(R)/q
            tq=Delta*(D(jz)-t*ju)
            target=z-t*F
            assert abs(tq-target)<=r/2
            assert abs(Wq+c*(v-t*s)+t*(c*s0-(s0+s0.exp()))-target)<=tau
            for n in (-U,-U/2,D(0),U/2,U):
                Y=v-t*s+sigma*n
                B=Wq+c*Y+t*(c*s0-(s0+s0.exp()))
                margin=min(margin,(H/4-abs(B-tq))/H)
                assert abs(B-tq)<H/4
                for moll in (-H/8,D(0),H/8):
                    # At the whole supported plateau: every translation is constant.
                    assert abs(sat(p_base(B-moll,H,lattice))-tq) < D("1e-74")
                    corners+=1
                count+=1
    assert margin>0
    return count,corners,margin


def main():
    slope,shift,res=exact_tests()
    with localcontext() as ctx:
        ctx.prec=90
        count,corners,margin=full_protocol_diagnostic()
    print(f"{slope} exact slope/curvature mesh intervals; {shift} rational plateau-shift checks")
    print(f"{res} signed residue identities")
    print(f"{count} original continuous-state/guard evaluations across 36 scale-grid settings")
    print(f"{corners} supported translation endpoints; smallest tested normalized quarter-period slack ~ {margin:.6f}")
    print("all diagnostics passed (rational and Decimal; no inference, no measurements)")


if __name__ == "__main__":
    main()
