#!/usr/bin/env python3
"""Continuous non-grid source fixture and geometric diagnostics, not a rate simulation."""
from decimal import Decimal as D,localcontext
from pathlib import Path
import json,platform,random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'continuum_risk'))
from check_codec import F,floor


def run(power):
    sigma=D(2)**-power;r=sigma*sigma;h=sigma.sqrt()/2;V=int((h/sigma).to_integral_value(rounding='ROUND_CEILING'))
    s0=D('.2');c=1+s0.exp();z0=D('.4');W0=z0-c*D('.25');rho=h/(32*D(V).sqrt());d=rho/(128*V)
    ulo=F(s0);uhi=F(s0+h);zlo=z0-h/2;zhi=z0+h/2;wlo=W0-sigma/2;whi=W0+sigma/2
    assert 0<s0<s0+h<D(2).ln() and 0<zlo<zhi<1
    assert 0<(zlo-whi)/c<(zhi-wlo)/c<D(2).ln()
    mass=( (s0+h).exp()-s0.exp()) * c*((zhi/c).exp()-(zlo/c).exp()) * c*((-wlo/c).exp()-(-whi/c).exp())/c
    assert mass>=2*h*h*sigma/9 and 4*rho*rho*sigma<=mass/(16*V)
    assert rho>=sigma and V+1<=2*V and h/V<=sigma
    assert D(V+1)*32*d/rho<=D('.5')
    rng=random.Random(2026112900+power);pair_checks=0;time_checks=0
    for _ in range(2000):
        a=D(rng.randrange(1,10**8))/10**8;j=min(V,floor(a*V));b=D(j)/V
        assert abs(a-b)<=D(1)/V
        s=s0+h*D(rng.randrange(10**8))/10**8;sp=s0+h*D(rng.randrange(10**8))/10**8
        assert abs((a-b)*(sp-s))<=sigma
        pair_checks+=1
        z=zlo+h*D(rng.randrange(10**8))/10**8;zp=zlo+h*D(rng.randrange(10**8))/10**8
        du=F(sp)-F(s);dz=zp-z
        if max(abs(du),abs(dz))<=rho:continue
        if du==0:
            assert abs(dz)>2*d;length=D(0)
        else:
            lo,hi=sorted(((dz-2*d)/du,(dz+2*d)/du));length=max(D(0),min(D(1),hi)-max(D(0),lo))
        assert length<=8*d/rho;time_checks+=1
    kappa=D(2)*D(-8).exp()/D('6.283185307179586476925286766559005768394338798750211641949889').sqrt()
    return {'sigma_power_of_two':-power,'V':V,'rho_over_sigma':str(rho/sigma),
      'actual_source_mass':str(mass),'near_mass_bound_over_total':str(4*rho*rho*sigma/mass),
      'required_near_fraction':str(D(1)/(16*V)),
      'action_union_bad_query_measure_bound':str(D(V+1)*32*d/rho),
      'conditional_integrated_risk_lower_bound_numeric':str(kappa*rho*rho/(262144*V*V)),
      'action_net_geometry_checks':pair_checks,'actual_far_pair_time_checks':time_checks}

if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=110
        print(json.dumps({'python':platform.python_version(),'decimal_precision':110,
          'scope':'actual positive-volume non-grid boxes plus finite geometry diagnostics; no all-source encoding',
          'runs':[run(32),run(40)]},indent=2))
