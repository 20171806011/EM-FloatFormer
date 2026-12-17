#!/usr/bin/env python3
"""Actual positive-volume source counterexample to a false SUFFICIENCY claim.
Finite quadrature reports are diagnostics; the nonzero risk has an analytic
Gaussian-overlap proof. No alternate source or extra observation is introduced.
"""
from decimal import Decimal as D, localcontext
from pathlib import Path
import json,math,platform,sys
import numpy as np
from scipy.integrate import quad
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'continuum_risk'))
from check_codec import floor


def conditional_mixture(nodes,sigma):
    x,w=np.polynomial.legendre.leggauss(nodes)
    offs=[-.25+x/32,.25+x/32]
    dens=[]
    for v in offs:
        q=w*np.exp(sigma*v);dens.append(q/q.sum())
    ratio=math.exp(sigma/2);prior=[1/(1+ratio),ratio/(1+ratio)]
    def py(y,j):
        return float(np.sum(dens[j]*np.exp(-.5*(y-offs[j])**2)/math.sqrt(2*math.pi)))
    def irreducible(y):
        a=prior[0]*py(y,0);b=prior[1]*py(y,1)
        return .04*a*b/(a+b) if a+b else 0.
    def reader(y):
        a=prior[0]*py(y,0);b=prior[1]*py(y,1)
        if not a+b: return 0.
        g=(.4*a+.6*b)/(a+b)
        return a*(g-.4)**2+b*(g-.6)**2
    info,err=quad(irreducible,-12,12,epsabs=1e-12,epsrel=1e-12)
    risk,err2=quad(reader,-12,12,epsabs=1e-12,epsrel=1e-12)
    assert abs(info-risk)<1e-13
    return {'nodes':nodes,'conditional_between_cluster_bayes_risk':info,
        'posterior_reader_risk':risk,'quadrature_abs_error':max(err,err2),
        'omitted_gaussian_tail_bound':2*math.exp(-.5*(12-.282)**2)}


def main():
    with localcontext() as ctx:
        ctx.prec=110
        sigma=D(2)**-10;r=sigma**2;eta=sigma/32;rho=r/64;d=sigma/128
        v0=D('.25');slo=D('.2');shi=D('.3');centers=[D('.4'),D('.6')]
        boxes=[]
        for sign,z in zip([-1,1],centers):
            vc=v0+sign*sigma/4;vlo=vc-eta;vhi=vc+eta;zlo=z-rho;zhi=z+rho
            assert 0<vlo<vhi<D(2).ln() and 0<zlo<zhi<1
            lo=floor(vlo/sigma);hi=floor(vhi/sigma);assert lo==hi
            zbinlo=floor(zlo/d);zbinhi=floor(zhi/d);assert zbinhi-zbinlo<=1
            mass=(shi.exp()-slo.exp())*(vhi.exp()-vlo.exp())*(zhi-zlo)
            assert mass>0
            boxes.append({'sensor_bin':lo,'target_bin_lo':zbinlo,'target_bin_hi':zbinhi,
              'mass':mass,'vlo':vlo,'vhi':vhi,'zlo':zlo,'zhi':zhi})
        assert boxes[0]['sensor_bin']+1==boxes[1]['sensor_bin']
        assert boxes[1]['vhi']-boxes[0]['vlo']<sigma
        gap=boxes[1]['zlo']-boxes[0]['zhi'];assert gap>D(3)/20
        total=sum(x['mass'] for x in boxes);pair=min(x['mass'] for x in boxes)
        kappa=D(2)*D(-8).exp()/D(str(2*math.pi)).sqrt()
        lower=kappa*(D(3)/20)**2*pair/(4*total)
        assert lower>0
        a=conditional_mixture(64,float(sigma));b=conditional_mixture(96,float(sigma))
        assert abs(a['conditional_between_cluster_bayes_risk']-b['conditional_between_cluster_bayes_risk'])<1e-13
        out={'python':platform.python_version(),'numpy':np.__version__,'decimal_precision':110,
          'original_query_t':0,'original_action_a':0,'message':'one shared message for union of two boxes',
          'sigma':str(sigma),'r':str(r),'d':str(d),'source_s_interval':[str(slo),str(shi)],
          'actual_total_source_mass':str(total),'fixed_bin_deficit':0,
          'conditional_analytic_risk_lower_bound_numeric':str(lower),
          'within_cluster_z_variance':str(rho*rho/3),
          'boxes':[{k:str(v) if isinstance(v,D) else v for k,v in x.items()} for x in boxes],
          'quadrature':[a,b],
          'scope':'conditional positive-volume counterexample; no all-source rate claim; quadrature is not proof'}
        print(json.dumps(out,indent=2))
if __name__=='__main__':main()
