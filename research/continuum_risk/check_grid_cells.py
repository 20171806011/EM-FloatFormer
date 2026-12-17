#!/usr/bin/env python3
"""Dense/sparse conditional ACTUAL-cell fixture; not an all-source code.
Every occupied region has positive continuous source measure. Grid masses
are integrated in (u,z,W) coordinates with the original exp(s+v) density.
Finite diagnostic values are not interval-certified mathematical proofs.
"""
from decimal import Decimal as D, localcontext
from collections import Counter
from itertools import product
import json, math, platform, random
from check_codec import F, invF, floor


def params(power,m,Dstep=None):
    sigma=D(2)**(-power); r=sigma*sigma; h=sigma.sqrt()/2
    s0=D('.2'); c=1+s0.exp(); u0=F(s0)+h/4
    step=Dstep if Dstep is not None else h/(2*m)
    z0=D('.4'); w0=z0-c*D('.25'); rho=r/64
    return dict(sigma=sigma,r=r,h=h,s0=s0,c=c,u0=u0,D=step,z0=z0,W=w0,rho=rho,m=m)


def geometry(p):
    m=p['m'];d=p['D'];rho=p['rho'];c=p['c'];sigma=p['sigma']
    us=[p['u0']+D(j)*d for j in range(m)]
    zs=[p['z0']+D(i)*d for i in range(m)]
    slo=[invF(u-rho) for u in us]; shi=[invF(u+rho) for u in us]
    centers=[invF(u) for u in us]
    assert all(p['s0']<=s<=p['s0']+p['h'] for s in slo+shi+centers)
    wlo=p['W']-sigma/2; whi=p['W']+sigma/2
    assert (zs[0]-rho-whi)/c>0 and (zs[-1]+rho-wlo)/c<D(2).ln()
    Iu=[sh.exp()-sl.exp() for sl,sh in zip(slo,shi)]
    Iz=[c*(((z+rho)/c).exp()-((z-rho)/c).exp()) for z in zs]
    Iw=c*((-wlo/c).exp()-(-whi/c).exp())
    masses={(i,j):Iu[j]*Iz[i]*Iw/c for i in range(m) for j in range(m)}
    return us,zs,slo,shi,centers,masses


def dense():
    p=params(24,128,D(2)**(-20));m=p['m'];sigma=p['sigma'];d=p['D'];c=p['c'];rho=p['rho']
    us,zs,slo,shi,centers,masses=geometry(p)
    bad={(i,j) for i in range(m) for j in range(m) if (i+3*j)%8==0}
    occupied=set(masses)-bad
    w=min(masses[x] for x in occupied);total=sum((masses[x] for x in occupied),D(0))
    balance=max(masses[x] for x in occupied)/w
    Q=int((d/sigma).to_integral_value(rounding='ROUND_CEILING'))
    assert m>=8*Q and len(bad)*8<=m*m and balance<2
    tau=D(2).sqrt()-1
    actions=[D(0),D(1),tau,D('.5'),D(1)/(2*m)]+[D(i)/37 for i in range(38)]
    checks=[]
    for a in actions:
        choices=[(k,N) for N in range(1,Q+1) for k in range(N+1) if abs(D(k)-a*N)<=D(1)/Q]
        assert choices
        k,N=choices[0]
        edges=[((i,j),(i+k,j+N)) for i in range(m-Q) for j in range(m-Q)
               if (i,j) in occupied and (i+k,j+N) in occupied]
        assert len(edges)*2>=m*m
        left=Counter(x for x,y in edges);right=Counter(y for x,y in edges)
        assert max(left.values())==max(right.values())==1
        assert all(w*n<=masses[x] for x,n in left.items())
        assert all(w*n<=masses[x] for x,n in right.items())
        qmass=w*len(edges)
        assert qmass>=total/(2*balance)
        # Exact extrema of sensor/target on each continuous product box.
        meanlo={(i,j):(zs[i]-rho-p['W']-sigma/2)/c-a*shi[j] for i,j in occupied}
        meanhi={(i,j):(zs[i]+rho-p['W']+sigma/2)/c-a*slo[j] for i,j in occupied}
        max_mu=max(max(abs(meanhi[y]-meanlo[x]),abs(meanhi[x]-meanlo[y])) for x,y in edges)
        min_target=abs(d*(D(k)-tau*N))-2*rho*(1+tau)
        assert max_mu<=3*sigma and min_target>=sigma/16
        checks.append({'action':str(a),'k':k,'N':N,'actual_edges':len(edges),
                       'paired_mass_over_cell_mass':str(qmass/total),
                       'max_mean_gap_over_sigma':str(max_mu/sigma),
                       'min_target_gap_over_sigma':str(min_target/sigma)})
    return {'sigma_power_of_two':-24,'m':m,'Q':Q,'actual_zero_mass_boxes':len(bad),
            'continuous_cell_mass':str(total),'mass_ratio':str(balance),'tested_actions':len(actions),
            'full_continuous_box_bounds':True,'checks':checks}


def sparse():
    rng=random.Random(2026112918);result=[]
    for m in (4,8,16):
        p=params(48,m);sigma=p['sigma'];rho=p['rho'];c=p['c']
        us,zs,slo,shi,ss,masses=geometry(p)
        a=D(1)/(2*m)
        centers={(i,j):(zs[i]-p['W'])/c-a*ss[j] for i in range(m) for j in range(m)}
        ordered=sorted(centers.values());gap=min(y-x for x,y in zip(ordered,ordered[1:]))
        assert gap>=p['D']/(12*m)
        U=(2*(128/(p['r']**2)).ln()).sqrt()
        assert p['D']/m>=96*sigma*(1+U)
        samples=[]
        for i,j in [(0,0),(m-1,m-1),(0,m-1),(m-1,0)]+[(rng.randrange(m),rng.randrange(m)) for _ in range(8)]:
            for ez,eu,ew in list(product((D(-1),D(1)),repeat=3))+[(D('.31'),D('-.27'),D('.19'))]:
                u=us[j]+eu*rho;z=zs[i]+ez*rho;W=p['W']+ew*sigma/2
                state=(invF(u),(z-W)/c,z)
                samples.append((state,(i,j)))
        queries=[D(0),D('.5'),D(1),D(2).sqrt()-1,D(1).exp()-2,D('0.2718281828459045235')]
        max_error=D(0);calls=0
        for (s,v,z),ij in samples:
            # This actual cell's encoder returns one message; the box index is withheld.
            msg=0
            for t in queries:
                for noise in (-U,D(-1),D(0),D(1),U):
                    action=a  # depends only on the complete message's public codebook
                    y=v-action*s+sigma*noise;calls+=1
                    estimate=min(centers,key=lambda index:abs(y-centers[index]))
                    assert estimate==ij
                    i,j=estimate
                    answer=min(D(1),max(-F(D(2).ln()),zs[i]-t*us[j]))
                    error=abs(answer-(z-t*F(s)))
                    assert error<=2*rho*D('1.0000000001')
                    max_error=max(max_error,error/p['r'])
        result.append({'sigma_power_of_two':-48,'m':m,'action':str(a),'center_count':len(centers),
            'min_center_gap_over_sigma':str(gap/sigma),'guard_U':str(U),
            'cases':calls,'one_read_calls':calls,'max_error_over_r':str(max_error),
            'scope':'conditional actual positive-volume cell; no all-source cover/bit-count claim'})
    return result


def main():
    with localcontext() as ctx:
        ctx.prec=110
        out={'python':platform.python_version(),'decimal_precision':110,
             'dense':dense(),'sparse':sparse(),
             'scope':'finite diagnostics plus actual positive-volume box bounds; general statements are in the written proof and Lean kernels'}
        print(json.dumps(out,indent=2))

if __name__=='__main__':
    main()
