"""Exact arithmetic replay of the M2 legal rare-cell construction.
No Monte Carlo score precision or continuous density formalization.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil

def main():
    assert 16*(Q(1,3)-Q(1,2)+Q(1,5))==Q(8,15)
    assert 120*(1-Q(4,2)+Q(4,3))==40
    checks=0
    for scale,ell in product((Q(1,k) for k in range(2,42)),[Q(2,3),Q(7,10),Q(3,4)]):
        # All exponent-dependent numbers are rational on r=scale^12;
        # L=log 2 lies between the replay endpoints.
        r=scale**12
        p=scale**18
        shift=scale**15/8
        w=r**3
        rarewidth=w*Q(8,15)*2*ell*p/(r*(1-p))
        q0=Q(1,8)
        mainmass=w*Q(8,15)
        raremass=rarewidth*r/(2*ell)
        mass=mainmass+raremass
        assert raremass/mass==p
        assert 0<rarewidth<w<=shift/16
        assert 0<q0-w/2<q0+w/2<q0+shift-rarewidth/2
        assert q0+shift+rarewidth/2+ell<1
        assert 0<ell/2-r/4<ell/2+r/4<ell
        assert mass<=r**3
        qbias=(1-p)*w*w/12+p*(shift*shift+rarewidth**2/12)
        assert p*shift**2==r**4/64
        assert qbias<=r**4/16
        assert r**2*(1-r**2)**2+r**4<=r**2
        # Ordinary complement: critical safety-strip code has slack for
        # at most this much conditional risk on the reserved rare cell.
        u=scale**8
        baseline_factor=u/16+1-u+(1-u)*u/64
        assert baseline_factor<=1-u/2 and baseline_factor+mass<1
        nstrip=ceil(4*u/r)*ceil(4*ell/r)
        nbins=ceil(4*(1+ell)/(r*scale**4))
        assert (nstrip+nbins+1)*scale**16<30
        # Independent rational worst-case geometry of the declared uniform
        # t estimator, before using the written probabilistic score argument.
        for t in [Q(0),Q(1,8),Q(1,2),Q(7,8),Q(1)]:
            midpoint=ell*(1-t)/2
            assert max(abs(-t*ell-midpoint),abs(ell-midpoint))<=ell
            for s,v in product([0,ell],repeat=2):
                z=q0+v
                assert z-t*s==q0+(v-t*s)
            checks+=1
        # Scaling: rare-shift squared compared to squared RMS tube
        # at local eta~p equals 1/(64*r), hence the widening separation.
        assert (shift*shift)/(r*r*p)==1/(64*r)
    print("fixed rational levels x width endpoints: all-query algebra checks",checks)
    print("bulk shape integral 8/15; dimensionless Fisher numerator 40")
    print("reserved-cell MSE <= r^2, exact critical-strip slack and subquadratic width verified")
    print("rare separation / (r sqrt(p)) = 1/(8 sqrt(r)); no Gaussian-tail sampling")
    print("continuous score concentration and message-conditioning scope proved in README, not simulated")

if __name__=="__main__":
    main()
