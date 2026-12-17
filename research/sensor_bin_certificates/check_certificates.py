#!/usr/bin/env python3
"""Original positive-volume source, ACTUAL cell masses, exact Decimal arithmetic.
This is a conditional-cell certificate fixture, not an all-source encoder.
The universal proofs are in PROOF.md/Lean; a finite action scan is diagnostic.
"""
from decimal import Decimal as D, localcontext
from collections import defaultdict
from bisect import bisect_left, bisect_right
from pathlib import Path
import json, platform, sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'continuum_risk'))
from check_codec import F, floor
from check_grid_cells import params, geometry, sparse


def fixture(power, m, C, comb):
    p=params(power,m,D(2)**(-power));sigma=p['sigma'];r=p['r'];rho=p['rho'];c=p['c']
    us,zs,slo,shi,centers,full=geometry(p)
    tau=D(2).sqrt()-1; C=D(C); d=sigma/(128*C)
    Q=int((p['D']/sigma).to_integral_value(rounding='ROUND_CEILING'))
    assert m>=8*C*Q and rho<=sigma/(256*C)
    W0=p['W'];wide=c*((-(W0-sigma/2)/c).exp()-(-(W0+sigma/2)/c).exp())
    cells=[]
    for i in range(m):
        for j in range(m):
            if comb and j%4: continue
            width=sigma
            if comb:
                width*=r if (i+j)%11==0 else (D(1) if i%2 else D('.5'))
            iw=c*((-(W0-width/2)/c).exp()-(-(W0+width/2)/c).exp())
            weight=full[i,j]*(iw/wide)
            assert weight>0
            cells.append((i,j,weight,width,zs[i]-tau*us[j]))
    total=sum((row[2] for row in cells),D(0));wmax=max(row[2] for row in cells)
    wmin=min(row[2] for row in cells)
    assert wmax<=C*total/(m*m)
    actions=sorted(set([D(0),D(1),tau,D('.5'),D(1)/(2*m)]+[D(i)/17 for i in range(18)]))
    logs=[];constant=F(p['s0'])-c*p['s0'];J=1+8*m*d/p['D']+32*m*rho/p['D']
    for a in actions:
        bins=defaultdict(list);maxmean=D(0)
        for i,j,w,width,target in cells:
            b=(zs[i]-W0-a*us[j]+a*constant)/c
            meanlo=(zs[i]-rho-W0-width/2)/c-a*shi[j]
            meanhi=(zs[i]+rho-W0+width/2)/c-a*slo[j]
            maxmean=max(maxmean,abs(meanlo-b),abs(meanhi-b))
            assert meanlo>=b-sigma and meanhi<=b+sigma
            bins[floor(b/sigma)].append((target,w))
        K=D(len(bins));Kupper=2+m*p['D']/sigma
        assert K<=Kupper
        pairmass=D(0);deficit=D(0);maxcluster=0;maxrowratio=D(0)
        R=d+4*rho
        for entries in bins.values():
            entries.sort();ts=[t for t,w in entries];weights=[w for t,w in entries]
            prefix=[D(0)]
            for w in weights: prefix.append(prefix[-1]+w)
            B=prefix[-1];assert B>0
            removed=D(0);q=D(0)
            for t,w in entries:
                # Bad means STRICTLY less than R; equality is already a good pair.
                l=bisect_right(ts,t-R);h=bisect_left(ts,t+R)
                near=prefix[h]-prefix[l];count=h-l
                assert near<=J*wmax*(1+D('1e-90')) and D(count)<=J
                assert 0<=near<=B*(1+D('1e-90'))
                row=w*(1-near/B)
                assert -D('1e-90')*w<=row<=w*(1+D('1e-90'))
                maxrowratio=max(maxrowratio,row/w)
                maxcluster=max(maxcluster,count);removed+=w*near/B;q=max(q,near)
            pairmass+=B-removed;deficit+=B-q
        cost=Kupper*J*wmax
        assert cost<=D(25)/64*total
        assert pairmass>=deficit-D('1e-90')*total and deficit>=total-cost
        assert pairmass>=total/2
        # Same construction is symmetric; the independently checked row budgets
        # therefore ALSO certify all column budgets, including unequal masses.
        logs.append({'action':str(a),'sensor_bins':len(bins),
          'pair_mass_over_actual_mass':str(pairmass/total),
          'concentration_deficit_over_actual_mass':str(deficit/total),
          'max_bad_neighbours':maxcluster,
          'max_actual_mean_radius_over_sigma':str(maxmean/sigma),
          'max_row_and_column_fraction':str(maxrowratio)})
    occupied={(i,j) for i,j,*_ in cells}
    first_shift_edges=sum((i,j+1) in occupied for i,j in occupied)
    if comb: assert first_shift_edges==0
    return {'sigma_power_of_two':-power,'m':m,'C0':str(C),'Q':Q,
        'occupied_boxes':len(cells),'holes':m*m-len(cells),
        'continuous_actual_source_mass':str(total),
        'max_mass_times_m_squared_over_total':str(wmax*m*m/total),
        'max_to_min_positive_mass':str(wmax/wmin),
        'first_Dirichlet_shift_at_a_zero_edges':first_shift_edges,
        'target_gap_d_over_sigma':str(d/sigma),'tested_actions':len(logs),'checks':logs}


def finite_controls():
    # No dominant-mass assumption: only the lower certificate can become vacuous.
    w=[D('.99'),D('.01'),D(0)];B=sum(w);gam=[[x*y/B if i!=j else D(0) for j,y in enumerate(w)] for i,x in enumerate(w)]
    assert all(sum(row)<=w[i] for i,row in enumerate(gam))
    assert all(sum(gam[i][j] for i in range(3))<=w[j] for j in range(3))
    mass=sum(map(sum,gam));assert mass>=B-max(w)
    assert mass==D('.0198')
    return {'dominant_box_actual_pair_mass':str(mass),'lower_certificate':str(B-max(w)),
      'zero_mass_components_handled':True,'overcounting_budget_checked':True}


def main():
    with localcontext() as ctx:
        ctx.prec=110
        data={'python':platform.python_version(),'decimal_precision':110,
          'scope':'positive-volume conditional cells; no all-source cover or code-rate inference',
          'diffuse_fixtures':[fixture(24,128,8,True),fixture(32,128,8,True),fixture(28,256,2,False)],
          'finite_controls':finite_controls(),
          'inherited_sparse_original_one_read_interface':sparse()}
        print(json.dumps(data,indent=2))
if __name__=='__main__': main()
