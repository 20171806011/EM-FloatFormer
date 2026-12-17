#!/usr/bin/env python3
"""Independent integer-grid oracle and comparison with the rational planner."""
import itertools
import json
import math
import random

from planner import arc, doubled, number, plan, posterior_bounds, prior_bounds


def potentials(raw, old):
    """Exhaustively change only the current true edge on each declared bad slot."""
    n = len(raw)
    worlds = set()
    for e in range(n):
        grid = [range(-r, r+1) if i != e else (0,) for i,r in enumerate(old)]
        for error in itertools.product(*grid):
            edges = [ri+di for ri,di in zip(raw,error,strict=True)]
            edges[e] -= sum(edges)
            phase = tuple(itertools.accumulate(edges[:-1], initial=0))
            worlds.add(phase)
    return sorted(worlds)


def direct_difference(x, pair):
    a,b = pair
    return x[b]-x[a]


def fresh_oracle(worlds, target, probe, width):
    by_center = {}
    for x in worlds:
        p = direct_difference(x,probe)
        t = direct_difference(x,target)
        a,b = by_center.get(p,(t,t))
        by_center[p] = (min(a,t),max(b,t))
    width = max(ymax-xmn for x,(xmn,_) in by_center.items()
                for y,(_,ymax) in by_center.items() if abs(y-x)<=width)
    return width


def posterior_oracle(worlds, target, probe, eta, read):
    xs = [direct_difference(x,target) for x in worlds if abs(direct_difference(x,probe)-read)<=eta]
    return None if not xs else (min(xs),max(xs))


def all_pairs_common_width(worlds, target, width):
    best = 0
    for x,y in itertools.product(worlds,repeat=2):
        offsets = [a-b for a,b in zip(x,y,strict=True)]
        if max(offsets)-min(offsets) <= width:
            best = max(best,direct_difference(offsets,target))
    return best


def witness_valid(w,raw,old,target,probe,eta):
    result=[]
    for x in w['worlds']:
        c = x['current_edges']
        assert len(c)==len(raw) and sum(c)==0
        assert all(abs(u-v)<=r for i,(u,v,r) in enumerate(zip(raw,c,old,strict=True)) if i!=x['allowed_bad_file'])
        p = tuple(itertools.accumulate(c[:-1],initial=0))
        assert x['target']==direct_difference(p,target)
        assert x['probe']==direct_difference(p,probe)
        assert abs(x['probe']-w['shared_read'])<=eta
        result.append(x['target'])
    assert result[0]-result[1]==w['diameter']


def main():
    rng = random.Random(570041)
    counts = dict(three_to_five_chain_panels=0, independent_integer_worlds=0,
                  menu_worst_posterior_comparisons=0, posterior_realized_hull_comparisons=0,
                  all_pairs_at_once_comparisons=0, reconstructed_worst_two_world_certificates=0,
                  rational_demo_scenarios=0)
    for n in (3,4,5):
        for k in range(27):
            raw=tuple(rng.randrange(-3,4) for _ in range(n))
            old=tuple(rng.randrange(0,3) if n<=4 else rng.randrange(0,2) for _ in range(n))
            worlds=potentials(raw,old)
            ta=tuple(rng.sample(range(n),2))
            A=arc(n,*ta)
            ts=[direct_difference(x,ta) for x in worlds]
            assert prior_bounds(raw,old,A)==(min(ts),max(ts))
            counts['three_to_five_chain_panels']+=1
            counts['independent_integer_worlds']+=len(worlds)
            for pr in itertools.combinations(range(n),2):
                B=arc(n,*pr)
                for diameter in (0,1,2,4):
                    eta = number(diameter)/2
                    ex = fresh_oracle(worlds,ta,pr,diameter)
                    assert doubled(raw,old,A,B,eta)==ex
                    w=doubled(raw,old,A,B,eta,witness=True)
                    witness_valid(w,raw,old,ta,pr,eta)
                    counts['reconstructed_worst_two_world_certificates']+=1
                    counts['menu_worst_posterior_comparisons']+=1
                    center = sorted({direct_difference(x,pr) for x in worlds})
                    # Shift half a tick iff eta is half-integral so both strip bounds are integral.
                    for read in (number(center[len(center)//2])+eta,number(center[-1]+1)+eta):
                        assert posterior_bounds(raw,old,A,B,eta,read)==posterior_oracle(worlds,ta,pr,eta,read)
                        counts['posterior_realized_hull_comparisons']+=1
            for diameter in (0,1,2,4):
                assert all_pairs_common_width(worlds,ta,diameter)==fresh_oracle(worlds,ta,ta,diameter)
                counts['all_pairs_at_once_comparisons']+=1
    with open('examples.json',encoding='utf8') as f:
        scenarios=json.load(f)['scenarios']
    expected = [
        ('ONE','pair_2_3'),('ONE','pair_0_3'),
        ('ABSTAIN_WITHIN_ONE_READ',None),('ZERO',None),('ONE','pair_0_2')
    ]
    for scenario,want in zip(scenarios,expected,strict=True):
        got = plan(scenario)
        assert (got['action'],got.get('requested_reference'))==want
        target=tuple(scenario['target_pair'])
        r=tuple(number(x) for x in scenario['old_reports'])
        rad=tuple(number(x) for x in scenario['old_radii'])
        for opt,item in zip(got['options'],scenario['fresh_menu'],strict=True):
            if opt['status']=='EXCLUDED_PROVENANCE':
                continue
            eta=number(item['bounded_error']); probe=tuple(item['pair'])
            factor=math.lcm(*(x.denominator for x in (*r,*rad,eta)))
            worlds=potentials([int(factor*x) for x in r],[int(factor*x) for x in rad])
            assert fresh_oracle(worlds,target,probe,int(2*factor*eta))==2*factor*opt['worst_radius']
            witness_valid(opt['witness'],r,rad,target,probe,eta)
        counts['rational_demo_scenarios']+=1
    print(json.dumps(counts,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
