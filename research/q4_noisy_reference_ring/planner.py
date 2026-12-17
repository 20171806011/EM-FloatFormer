#!/usr/bin/env python3
"""Exact rational single-read minimax certificate for an unwrapped noisy old ring."""
from fractions import Fraction as F
from itertools import product
import argparse
import json


def number(v):
    if isinstance(v, (int, F)) and not isinstance(v, bool):
        return F(v)
    if isinstance(v, str):
        return F(v)
    raise ValueError("enter finite exact integers or rational strings, not floats")


def arc(n, a, b):
    if type(a) is not int or type(b) is not int or not (0 <= a < n and 0 <= b < n and a != b):
        raise ValueError("an arc must give two distinct chain IDs")
    return tuple(int(((i-a) % n) < ((b-a) % n)) for i in range(n))


def form(records, mask, fault):
    """Return the center and independent calibrated-error coefficients (fault slot coefficient 0)."""
    weights = tuple(flag-mask[fault] for flag in mask)
    return sum(w*r for w, r in zip(weights, records, strict=True)), weights


def linear_opt(t0, p0, a, b, radii, lo, hi, witness=False):
    """Max t0+a·x with |x_i|≤r_i and lo≤p0+b·x≤hi, or None."""
    size = {-1: F(0), 0: F(0), 1: F(0), 'free': F(0)}
    for ai, bi, ri in zip(a, b, radii, strict=True):
        if ai not in (-1,0,1) or bi not in (-1,0,1) or ri < 0:
            raise ValueError("bad linear coefficients or uncertainty radius")
        if bi:
            size[ai*bi] += ri
        elif ai:
            size['free'] += ri
    m, z, p = (size[k] for k in (-1,0,1))
    pl, ph = p-m-z, p-m+z
    l, h = max(lo-p0, -p-m-z), min(hi-p0, p+m+z)
    if l > h:
        return None
    s = min(h, max(l, pl))
    idx = (p-max(0, pl-s), min(z, max(-z, s-(p-m))), -m+max(0, s-ph))
    loss = max(0, s-ph, pl-s)
    value = t0+size['free']+m+p-loss
    if not witness:
        return value
    totals = dict(zip((1, 0, -1), idx, strict=True))
    x = tuple((bi*ri*totals[ai*bi]/size[ai*bi] if size[ai*bi] else F(0))
              if bi else ai*ri for ai, bi, ri in zip(a,b,radii,strict=True))
    assert all(abs(xi)<=ri for xi,ri in zip(x,radii,strict=True))
    assert lo <= p0 + sum(u*v for u,v in zip(b,x,strict=True)) <= hi
    assert value == t0 + sum(u*v for u,v in zip(a,x,strict=True))
    return value, x


def representative_faults(*masks):
    """Keep one fault per membership pattern; forms depend only on this pattern."""
    seen = set()
    for i,key in enumerate(zip(*masks, strict=True)):
        if key not in seen:
            seen.add(key)
            yield i


def prior_bounds(records, radii, target):
    branches = [form(records, target, e) for e in representative_faults(target)]
    return tuple(extreme(c+s*sum(abs(ai)*di for ai,di in zip(a,radii,strict=True))
                         for c,a in branches) for s,extreme in [(-1,min),(1,max)])


def doubled(records, radii, target, probe, fresh_radius, witness=False):
    """Worst possible posterior diameter, maximized over reports, for this allowed probe."""
    n = len(records)
    faults = tuple(representative_faults(target,probe))
    t = {e:form(records,target,e) for e in faults}
    p = {e:form(records,probe,e) for e in faults}
    best = None
    for e,f in product(faults, repeat=2):
        ct, at = t[e]
        dt, bt = t[f]
        cp, ap = p[e]
        dp, bp = p[f]
        args = (ct-dt, cp-dp, at+tuple(-v for v in bt), ap+tuple(-v for v in bp),
                radii+radii, -2*fresh_radius, 2*fresh_radius)
        candidate = linear_opt(*args)
        if candidate is not None and (best is None or candidate > best[0]):
            best = (candidate, e, f, args)
    assert best is not None
    value, e, f, args = best
    if not witness:
        return value
    _, eps = linear_opt(*args, witness=True)
    worlds = []
    for fault, errors in [(e,eps[:n]),(f,eps[n:])]:
        true_edges = [ui+ei for ui,ei in zip(records,errors,strict=True)]
        true_edges[fault] -= sum(true_edges)
        assert sum(true_edges) == 0
        assert all(i == fault or abs(u-v)<=r for i,(u,v,r) in enumerate(zip(true_edges,records,radii,strict=True)))
        d = sum(v*a for v,a in zip(true_edges,target,strict=True))
        h = sum(v*a for v,a in zip(true_edges,probe,strict=True))
        worlds.append({'allowed_bad_file':fault, 'current_edges':true_edges, 'target':d,'probe':h})
    assert worlds[0]['target'] - worlds[1]['target'] == value
    read = (worlds[0]['probe']+worlds[1]['probe'])/2
    assert all(abs(w['probe']-read)<=fresh_radius for w in worlds)
    return {'diameter':value,'shared_read':read,'worlds':worlds}


def posterior_bounds(records, radii, target, probe, eta, read):
    """Sharp lower and upper possible targets conditioned on a newly revealed reading."""
    opt = []
    for s in (-1,1):
        values = []
        for e in representative_faults(target,probe):
            ct, at = form(records,target,e)
            cp, ap = form(records,probe,e)
            val = linear_opt(s*ct,cp,tuple(s*v for v in at),ap,radii,read-eta,read+eta)
            if val is not None:
                values.append(val)
        if not values:
            return None
        opt.append(s*max(values))
    return tuple(opt)


def plan(scenario):
    records = tuple(number(x) for x in scenario['old_reports'])
    radii = tuple(number(x) for x in scenario['old_radii'])
    tolerance = number(scenario['target_tolerance'])
    n = len(records)
    target = arc(n,*scenario['target_pair'])
    if n < 3 or n != len(radii) or min(radii) < 0 or tolerance < 0:
        raise ValueError("need n >= 3, one nonnegative error radius per record, nonnegative tolerance")
    pri = prior_bounds(records,radii,target)
    verdict = {'old_closure':sum(records),'allowed_error':tolerance,
               'prior_interval_hull':pri,'prior_radius':(pri[1]-pri[0])/2,'options':[]}
    seen=set()
    for item in scenario['fresh_menu']:
        name = item['id']
        if not isinstance(name,str) or not name or name in seen:
            raise ValueError("fresh reference IDs must be nonempty and unique")
        seen.add(name)
        if not (item.get('same_registered_session') is True and item.get('independent_current_measurement') is True):
            verdict['options'].append({'id':name,'status':'EXCLUDED_PROVENANCE'})
            continue
        probe = arc(n,*item['pair'])
        eta = number(item['bounded_error'])
        if eta < 0:
            raise ValueError("fresh error radius cannot be negative")
        w = doubled(records,radii,target,probe,eta,witness=True)
        radius = w['diameter']/2
        opt = {'id':name,'status':'CERTIFIED' if radius<=tolerance else 'NO_UNIFORM_GUARANTEE',
               'worst_radius':radius,'witness':w}
        verdict['options'].append(opt)
    opts = [o for o in verdict['options'] if o['status']=='CERTIFIED']
    if verdict['prior_radius']<=tolerance:
        verdict.update(action='ZERO', answer=sum(pri)/2)
    elif opts:
        best = min(opts,key=lambda o:(o['worst_radius'],o['id']))
        verdict.update(action='ONE', requested_reference=best['id'])
    else:
        verdict.update(action='ABSTAIN_WITHIN_ONE_READ')
    return verdict


def apply_reveal(scenario, reference_id, value):
    """Decode or reject after a physically obtained reading, without changing the plan."""
    registered = plan(scenario)
    item = next((i for i in scenario['fresh_menu'] if i['id']==reference_id), None)
    option = next((i for i in registered['options'] if i['id']==reference_id), None)
    if item is None or option['status']=='EXCLUDED_PROVENANCE':
        raise ValueError("the reading must come from an eligible, registered current reference")
    raw = tuple(number(x) for x in scenario['old_reports'])
    rad = tuple(number(x) for x in scenario['old_radii'])
    ta = arc(len(raw),*scenario['target_pair'])
    pr = arc(len(raw),*item['pair'])
    hull = posterior_bounds(raw,rad,ta,pr,number(item['bounded_error']),number(value))
    if hull is None:
        return {'status':'REJECT_INCONSISTENT_MODEL','reference_id':reference_id}
    radius = (hull[1]-hull[0])/2
    result = {'reference_id':reference_id,'interval_hull':hull,'radius':radius}
    if radius <= registered['allowed_error']:
        return dict(result,status='ANSWER',answer=sum(hull)/2)
    return dict(result,status='ABSTAIN_AT_REVEAL')


def serial(obj):
    if isinstance(obj,F):
        return int(obj) if obj.denominator == 1 else str(obj)
    raise TypeError(f'cannot serialize {type(obj)}')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('scenario')
    p.add_argument('--apply', nargs=3, metavar=('SCENARIO_NAME','REFERENCE_ID','VALUE'))
    cli = p.parse_args()
    with open(cli.scenario,encoding='utf8') as f:
        sc = json.load(f)
    items = {item['name']:item for item in sc['scenarios']}
    if cli.apply is None:
        result = {name:plan(item) for name,item in items.items()}
    else:
        name,reference_id,value = cli.apply
        result = apply_reveal(items[name],reference_id,value)
    print(json.dumps(result, default=serial, ensure_ascii=False, sort_keys=True, indent=2))


if __name__=='__main__':
    main()
