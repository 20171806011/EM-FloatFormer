"""Exact, stdlib only. All integer measurements in units where error <= 1."""
from collections import defaultdict
from fractions import Fraction
from itertools import product, combinations
from functools import cache
import json
def reads():
    # Every record includes *both analog numbers*, not just their signs.
    d=defaultdict(lambda:defaultdict(set));n=0
    for g in (-4,-3,3,4):
      for r1,r2,e1,e2,ep in product((-1,1),(-1,1),(-1,0,1),(-1,0,1),(-1,0,1)):
        d[(g*r1+e1,g*r2+e2)][g+ep].add((r1,r2));n+=1
    for obs,by_pilot in d.items():
        sy=lambda n:1 if n>0 else -1
        p=sy(obs[0])*sy(obs[1])
        assert set.union(*by_pilot.values())=={(1,p),(-1,-p)}
        for h,worlds in by_pilot.items():
            assert worlds=={(sy(obs[0])*sy(h),sy(obs[1])*sy(h))}
    return d,n
def mode(s,r):
    return s[0] if r[0]==r[1] else s[1]
def score(s,r):
    a,b=s;i,j=r
    assert ((a+b)*i+(a-b)*j)%2==0
    return ((a+b)*i+(a-b)*j)//2
def oracle_cache(d,olds,t,regime):
    # For each ACTUAL two-number receipt test both decoder actions. Certificate
    # version allows extra small anchors if they could help compressed cache.
    for obs,by_pilot in d.items():
        rs=set.union(*by_pilot.values())
        by_old=[{score(s,r) for r in rs} for s in olds]
        all_scores=set.union(*by_old)
        if regime=="sharp":
            unanch=(max(all_scores)-min(all_scores)<=2*t
                    and len({(min(a),max(a)) for a in by_old})==1)
        else:
            unanch=max(all_scores)-min(all_scores)<=2*t
        if unanch:continue
        if regime=="width" and any(max(a)-min(a)<=2*t for a in by_old):
            return False # cannot call an anchor on a world whose own old state suffices
        for h,aligned in by_pilot.items():
            targets={score(s,r) for r in aligned for s in olds}
            if max(targets)-min(targets)>(0 if regime=="sharp" else 2*t):return False
    return True
def sharp(v,t):return ('mag',abs(v)) if abs(v)<=t else ('value',v)
def width(v,t):
    if abs(v)<=t:return (0,0)
    return (1 if v>0 else -1,(abs(v)-t-1)//(2*t+1))
def tiny_partition(d,olds,t,regime):
    cells=[]
    for mask in range(1<<len(olds)):
        if mask==0:cells.append(True);continue
        cells.append(oracle_cache(d,[s for j,s in enumerate(olds) if mask>>j&1],t,regime))
    @cache
    def best(mask):
        if not mask:return 0
        pick=mask&-mask;rest=mask^pick;s=rest;z=len(olds)
        while True:
            if cells[s|pick]:z=min(z,1+best(mask^(s|pick)))
            if s==0:break
            s=(s-1)&rest
        return z
    return best(len(cells)-1)
def main():
    d,n=reads(); cellcnt=cliquecnt=fcount=rawcount=0
    for l in range(1,5):
      for t in range(l+1):
        vals=range(-l,l+1);olds=list(product(vals,repeat=2));fcount+=1
        for regime in ('sharp','width'):
            c=defaultdict(list);lab=sharp if regime=='sharp' else width
            for s in olds:c[tuple(lab(v,t) for v in s)].append(s)
            k=(2*l+1-t if regime=='sharp' else 1+2*((l-t+2*t)//(2*t+1)))
            assert len(c)==k*k
            for cell in c.values():
                assert oracle_cache(d,cell,t,regime);cellcnt+=1
            reps=([0]+list(range(t+1,l+1))+list(range(-l,-t)) if regime=='sharp'
                  else [0]+list(range(t+1,l+1,2*t+1))+list(range(-t-1,-l-1,-(2*t+1))))
            if regime=='sharp':reps+=list(range(1,t+1))
            assert len(reps)==k
            for s,w in combinations(product(reps,repeat=2),2):
                assert not oracle_cache(d,[s,w],t,regime);cliquecnt+=1
        rate=Fraction(sum(abs(mode(s,r))>t for s in olds for r in product((-1,1),repeat=2)),4*len(olds))
        assert rate==Fraction(2*(l-t),2*l+1)
    for h in range(9):
        for t in range(2*h+1):
            xs=list(product(range(-h,h+1),repeat=2))
            pairs=[(x+y,x-y) for x,y in xs]
            sig={(sharp(a,t),sharp(b,t)) for a,b in pairs}
            expected=(h+1)**2+2*((2*h-t+1)**2//4)+max(h-t,0)**2
            assert len(sig)==expected
            assert Fraction(sum(abs(a)>t for a,b in pairs),len(xs))==Fraction((2*h-t)*(2*h-t+1),(2*h+1)**2)
            rawcount+=1
    tt=list(product((-3,-2,2),repeat=2)) # nontrivial large pairs with noise and +/− polarities
    tin={};tc=0
    for t in (0,1,2,3):
        for regime in ('sharp','width'):
            got=tiny_partition(d,tt,t,regime)
            expected=len({(sharp(a,t),sharp(b,t)) for a,b in tt}) if regime=='sharp' else {0:9,1:4,2:4,3:1}[t]
            assert got==expected,(t,regime,got,expected)
            tin[f"{regime}:{t}"]=got;tc+=512
    # Weak anchor A=1/3 at |g|=3 (eta=1) can report analog zero in both
    # worlds despite the *same* strong payload analog numbers.
    weak=[]
    for g,r,e in [(3,(1,-1),-1),(-3,(-1,1),1)]:
        weak.append((tuple(g*i for i in r),Fraction(g,3)+e,score((1,2),r)))
    assert weak[0][:2]==weak[1][:2] and weak[0][2]==-weak[1][2]
    print(json.dumps({"source":"synthetic exact signed calibration",
      "raw_noise_gain_reference_pilot_worlds":n,"distinct_preanchor_analog_pairs":len(d),
      "mode_square_parameter_cases":fcount,"independent_raw_square_cases":rawcount,
      "full_encoder_cells_directly_observed_valid":cellcnt,"packing_pairs_directly_impossible":cliquecnt,
      "arbitrary_old_cell_masks_checked_tiny":tc,"tiny_minimum_messages":tin,
      "weak_pilot_at_touch_same_analog_3_minus3_and_zero_scores":[weak[0][2],weak[1][2]]},sort_keys=True,indent=2))
if __name__=='__main__':main()
