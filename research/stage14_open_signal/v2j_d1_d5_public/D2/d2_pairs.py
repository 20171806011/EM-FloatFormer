"""Pure aggregate math. x=FP passes, y=BF passes, j=both passes."""
from fractions import Fraction
from math import comb

def bounds(n,x,y):
    if any(type(z) is not int for z in (n,x,y)) or not (n>0 and 0<=x<=n and 0<=y<=n):
        raise ValueError("bad margins")
    lo,hi=max(0,x+y-n),min(x,y)
    return (lo,hi),(abs(x-y),x+y-2*lo,2)

def paired(n,x,y,j):
    (lo,hi),_=bounds(n,x,y)
    if type(j) is not int or not lo<=j<=hi:
        raise ValueError("bad intersection")
    loss,gain=x-j,y-j
    flips=loss+gain
    tail=sum(comb(flips,k) for k in range(min(loss,gain)+1))
    p=min(Fraction(1),Fraction(2*tail,1<<flips)) # p=1 convention if flips=0
    return (j,loss,gain,n-x-y+j),p

def test_bounds():
    from collections import defaultdict
    from itertools import product
    
    checked=0
    for n in range(1,9):
        seen=defaultdict(set)
        for fp,bf in product(range(1<<n),repeat=2):
            x,y=fp.bit_count(),bf.bit_count()
            j=(fp&bf).bit_count()
            f=(fp^bf).bit_count()
            seen[x,y].add((j,f))
            checked+=1
        for (x,y),got in seen.items():
            (lo,hi),(a,b,s)=bounds(n,x,y)
            assert got=={(j,x+y-2*j) for j in range(lo,hi+1)}
            assert {f for j,f in got}==set(range(a,b+1,s))
            for j,f in got:
                (both,loss,gain,neither),p=paired(n,x,y,j)
                assert both+loss+gain+neither==n and loss+gain==f
                assert min(both,loss,gain,neither)>=0
                assert both+loss==x and both+gain==y
                assert 0<p<=1 and (x!=y or p==1)
    assert checked==87380
    assert paired(8,8,0,0)[1]==Fraction(1,128)
    assert paired(10,8,2,1)[1]==Fraction(9,128)
    assert paired(10,2,8,1)[1]==Fraction(9,128)
    assert paired(512,512,512,512)==((512,0,0,0),1)
    bad_cases=[(0,0,0,0), (10,-1,0,0),(10,0,11,0),(10,1.,1,1),(10,1,False,0),
                (512,432,432,351),(512,432,432,433),(512,432,432,352.0),(1,1,1,True)]
    for bad in bad_cases:
        try: paired(*bad)
        except ValueError: continue
        raise AssertionError(bad)
    for tag,x in [('P',432),('ID',512),('H',424)]:
        n=512
        (lo,hi),span=bounds(n,x,x)
        for j in range(lo,hi+1):
            X=set(range(x))
            Y=set(range(j))|set(range(x,2*x-j))
            table,p=paired(n,x,x,j)
            assert (len(X&Y),len(X-Y),len(Y-X),n-len(X|Y))==table
            assert p==1
        print(tag,'intersection=',(lo,hi),'flips (lo,hi,step)=',span,'tables=',hi-lo+1)
    print('mask-pair exhaustive',checked,'bad inputs rejected',len(bad_cases))


import json
from hashlib import sha1
# Use only public decimal aggregates; toy endpoint rule, NOT the real scoring code.
def synthetic(m,x,n=512):
    c=m["mean_abs_center_samples"]
    a=m["mean_abs_halfwidth_samples"]
    s=m["mean_signed_halfwidth_samples"]
    positive=x if x<n else n//2
    h1=(a+s)*n/(2*positive)
    h2=(s-a)*n/(2*(n-positive))
    h=[h1]*positive+[h2]*(n-positive)
    l=[c-v for v in h]
    r=[c+v for v in h]
    # duplicate errors for both members i, i+n, no actual data
    def avg(g): return sum(g(u,v) for u,v in zip(l+l,r+r))/(4*n)
    assert avg(lambda u,v:abs(u+v))==c
    assert avg(lambda u,v:abs(v-u))==a
    assert avg(lambda u,v:v-u)==s
    scores=[max(abs(u),abs(v)) for u,v in zip(l,r)]
    bits=[e<=128 for e in scores]
    assert all(e<21 or e>409 for e in scores)
    assert bits==[True]*x+[False]*(n-x)
    print('toy success max, failure min',float(max(scores[:x])),float(min(scores[x:])) if x<n else 'n/a')
    return bits
def test_moments(raw):
    data=raw.encode()
    assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()=='4d1c55b533a2975ff509e090bb9b0754eb7196d6'
    j=json.loads(raw,parse_float=Fraction)
    count=0
    for cell,w in j["WBL"].items():
        a,b=[w["W_by_precision"][q] for q in ("fp32","bf16")]
        assert a==b
        m1,m2=[j["timing_moments"][cell+'/2241900/'+q] for q in ('fp32','bf16')]
        assert m1!=m2
        print(cell)
        X=synthetic(m1,a)
        Y=synthetic(m2,b)
        (lo,hi),_=bounds(512,a,b)
        for overlap in range(lo,hi+1):
            # permute whole pairs within BF, preserving all BF moments.
            t=a-overlap
            Z=Y[-t:]+Y[:-t]
            assert len(Z)==512
            assert sum(x and z for x,z in zip(X,Z))==overlap
            assert sum(x!=z for x,z in zip(X,Z))==a+b-2*overlap
            count+=1
    print('Aggregate-matching synthetic tables',count)
    assert count==171

# Pinned public aggregate, NOT individual predictions.
SUMMARY = r'''{
  "decision": "NO_GO",
  "classification": "DIAGNOSTIC_HISTORY_ONLY",
  "selected_arm": null,
  "phase3a_admitted": false,
  "gpu_spend_usd": 0,
  "independent_parent_confirmation": false,
  "status": "PARTIAL",
  "native_fits": 1,
  "optimizer_steps": 1280,
  "reused_fits": 0,
  "WBL": {
    "onset_and_offset/full116/phase2_promotion": {
      "W_by_precision": {
        "fp32": 432,
        "bf16": 432
      },
      "B": null,
      "L": null,
      "worst_W": null
    },
    "onset_and_offset/full116/in_dist_same_regime": {
      "W_by_precision": {
        "fp32": 512,
        "bf16": 512
      },
      "B": null,
      "L": null,
      "worst_W": null
    },
    "onset_and_offset/full116/phase2_heldout_tpl": {
      "W_by_precision": {
        "fp32": 424,
        "bf16": 424
      },
      "B": null,
      "L": null,
      "worst_W": null
    }
  },
  "Linux_116_minus_92": null,
  "historical_count_screen_only": null,
  "matched_Windows_tests": null,
  "role_full116_gate": null,
  "mixed_RF": null,
  "frequency_ID_historical_comparator": null,
  "host_gate": null,
  "selected_arm_reason": "NOT_AUTHORIZED",
  "timing_moments": {
    "onset_and_offset/full116/phase2_promotion/2241900/fp32": {
      "mean_abs_center_samples": 13.344511955976486,
      "mean_abs_halfwidth_samples": 61.991573721170425,
      "mean_signed_halfwidth_samples": -61.906379133462906
    },
    "onset_and_offset/full116/phase2_promotion/2241900/bf16": {
      "mean_abs_center_samples": 13.346394687891006,
      "mean_abs_halfwidth_samples": 61.99816486239433,
      "mean_signed_halfwidth_samples": -61.91325268149376
    },
    "onset_and_offset/full116/in_dist_same_regime/2241900/fp32": {
      "mean_abs_center_samples": 10.368542045354843,
      "mean_abs_halfwidth_samples": 9.742426306009293,
      "mean_signed_halfwidth_samples": -0.7206573784351349
    },
    "onset_and_offset/full116/in_dist_same_regime/2241900/bf16": {
      "mean_abs_center_samples": 10.370591044425964,
      "mean_abs_halfwidth_samples": 9.73958534002304,
      "mean_signed_halfwidth_samples": -0.7226852178573608
    },
    "onset_and_offset/full116/phase2_heldout_tpl/2241900/fp32": {
      "mean_abs_center_samples": 10.950851857662201,
      "mean_abs_halfwidth_samples": 85.23244619369507,
      "mean_signed_halfwidth_samples": -85.23244619369507
    },
    "onset_and_offset/full116/phase2_heldout_tpl/2241900/bf16": {
      "mean_abs_center_samples": 10.949305921792984,
      "mean_abs_halfwidth_samples": 85.2350705564022,
      "mean_signed_halfwidth_samples": -85.2350705564022
    }
  },
  "role_FRW": {}
}
'''

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('use default Python, not -O')
    test_bounds()
    test_moments(SUMMARY)
    print('PASS: aggregate math and synthetic witnesses only; no native evaluator.')
