"""Exact integer arithmetic diagnostics, no dependencies or random sampling."""
from itertools import product
import json

def report_interval(s,t,y,h,B):
    lo=max([-B]+[z-v*w-h for z,v,w in zip(y,s,t)])
    hi=min([ B]+[z-v*w+h for z,v,w in zip(y,s,t)])
    return (lo,hi) if lo<=hi else None

def cutoff_route(n,ask):
    d=n.bit_length()  # least d with n+1<=2^d
    lo=0
    calls=[]
    for j in reversed(range(d)):
        m=lo+(1<<j)
        if m>n:
            yes=True
        else:
            calls.append(m-1)
            yes=ask(m-1)
        if not yes:
            lo=m
    return lo,calls

def main():
    n,h,t,query,B=7,20,21,41,20
    phasepanels=trials=dark_tests=absolute_tests=0
    max_calls=0
    for s in product((-1,1),repeat=n):
        for e in product((-h,0,h),repeat=n):
            b=((-20,0,20)[phasepanels%3])
            y=[t*si+b+di for si,di in zip(s,e)]
            order=sorted(range(n),key=y.__getitem__)
            seq=[s[i] for i in order]
            assert seq==sorted(s)
            def ask(j):
                # The universal one-bit read is separately stress-tested below.
                return seq[j]==1
            k,asked=cutoff_route(n,ask)
            assert k==s.count(-1) and all((j>=k)==(seq[j]==1) for j in range(n))
            max_calls=max(max_calls,len(asked))
            phasepanels+=1
    for signo,e0,e1,b in product((-1,1),range(-20,21),range(-20,21),(-50,-20,0,20,50)):
        y0=signo*query+b+e0
        y1=b+e1
        assert (y0>y1)==(signo>0) and y0!=y1
        dark_tests+=1
    for signo,b,e in product((-1,1),range(-9,10),range(-20,21)):
        assert (signo*(h+9+1)+b+e>0)==(signo>0)
        absolute_tests+=1
    # A single first vector is compatible with all eight cutoffs.
    identical_y=tuple(2*j-6 for j in range(n))
    compatible={}
    for k in range(n+1):
        s=(-1,)*k+(1,)*(n-k)
        r=report_interval(s,(t,)*n,identical_y,h,B)
        assert r is not None
        compatible[k]=r
    # All fixed designs that never cross T at i have this per-shot two-world
    # overlap, including arbitrary signs on other driven channels. Exhaust
    # small integer samples independently by allowed intervals, not Lean code.
    for h0 in (0,1,2,4):
      for B0 in (0,1,3,7):
        T=h0+min(h0,B0)
        for a in product(range(-T-2,T+3),repeat=3):
            for i in range(3):
                if abs(a[i])>T: continue
                mid=tuple(0 if j==i else a[j] for j in range(3))
                s=(1,1,1); q=tuple(-1 if j==i else 1 for j in range(3))
                assert report_interval(s,a,mid,h0,B0) is not None
                assert report_interval(q,a,mid,h0,B0) is not None
                trials+=1
    # Margin is strict; even sorting can fail at t=eta with ties.
    assert all(report_interval(s,(h,)*n,(0,)*n,h,B)
               for s in product((-1,1),repeat=n))
    assert 7*t+3*query==270<7*(2*h)==280
    return dict(first_shot_cartesian_cases=phasepanels,
                max_targeted_followups=max_calls,
                exact_dark_reference_cases=dark_tests,
                exact_absolute_reference_cases=absolute_tests,
                exact_small_fixed_pair_witnesses=trials,
                common_first_vector=identical_y,
                eight_cutoffs_allowed_bias_intervals=compatible,
                eta_ticks=h,first_amplitude_ticks=t,
                followup_amplitude_ticks=query,energy=270,fixed_infimum=280)
if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True,indent=2))
