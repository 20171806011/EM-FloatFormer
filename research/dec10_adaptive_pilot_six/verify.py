"""Exact integer replay. The general continuous exclusion is not a sample claim."""
import itertools
import json

ETA = 100
FOLLOW = 202

def iso(labels, reports, amps):
    lo = max(y-s*t-ETA for y,s,t in zip(reports,labels,amps))
    hi = min(y-s*t+ETA for y,s,t in zip(reports,labels,amps))
    return (lo,hi) if lo<=hi else None

def candidate_list(reports, amps):
    order = sorted(range(6),key=reports.__getitem__)
    ans=[]
    for k in range(7):
        s=[1]*6
        for j in order[:k]: s[j] = -1
        s=tuple(s)
        if iso(s,reports,amps) is not None:
            ans.append(s)
    return ans

def decode(reports,target,amps,maximum_followups):
    ans=candidate_list(reports,amps)
    assert target in ans and len(ans)<=2**maximum_followups
    calls=0
    while len(ans)>1:
        m=len(ans)//2
        pivot=next(j for j in range(6) if ans[m-1][j] != ans[m][j])
        # The physical query's worst-case correctness is verified separately.
        ans=[s for s in ans if s[pivot]==target[pivot]]
        calls+=1
    assert ans==[target] and calls<=maximum_followups
    return calls

def test(amp,groups,bias,maximum_followups):
    trials=0; min_calls=2; max_calls=0; max_candidates=0
    for s in itertools.product((-1,1),repeat=6):
      for e in itertools.product((-100,0,100),repeat=6):
        b=(-103,0,103)[trials%3]
        y=tuple(si*ti+b+ei for si,ti,ei in zip(s,amp,e))
        d=decode(y,s,amp,maximum_followups)
        min_calls=min(min_calls,d)
        max_calls=max(max_calls,d)
        max_candidates=max(max_candidates,len(candidate_list(y,amp)))
        trials+=1
    y=[]
    intended=[]
    for k in range(len(bias)):
        intended.append(tuple(-1 if g<k else 1 for g in groups))
    for j,a in enumerate(amp):
        preds=[s[j]*a+b for s,b in zip(intended,bias)]
        y.append(max(preds)-ETA)
        assert max(preds)-min(preds)<=2*ETA
    cand=candidate_list(y,amp)
    assert cand==intended and len(cand)==2**maximum_followups
    assert min(decode(y,s,amp,maximum_followups) for s in cand)==maximum_followups
    return dict(first_shot_cases=trials,maximum_candidates=max(max_candidates,len(cand)),
                minimum_feedback_count=min_calls,maximum_feedback_count=max(max_calls,maximum_followups),
                maximal_ambiguity_report=y,maximal_ambiguity_biases=bias,
                maximal_ambiguity_candidates=cand,
                first_amplitudes=amp,followup_amplitude=FOLLOW,
                energy_ticks=sum(amp)+maximum_followups*FOLLOW)

def main():
    t0=test((126,126,126,126,126,151),(0,0,1,2,2,1),(-103,-51,51,103),2)
    t1=test((151,151,151,151,151,201),(0,1,1,1,1,1),(-51,51),1)
    probes=0
    for signs,ei,ej in itertools.product((-1,1),range(-100,101),range(-100,101)):
        a=signs*FOLLOW+ei
        b=ej  # arbitrary common zero cancels
        assert a != b and (a>b)==(signs>0)
        probes+=1
    assert t1['energy_ticks']==1158<t0['energy_ticks']==1185<1200
    return dict(two_feedback_protocol=t0,one_feedback_protocol=t1,dark_comparison_cases=probes,
                eta_ticks=ETA,fixed_infimum_ticks=12*ETA)

if __name__ == '__main__':
    print(json.dumps(main(),sort_keys=True,indent=2))
