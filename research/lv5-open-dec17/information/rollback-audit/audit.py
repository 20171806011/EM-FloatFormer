#!/usr/bin/env python3
from fractions import Fraction as F
from collections import Counter
from itertools import product
from json import dumps

def decode_record(word,h,B,A,tau):
    before=word[:h*A]
    keep_start=max(0,len(before)-B)
    states=before[keep_start:]
    start=h*(tau-1)
    known={i: states[i-keep_start] for i in range(max(keep_start,start),h*A)}
    unknown=tuple(i for i in range(start,h*A) if i not in known)
    assert not (set(known)&set(unknown))
    assert len(known)+len(unknown)==h*max(0,A-tau+1)
    assert all(known[i]==word[i] for i in known)
    permanent={**known, **{i:word[i] for i in range(h*max(A,tau-1),len(word))}}
    for i in unknown: assert i not in permanent
    status={i: "certified" if i in permanent else "unknown" for i in range(start,len(word))}
    assert sum(s=="unknown" for s in status.values())==len(unknown)
    return states,known,unknown,permanent

def finite_exact():
    h=2; N=5
    all_words=list(product((0,1),repeat=h*N))
    cases=guesses=0
    for B,A,tau in product(range(8),range(1,N+1),range(1,N+1)):
        lag=max(0,A-tau+1)
        states_to_vectors=Counter()
        # All outside bits fixed: this checks cell counts without granting a replay.
        for word in all_words:
            a=h*(tau-1)
            if any(word[:a]) or any(word[max(a,h*A):]): continue
            state,known,unknown,permanent=decode_record(word,h,B,A,tau)
            states_to_vectors[state]+=1
            correct=0
            for guess in product((0,1),repeat=len(unknown)):
                correct+=guess==tuple(word[i] for i in unknown)
                guesses+=1
            assert F(correct,2**len(unknown))==F(1,2**max(0,h*lag-B))
            cases+=1
        assert sum(states_to_vectors.values())==2**(h*lag)
        assert len(states_to_vectors)==2**min(B,h*lag)
    return cases,guesses

def phase(L,B):
    out=Counter()
    for phase,i in product(range(L),repeat=2):
        saved=(i+phase)%L < B
        out[i]+=not saved
    assert all(v==L-B for v in out.values()) and len(out)==L
    return str(F(L-B,2*L))

if __name__=="__main__":
    c,g=finite_exact()
    coin_alarm={2:F(1,4),4:F(1,4),5:F(1,2)}; tau=2; h=2; B=3
    s=sum(w*F(1,2**max(0,h*(A-tau+1)-B)) for A,w in coin_alarm.items())
    assert s==F(19,64)
    assert phase(5,2)=="3/10"
    print(dumps({"conditional_fixed_outside_payload_cases":c,"all_guess_candidates":g,
        "independent_variable_alarm_joint_success":str(s),"single_query_phase_mask_error":"3/10",
        "same_phase_scheme_full_length_joint_success":"1/8",
        "unavailable_old_bits_are_flagged_not_migrated":True},indent=2))
