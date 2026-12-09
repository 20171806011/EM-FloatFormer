#!/usr/bin/env python3
"""Exact finite witness accessibility checks; no signal/model/net input."""
from itertools import combinations, product
from math import comb
import json


def subsets(n,k):
    return tuple(frozenset(p) for p in combinations(range(n),k))


def report(inactive,p):
    return int(not p.issubset(inactive))


def promised_worlds(n,b):
    return [p for k in range(b,n+1) for p in subsets(n,k)]


def decode_all_but_one(inactive,pools,skipped):
    observed=[v for v in pools if v!=skipped and report(inactive,v)==0]
    return frozenset().union(*observed) if observed else skipped


def robust_word(inactive,pools,reps):
    return tuple(bit for p,count in zip(pools,reps,strict=True) for bit in [report(inactive,p)]*count)


def distance(a,b):
    return sum(x!=y for x,y in zip(a,b,strict=True))


def enum_noiseless():
    decodes,collisions,bound_certificates=0,0,0
    cases=[]
    for n in range(3,8):
        for b in range(2,n):
            pools=subsets(n,b)
            worlds=promised_worlds(n,b)
            for I,skipped in product(worlds,pools):
                assert decode_all_but_one(I,pools,skipped)==I
                decodes+=1
            for skipped_a,skipped_b in combinations(pools,2):
                asks=[p for p in pools if p!=skipped_a and p!=skipped_b]
                assert all(report(skipped_a,p)==report(skipped_b,p)==1 for p in asks)
                assert skipped_a!=skipped_b
                bound_certificates+=1
            all_yes = tuple(1 for _ in pools)
            dense=[I for k in range(b) for I in subsets(n,k)]
            assert all(tuple(report(I,p) for p in pools)==all_yes for I in dense)
            collisions+=len(dense)
            cases.append({"n":n,"b":b,"minimax_noiseless":len(pools)-1})
    return decodes,collisions,bound_certificates,cases


def enum_robust():
    code_distance_checks=0
    flip_decodes=0
    for n in range(3,7):
        for b in range(2,n):
            pools=subsets(n,b)
            worlds=promised_worlds(n,b)
            for e in range(3):
                r=(e,)+(e+1,)*(len(pools)-1)
                costs=sum(r)
                assert costs==len(pools)*(e+1)-1
                codes=[robust_word(I,pools,r) for I in worlds]
                assert len(set(codes))==len(worlds)
                for u,v in combinations(codes,2):
                    assert distance(u,v)>=2*e+1
                    code_distance_checks+=1
                # Exhaustively mutate up to e reply bits on small codebooks.
                if n<=4:
                    for I,w in zip(worlds,codes,strict=True):
                        for m in range(e+1):
                            for err in combinations(range(costs),m):
                                wrong=set(err)
                                obs=tuple(b^(i in wrong) for i,b in enumerate(w))
                                near=[J for J,w2 in zip(worlds,codes,strict=True) if distance(obs,w2)<=e]
                                assert near==[I]
                                flip_decodes+=1
    # Directly enumerate all repetition allocations on toy pool menus.
    allocation_checks=0
    for M in range(2,6):
        for e in range(3):
            minimum=None
            for a in product(range(2*e+2),repeat=M):
                if all(i+j>=2*e+1 for i,j in combinations(a,2)):
                    minimum=min(minimum,sum(a)) if minimum is not None else sum(a)
                allocation_checks+=1
            assert minimum==M*(e+1)-1
    return code_distance_checks,flip_decodes,allocation_checks


def private_mask_check():
    # Abstract possible receiver masks, beyond the size-b interpretation.
    masks=tuple(subsets(3,k) for k in range(4))
    masks=sum(masks,())
    worlds=masks
    checks=0
    for allow in product((0,1),repeat=len(masks)):
        menu=[s for s,ok in zip(masks,allow,strict=True) if ok]
        pattern={tuple(bool(W&s) for s in menu) for W in worlds}
        singletons=all(frozenset((i,)) in menu for i in range(3))
        assert (len(pattern)==len(worlds))==singletons
        checks+=1
    return checks


def dummy_check():
    failures=0
    successes=0
    for n in range(3,8):
        for b in range(2,n):
            for d in range(b-1):  # d<=b-2
                t=n+d
                packet=subsets(t,b)
                all_active=frozenset()
                one_inactive=frozenset([0])
                dummy=frozenset(range(n,t))
                assert all(report(all_active|dummy,p)==report(one_inactive|dummy,p)==1 for p in packet)
                failures+=len(packet)
            dummy=frozenset(range(n,n+b-1))
            for I in (v for k in range(n+1) for v in subsets(n,k)):
                got=frozenset(j for j in range(n) if report(I|dummy,dummy|{j})==0)
                assert got==I
                successes+=1
    return failures,successes


if __name__=="__main__":
    decode,alias,lb,small=enum_noiseless()
    pairs,flips,allocation=enum_robust()
    masked=private_mask_check()
    dummybad,dummygood=dummy_check()
    n,b,e=12,3,1
    M=comb(n,b)
    pools=subsets(n,b)
    assert len(pools)==M and decode_all_but_one(pools[0],pools,pools[0])==pools[0]
    assert decode_all_but_one(frozenset(range(7)),pools,pools[0])==frozenset(range(7))
    promised_count=sum(comb(n,i) for i in range(b,n+1))
    assert promised_count>2**(n-1)
    print(json.dumps({
        "scope":"exact finite one-bit pool oracle, not physical receiver measurement",
        "noiseless_decodes_after_skip_cases":decode,
        "dense_alias_worlds":alias,
        "all_positive_two_unasked_pool_certificates":lb,
        "unrestricted_three_witness_mask_menus":masked,
        "robust_pair_distances_checked":pairs,
        "adversarial_flip_decodes":flips,
        "small_nonadaptive_repetition_allocations":allocation,
        "dummy_impossibility_packets_checked":dummybad,
        "dummy_recovery_worlds":dummygood,
        "small_noiseless_minimax":small,
        "example": {
            "real_slots":n,"mandatory_distinct_slots":b,
            "promised_at_least_b_inactive_families":promised_count,
            "noiseless_adaptive_minimax":M-1,
            "one_wrong_report_nonadaptive_optimum":M*(e+1)-1,
            "one_wrong_report_adaptive_lower_only":(M-1)*(e+1),
            "same_promised_family_with_authenticated_neutral_slots_noiseless_optimum":n,
            "minimum_authentic_neutral_slots_for_unrestricted_noiseless_recovery":b-1,
        }
    },indent=2,sort_keys=True))
