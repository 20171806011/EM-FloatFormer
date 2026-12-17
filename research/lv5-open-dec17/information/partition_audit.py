#!/usr/bin/env python3
"""Exact small hidden-partition checks and seeded occupancy witness."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,permutations,product
from math import comb,exp,floor,log
from random import Random
import json

def check(a,*why):
    if not a:raise AssertionError(why)

def canonical_partition(b):
    return tuple(sorted(tuple(sorted(g)) for g in b))

def partitions(k,q):
    def gen(U):
        if not U:
            yield ()
        else:
            a=min(U)
            for tail in combinations(sorted(U-{a}),q-1):
                G=(a,*tail)
                for p in gen(U-set(G)):
                    yield (G,*p)
    yield from gen(set(range(k)))

def planted(q):
    return tuple(tuple(g*q+i for i in range(q)) for g in range(q))

def transversals(p):
    return {tuple(sorted(F)) for F in product(*p)}

def verify_partitions(q,max_m):
    k=q*q;P=list(partitions(k,q));true=planted(q)
    ti=P.index(true)
    check(len(P)==(3 if q==2 else 280))
    good={F for F in transversals(true)}
    G=[transversals(p) for p in P]
    mask={F:sum(1<<i for i,v in enumerate(G) if F in v) for F in good}
    states={(1<<len(P))-1:1}; sums=[]
    for m in range(max_m+1):
        comp=Counter()
        for s,n in states.items():
            check(s>>ti&1)
            comp[s.bit_count()]+=n
        den=len(good)**m
        unique=Fraction(comp[1],den)
        if q==2:
            check(unique==(0 if not m else 1-Fraction(2,2**m)))
        sums.append({"m":m,"unique_probability":str(unique),"histogram":dict(sorted(comp.items())),
                     "unique_candidate_subsets":len(states),"sample_sequence_count":den})
        if m==max_m:break
        nxt=defaultdict(int)
        for s,n in states.items():
            for F in good:nxt[s&mask[F]]+=n
        states=nxt
    diff_masks=[mask[F] for F in [tuple(g*q+a for g in range(q)) for a in range(q)]]
    l=(1<<len(P))-1
    for s in diff_masks:l&=s
    check(l.bit_count()==(2 if q==2 else 36))
    mincommon=len(good);common_pairs=0
    for i,a in enumerate(G):
        for b in G[i+1:]:
            n=len(a&b)
            check(n>0)
            mincommon=min(mincommon,n);common_pairs+=1
    if q==3:
        l=(1<<len(P))-1
        for F in [tuple((a,3+b,6+(a+b)%3)) for a,b in product(range(3),repeat=2)]:
            l&=mask[F]
        check(l==(1<<ti))
    # Check exact late-support freedom for several observed histories.
    histories=[[],[tuple(g*q for g in range(q))],
                 [tuple(g*q for g in range(q)),tuple(g*q+1 for g in range(q))]]
    closure=[]
    for hist in histories:
        l=(1<<len(P))-1
        for F in hist:l&=mask[F]
        U=set(range(k))-{u for F in hist for u in F}
        v=[next((u for u in group if u in U),group[0]) for group in true]
        fixed=set(v)-U
        d=q-len(fixed)
        poss=set.union(*(G[i] for i in range(len(P)) if l>>i&1))
        n=0
        for S in combinations(sorted(U),d):
            F=tuple(sorted(fixed|set(S)))
            check(F in poss,q,hist,F)
            n+=1
        closure.append({"calibrations":len(hist),"unseen":len(U),"replaceable_erasures":d,"checked_sets":n})
    return {"q":q,"partitions":len(P),"true_transversals":len(good),
            "sample_counts":sums,"common_late_transversal_pairs":common_pairs,
            "smallest_common_transversal_count":mincommon,
            "disjoint_samples_compatible_count":(2 if q==2 else 36),
            "closure_examples":closure}

def overlaps():
    mats=0; pmn=None; worst=None
    row=[(a,b,3-a-b) for a in range(4) for b in range(4-a)]
    per=list(permutations(range(3)))
    for A in product(row,repeat=3):
        if any(sum(A[i][j] for i in range(3))!=3 for j in range(3)):continue
        d=9-max(sum(A[i][p[i]] for i in range(3)) for p in per)
        p=Fraction(sum(A[0][u]*A[1][v]*A[2][w] for u,v,w in per),27)
        count=sum(A[0][u]*A[1][v]*A[2][w] for u,v,w in product(range(3),repeat=3)
                  if len({u,v,w})==3)
        check(p==Fraction(count,27))
        empty=[Fraction((3-A[0][j])*(3-A[1][j])*(3-A[2][j]),27) for j in range(3)]
        pbound=(1-empty[0])*(1-empty[1])*(1-empty[2])
        check(p<=pbound and float(p)<=exp(-d/24)+1e-12 and sum(empty)>=Fraction(d,24),A,p,d)
        if d:
            c=-log(float(p))*3/d
            pmn=c if pmn is None else min(pmn,c)
            worst=float(p) if worst is None else max(worst,float(p))
        mats+=1
    return {"overlap_matrices":mats,"smallest_observed_exp_constant":pmn,
            "largest_passive_collision_nontrivial":worst}

def coupling():
    q=3; W=sorted(transversals(planted(q)));cases=outcomes=0;max_points_changed=0
    for a in range(q*q):
        g=a//q
        for b in (False,True):
            allowed=[u for u in planted(q)[g] if (u==a)==b]
            counts=defaultdict(Fraction)
            for F in W:
                old=F[g]
                choices=[old] if old in allowed else allowed
                for z in choices:
                    G=F[:g]+(z,)+F[g+1:]
                    check((a in G)==b and len(set(F)-set(G))<=1)
                    counts[G]+=Fraction(1,len(W)*len(choices))
                    max_points_changed=max(max_points_changed,len(set(F)-set(G)))
                    outcomes+=1
            subset={F for F in W if (a in F)==b}
            check(set(counts)==subset and set(counts.values())=={Fraction(1,len(subset))})
            cases+=1
    return {"conditional_laws":cases,"coupled_atoms":outcomes,"different_group_choices_at_most":max_points_changed}

def closure_q4():
    q=4;k=16;true=planted(q);obs=tuple(g*q for g in range(q))
    U=set(range(k))-set(obs)
    old=tuple(g*q+1 for g in range(q))
    n=0
    for S in combinations(sorted(U),q):
        mapping=dict(zip(old,S))
        mapping.update(zip(sorted(U-set(old)),sorted(U-set(S))))
        p=[tuple(mapping.get(x,x) for x in G) for G in true]
        check(all(len(set(g)&set(obs))==1 and len(set(g)&set(S))==1 for g in p))
        check(len(set(x for g in p for x in g))==k)
        n+=1
    L=sum(comb(len(U),j) for j in range(q//2+1))
    check(L==79 and (L-1).bit_length()==7 and n==495)
    return {"unseen_tracks":len(U),"extension_constructions":n,"packing_ball":L,"bits_lower":7}

def zero_codec():
    q=3;P=planted(q);n=0
    # Treat the membership metadata as explicitly supplied after sealing.
    for x in range(1<<(q*q)):
        state=[sum(x>>i&1 for i in G)%2 for G in P]
        for F in transversals(P):
            for i in F:
                g=i//q
                live=[j for j in P[g] if j!=i]
                check(len(live)==q-1 and not set(live)&set(F))
                ans=state[g]^(sum(x>>j&1 for j in live)%2)
                check(ans==(x>>i&1));n+=1
    return {"target_recoveries":n,"stored_bits":q,"paid_live_bits":q-1}

def occupancy_panel():
    pan=[]
    for q in (32,64,128):
        for a in (0.4,0.7):
            m=floor(a*q*log(q))
            mu=q*(1-1/q)**m
            for seed in range(4):
                rng=Random(5_000_000+q*100+round(a*10)*10+seed)
                ref_seen=set();act_seen=set()
                for step in range(m):
                    ref=[rng.randrange(q)+j*q for j in range(q)]
                    force=next((u for u in range(q*q) if u not in act_seen),0)
                    active=ref[:];active[force//q]=force
                    check(sum(a!=b for a,b in zip(ref,active))<=1)
                    ref_seen.update(ref);act_seen.update(active)
                U0=set(range(q*q))-ref_seen
                U1=set(range(q*q))-act_seen
                z=[sum(i//q==g for i in U0) for g in range(q)]
                h=sum(any(i//q==g for i in U1) for g in range(q))
                # Check pathwise guaranteed counts using measured passive group counts.
                mes=[i for i in z if i>=mu/2]
                h_low=max(0,len(mes)-floor(2*m/mu))
                check(len(U0)-len(U1)<=m and len(U0-U1)<=m and h>=h_low)
                L=sum(comb(len(U1),j) for j in range(h//2+1))
                pan.append({"q":q,"a":a,"seed":seed,"paid":m,"passive_unvisited":len(U0),
                            "active_unseen":len(U1),"actual_uncertain_groups":h,
                            "pathwise_min_groups":h_low,"late_memory_lower_bits":(L-1).bit_length()})
    return pan

if __name__=='__main__':
    print(json.dumps({"small":[verify_partitions(2,6),verify_partitions(3,4)],
       "permanent_checks":overlaps(),"screen_coupling":coupling(),"q4_closure":closure_q4(),
       "explicit_code":zero_codec(),"occupancy_panel":occupancy_panel()},indent=2,sort_keys=True))

