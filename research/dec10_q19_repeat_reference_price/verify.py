#!/usr/bin/env python3
"""Brute force four-record worlds and actual transcript partitions (no packages)."""
from fractions import Fraction as Q
from itertools import product
import json

WORLDS = tuple(product((0,1),repeat=2))
CODES = tuple(product((0,1),repeat=4))
ACTS = tuple(product((None,0,1),repeat=2))


def splits(worlds, q):
    return len({world[q] for world in worlds}) == 2


def score(cells, first, early):
    # If the carry cell still contains both values, an actual stage-2
    # observation is necessary. A direct physical read is always sufficient.
    return (early,
            sum(len(cell) for cell in cells if splits(cell,first)),
            sum(len(cell) for cell in cells if splits(cell,1-first)))


def atoms(enc, first, act):
    # Run the first-stage offered policy independently on each real world.
    # Posterior atoms contain only the old message and the allowed read reply.
    buckets = {}
    paid=0
    for world,m in zip(WORLDS,enc):
        r=act[m]
        out=world[r] if r is not None else None
        if r is not None:
            paid+=1
        buckets.setdefault((m,out),[]).append(world)
    cells=list(buckets.values())
    if any(splits(cell,first) for cell in cells):
        return None
    return cells,paid


def bucketize(cells, labels):
    result={}
    for cell,label in zip(cells,labels):
        result.setdefault(label,[]).extend(cell)
    return tuple(result.values())


def all_branch(enc, q, capacity):
    outcomes=set()
    update_count=0
    legal=0
    for act in ACTS:
        p=atoms(enc,q,act)
        if p is None:
            continue
        atoms1,paid=p
        legal+=1
        for code in product(range(capacity),repeat=len(atoms1)):
            update_count+=1
            outcomes.add(score(bucketize(atoms1,code),q,paid))
    return outcomes,update_count,legal


def trim(points):
    return sorted(p for p in points if not any(t!=p and all(x<=y for x,y in zip(t,p)) for t in points))


def combine(a,b):
    return tuple(x+y for x,y in zip(a,b))


def v11_formula(e,l,r):
    return min(e/2+(1-r)*l,e/2+l/2,e+r*l)


def v12_formula(e,l,r):
    return min(e/2+(1-r)*l/2,e)


def v21_formula(e,l,r):
    return min(r,1-r)*l


def weigh(c,e,l,r):
    a,s,d=c
    return (a*e+s*r*l+d*(1-r)*l)/8


def actual_event_availability():
    # A controlled stable two-mode fixture needs no natural event label:
    # old state w is encoded in the signs of two orthogonal projections.
    u=(1,1,-1,-1)
    v=(1,-1,1,-1)
    output=[]
    for x,y in WORLDS:
        rf=tuple((-1)**x*i+(-1)**y*j for i,j in zip(u,v))
        projections=tuple(sum(a*b for a,b in zip(rf,q))//4 for q in (u,v))
        got=tuple(int(a<0) for a in projections)
        assert got==(x,y)
        output.append({"typed_projection_signs":list(got), "fixed_fixture_samples":list(rf)})
    return output


def costs_from_each_case(e,l,r,fronts):
    return {size:min(weigh(p,e,l,r) for p in points) for size,points in fronts.items()}


def main():
    all_fronts={}
    outcomes_count={}
    under={}
    for cap in (2,4):
        points=set()
        nupdate=nlegal=0
        groups={}
        for f in CODES:
            a,ua,la=all_branch(f,0,cap)
            b,ub,lb=all_branch(f,1,cap)
            nupdate+=ua+ub
            nlegal+=la+lb
            pts={combine(p,q) for p in a for q in b}
            groups[''.join(map(str,f))]=trim(pts)
            points |= pts
        key=f"1{1 if cap==2 else 2}"
        all_fronts[key]=trim(points)
        outcomes_count[key]={"valid_first_branch_actions":nlegal,
                             "complete_legal_updates":nupdate,
                             "distinct_count_triples":len(points)}
        under[key]=groups
    assert all_fronts["11"]==[(4,0,8),(4,3,7),(4,4,4),(6,7,3),(8,8,0)]
    assert all_fronts["12"]==[(4,0,4),(6,0,2),(8,0,0)]
    points21=set()
    for g0,g1 in product(CODES,repeat=2):
        t0=bucketize([[x] for x in WORLDS],g0)
        t1=bucketize([[x] for x in WORLDS],g1)
        points21.add(combine(score(t0,0,0),score(t1,1,0)))
    all_fronts["21"]=trim(points21)
    assert all_fronts["21"]==[(0,0,8),(0,3,7),(0,4,4),(0,7,3),(0,8,0)]
    all_fronts["22"]=[(0,0,0)]
    examples={}
    grids=0
    for e,l,r in product(
          (Q(0),Q(1,20),Q(1,5),Q(2,5),Q(1,2),Q(1),Q(2)),
          (Q(0),Q(1,5),Q(1,2),Q(1),Q(5)),
          tuple(Q(k,20) for k in range(21))):
        sc=costs_from_each_case(e,l,r,all_fronts)
        assert sc=={"11":v11_formula(e,l,r),"12":v12_formula(e,l,r),
                    "21":v21_formula(e,l,r),"22":Q(0)}
        grids+=1
    for r in (Q(9,20),Q(19,20)):
        e,l=Q(2,5),Q(1)
        sc=costs_from_each_case(e,l,r,all_fronts)
        examples[str(r)]={"min_cost":{k:str(v) for k,v in sc.items()},
                         "carry_gain":str(sc["11"]-sc["12"]),
                         "initial_gain":str(sc["11"]-sc["21"]),
                         "best_one_bit_location":("carry_between_answers" if sc["12"]<sc["21"] else
                                                   "before_first_question")}
    assert examples["9/20"]["carry_gain"] == "3/10"
    assert examples["9/20"]["initial_gain"] == "1/4"
    assert examples["19/20"]["carry_gain"] == "1/40"
    assert examples["19/20"]["initial_gain"] == "1/5"
    one_scores = []
    for f in CODES:
        old_cells = bucketize([[w] for w in WORLDS],f)
        n = sum(sum(len(c) for c in old_cells if splits(c,q)) for q in (0,1))
        one_scores.append(n)
    assert min(one_scores) == 4
    assert tuple(x for x in (sum(Q(1,2)*(r if first==q else 1-r)
                                  for first in (0,1))
                              for q in (0,1) for r in (Q(9,20),Q(19,20)))) == (Q(1,2),)*4
    out={"source_worlds":len(WORLDS),
         "first_cache_maps":len(CODES),
         "branch_policy_counts":outcomes_count,
         "count_triples_e_same_different_out_of_8":all_fronts,
         "orbit_representatives":{key:{f:v[f] for f in ("0000","0001","0011","0101","0110")}
                                  for key,v in under.items()},
         "exact_weight_panels":grids, "paired_workload_examples":examples,
         "single_task_min_read_probability_from_one_old_bit": str(Q(min(one_scores),8)),
         "synthetic_two_mode_implementation":actual_event_availability()}
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
