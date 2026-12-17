#!/usr/bin/env python3
"""Exact law and deterministic/stochastic update checks for the typed fixture."""
from fractions import Fraction as F
from itertools import product

A=((2,10,4),(1,12,1),(1,1,18))
B=((2,4,10),(1,18,1),(1,1,12))
N=4
METRICS=(0,1,2) # field 1, field 2, full packet
ALL=tuple(range(N))
FLIP=((0,0),(1,0),(0,1),None)


def error(u, st, q):
    if FLIP[st] is None:
        return 1
    if q==2:
        return FLIP[u]!=FLIP[st]
    return FLIP[u][q]!=FLIP[st][q]


def score(world_data, policy, q):
    return sum(mass*label_prob*error(u,s,q)
               for row,out in zip(world_data,policy)
               for u,mass in enumerate(row)
               for s,label_prob in enumerate(out))/sum(map(sum,world_data))


def vector(data, policy):
    return tuple(score(w,policy,q) for w in data for q in METRICS)


def lift(policy):
    return tuple(tuple(F(a==j) for a in ALL) for j in policy)


def compress(z):
    return tuple(tuple(row[u]+F(z[0][u],2) for u in range(3)) for row in z[1:])


def world_profile(data,policy,u):
    total=sum(row[u] for row in data)
    return tuple(sum(row[u]*k[s] for row,k in zip(data,policy))/total for s in ALL)


def tv(lhs,rhs):
    return sum(abs(a-b) for a,b in zip(lhs,rhs))/2


def main():
    data=(A,B)
    assert all(tuple(sum(row[u] for row in m) for u in range(3))==(4,23,23) for m in data)
    assert (tuple(map(sum,A)),tuple(map(sum,B)))==((16,14,20),(16,20,14))
    assert all(x>0 for m in data for row in m for x in row)
    old_data=tuple(compress(w) for w in data)
    # Common Markov garbling of Z to Y, + ordinary deterministic old updater.
    Pold=lift((1,2))
    baseline=vector(old_data,Pold)
    assert baseline==(F(11,50),F(11,50),F(13,50))*2
    old_profiles={(g,u):world_profile(w,Pold,u)
                  for g,w in enumerate(old_data) for u in range(3)}

    records={}
    for maps in product(ALL,repeat=3):
        cand=lift(maps)
        vec=vector(data,cand)
        deficiency_det=max(tv(world_profile(w,cand,u),old_profiles[g,u])
                           for g,w in enumerate(data) for u in range(3))
        records[maps]=vec,deficiency_det
    joint_ids=(2,5)
    field_ids=(0,1,3,4)
    opt_joint=min(max(r[i] for i in joint_ids) for r,_ in records.values())
    opt_field=min(max(r[i] for i in field_ids) for r,_ in records.values())
    opt_regret=min(max(v-b for v,b in zip(r,baseline)) for r,_ in records.values())
    assert (opt_joint,opt_field,opt_regret)==(F(16,50),F(13,50),F(4,50))
    assert min(t for _,t in records.values())==F(1,4)
    assert all(any(v>b for v,b in zip(r,baseline)) for r,_ in records.values())

    # Sharp stochastic lower bounds by explicit dual weights over metrics,
    # independently checking all deterministic extreme points.
    assert min((r[2]+r[5])/2 for r,_ in records.values())==F(13,50)
    assert min((2*r[0]+r[3])/3 for r,_ in records.values())==F(11,50)
    assert min((r[1]+2*r[4])/3 for r,_ in records.values())==F(11,50)
    steady=lift((1,2))
    combo=(tuple(F(x,2) for x in (0,1,1,0)),)+steady
    for g,w in enumerate(data):
        for u in range(3):
            assert world_profile(w,combo,u)==old_profiles[g,u]
    assert vector(data,combo)==baseline

    for g,w in enumerate(data):
        oracle_joint=min(score(w,lift(p),2) for p in product(ALL,repeat=3))
        oracle_field=min(max(score(w,lift(p),q) for q in (0,1))
                         for p in product(ALL,repeat=3))
        old_joint=min(score(old_data[g],lift(p),2) for p in product(ALL,repeat=2))
        assert (oracle_joint,oracle_field,old_joint)==(F(10,50),F(9,50),F(13,50))

    blank_mixes = 0
    for a,b,c in product(range(17),repeat=3):
        if a+b+c>16:
            continue
        p=(tuple(F(k,16) for k in (a,b,c,16-a-b-c)),)+steady
        got=vector(data,p)
        if all(v<=l for v,l in zip(got,baseline)):
            assert (a,b,c)==(0,8,8)
        blank_mixes += 1
    print("columns A-field1 A-field2 A-joint B-field1 B-field2 B-joint, denominator 50")
    for a in ALL:
        vals=records[(a,1,2)][0]
        print("blank",a," ".join(str(v*50) for v in vals))
    print("old or fair blank coin"," ".join(str(v*50) for v in baseline))
    print(f"exact worst deterministic (joint, field, relative vector): {opt_joint}, {opt_field}, {opt_regret}")
    print("exact deterministic world-wise semantic TV floor 1/4; randomized floor 0")
    print("known parent worst (joint, field): 1/5, 9/50; same edit truth prior in both parents")
    print(f"64 deterministic policies and {blank_mixes} rational blank mixes checked")
    print("all checks passed; no model, measurements, or empirical Blackwell claim")


if __name__ == "__main__":
    main()
