"""Cross-audit of planner outputs. All inputs below are mathematical fixtures."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import json
import exact
import plan

if not __debug__:
    raise SystemExit("Assertions are required")
BASE=Path(__file__).resolve().parent


def fold(raw):
    """Upper triangle coefficients of a symmetric law, in EE EC EF CC CF FF order."""
    return (raw[0],raw[1]+raw[3],raw[2]+raw[6],raw[4],raw[5]+raw[7],raw[8])


def raw_cloud():
    all_rows=set()
    n=0
    for t in exact.trees():
        n+=1
        s,m=zip(*exact.raw_rows(t))
        all_rows.add((fold(s),fold(m)))
    assert n==11666
    return sorted(all_rows)


def check_dual(raw,sol,qs,cap):
    """Only the law mixture, price and claimed value are taken from the planner."""
    if "path" in sol:
        w=sol["support_weight"]
        mu=sol["support_dual"]["expected_cost"]
    else:
        w=sol["vertex_weights"]
        mu=sol["dual"]["expected_cost"]
    assert min(w)>=0 and sum(w)==1 and len(w)==len(qs) and mu>=0
    q=[sum(v*x for v,x in zip(w,col)) for col in zip(*qs)]
    # True-transcript support line, not the LP construction.
    upper=max(sum(q[i]*(F(s[i],4)-mu*F(m[i],2)) for i in range(6)) for s,m in raw)
    assert upper+mu*cap==F(1,2)-sol["unresolved_error"]
    # Independent consistency check for the written call-price formula.
    ee,ec,ef,cc,cf,ff=q
    e,C,f=ee+ec+ef,ec+cc+cf,ef+cf+ff
    g=(C-f)/2
    A,G,B=abs(ec-ef)/2,abs(cc-cf)/2,abs(ff-cf)/2
    D=-mu+max(0,A-e*mu)+max(g,A+G+B-(C+f)*mu)
    R=-mu+max(0,A-e*mu)+max(0,G-C*mu)+max(0,B-f*mu)
    assert max(0,D,R)==upper


def fixtures(rng):
    margins=((1,31,0),(31,1,0),(1,16,15),(6,13,13),(8,21,3),
             (20,8,4),(3,22,7),(4,22,6),(19,12,1),(12,11,9))
    for e,c,f in margins:
        for cap in (F(0),F(1,2),F(1),F(9,8),F(7,5),F(3,2),F(15,8),F(2)):
            for n in (1,4):
                laws=[]
                while len(laws)<n:
                    v=rng.randrange(min(e,c)+1)
                    w=rng.randrange(min(e-v,f)+1)
                    u=rng.randrange(min(f-w,c-v)+1)
                    laws.append(tuple(F(x,32) for x in [e-v-w,v,w,c-v-u,u,f-u-w]))
                yield laws,cap


def check():
    cloud=raw_cloud()
    rng=Random(48205)
    n=max_pivots=0
    for qs,cap in fixtures(rng):
        sol=plan.vertices(qs,cap)
        check_dual(cloud,sol,qs,cap)
        n+=1
        max_pivots=max(max_pivots,sol["pivots"])
    paths=0
    cap_star=F(8243,6300)
    for path in ["rising","falling"]:
        for cap in [F(1)+F(i,16) for i in range(17)]+[
                cap_star,cap_star-F(1,10**8),F(1169,820),F(1079,748)]:
            sol=plan.path(path,cap)
            q=exact.via(sol["least_favorable_parameter"],1 if path=="rising" else -1)
            assert q==sol["support_kernel"]
            check_dual(cloud,sol,[q],cap)
            assert (sol["unresolved_error"]<=F(9,50)) == (path=="rising" and cap>=cap_star)
            paths+=1
    bad=[{"cap":1,"epsilon":0.2,"path":"rising"},
         {"cap":2,"epsilon":"1/4","path":"rising","vertices":[]},
         {"cap":2,"epsilon":"1/4","vertices":[]},
         {"cap":-1,"epsilon":"1/4","path":"falling"},
         {"cap":2,"epsilon":"1/4","vertices":[[0,0,0,0,0,0]]},
         {"cap":2,"epsilon":"1/4","vertices":[["1/2",0,0,"1/2",0,0],["1/4",0,0,"3/4",0,0]]}]
    for item in bad:
        try:
            plan.plan({"profiles":["0","1"],"tasks":[item]})
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")
    data=json.loads((BASE/"example.json").read_text())
    report=plan.plan(data)
    assert report["old_names"]==4 and report["old_bits"]==2 and report["hard_zero_based"]==[1,2]
    vals=[r["ambiguity_certificate"]["unresolved_error"] for r in report["decisions"]]
    assert vals==[F(9,50),F(47,256),F(143,800),F(355,1952)]
    for profile,label in zip(data["profiles"],report["name_by_input_row"]):
        assert profile[1:3] == report["hard_answers_by_name"][label]
    # Identify duplicate hard coordinates correctly: one old bit rather than two.
    data["profiles"]=["".join(h) for h in product("01",repeat=4) if h[1]==h[2]]
    folded=plan.plan(data)
    assert folded["old_bits"]==1
    return {"status":"PASS","raw_trees":11666,"distinct_upper_triangle_pairs":len(cloud),
        "finite_lp_cases":n,"path_lp_cases":paths,"max_finite_pivots":max_pivots,
        "invalid_inputs_rejected":len(bad),"example_errors":vals,
        "example_old_bits":report["old_bits"],"duplicate_hard_tasks_old_bits":folded["old_bits"]}


if __name__=="__main__":
    print(json.dumps(check(),sort_keys=True,indent=2,default=str))
