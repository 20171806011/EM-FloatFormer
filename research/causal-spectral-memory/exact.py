"""Repeat exact CPU checks and verify the two serialized controllers."""
from fractions import Fraction as Q
from pathlib import Path
import json
import re
from random import Random

if not __debug__:
    raise RuntimeError("Do not disable checks with -O or PYTHONOPTIMIZE.")

import audit_filter
import audit_modes
import audit_smooth
import audit_stair
import audit_transducer
import mode_controller
import one_bit
import plateau
import closed
import controller
import eight_oracle
import frontier

ROOT = Path(__file__).resolve().parent


def serialize(data):
    return json.dumps(data,sort_keys=True,indent=2)+"\n"


def recorded(name, data):
    if serialize(data).encode() != (ROOT/"records"/name).read_bytes():
        raise ValueError(name+" differs from the computed table")


def lean_rows(data,n):
    src = (ROOT/"Tables.lean").read_text()
    name = {7:"seven",9:"nine"}[n]
    block = src.split("def "+name+" : ",1)[1].split("\n\n",1)[0]
    rows = re.findall(r"(?m)^  \| ([_0-9]+) => ⟨([^⟩]+)⟩$",block)
    assert len(rows)==n
    table = data[str(n)]["tables"]
    assert table["initial"]==0
    for i,((idx,fields),row) in enumerate(zip(rows,table["pre"],strict=True)):
        assert idx==(str(i) if i<n-1 else "_")
        lo,hi,aa,b,den,high,left,right = fields.split(",")
        assert high in {"true","false"}
        assert re.fullmatch(r"-?\d+(?:\*\d+)?",aa)
        a = 1
        for v in aa.split("*"):
            a *= int(v)
        x,y = Q(a,int(den)),Q(int(b),int(den))
        assert [int(lo),int(hi)]==row["range64"]
        assert row["center64"]*2==int(lo)+int(hi)
        assert [str(x),str(y)]==row["w"]
        assert [int(left),int(right)]==row["step"]
        assert x*x+y*y==Q(1049 if high=="true" else 1033,1024)
        for post,z in zip(row["on_receipt"],[-1,1],strict=True):
            assert table["post"][post]==[z,str(x*x+y*y)]
    return len(rows)


def plateau_rows(data,m):
    # Lean stores one start and a sign times a nonzero absolute interval.
    # The independent CPU program constructs both signs as separate rows.
    src = (ROOT/"PlateTable.lean").read_text()
    table = data[str(m)]["controller"]
    name = "arc"+str(m)
    body = src.split("def "+name+" : ",1)[1].split("\n\n",1)[0]
    arcs = re.findall(r"(?m)^  \| ([_0-9]+) => ⟨([^⟩]+)⟩$",body)
    h = (m-1)//2
    assert len(arcs)==h+1
    assert table["initial"]==0
    for i,(idx,fields) in enumerate(arcs):
        assert idx==(str(i) if i<h else "_")
        lo,hi,r,up,same,flip = fields.split(",")
        assert up in {"true","false"}
        l,u,q = int(lo),int(hi),Q(r)
        j,k = int(same),int(flip)
        assert 1<=j<=h and 1<=k<=h
        for sign in ([-1,+1] if i else [+1]):
            row=table["pre"][i if sign>0 else i+h]
            assert sorted([sign*l,sign*u])==row["range128"]
            assert sign*q==Q(row["slope"])
            assert row["step"]==([h+k,j] if sign>0 else [h+j,k])
            assert row["on_receipt"]==[0,2 if up=="true" else 1]
    return m


def eight():
    support = closed.compute()
    raw = eight_oracle.independent()
    assert set(support)==set(raw["immediate"])==set(raw["one_cut"])
    for cap,data in support.items():
        m,n,k = data["widths"]
        assert m==raw["immediate"][cap]
        assert n==raw["one_cut"][cap]
        if Q(cap)==0:
            assert k==raw["exact_profiles"]
        else:
            assert k==min(int(size) for size,hist in raw["oracle_tables"].items()
                          if min(map(Q,hist))<=Q(cap))
        data["cross_check"] = eight_oracle.audit_reach((cap,data))
    assert raw["oracle_tables"]["4"]["1/40"]==18
    return {"support":support,"raw":raw}


def stress():
    rng=Random(732141)
    checked=0
    for _ in range(100):
        theta=Q(rng.randrange(1001),2000)
        b=rng.randrange(1,26)
        M,L=rng.randint(1,70),rng.randint(2,120)
        t=controller.build(theta,M,L,b)
        controller.analyze(t)
        for _ in range(30):
            word=[rng.randrange(2) for _ in range(rng.randrange(30))]
            a,_=controller.evaluate(t,word,rng.choice([-1,1]),rng.choice([0,1]))
            assert sum(Q(v)**2 for v in a)==1
            checked+=1
    for _ in range(22):
        theta=Q(rng.randrange(501),1002)
        one_bit.verify(one_bit.build(theta))
    rejected=0
    for action in (lambda:mode_controller.command(2,"hidden",0,(1,1)),
                   lambda:mode_controller.command(2,"late",0,(1,-1)),
                   lambda:mode_controller.rewrite(2,"early",0,1),
                   lambda:mode_controller.answer(2,"early",0,0,(1,1)),
                   lambda:mode_controller.answer(2,"late",0,0)):
        try:
            action()
        except ValueError:
            rejected+=1
    assert rejected==5
    return {"seed":732141,"unit_vector_lookups":checked,"adaptive_tables":22,
            "configurations":100,"invalid_mode_timings_rejected":rejected}


def check():
    f = frontier.exact()
    x = controller.example()
    recorded("controller.json",x)
    recorded("modes.json",mode_controller.example())
    recorded("one-bit.json",one_bit.build(Q(1,4)))
    p = plateau.check()
    recorded("plateau.json",p)
    recorded("frontier.json",f)
    assert Q(x["bounds"]["rational_table_supremum"])==Q(219982705,35700305035264)
    return {"stress":stress(),
            "one_bit_h_depth_M_longest_run_counts":one_bit.check(),
            "sharp_plateau_edges":p["unresolved_pairs_by_radius_alone"],
            "plateau_lean_rows":[plateau_rows(p,m) for m in (11,13)],
            "controller":x["bounds"],"frontier_lean_rows":[lean_rows(f,n) for n in (7,9)],
            "filter":audit_filter.check(),"eight":eight(),"modes":audit_modes.check(),
            "release_program":audit_transducer.check(),
            "smooth":audit_smooth.check(),"first_pulse":audit_stair.check()}


if __name__=="__main__":
    print(serialize(check()),end="")
