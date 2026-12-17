from collections import Counter,defaultdict
from dataclasses import asdict,dataclass
from itertools import product
import json

# The oracle labels are a fixture manifest, independent of both readouts.
TRUTH=(("LEFT","RIGHT","NO_MATCH"),("RIGHT","LEFT","NO_MATCH"))
REFS=("A","B","ABSENT")
KINDS=("raw","selected","native")
ACCESS={"raw":("raw_permutation","late_ref","nuisance"),
        "selected":("sealed_state","late_ref","nuisance"),
        "native":("sealed_state","late_ref","nuisance")}
MAX_CONTACTS=4
MAX_CALLS={k:24 for k in KINDS}
MIN_CONFIRM_ROOTS=2
ABSTAIN="NO_MATCH"

@dataclass(frozen=True)
class Root:
    split:str
    rid:str
    origin:str
    nuisance:int
    eligible:bool

@dataclass(frozen=True)
class Row:
    root:str
    split:str
    origin:str
    nuisance:int
    source_action:int
    reference:str
    reader:str
    fork:str
    parent:str
    snapshot:tuple
    input_context:tuple
    paid_access:tuple
    ordinal:int
    result:str
    truth:str

def roots(scenario):
    r=[Root("development","D0","ORIG0",1,True),
       Root("confirm","C0","ORIG1",0,True),
       Root("confirm","C1","ORIG2",1,True),
       Root("confirm","C2","ORIG3",0,False)]
    if scenario=="root_alias":r[1]=Root("confirm","C0","ORIG0",0,True)
    if scenario=="rare_zero":r=[r[0]]+[Root(z.split,z.rid,z.origin,z.nuisance,False) for z in r[1:]]
    if scenario=="rare_one":r[2]=Root("confirm","C1","ORIG2",1,False)
    if scenario=="rare_nuisance":r[2]=Root("confirm","C1","ORIG2",0,True)
    return r

def raw_view(source):
    return ("A","B") if source==0 else ("B","A")

def encoder(raw,c,erased):
    # The only handed-off state is the specified tuple. No trial IDs.
    return (c,None if erased else raw.index("A")^c)

def raw_read(view,ref,c):
    del c
    return ("LEFT","RIGHT")[view.index(ref)] if ref in view else ABSTAIN

def bypass(e,ref,c):
    del e,c
    return {"A":"LEFT","B":"RIGHT","ABSENT":ABSTAIN}[ref]

def independent(e,ref,c):
    if ref=="ABSENT":return ABSTAIN
    if e[1] is None: return bypass(e,ref,c)
    pos_a=e[1]^c
    return ("LEFT","RIGHT")[pos_a^(ref=="B")]

def build(scenario):
    plan=roots(scenario); seals={}; rows=[]
    erased=scenario=="erasure"
    chosen=bypass if scenario=="weak_reader" else independent
    native=independent if scenario in ("good","rare_zero","rare_one","root_alias") else bypass
    # Held-out design block reverses source order at the other nuisance value.
    for z in plan:
        if not z.eligible: continue
        for src in (0,1):
            seals[(z.rid,src)]=(f"{z.rid}:frozen:{src}",encoder(raw_view(src),z.nuisance,erased))
        for src in ((0,1) if z.nuisance==0 else (1,0)):
            parent,snap=seals[z.rid,src]
            ref_order=REFS if src^z.nuisance==0 else REFS[::-1]
            for ref in ref_order:
                q=REFS.index(ref)
                for reader,fn in zip(KINDS,(raw_read,chosen,native)):
                    outcome=fn(raw_view(src) if reader=="raw" else snap,ref,z.nuisance)
                    if scenario=="bad_raw" and reader=="raw":outcome=ABSTAIN
                    rows.append(Row(z.rid,z.split,z.origin,z.nuisance,src,ref,reader,
                       f"{parent}:{ref}:{reader}:fresh",parent,snap,
                       (z.nuisance,"fixed_timing","fixed_aperture"),ACCESS[reader],
                       len(rows),outcome,TRUTH[src][q]))
    return plan,seals,rows

def ledger(plan,seals,rows):
    ids={r.rid:r for r in plan}
    if len(plan)>MAX_CONTACTS or len(ids)!=len(plan):return "contact_budget_or_id"
    # Independent origins, not displayed pseudonyms, are the repeat unit.
    if len({r.origin for r in plan})!=len(plan):return "reused_origin"
    expected={(z.rid,s,q,k) for z in plan if z.eligible
               for s,q,k in product(range(2),REFS,KINDS)}
    actual={(x.root,x.source_action,x.reference,x.reader) for x in rows}
    if expected!=actual or len(rows)!=len(actual):return "panel_not_exact"
    expected_seals={(z.rid,s) for z in plan if z.eligible for s in range(2)}
    if set(seals)!=expected_seals:return "seal_registry_not_exact"
    if len({x.fork for x in rows})!=len(rows):return "fork_reused"
    calls=Counter(x.reader for x in rows)
    if any(calls[k]>MAX_CALLS[k] for k in KINDS):return "call_budget"
    for i,x in enumerate(rows):
        z=ids[x.root]
        if (x.origin,x.split,x.nuisance)!=(z.origin,z.split,z.nuisance):
            return "root_or_split_mismatch"
        if x.input_context!=(z.nuisance,"fixed_timing","fixed_aperture"):
            return "unmatched_nuisance"
        if x.paid_access!=ACCESS[x.reader]:return "access_violation"
        if (x.parent,x.snapshot)!=seals[x.root,x.source_action]:return "seal_changed"
        if x.truth!=TRUTH[x.source_action][REFS.index(x.reference)]:
            return "truth_mismatch"
        if len(x.paid_access)!=3 or x.ordinal!=i:return "order_or_access"
    for z in plan:
        if not z.eligible:continue
        actual_order=[(x.source_action,x.reference,x.reader) for x in rows if x.root==z.rid]
        order=[]
        for src in ((0,1) if z.nuisance==0 else (1,0)):
            qs=REFS if src^z.nuisance==0 else REFS[::-1]
            order.extend((src,q,k) for q in qs for k in KINDS)
        if actual_order!=order:return "matched_order_mismatch"
    return None

def diagnose(plan,seals,rows):
    bad=ledger(plan,seals,rows)
    if bad:return dict(verdict="LEDGER_REJECT",reason=bad)
    valid_roots=[z.rid for z in plan if z.split=="confirm" and z.eligible]
    charged={"contacts":len(plan),"calls_all":dict(Counter(x.reader for x in rows))}
    if not valid_roots:return dict(verdict="NO_COVERAGE",counts=charged)
    if len(valid_roots)<MIN_CONFIRM_ROOTS:return dict(verdict="INSUFFICIENT_SUPPORT",counts=charged)
    if {z.nuisance for z in plan if z.rid in valid_roots}!={0,1}:
        return dict(verdict="INSUFFICIENT_NUISANCE_COVERAGE",counts=charged)
    X={(x.root,x.source_action,x.reference,x.reader):x for x in rows if x.root in valid_roots}
    metrics={}
    for k in KINDS:
        Q=[x for x in X.values() if x.reader==k]
        def get(r,s,q):
            return X[r,s,q,k].result
        metrics[k]={
          "n":len(Q),"correct":sum(x.result==x.truth for x in Q),
          "absent_true":sum(x.result==ABSTAIN for x in Q if x.reference=="ABSENT"),
          "reference_switches":sum(get(r,s,"A")!=get(r,s,"B") and
                    ABSTAIN not in (get(r,s,"A"),get(r,s,"B"))
                    for r,s in product(valid_roots,range(2))),
          "source_switches":sum(get(r,0,q)!=get(r,1,q) and
                    ABSTAIN not in (get(r,0,q),get(r,1,q))
                    for r,q in product(valid_roots,("A","B")))}
    z=dict(counts=charged,confirm_roots=len(valid_roots),metrics=metrics)
    if metrics["raw"]["correct"]!=metrics["raw"]["n"]:
        return dict(z,verdict="RAW_FEASIBILITY_NOT_SHOWN")
    # Only actual accessible state + late context define the collision cell.
    # Root id, source assignment, reader id and administrative fields are excluded.
    cells=defaultdict(dict)
    for x in X.values():
        if x.reader=="selected":
            cells[x.snapshot,x.input_context,x.reference].setdefault(x.truth,
                                               (x.root,x.source_action,x.reference))
    collision=next((list(y.values()) for y in cells.values() if len(y)>1),None)
    if collision:return dict(z,verdict="RETENTION_COLLISION",witness=collision)
    native_ok=metrics["native"]["correct"]==metrics["native"]["n"]
    chosen_ok=metrics["selected"]["correct"]==metrics["selected"]["n"]
    if native_ok:
        return dict(z,verdict="PANEL_PASS" if chosen_ok else "NATIVE_PASS_CHOSEN_READER_FAILED")
    return dict(z,verdict="NATIVE_USE_FAILURE_ON_PANEL" if chosen_ok else "UNRESOLVED_READOUT")

def replay_strong(rows):
    from dataclasses import replace
    return [replace(x,result=independent(x.snapshot,x.reference,x.nuisance))
       if x.reader=="selected" else x for x in rows]

def main():
    from dataclasses import replace
    fixtures=("good","bypass","erasure","weak_reader","root_alias","rare_zero",
              "rare_one","rare_nuisance","bad_raw")
    result={k:diagnose(*build(k)) for k in fixtures}
    plan,seals,rows=build("weak_reader")
    result["weak_reader_strong_replay"]=diagnose(plan,seals,replay_strong(rows))
    result["weak_reader_strong_replay"]["incremental_selected_replay_calls"]=sum(
        x.reader=="selected" for x in rows)
    plan,seals,rows=build("good")
    result["extra_access"]=diagnose(plan,seals,[replace(rows[0],
                    paid_access=rows[0].paid_access+("other_raw",))]+rows[1:])
    result["altered_seal"]=diagnose(plan,seals,[replace(rows[0],snapshot=(99,99))]+rows[1:])
    result["missing_case"]=diagnose(plan,seals,rows[:-1])
    exchanged=rows[:]
    exchanged[0],exchanged[1]=exchanged[1],exchanged[0]
    exchanged=[replace(x,ordinal=i) for i,x in enumerate(exchanged)]
    result["order_violation"]=diagnose(plan,seals,exchanged)
    expected={
      "good":"PANEL_PASS","bypass":"NATIVE_USE_FAILURE_ON_PANEL",
      "erasure":"RETENTION_COLLISION","weak_reader":"UNRESOLVED_READOUT",
      "root_alias":"LEDGER_REJECT","rare_zero":"NO_COVERAGE",
      "rare_one":"INSUFFICIENT_SUPPORT","rare_nuisance":"INSUFFICIENT_NUISANCE_COVERAGE",
      "bad_raw":"RAW_FEASIBILITY_NOT_SHOWN",
      "weak_reader_strong_replay":"NATIVE_USE_FAILURE_ON_PANEL",
      "extra_access":"LEDGER_REJECT","altered_seal":"LEDGER_REJECT",
      "missing_case":"LEDGER_REJECT","order_violation":"LEDGER_REJECT"}
    assert {k:v["verdict"] for k,v in result.items()}==expected
    assert result["erasure"]["metrics"]==result["weak_reader"]["metrics"]
    assert result["bypass"]["metrics"]["native"]==dict(
          n=12,correct=8,absent_true=4,reference_switches=4,source_switches=0)
    print(json.dumps(result,indent=2))
if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--ledger",metavar="SCENARIO")
    args=parser.parse_args()
    if args.ledger is None:
        main()
    else:
        allowed=("good","bypass","erasure","weak_reader","root_alias","rare_zero",
                 "rare_one","rare_nuisance","bad_raw")
        if args.ledger not in allowed:parser.error("unknown scenario")
        rr,ss,xx=build(args.ledger)
        print(json.dumps(dict(scenario=args.ledger,roots=[asdict(z) for z in rr],
            frozen=[dict(root=k[0],source=k[1],parent=v[0],state=v[1])
                    for k,v in ss.items()],rows=[asdict(z) for z in xx]),indent=2))
