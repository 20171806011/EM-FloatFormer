"""Pure Q12/Q13 release gate for a separately authenticated keyed manifest."""
import argparse,json
from collections import Counter,defaultdict
from fractions import Fraction
from pathlib import Path

def check(manifest,packets,overall="3/4",per_group="1/2"):
    if not manifest or not 0<=Fraction(overall)<=1 or not 0<=Fraction(per_group)<=1:
        raise ValueError("manifest and coverage policy")
    counts=Counter(); per=defaultdict(Counter); issues={}; external_issues={}
    kinds=set(); ext_kinds=set()
    extra=sorted(set(packets)-set(manifest))
    for cid,c in sorted(manifest.items()):
        old,new=c["before"],c["after"]
        if not old or set(old)!=set(new) or not all(isinstance(v,str) for pair in (old,new) for v in pair.values()):
            raise ValueError("invalid trusted key set")
        if not c["group"] or not c["group_kind"]:
            raise ValueError("group identity required")
        kinds.add(c["group_kind"]); group=per[c["group"]]
        ref=c.get("external_after"); ext=c.get("external_kind")
        if (ref is None) != (ext is None):
            raise ValueError("incomplete external target declaration")
        if ref is not None and (not ext or set(ref)!=set(new) or not all(isinstance(v,str) for v in ref.values())):
            raise ValueError("incomplete external target declaration")
        if ext is not None: ext_kinds.add(ext)
        group["intended"]+=1;counts["cases"]+=1
        counts["external_targets"]+=ref is not None
        p=packets.get(cid); error=None; result=None
        if p is None:
            error={"type":"missing_response"}
        elif not isinstance(p,dict):
            error={"type":"invalid_packet"}
        elif p.get("mode")=="abstain" and set(p)=={"mode","reason"} and isinstance(p["reason"],str) and p["reason"]:
            counts["explicit_abstention"]+=1
        elif p.get("mode") not in ("snapshot","delta") or set(p)!={"mode","fields"} or not isinstance(p["fields"],dict):
            error={"type":"invalid_packet"}
        else:
            raw=p["fields"]; keys=set(raw); unknown=keys-set(new)
            missing=(set(new)-keys) if p["mode"]=="snapshot" else set()
            bad={k for k,x in raw.items() if not isinstance(x,str)}
            if missing:
                error={"type":"missing_response","keys":sorted(missing)}
                if unknown:error["unknown_keys"]=sorted(unknown)
                if bad:error["invalid_keys"]=sorted(bad)
            elif unknown or bad:
                error={"type":"invalid_fields","keys":sorted(unknown|bad)}
            else:
                result=dict(old) if p["mode"]=="delta" else {}
                result.update(raw)
                counts["complete_responses"]+=1;group["complete_responses"]+=1
                wrong=sorted(k for k in new if result[k]!=new[k])
                omitted=sorted(k for k in wrong if old[k]!=new[k] and result[k]==old[k])
                unauthorized=sorted(k for k in wrong if old[k]==new[k])
                redundant=sorted(k for k in raw if old[k]==new[k] and raw[k]==old[k]) if p["mode"]=="delta" else []
                if wrong or redundant:
                    error={"type":"detector_state_mismatch","wrong":wrong,"omitted_updates":omitted,
                           "unauthorized_rewrites":unauthorized,"redundant_delta_fields":redundant}
                else:counts["detector_exact"]+=1
        if error:
            issues[cid]=error; counts[error["type"]]+=1
        if ref is not None and result is not None:
            wrong=sorted(k for k in ref if result[k]!=ref[k])
            if wrong: external_issues[cid]=wrong
            else: counts["external_exact"]+=1
    if len(kinds)!=1 or len(ext_kinds)>1:raise ValueError("mixed group or external-truth kinds")
    keys=("cases","complete_responses","explicit_abstention","missing_response","invalid_packet","invalid_fields",
          "detector_state_mismatch","detector_exact","external_targets","external_exact")
    C={k:counts[k] for k in keys}
    overall_ok=Fraction(C["complete_responses"],C["cases"])>=Fraction(overall)
    group_fails=sorted(k for k,v in per.items() if Fraction(v["complete_responses"],v["intended"])<Fraction(per_group))
    blockers=[]
    if extra:blockers.append("unmanifested_case")
    if any(C[k] for k in ("missing_response","invalid_packet","invalid_fields")):blockers.append("response_integrity")
    if C["detector_state_mismatch"]:blockers.append("detector_state")
    if not overall_ok:blockers.append("aggregate_coverage")
    if group_fails:blockers.append("group_coverage")
    truth=[]
    if C["external_targets"]<C["cases"]:truth.append("independent_external_truth_unavailable")
    if external_issues:truth.append("external_truth_mismatch")
    unavailable=C["external_targets"]<C["cases"]
    truth_profile="BLOCKED" if unavailable else ("FAIL" if blockers or truth else "PASS")
    if unavailable:truth_track="BLOCKED"
    elif external_issues:truth_track="FAIL"
    elif not C["complete_responses"]:truth_track="NOT_EVALUATED"
    elif C["complete_responses"]<C["cases"]:truth_track="PASS_ON_REPORTED"
    else:truth_track="PASS"
    return {"counts":C,"group_kind":next(iter(kinds)),"external_kind":next(iter(ext_kinds),None),
            "groups":{k:{"intended":v["intended"],"complete_responses":v["complete_responses"]} for k,v in sorted(per.items())},
            "aggregate_coverage_pass":overall_ok,"group_coverage_below_floor":group_fails,
            "state_release":"FAIL" if blockers else "PASS","state_blockers":blockers,
            "external_truth_track":truth_track,
            "external_release":truth_profile,"external_blockers":truth,
            "unmanifested_cases":extra,"state_issues":issues,"external_wrong_fields":external_issues}

def load_unique(path):
    def unique(items):
        obj=dict(items)
        if len(obj)!=len(items):raise ValueError("duplicate JSON key")
        return obj
    return json.loads(path.read_text(),object_pairs_hook=unique)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("manifest",type=Path,help="Trusted pre/post keyed manifest, not host asserted")
    p.add_argument("packets",type=Path,help="Untrusted host replies or derived packets")
    p.add_argument("--overall",default="3/4");p.add_argument("--per-group",default="1/2")
    p.add_argument("--require",choices=("state","external"),help="CI exit: 0 pass, 1 fail, 2 external evidence blocked")
    a=p.parse_args()
    report=check(load_unique(a.manifest),load_unique(a.packets),a.overall,a.per_group)
    print(json.dumps(report,indent=2,sort_keys=True))
    if a.require:raise SystemExit({"PASS":0,"FAIL":1,"BLOCKED":2}[report[a.require+"_release"]])
