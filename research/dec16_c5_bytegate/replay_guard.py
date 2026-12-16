#!/usr/bin/env python3
"""Custodian-only C5 lineage preflight and scoring wrapper (stdlib).
No execution of models, no generation or selection of confirmation roots.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys
import unittest

import c5_gate as g

ROOT_FIELDS = ("root", "kind", "origin", "old_f32le_hex", "dependency_ids", "inputs")
ORIGIN_FIELDS = ("namespace", "event", "start", "end")
REVIEW_FIELDS = ("schema", "truth_sha256", "lineage_sha256", "custodian", "reviewer",
                 "runtime_receipt", "design_evidence", "pre_inference_receipt",
                 "complete_visible_capture_attested", "iid_basis_accepted")
HEX = re.compile(r"(?:[0-9a-f]{2})+\Z")
MAX_HEX = 1 << 25


def text_field(v):
    return type(v) is str and bool(v.strip())


def hex_bytes(blob):
    g.require(type(blob) is str and len(blob) <= MAX_HEX and HEX.fullmatch(blob) is not None,
              "invalid canonical byte field")
    return bytes.fromhex(blob)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical_old(blob):
    # Normalize only noise-free encoding differences such as signed zero on
    # the canonical archived PRE-BRANCH source; never use a later model feature.
    raw = hex_bytes(blob)  # keep bytes untouched until parsing
    bad = b"\x00\x00\x00\x80"
    raw = b"".join(b"\x00"*4 if raw[i:i+4]==bad else raw[i:i+4]
                   for i in range(0,len(raw),4))
    return g.pack_iq(g.unpack_iq(raw))


def index_truth(truth, n):
    m = g.index(truth,["uid","root","arm","wording","sign","visible_hex"],"truth")
    by_root = defaultdict(dict)
    grid = {(arm,w,y) for arm in g.ARMS for w in g.WORDS for y in g.SIGNS}
    for u,x in m.items():
        root,k = x["root"],(x["arm"],x["wording"],x["sign"])
        g.require(text_field(root) and type(x["wording"]) is int and k in grid,
                  "invalid roster cell")
        g.require(k not in by_root[root], "repeated roster cell")
        by_root[root][k]=(u,hex_bytes(x["visible_hex"]))
    g.require(len(by_root)==n and all(set(c)==grid for c in by_root.values()),
              "preflight: wrong whole-root roster")
    for cells in by_root.values():
        for w in g.WORDS:
            g.require(cells["power",w,"NEG"][1]==cells["power",w,"POS"][1],
                      "preflight: pure-power twins differ in actual envelope")

    return by_root


def lineage(truth, d, n):
    roots=index_truth(truth,n)
    g.require(g.exact_fields(d,["schema","roots"]) and d["schema"]=="c5-lineage-v1"
              and type(d["roots"]) is list and len(d["roots"])==n,
              "missing or malformed committed lineage")
    seen=set()
    old=defaultdict(list)
    origins=defaultdict(list)
    deps=defaultdict(list)
    # A once-measured/constructed old parent belongs to one root only.
    for rec in d["roots"]:
        g.require(g.exact_fields(rec,ROOT_FIELDS),"unknown/missing lineage fields")
        r,k,o=rec["root"],rec["kind"],rec["origin"]
        g.require(text_field(r) and r in roots and r not in seen and k in ("generator","capture"),
                  "unrecognized/duplicated root provenance")
        seen.add(r)
        g.require(g.exact_fields(o,ORIGIN_FIELDS) and text_field(o["namespace"])
                  and text_field(o["event"]),"unbound origin")
        canon=canonical_old(rec["old_f32le_hex"])
        old[canon].append(r)  # full canonical pre-branch bytes, not a hash proxy
        a,b=o["start"],o["end"]
        if k=="capture":
            g.require(type(a) is int and type(b) is int and 0<=a<b and b-a==len(canon)//8,
                      "invalid original ADC sample interval")
        else:
            g.require(a is None and b is None,"generator origin uses an event, not an ADC interval")
        origins[k,o["namespace"],o["event"]].append((r,a,b))
        ds=rec["dependency_ids"]
        g.require(type(ds) is list and bool(ds) and all(text_field(x) for x in ds)
                  and len(ds)==len(set(ds)),"unknown stochastic lineage")
        for x in ds:
            deps[x].append(r)
        expected={u:digest(raw) for u,raw in roots[r].values()}
        g.require(type(rec["inputs"]) is dict and rec["inputs"]==expected,
                  "roster-to-delivered-envelope map differs from precommit")
    g.require(seen==set(roots),"origin roster mismatch")
    reasons=[]
    if any(len(x)>1 for x in old.values()):
        reasons.append("same_canonical_prebranch_source_across_roots")
    if any(len(x)>1 for x in deps.values()):
        reasons.append("shared_stochastic_dependency_across_roots")
    for (kind,_,_), group in origins.items():
        if len(group)<2:
            continue
        if kind=="generator":
            reasons.append("same_generator_event_across_roots")
        else:
            spans=sorted((a,b) for _,a,b in group)
            if any(b>c for (_,b),(c,_) in zip(spans,spans[1:])):
                reasons.append("overlapping_raw_capture_intervals")
            # Disjoint windows of the same capture are not granted IID by code.
            reasons.append("same_capture_event_across_roots")
    return sorted(set(reasons))


def reviewed(review,tsha,lsha):
    return (g.exact_fields(review,REVIEW_FIELDS) and review["schema"]=="c5-review-v1"
            and review["truth_sha256"]==tsha and review["lineage_sha256"]==lsha
            and bool(g.SHA.fullmatch(tsha)) and bool(g.SHA.fullmatch(lsha))
            and all(text_field(review[k]) for k in ("custodian","reviewer","runtime_receipt",
                      "design_evidence","pre_inference_receipt"))
            and review["custodian"]!=review["reviewer"]
            and review["complete_visible_capture_attested"] is True
            and review["iid_basis_accepted"] is True)


def band(k):
    return "above" if k>=30 else "below" if k<=21 else "unresolved"


def attach_decision(result, reasons, fixture=False):
    result["independence_findings"]=sorted(set(reasons))
    result["iq_one_sided_95_if_iid_each"]=None
    result["engineering_band"]=None
    if result.get("iq_twin_input_collisions",0):
        result["independence_findings"] += ["iq_twin_input_collision_not_source_duplication"]
    if fixture:
        result["status"]="FIXTURE_ONLY_NO_INFERENCE"
    elif result["independence_findings"]:
        result["status"]="DESCRIPTIVE_ONLY_NO_IID_GATE"
    else:
        g.require(result["n_roots"]==32,"unexpected decision denominator")
        k=result["by_arm"]["iq"]["correct_roots"]
        result["status"]="CONDITIONAL_ON_EXTERNAL_IID_REVIEW"
        result["iq_one_sided_95_if_iid_each"]=g.bounds(k,32)
        result["engineering_band"]=band(k)
    return result


def pick_bytes(path, d, role):
    g.require(type(d) is str and g.SHA.fullmatch(d) is not None,"missing "+role+" receipt")
    raw=Path(path).read_bytes()
    g.require(digest(raw)==d,"mismatched "+role+" receipt")
    return raw


def decode_list(raw):
    return [g.strict_json(line) for line in raw.decode("utf-8").splitlines()]


def custody(args,truth):
    if any(getattr(args,k,None) is None for k in ("lineage_json","lineage_sha256",
                                               "review_json","review_sha256")):
        return ["missing_independently_reviewed_prelock"]
    reasons=[]
    try:
        lin=pick_bytes(args.lineage_json,args.lineage_sha256,"prelocked lineage").decode("utf-8")
        d=g.strict_json(lin)
        reasons.extend(lineage(truth,d,32))
        rev=g.strict_json(pick_bytes(args.review_json,args.review_sha256,
                                     "independent review").decode("utf-8"))
        if not reviewed(rev,args.prelocked_truth_sha256,args.lineage_sha256):
            reasons.append("unverified_or_mismatched_external_review")
    except (ValueError,OSError,TypeError,KeyError) as exc:
        detail=str(exc)
        reasons.append("lineage_evidence_error: "+detail[:180])
    return reasons


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="cmd",required=True)
    sub.add_parser("self-test",help="invented developer records only")
    for cmd in ("preflight","score"):
        s=sub.add_parser(cmd)
        s.add_argument("truth_jsonl")
        s.add_argument("--prelocked-truth-sha256",required=True)
        s.add_argument("--lineage-json")
        s.add_argument("--lineage-sha256")
        s.add_argument("--review-json")
        s.add_argument("--review-sha256")
        if cmd=="score":
            s.add_argument("predictions_jsonl")
            s.add_argument("--closed-prediction-sha256",required=True)
    a=p.parse_args()
    if a.cmd=="self-test":
        unittest.main(argv=[sys.argv[0]],verbosity=2)
        return
    try:
        truth=decode_list(pick_bytes(a.truth_jsonl,a.prelocked_truth_sha256,"prelocked truth"))
        roster=index_truth(truth,32)
        reasons=custody(a,truth)
        if a.cmd=="preflight":
            for cells in roster.values():
                if any(cells["iq",w,"NEG"][1]==cells["iq",w,"POS"][1] for w in g.WORDS):
                    reasons.append("iq_twin_input_collision_not_source_duplication")
                    break
            result={"status":"DESCRIPTIVE_ONLY_NO_IID_GATE" if reasons else
                    "CONDITIONAL_ON_EXTERNAL_IID_REVIEW",
                    "n_roots":32,"roster_rows":256,"independence_findings":reasons,
                    "no_model_or_automatic_advancement":True}
        else:
            pred=decode_list(pick_bytes(a.predictions_jsonl,a.closed_prediction_sha256,
                                        "closed predictions"))
            result=attach_decision(g.score(truth,pred),reasons)
        print(json.dumps(result,indent=2,sort_keys=True,allow_nan=False))
    except (ValueError,OSError,TypeError,KeyError) as exc:
        print(json.dumps({"status":"BLOCKED_TECHNICAL","reason":str(exc)[:300]}))
        sys.exit(2)


def fictitious_panel(n):
    """Not data; deliberately repeated visible envelopes with no scientific meaning."""
    truth=[]; preds=[]; rec=[]
    for i in range(n):
        t,p=g.fake_tapes()
        root="fictional-"+str(i)
        for j,(a,b) in enumerate(zip(t,p)):
            a.update(root=root,uid="%032x"%(8*i+j))
            b["uid"]=a["uid"]
        rec.append(dict(root=root,kind="generator",
                        origin=dict(namespace="toy",event="toy-"+str(i),start=None,end=None),
                        dependency_ids=["toy-ancestry-"+str(i)],
                        old_f32le_hex=g.pack_iq([(1.+i,0.)]).hex(),
                        inputs={x["uid"]:digest(bytes.fromhex(x["visible_hex"])) for x in t}))
        truth.extend(t);preds.extend(p)
    return truth,preds,dict(schema="c5-lineage-v1",roots=rec)


class Tests(unittest.TestCase):
    def test_power_repetition_and_replay_across_root_arm_wording(self):
        t,p,d=fictitious_panel(32)
        # All 32 roots share the same visible power bytes with opposite truths.
        # Every row is retained. The raw prediction must be exactly the same.
        r=g.score(t,p)
        self.assertEqual(r["n_roots"],32)
        self.assertEqual(r["by_arm"]["power"]["correct"],64)
        self.assertEqual(r["by_arm"]["power"]["correct_roots"],0)
        self.assertEqual(r["by_arm"]["iq"]["correct_roots"],32)
        self.assertIsNone(r["engineering_band"])
        p[0]["raw"]="POS"
        with self.assertRaisesRegex(g.Blocked,"GLOBAL_REPLAY"):
            g.score(t,p)
        p[0]["raw"]="NEG"
        # Exact same envelope across arm and wording, different merely in raw whitespace.
        t[2]["visible_hex"]="00"
        p[2]["raw"]=" POS"
        with self.assertRaisesRegex(g.Blocked,"GLOBAL_REPLAY"):
            g.score(t,p)
        p[2]["raw"]="POS"
        self.assertEqual(g.score(t,p)["by_arm"]["iq"]["correct_roots"],31)
        t[3]["visible_hex"]="00"
        out=attach_decision(g.score(t,p),[])
        self.assertEqual(out["iq_twin_input_collisions"],1)
        self.assertEqual(out["by_arm"]["iq"]["answers"],128)
        self.assertIsNone(out["engineering_band"])

    def test_fake_root_renaming_and_valid_observation_collisions(self):
        t,p,d=fictitious_panel(32)
        # Ancient faulty inference from distinct IDs/envelopes alone.
        for r in d["roots"][1:]:
            r["old_f32le_hex"]=d["roots"][0]["old_f32le_hex"]
        errors=lineage(t,d,32)
        self.assertIn("same_canonical_prebranch_source_across_roots",errors)
        out=attach_decision(g.score(t,p),errors)
        self.assertEqual(out["n_roots"],32)
        self.assertEqual(out["by_arm"]["iq"]["correct_roots"],32)
        self.assertIsNone(out["iq_one_sided_95_if_iid_each"])
        self.assertIsNone(out["engineering_band"])
        t,p,d=fictitious_panel(32)
        # Unique old sources + all identical quantized visible envelopes.
        # No automatic duplicate source finding. External IID review still needed.
        self.assertEqual(lineage(t,d,32),[])
        no_review=attach_decision(g.score(t,p),["missing_independently_reviewed_prelock"])
        self.assertIsNone(no_review["engineering_band"])
        # Capture lineage or derivation survives rebundling to different bytes.
        for i in (0,1):
            d["roots"][i].update(kind="capture",
                origin=dict(namespace="adc",event="session1",start=0,end=1))
        self.assertIn("overlapping_raw_capture_intervals",lineage(t,d,32))
        d["roots"][2]["dependency_ids"]=d["roots"][1]["dependency_ids"][:]
        self.assertIn("shared_stochastic_dependency_across_roots",lineage(t,d,32))
        d["roots"][3]["inputs"]={}
        with self.assertRaisesRegex(g.Blocked,"map differs"):
            lineage(t,d,32)

    def test_boundaries_and_receipt_semantics(self):
        h="1"*64
        r=dict(schema="c5-review-v1",truth_sha256=h,lineage_sha256=h,
               custodian="fictional keeper",reviewer="fictional reviewer",
               runtime_receipt="fixture",design_evidence="fixture",pre_inference_receipt="fixture",
               complete_visible_capture_attested=True,iid_basis_accepted=True)
        self.assertTrue(reviewed(r,h,h))  # shape, not authentication
        self.assertFalse(reviewed(r,h,"2"*64))
        r["reviewer"]=r["custodian"]
        self.assertFalse(reviewed(r,h,h))
        self.assertEqual([band(i) for i in (21,22,29,30)],
                         ["below","unresolved","unresolved","above"])
        t,p,_=fictitious_panel(32)
        self.assertIsNone(attach_decision(g.score(t,p),[],fixture=True)["engineering_band"])


if __name__=="__main__":
    main()
