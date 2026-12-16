#!/usr/bin/env python3
"""Read-only evidence preflight, not a runner. All included fixtures are invented."""
import argparse
import hashlib
import types
import itertools
import json
from pathlib import Path
import sys
import unittest

SCORER_GIT_BLOB = "21eba15e542d3c914c33e2833b4e60b6cab747b2"


class Blocked(ValueError):
    pass


def need(ok, message):
    if not ok:
        raise Blocked(message)


def load_guard(path):
    # Only the public exact ef16d659 scorer; never execute arbitrary input code.
    p = Path(path).resolve()
    raw = p.read_bytes()
    tagged = ("blob %d\x00" % len(raw)).encode("ascii") + raw
    need(hashlib.sha1(tagged).hexdigest() == SCORER_GIT_BLOB, "wrong ef16d659 scorer bytes")
    module = types.ModuleType("c5_verified")
    exec(compile(raw,str(p),"exec"),module.__dict__)
    return module


def archive_report(r):
    a=r.get("gate0_text_controls",r.get("gate0",{}))
    b=r.get("gate3_frozen_0p5b_blind",{})
    return {"status":"AGGREGATE_ONLY_NOT_A_REPLAY_RECEIPT",
            "top_level_fields":sorted(r),
            "reported_text_roots":{k:[v.get("strict_free_roots"),v.get("n_independent_roots")]
                                   for k,v in a.items()},
            "reported_host_roots":{k:[v.get("strict_free_roots"),v.get("n_independent_roots")]
                                   for k,v in b.items()},
            "missing_for_original_replay":["paired native raw tape/token/stop",
                 "anonymized complete as-fed envelope and roster receipts","one shared parent KV receipt"],
            "past_power_equality":"reported aggregate only; not full visible envelope independently checked",
            "can_emit_individual_host_scores":False}


def digest(x):
    return hashlib.sha256(x).hexdigest()


def check_ab(records, guard):
    """Evaluate original raw A/B first. Convert only for the pinned semantic scorer."""
    need(bool(records), "no per-question receipts (aggregate only)")
    all_seen={}; rows={}; kv={}; uids=set(); forks=set(); styles={"zs","icl"}; engines=set()
    for r in records:
        keys={"mode","uid","root","arm","wording","truth","ab_to_sign","visible_hex",
              "capture_group","parent_in","parent_out","parent_live","prefill_count",
              "parent_sealed_seq","question_open_seq","branch_prefill_receipt",
              "full_prefix_raw_hex","full_prefix_receipt","fork_id","parent_kv_len",
              "before_suffix_kv_len","token_ids","stop","raw_hex","known_terminator_hex",
              "declared_engine"}
        need(type(r) is dict and set(r)==keys, "incomplete or unknown receipt")
        need(r["mode"] in styles and r["arm"] in {"iq","power"}, "bad arm")
        need(type(r["uid"]) is str and r["uid"] not in uids,"repeated UID")
        uids.add(r["uid"])
        need(type(r["token_ids"]) is list and all(type(i) is int and i>=0 for i in r["token_ids"])
             and type(r["stop"]) is str and bool(r["stop"]), "missing tokens or stop")
        need(all(type(r[k]) is str and r[k] for k in
                 ("capture_group","branch_prefill_receipt","declared_engine","root","fork_id",
                  "full_prefix_receipt")),
             "missing parent/runtime receipt identifier")
        need(r["fork_id"] not in forks,"shared mutable fork identifier")
        forks.add(r["fork_id"])
        engines.add(r["declared_engine"])
        need(len(engines)==1,"multiple runtime contracts in one submitted tape")
        opt=r["ab_to_sign"]
        need(type(opt) is dict and set(opt)=={"A","B"} and set(opt.values())=={"POS","NEG"},
             "missing committed original A/B map")
        bh=r["visible_hex"]
        vis, raw=bytes.fromhex(bh), bytes.fromhex(r["raw_hex"])
        need(bool(vis) and bh==vis.hex(), "empty or noncanonical complete envelope")
        key=(r["declared_engine"],vis)
        if key in all_seen:
            old, omap=all_seen[key]
            need(old==raw, "GLOBAL_REPLAY_CONFLICT_ORIGINAL_AB_RAW")
            need(opt==omap, "same complete identical envelope maps A/B differently")
        all_seen[key]=(raw,opt)
        # Distinct mutable children share exactly one immutable parent for this history.
        par=r["parent_live"]
        need(type(par) is str and len(par)==64 and all(c in "0123456789abcdef" for c in par)
             and r["parent_in"]==par==r["parent_out"], "mutated or missing actual parent")
        need(type(r["prefill_count"]) is int and r["prefill_count"]==1
             and type(r["parent_sealed_seq"]) is int and type(r["question_open_seq"]) is int
             and 0<=r["parent_sealed_seq"]<r["question_open_seq"]
             and type(r["parent_kv_len"]) is int and r["parent_kv_len"]>0
             and r["before_suffix_kv_len"]==r["parent_kv_len"]
             and bytes.fromhex(r["full_prefix_raw_hex"])==raw,
             "no once-only seal-before-question and matched full-prefix raw reply")
        tag=(r["declared_engine"],r["mode"],r["arm"],r["root"],r["truth"])
        parent=(r["parent_live"],r["branch_prefill_receipt"],r["parent_sealed_seq"],r["capture_group"])
        need(kv.setdefault(tag,parent)==parent,"different parent/prefill event within same history")
        # Interpret only the prelocked exact terminal suffix; no rewriting otherwise.
        end=bytes.fromhex(r["known_terminator_hex"])
        surface=raw[:-len(end)] if end and raw.endswith(end) else raw
        letter=surface.strip(b" \t\r\n")
        answer=opt.get(letter.decode("ascii",errors="replace"),"INVALID")
        t,p=rows.setdefault(r["mode"],([],[]))
        t.append(dict(uid=r["uid"],root=r["root"],arm=r["arm"],wording=r["wording"],
                      sign=r["truth"],visible_hex=bh))
        p.append(dict(uid=r["uid"],raw=answer))
    need(set(rows)==styles, "missing ICL or zero-shot complete control")
    # All power pairs, both original raw and actual envelope, pass the shared
    # production guard. Its output is descriptive and n=32 per mode.
    scores={mode:guard.score(t,p) for mode,(t,p) in rows.items()}
    return {"status":"CONDITIONAL_ON_REAL_CUSTODY_AND_RECEIPT_AUTHENTICITY",
            "scores":scores,"one_prefill_external_attestation_required":True}


def d(phi,i,j):
    return (phi[j]-phi[i])%4


def admissible_edges(phi):
    # π and 0 remain distinct controls, neither is a ± quarter turn.
    return {(i,j):d(phi,i,j) for i,j in itertools.permutations(range(3),2)
            if d(phi,i,j) in (1,3)}


def compose(a,b):
    return (a+b)%4


def stft_support(L,r,n=8192,n_valid=8192):
    need(L in (64,256,1024) and 0<=r<8 and 0<=n_valid<=n,"bad STFT geometry")
    h=L//4; T=(n-L)//h+1
    t0=(r*T)//8
    t1=min(T,max(t0+1,((r+1)*T)//8))
    tl0=min(t0,max(0,T-2)); tl1=min(max(tl0+1,t1-1),T-1)
    hi=min(n_valid,h*max(t1-1,tl1)+L)
    lo=min(n_valid,h*min(t0,tl0))
    return {"fft":L,"hop":h,"frames":T,"region":r,"local_support":[lo,hi],
            "effective_full_frontend_support":[0,n_valid],
            "why":"page RMS, spectrum normalization and meta row 91 are not local"}


def parity_guard():
    correct=total=0
    for p in itertools.permutations(range(3)):
        b=sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))%2
        for i,j in itertools.permutations(range(3),2):
            if abs(p[i]-p[j])==1:
                total+=1
                correct+=int((((i-j)%3==1)^bool(b))==(p[i]-p[j]==1))
    answers=list(itertools.product((0,1),repeat=2))
    exact=max(sum(u==a or u==b for u in answers) for a,b in itertools.product(answers,repeat=2))
    per_question=max(sum(max(sum(x==y for x,y in zip(u,a)),
                             sum(x==y for x,y in zip(u,b))) for u in answers)
                     for a,b in itertools.product(answers,repeat=2))
    return dict(weak_permutation_one_bit=[correct,total],
                star_two_answer_single_bit_max_exact=[exact,4],
                star_single_question_single_bit_max=[per_question,8],
                star_roles="fixed shared reference; independent uniform +/- quarter for two leaves")


def geometry_report(phi=(0,1,2)):
    ok=[(a,b,c) for a,b,c in itertools.product(range(4),repeat=3) if compose(a,b)==c]
    quarter_triangle=[(a,b,c) for a,b,c in ok if a in (1,3) and b in (1,3) and c in (1,3)]
    e=admissible_edges(phi); chosen=(0,1)
    changed=list(phi);changed[1]=(changed[1]+2)%4
    sham=list(phi);sham[2]=(sham[2]+2)%4
    return {"phase_difference_triples":len(ok),"all_quarter_triangles":len(quarter_triangle),
            "didactic_quarter_edges_only":[[*k,v] for k,v in e.items()],
            "one_bit_leak_and_star_repair":parity_guard(),
            "selected_edge":[d(phi,*chosen),d(changed,*chosen),d(sham,*chosen)],
            "raw_supports":[[128*k,128*(k+1)] for k in range(64)],
            "spec_supports":[stft_support(L,r) for L in (64,256,1024) for r in range(8)],
            "strict_first_bridge":"raw 64 only, or fixed/zero/masked spec and page-RMS meta row"}


def sealed_trial(arm):
    """Only audit one arm's authentic event receipts, never open bits/keys or IQ."""
    keys={"root","arm","old_capture","old_root","schema","available_handles",
          "released_handles","other_arm_visible","seal","close","authorize","effective_visible_bits",
          "read","results_seq","sandbox_id","complete","old_end","auditor_checked_code"}
    need(type(arm) is dict and set(arm)==keys and arm["complete"] is True,"missing arm receipt")
    name=arm["arm"]
    expected={"AS_R0":("a","s"),"AB_R1":("a","b"),"ABS_R0":("a","b","s")}
    need(name in expected and tuple(arm["schema"])==expected[name],"CODE_SCHEMA")
    need(arm["effective_visible_bits"]==len(expected[name]) and
         arm["available_handles"]==[name+"_sealed"] and
         arm["other_arm_visible"] is False,"CROSS_ARM_ACCESS_OR_BIT_BUDGET")
    code=arm["auditor_checked_code"]
    need(type(code) is int and 0<=code<2**len(expected[name]),"CODE_VALUE")
    need(set(arm["released_handles"])>={"old_handle","old_raw","old_decoder_state"},
         "UNCLOSED_OLD_PATH")
    need(all(type(arm[k]) is str and arm[k] for k in ("root","old_capture","old_root","sandbox_id"))
         and arm["old_root"]==arm["root"],"WRONG_TRIAL")
    a,c,gseq,z=(arm[k] for k in ("seal","close","authorize","results_seq"))
    old_end=arm["old_end"]
    need(all(type(i) is int for i in (old_end,a,c,gseq,z)) and
         0<=old_end<a<=c<gseq<z,"SEAL_BEFORE_TRIGGER")
    v=arm["read"]
    if name!="AB_R1":
        need(v is None,"UNBUDGETED_READ")
    else:
        fields={"request_seq","tx_seq","adc_seq","delivery_seq","root","capture","parent",
                "source","coordinate","bits","nonce","origin_attestation"}
        need(type(v) is dict and set(v)==fields,"MISSING_FRESH_RECEIPT")
        need(v["root"]==arm["root"],"WRONG_TRIAL")
        need(v["capture"]!=arm["old_capture"] and v["parent"]!=arm["old_capture"]
             and v["source"]=="physical_new_adc","ARCHIVE_ACCESS")
        need(type(v["nonce"]) is str and bool(v["nonce"]) and type(v["origin_attestation"]) is str
             and bool(v["origin_attestation"]),"MISSING_TRIGGER_OR_IDENTITY")
        need(v["coordinate"]=="s" and type(v["bits"]) is int and v["bits"]==1,
             "EXTRA_LATE_ACCESS")
        req,tx,adc,deliv=(v[k] for k in ("request_seq","tx_seq","adc_seq","delivery_seq"))
        need(all(type(i) is int for i in (req,tx,adc,deliv)) and
             gseq<=req<tx<adc<=deliv<z,"PRESEAL_ACQUISITION_OR_BAD_ORDER")
    return "STRUCTURE_ONLY_NOT_HARDWARE_CERTIFICATION"


def sealed_panel(rows):
    need(type(rows) is list and bool(rows),"no individual seals")
    roots={}; nonce=set(); captures=set(); old_roots={}
    for r in rows:
        sealed_trial(r)
        need(old_roots.setdefault(r["old_capture"],r["root"])==r["root"],
             "OLD_CAPTURE_REUSED_ACROSS_ROOTS")
        dct=roots.setdefault(r["root"],{})
        need(r["arm"] not in dct,"duplicate arm")
        dct[r["arm"]]=r
        if r["read"] is not None:
            q=r["read"]
            need(q["nonce"] not in nonce and q["capture"] not in captures,
                 "REUSED_NONCE_OR_NEW_CAPTURE")
            nonce.add(q["nonce"]);captures.add(q["capture"])
    for v in roots.values():
        need(set(v)=={"AS_R0","AB_R1","ABS_R0"},"missing paired alternative")
        need(len({r["sandbox_id"] for r in v.values()})==3 and
             len({r["old_capture"] for r in v.values()})==1,"CROSS_ARM_OR_UNPAIRED_ROOT")
        need(max(r["close"] for r in v.values())<v["AB_R1"]["read"]["tx_seq"],
             "LATE_ACQUISITION_BEFORE_ALL_ALTERNATIVES_CLOSED")
    return {"roots":len(roots),"arms":len(rows),"fresh_bits":len(nonce),
            "status":"STRUCTURE_ONLY_NOT_HARDWARE_CERTIFICATION"}


def fixture():
    res=[]
    for i,(a,sc) in enumerate((("AS_R0",["a","s"]),("AB_R1",["a","b"]),("ABS_R0",["a","b","s"]))):
        r=dict(root="toy",arm=a,old_capture="old",old_root="toy",schema=sc,
               available_handles=[a+"_sealed"],released_handles=["old_handle","old_raw","old_decoder_state"],
               other_arm_visible=False,old_end=0,seal=1+i,close=i+4,authorize=8,
               auditor_checked_code=1,effective_visible_bits=len(sc),
               read=None,results_seq=15,sandbox_id=a,complete=True)
        if a=="AB_R1":
            r["read"]=dict(request_seq=8,tx_seq=9,adc_seq=10,delivery_seq=11,root="toy",
                           capture="late",parent="lateTX",source="physical_new_adc",coordinate="s",
                           bits=1,nonce="once",origin_attestation="toy data only")
        res.append(r)
    return res


class Fictional(unittest.TestCase):
    def test_cycles(self):
        z=geometry_report()
        self.assertEqual((z["phase_difference_triples"],z["all_quarter_triangles"]),(16,0))
        self.assertEqual(z["selected_edge"],[1,3,1])
        self.assertEqual(len(z["didactic_quarter_edges_only"]),4)
        par=z["one_bit_leak_and_star_repair"]
        self.assertEqual(par["weak_permutation_one_bit"],[24,24])
        self.assertEqual(par["star_two_answer_single_bit_max_exact"],[2,4])
        self.assertEqual(par["star_single_question_single_bit_max"],[6,8])
        self.assertEqual([stft_support(L,0)["frames"] for L in (64,256,1024)],[509,125,29])
        # Holding the two nonselected actual edges forces the selected edge.
        for a,b,c in itertools.product(range(4),repeat=3):
            if compose(a,b)==c:
                self.assertEqual([d for d in range(4) if compose(d,b)==c],[a])

    def test_arm_guards(self):
        self.assertEqual(sealed_panel(fixture())["fresh_bits"],1)
        for key,bad,why in (("parent","old","ARCHIVE"),("root","other","WRONG_TRIAL"),
                            ("bits",3,"EXTRA"),("tx_seq",2,"PRESEAL")):
            r=fixture(); r[1]["read"][key]=bad
            with self.assertRaisesRegex(Blocked,why):
                sealed_panel(r)
        r=fixture();r[1]["available_handles"]+=["AS_R0_sealed"]
        with self.assertRaisesRegex(Blocked,"CROSS_ARM"):
            sealed_panel(r)
        r=fixture();r[2]["close"]=10;r[2]["authorize"]=12
        with self.assertRaisesRegex(Blocked,"BEFORE_ALL"):
            sealed_panel(r)

    def test_no_raw_receipt(self):
        with self.assertRaisesRegex(Blocked,"aggregate only"):
            check_ab([],None)
        self.assertFalse(archive_report({"gate0":{}})["can_emit_individual_host_scores"])

    def test_ab_adapter_original_bytes_precede_mapping(self):
        # Stub only tests wrapper / A-B plumbing, not the production guard.
        class Plumbing:
            def score(self,t,p):
                return [x["raw"] for x in p]
        def example(mode,uid,answer,vis):
            return dict(mode=mode,uid=uid,root="invented",arm="power",wording=0,truth="POS",
                        ab_to_sign={"A":"POS","B":"NEG"},visible_hex=vis,capture_group="toy",
                        parent_in="a"*64,parent_out="a"*64,parent_live="a"*64,prefill_count=1,
                        parent_sealed_seq=1,question_open_seq=2,branch_prefill_receipt="toy prefill",
                        full_prefix_raw_hex=answer.hex(),full_prefix_receipt="toy replay",
                        fork_id=uid,parent_kv_len=10,before_suffix_kv_len=10,token_ids=[7],
                        stop="toy",raw_hex=answer.hex(),known_terminator_hex="",declared_engine="toy")
        a=example("zs","z",b"A","00")
        b=example("icl","i",b" A","00")
        with self.assertRaisesRegex(Blocked,"GLOBAL_REPLAY_CONFLICT"):
            check_ab([a,b],Plumbing())
        b["visible_hex"]="01"
        self.assertEqual(check_ab([a,b],Plumbing())["scores"],{"zs":["POS"],"icl":["POS"]})
        b["parent_out"]="b"*64
        with self.assertRaisesRegex(Blocked,"parent"):
            check_ab([a,b],Plumbing())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="cmd",required=True)
    for name in ("self-test","geometry"):
        sub.add_parser(name)
    for name in ("archive","seal","native-ab"):
        c=sub.add_parser(name)
        c.add_argument("json")
        if name=="native-ab":
            c.add_argument("--pinned-ef16d659-c5-gate",required=True)
    a=p.parse_args()
    if a.cmd=="self-test":
        unittest.main(argv=[sys.argv[0]],verbosity=2);return
    try:
        if a.cmd=="geometry": ans=geometry_report()
        else:
            j=json.loads(Path(a.json).read_text(encoding="utf-8"))
            if a.cmd=="archive": ans=archive_report(j)
            elif a.cmd=="seal": ans=sealed_panel(j)
            else: ans=check_ab(j,load_guard(a.pinned_ef16d659_c5_gate))
        print(json.dumps(ans,sort_keys=True,indent=2,allow_nan=False))
    except (ValueError,TypeError,KeyError,OSError) as exc:
        print(json.dumps({"status":"BLOCKED","reason":str(exc)}))
        sys.exit(2)


if __name__=="__main__":
    main()
