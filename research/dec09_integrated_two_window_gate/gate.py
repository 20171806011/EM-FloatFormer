#!/usr/bin/env python3
"""Exact two-window evidence gate. Digital simulation only; never releases RF truth."""
from copy import deepcopy
from hashlib import sha256
from itertools import product
import json

SIGN = (-1, 1)
CARRIER = ((1, 0), (0, 1), (-1, 0), (0, -1))
ORTH = ((1, 0), (-1, 0), (1, 0), (-1, 0))
OLD = (1, -1, 1, 1, -1, 1, -1, -1)
REMOTE_OBS = tuple(-a if i in (0, 7) else a for i, a in enumerate(OLD))
KEYS = ("p", "corr_n", "re_conj", "re_prod")
PENDING = "need_same_epoch_signed_pilot"
SCHEMA = "p:3,k:4,u:1,v:1,t:1"
MANIFEST = {
    "kind": "simulation",
    "budget": {"frozen_word_bits": 10, "optional_simulated_symbols_per_trial": 1,
               "hardware_acquisitions": 0, "host_calls": 0},
    "evidence": {
        "p": {"unit": "old_slot_zero_based", "requires": ["old_marker_position"], "pilot_can_revise": False},
        "corr_n": {"unit": "signed_correlation_times_8",
                   "requires": ["raw_mismatch_count", "signed_same_epoch_pilot_if_nonzero"]},
        "re_conj": {"unit": "integer_real_part",
                    "requires": ["u,v,t", "signed_same_epoch_pilot_if_1_plus_vt_nonzero"]},
        "re_prod": {"unit": "integer_real_part",
                    "requires": ["u,v,t", "signed_same_epoch_pilot_if_1_minus_vt_nonzero"]},
    },
    "ordering": ["old_and_remote_data", "seal", "reveal", "optional_simulated_read", "answer"],
    "required_hardware_only": ["independent_signed_truth", "actual_source_to_word_receipt", "actual_acquisition"],
}
RECIPES = [{"id": f"r{i}", "p": 1, "v": v, "t": t, "lam": lam}
           for i, (v, t, lam) in enumerate(product(SIGN, repeat=3))]
RECIPES.append(dict(RECIPES[1], id="r8", p=6))
LOCK = {"schema": SCHEMA, "manifest": MANIFEST, "recipes": RECIPES, "old_bpsk": OLD,
        "remote_observed_bpsk": REMOTE_OBS, "modulation": [CARRIER, ORTH]}


def digest(x):
    return sha256(json.dumps(x, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c)


def wave(z, carrier=CARRIER):
    return tuple(mul(z, q) for q in carrier)


def decode(samples, carrier=CARRIER):
    p = [mul(s, (r[0], -r[1])) for s, r in zip(samples, carrier, strict=True)]
    u, v = (sum(z[j] for z in p) for j in (0, 1))
    assert u % 4 == v % 4 == 0
    return (u//4, v//4)


def data_and_truth(recipe):
    v, t, lam, p = (recipe[k] for k in ("v", "t", "lam", "p"))
    xq, yq = (1, v), (lam, lam*t)
    sent = tuple(lam*z for z in REMOTE_OBS)
    pulse = [tuple((a+c, b+d) for (a,b),(c,d) in
                   zip(wave((8,0)), wave((int(slot==p),0), ORTH), strict=True))
             for slot in range(8)]
    data = {"pulse": pulse, "old": tuple(wave((s,0)) for s in OLD), "old_q": wave(xq),
            "remote": tuple(wave((lam*s,0)) for s in sent),
            "remote_q": wave(mul((lam,0),yq))}
    truth = dict(p=p, corr_n=sum(a*b for a,b in zip(OLD,sent,strict=True)),
                 re_conj=mul(xq,(yq[0],-yq[1]))[0], re_prod=mul(xq,yq)[0])
    return data, truth


def encode(raw):
    present = [i for i,w in enumerate(raw["pulse"]) if decode(w, ORTH)==(1,0)]
    assert len(present)==1
    old,new = ([decode(w)[0] for w in raw[k]] for k in ("old", "remote"))
    a,b = decode(raw["old_q"])
    c,d = decode(raw["remote_q"])
    assert all(s in SIGN for s in (*old,*new,a,b,c,d))
    k = sum(x!=y for x,y in zip(old,new,strict=True))
    word = present[0] | (k<<3) | ((a*c>0)<<7) | ((a*b>0)<<8) | ((c*d>0)<<9)
    return f"{word:010b}"


def unpack(word):
    assert type(word) is str and len(word)==10 and set(word)<={"0","1"}
    z=int(word,2)
    p,k=z&7,(z>>3)&15
    assert k<=8
    return p,k,tuple(1 if z>>i&1 else -1 for i in (7,8,9))


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def schema_seal(seal):
    require(set(seal)=={"word","commit","tick"}, "PRESEAL_FIELD_LEAK")
    require(seal["tick"]==20 and digest(seal["word"])==seal["commit"], "SEAL_MUTATED")
    unpack(seal["word"])


class Trial:
    def __init__(self, recipe):
        self.recipe = recipe
        data, self.truth = data_and_truth(recipe)
        word=encode(data)
        self.receipt={"parent":recipe["id"],"epoch":"same_W1_phase_epoch","chain":"one_digital_chain",
                      "scope":"simulation","data_capture":recipe["id"]+":W1_data"}
        self.seal={"word":word,"commit":digest(word),"tick":20}
        self.timeline = [{"at":10,"op":"data","source":self.receipt["data_capture"],"sha":digest(data)},
                         {"at":20,"op":"seal","sha":self.seal["commit"]}]
        self.query = None
        self.read_receipt = None
        # Raw data is not retained on the business path after sealing.

    def reveal(self):
        schema_seal(self.seal)
        require(self.query is None and self.timeline[-1]["op"]=="seal", "REVEAL_ORDER")
        self.query={"tick":30,"keys":KEYS}
        self.timeline.append({"at":30,"op":"reveal"})

    def read(self, arm):
        require(self.query is not None, "PILOT_BEFORE_REVEAL")
        require(self.read_receipt is None, "READ_BUDGET_EXCEEDED")
        require(arm in ("signed","magnitude"), "INVALID_ARM")
        raw=wave((self.recipe["lam"],0))   # only generated by post-reveal call
        sign=decode(raw)[0]
        read=dict(self.receipt, tick=40, ref=arm, origin="simulation_new",
                  read_id=self.recipe["id"]+":late_pilot", sha=digest(raw),
                  bit=sign if arm=="signed" else abs(sign))
        self.read_receipt=read
        self.timeline.append({"at":40,"op":"simulated_pilot","receipt_sha":digest(read)})
        verify_read(self, read)
        return read

    def view(self, erase=False):
        schema_seal(self.seal)
        require(self.query is not None,"NO_QUERY")
        word=self.seal["word"]
        if erase: word=f"{int(word,2)&~7:010b}"  # diagnostic copy; no test tag in view
        r=self.read_receipt
        if r is not None:
            verify_read(self,r)
        view={"word":word,"query":self.query["keys"],
              "reference":None if r is None else {"kind":r["ref"],"bit":r["bit"]}}
        verify_view(view)
        return view

    def answer(self):
        require(self.timeline[-1]["op"] in ("reveal","simulated_pilot"), "ANSWER_ORDER")
        out=direct(self.view())
        self.timeline.append({"at":50,"op":"answer","sha":digest(out)})
        return out


def verify_read(trial, read):
    require(trial.query is not None and read["tick"]>trial.query["tick"]>trial.seal["tick"],
            "PILOT_BEFORE_REVEAL")
    require(read["scope"]=="simulation" and read["origin"]=="simulation_new"
            and read["read_id"]!=trial.receipt["data_capture"], "PILOT_NOT_NEW")
    require(all(read[k]==trial.receipt[k] for k in ("parent","chain","epoch","scope")),
            "REFERENCE_LINEAGE_MISMATCH")
    require(read["ref"] in ("signed","magnitude"), "INVALID_ARM")
    if read["ref"]=="magnitude":
        require(type(read["bit"]) is int and read["bit"]==1, "MAGNITUDE_LEAK")
    else:
        require(type(read["bit"]) is int and read["bit"]==trial.recipe["lam"],
                "SIMULATION_REFERENCE_TRUTH_MISMATCH")
    require(read["sha"]==digest(wave((trial.recipe["lam"],0))),
            "SIMULATION_CAPTURE_DIGEST_MISMATCH")
    require([x for x in trial.timeline if x["op"]=="simulated_pilot"]==
        [{"at":40,"op":"simulated_pilot","receipt_sha":digest(read)}], "PILOT_EVENT_LINK_MISMATCH")


def verify_view(view):
    require(set(view)=={"word","query","reference"}, "BUSINESS_SIDE_CHANNEL")
    unpack(view["word"])
    require(tuple(view["query"])==KEYS, "QUERY_CONTRACT")
    ref=view["reference"]
    if ref is not None:
        require(set(ref)=={"kind","bit"} and type(ref["bit"]) is int
                and ref["kind"] in ("signed","magnitude") and ref["bit"] in SIGN,
                "REFERENCE_SCHEMA")
        if ref["kind"]=="magnitude": require(ref["bit"]==1,"MAGNITUDE_LEAK")


def direct(view):
    verify_view(view)
    p,k,(u,v,t)=unpack(view["word"])
    ref=view["reference"]
    lam=ref["bit"] if ref and ref["kind"]=="signed" else None
    def corrected(x):
        return x*lam if lam is not None else (0 if x==0 else PENDING)
    return dict(p=p,corr_n=corrected(8-2*k),re_conj=corrected(u*(1+v*t)),
                re_prod=corrected(u*(1-v*t)))


def judge(after, truth, before=None):
    if (type(after) is not dict or set(after)!=set(KEYS)
            or any(type(x) is not int and x!=PENDING for x in after.values())):
        return {"class":"FORMAT_DIAGNOSTIC"}
    if before is None:
        bad=sorted(k for k in KEYS if after[k]!=truth[k])
        return {"class":"READOUT_MISMATCH","keys":bad} if bad else {"class":"PASS"}
    changed=sorted(k for k in KEYS if before[k]!=after[k])
    intended=sorted(k for k in KEYS if before[k]!=truth[k])
    collateral=sorted(set(changed)-set(intended))
    wrong=sorted(k for k in intended if after[k]!=truth[k])
    return {"class":"REVISION_MISMATCH" if (collateral or wrong) else "PASS",
            "collateral":collateral,"missed_or_wrong":wrong,"intended":intended}


def trial_for(recipe, arm=None):
    trial=Trial(recipe)
    trial.reveal()
    if arm is not None: trial.read(arm)
    return trial


def expect(code, action):
    try:
        action()
    except ValueError as e:
        assert str(e)==code, (code,str(e))
        return code
    raise AssertionError(f"Negative control passed: {code}")


def test():
    assert len(RECIPES)==9
    sign=[trial_for(r,"signed") for r in RECIPES]
    mag=[trial_for(r,"magnitude") for r in RECIPES]
    pre=[trial_for(r) for r in RECIPES]
    direct_records=[]
    for i,(g,m,n) in enumerate(zip(sign,mag,pre,strict=True)):
        assert g.timeline[-1]["op"]=="simulated_pilot" and len(g.timeline)==4
        assert g.seal==m.seal==n.seal and g.seal["word"]==encode(data_and_truth(RECIPES[i])[0])
        assert judge(deepcopy(g.truth),g.truth)=={"class":"PASS"} # supplied truth format control
        assert judge(g.answer(),g.truth)=={"class":"PASS"}
        ng=n.answer()
        assert m.answer()==ng and ng["corr_n"]==PENDING
        assert ng["p"]==g.truth["p"]
        for k in ("re_conj","re_prod"):
            assert ng[k]==(0 if g.truth[k]==0 else PENDING)
        old=dict(n.view(),reference={"kind":"signed","bit":1})
        before=direct(old)  # explicit provisional convention; not a verified pilot
        reset=direct(g.view())
        online=direct(g.view())  # no model: canary control uses same exact stateless oracle
        assert online==reset
        j=judge(online,g.truth,before)
        assert j["class"]=="PASS"
        direct_records.append({"recipe":g.recipe["id"],"word":g.seal["word"],
                               "truth":g.truth,"requires_revision":j["intended"]})
    for i in (0,2,4,6):
        assert pre[i].timeline[0]["sha"]==pre[i+1].timeline[0]["sha"]
        assert pre[i].view()==pre[i+1].view() and mag[i].view()==mag[i+1].view()
        assert pre[i].truth["corr_n"]==-pre[i+1].truth["corr_n"]!=0
        assert sign[i].view()!=sign[i+1].view()
    j=1
    assert pre[j].truth["p"]!=pre[8].truth["p"]
    assert sign[j].view()!=sign[8].view() and sign[j].view(True)==sign[8].view(True)
    assert sign[j].seal["word"][0:7]==sign[8].seal["word"][0:7]
    seq=[g.truth["re_conj"] for g in sign[1:8:2]]
    assert seq[0]-seq[1]-seq[2]+seq[3]==4
    clean=sign[0]        # lambda=-1, a nonzero long correction and one invariant zero
    before=direct(dict(pre[0].view(),reference={"kind":"signed","bit":1}))
    bad_content=dict(clean.read_receipt,bit=-clean.read_receipt["bit"])
    x=Trial(RECIPES[0]); x.seal=dict(x.seal,pilot=RECIPES[0]["lam"])
    leaked=pre[0].view()
    leaked["word"]=f"{int(leaked['word'],2)^128:010b}"
    verify_view(leaked)  # valid-width side-channel must be found by the twin check
    negatives={
        "prehidden_ref_in_valid_word":expect("PREFLIGHT_REFERENCE_TWIN_DIVERGED",lambda:
            require(leaked==pre[1].view(),"PREFLIGHT_REFERENCE_TWIN_DIVERGED")),
        "prehidden_ref_field":expect("PRESEAL_FIELD_LEAK",x.reveal),
        "read_before_reveal":expect("PILOT_BEFORE_REVEAL",lambda:Trial(RECIPES[0]).read("signed")),
        "mutated_seal":expect("SEAL_MUTATED",lambda:schema_seal(dict(clean.seal,word="0"*10))),
        "position_hint":expect("BUSINESS_SIDE_CHANNEL",
                               lambda:verify_view(dict(sign[8].view(True),p_debug=6))),
        "wrong_epoch":expect("REFERENCE_LINEAGE_MISMATCH",lambda:verify_read(clean,
                              dict(clean.read_receipt,epoch="other_epoch"))),
        "wrong_parent":expect("REFERENCE_LINEAGE_MISMATCH",lambda:verify_read(clean,
                               dict(clean.read_receipt,parent="other_parent"))),
        "replayed_ref":expect("PILOT_NOT_NEW",lambda:verify_read(clean,
                               dict(clean.read_receipt,origin="archive_replay"))),
        "fabricated_acquisition_id":expect("PILOT_EVENT_LINK_MISMATCH",lambda:verify_read(clean,
                                          dict(clean.read_receipt,read_id="unlinked_new"))),
        "wrong_ref_sign":expect("SIMULATION_REFERENCE_TRUTH_MISMATCH",lambda:verify_read(clean,bad_content)),
        "second_read":expect("READ_BUDGET_EXCEEDED",lambda:clean.read("magnitude")),
        "magnitude_sign_leak":expect("MAGNITUDE_LEAK",lambda:verify_view(
            dict(mag[0].view(),reference={"kind":"magnitude","bit":-1}))),
        "malformed":judge(dict(clean.truth,p=True),clean.truth,before),
        "wrong_arithmetic_not_format":judge(dict(clean.truth,re_conj=0),clean.truth),
        "collateral":judge(dict(clean.truth,p=7,re_prod=1),clean.truth,before),
        "missed":judge(dict(clean.truth,corr_n=before["corr_n"]),clean.truth,before),
    }
    assert negatives["malformed"]=={"class":"FORMAT_DIAGNOSTIC"}
    assert negatives["wrong_arithmetic_not_format"]=={"class":"READOUT_MISMATCH","keys":["re_conj"]}
    assert negatives["collateral"]["collateral"]==["p","re_prod"] and not negatives["collateral"]["missed_or_wrong"]
    assert negatives["missed"]["missed_or_wrong"]==["corr_n"] and not negatives["missed"]["collateral"]
    return {"status":"SIMULATION_GATE_PASS", "recorded_rf_status":"BLOCKED_NO_HARDWARE_RECEIPT",
            "scope":MANIFEST, "plan_sha256":digest(LOCK), "logic_recipes":len(RECIPES),
            "nonindependent_simulation_arms":{"signed":len(sign),"magnitude":len(mag),"no_read":len(pre)},
            "gates":{"location_erased_pair_equal":True,"reference_twins":4,
                     "affine_counter_witness_mixed_difference":4,
                     "reset_and_online_direct_control_agree":True},
            "predicted_exact_digital_records":direct_records,"negative_controls":negatives}


if __name__=="__main__":
    print(json.dumps(test(),sort_keys=True,indent=2))
