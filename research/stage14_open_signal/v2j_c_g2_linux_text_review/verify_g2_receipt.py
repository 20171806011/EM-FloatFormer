"""Check/redact an authentic-local G2 candidate receipt, not source authentication."""
import argparse
import hashlib
import json
import math
from pathlib import Path

HIST = "ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea"
LINUX = "3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac"
PARENT = "a2b8275261bcd1a21ff82aaa61138845f6618e8a"
FRONT = "8b1cb8135d6eef8a9a2c32ca277d98192559732bfda637e833785b28c8fcf678"
MODES=("full","power_only","metadata_only")
PAGES=(1,4,8,16)


def need(ok,label):
    if not ok:
        raise ValueError(label)


def brief(raw):
    actual=json.loads(raw)
    need(actual["status"]=="LINUX_CPU_DIAGNOSTIC_OBSERVED"
         and actual["reference"]=="C-LINUX-G2-CPU-v1"
         and actual["parent_ref"]==PARENT and actual["stage_C"]=="NOT_EVALUATED"
         and all(actual[k] is False for k in
                 ("model4b_loaded","native_run","gpu","passed_production_binding"))
         and type(actual["cu"]) is type(actual["optimizer_steps"]) is int
         and actual["cu"]==actual["optimizer_steps"]==0, "incorrect evidence scope")
    need(actual["diagnostic_U_sha256"]==LINUX
         and actual["historical_U_sha256"]==HIST and LINUX!=HIST
         and actual["frozen_frontend_parameter_sha256"]==FRONT
         and actual["beta_r"]==0.6570129990577698
         and 0<=actual["orthogonality_max"]<1e-4
         and actual["asset_count"]==2 and actual["pinned_source_files"]==40,
         "precommitted projection or source")
    rows=actual["generation"]
    need(set(rows)==set(MODES),"generation coverage")
    need(all(rows[m]==rows[MODES[0]] for m in MODES),"mode-specific projection surprise")
    for mode in MODES:
        r=rows[mode]
        u=r["u_used_by_g2"]
        need(u==r["u_from_original_function"] and u["shape"]==[2560,192]
             and u["dtype"]=="torch.float32" and u["sha256"]==LINUX,
             "generated U not bound")
    context=actual["integration"]
    need(context["exact_original_binding_helper"]=="e3.frontend.bind_original"
         and context["paired_mode_slots"]==12 and context["parity_measurements"]==24
         and context["bound_signal_calls"]==17
         and context["source_frozen_for_main"] is True
         and context["claimed_historical_equivalence"] is False
         and context["parity_W_calls"]==dict(original_full=4,bound_full=4,cuts=0)
         and context["original_windows_guard_rejections_before"]==
             context["original_windows_guard_rejections_after"]==3
         and context["observed_encoder_calls"]==dict(full=21,power_only=0,metadata_only=0),
         "actual three-mode binding shape or live call count")
    need(context["bypass"]==dict(absent_and_dark_no_encoder=True,
                                 valid_zeros_are_not_bypassed=True),"bypass coverage")
    pages=context["pages"]
    need([r["pages"] for r in pages]==list(PAGES),"page order")
    results=[]
    for p,row in zip(PAGES,pages,strict=True):
        need(row["slots"]==116*p and row["main_encoder_calls"]==1
             and row["full_state_frozen"] is True
             and row["exact_original_parity_modes"]==list(MODES)
             and row["controls"]==dict(full="different",power_only="same",metadata_only="same"),
             "page/controls")
        g=row["W"]
        expect=math.sqrt((12**2+3*8**2+3*24**2)*2560)*p
        need(g["nonzero_elements"]==7*2560 and g["sum"]==108*2560*p
             and g["exact_closed_form_bytes"] is True and math.isfinite(g["l2"])
             and abs(g["l2"]-expect) <= 1e-12*expect,"closed-form W")
        results.append(dict(pages=p, slots=116*p, parity_modes=3,
                            finite_nonzero_w_elements=g["nonzero_elements"],
                            analytical_w_l2=expect, same_mode_controls=True))
    # Preserve old denial fact and any stronger stable fields emitted by the
    # actual process. This verifier does not rerun the historical loader.
    neg=context["negative_cases"]
    need(type(neg) is list and len(set(neg))==len(neg)
         and all(type(k) is str for k in neg),"negative results")
    need(all("old_Windows_U_"+phase+"_"+mode in neg for phase in ("before","after") for mode in MODES)
         and all(k in neg for k in ("bad_u","bad_inner_mode","bad_source_frozen_bit",
                                     "bad_w_bytes","nonfinite_acquired")),"negative scope")
    return dict(scope="AUTHENTIC_LOCAL_G2_LINUX_CPU_DIAGNOSTIC",
                raw_receipt_sha256=hashlib.sha256(raw).hexdigest(),
                historical_U_sha256=HIST,linux_U_sha256=LINUX,
                historical_equivalence=False,production_binding_pass=False,
                projection_trace_reproducible_modes=len(rows),
                frozen_original_asset_count=actual["asset_count"],
                modes=len(MODES),pages=results,paired_original_vs_bound_count=12,
                historical_guard_rejections_before=3,historical_guard_rejections_after=3,
                observed_W_in_parity=dict(original_full=4,bound_full=4,cuts=0),
                negative_cases=neg,unused_host_fixture_report=context["supplementary_thin_host"] is not None,
                real_4b_loaded=False,gpu=False,cu=0,stage_C="NOT_EVALUATED")


if __name__=="__main__":
    main=argparse.ArgumentParser(allow_abbrev=False,description=__doc__)
    main.add_argument("private_receipt",type=Path)
    a=main.parse_args()
    print(json.dumps(brief(a.private_receipt.read_bytes()),sort_keys=True,indent=2))
