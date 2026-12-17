#!/usr/bin/env python3
"""Solely synthetic receipt validation. Never a claim about live traffic."""
from copy import deepcopy
import json
from pathlib import Path
import policy as p


def seal(x):
    x["prospective_lock_sha256"] = p.digest(x["prospective_lock"])
    x["cohort"]["offered_owner_manifest_sha256"] = p.digest(p.inventory_view(x["records"]))
    x["cohort"]["oracle_manifest_sha256"] = p.digest(p.oracle_view(x["records"]))
    return x


def build(overlap=False):
    lock = {
        "arms": list(p.ARMS), "decision_rule": "expand_all_fixed_at_packet_commit",
        "payload_scope":p.UNITS, "stage_budgets_frozen":True, "frozen_at_ns":0,
        "limits":{"max_offers_per_record":2, "max_retained_payload_B":400, "max_offer_wall_ns":12},
        "implementation_sha256":{a:p.digest(a+"-demo") for a in p.ARMS},
    }
    cohort = {
        "clock":p.CLOCK, "admissions":3,"offers":4,"zero_offer_records":1,"parents":["P0","P1"],
        "offered_source_independent_of_implementation":True,
        "start_empty_verified":True,"admission_inventory_complete":True,"tail_observed_complete":True,
        "same_offered_schedule_replayed":True, "separate_oracle":True,
        "admission_start_ns":0,"admission_stop_ns":100,"drained_through_ns":105,
        "runtime_configuration_sha256":p.digest("runtime configuration demo"),
        "source_scope_sha256":p.digest("synthetic demo scope"),
    }
    rows = []
    for i, (t, parent, n) in enumerate(((10,"P0",2),(30 if overlap else 50,"P1",2),(90,"P1",0))):
        r = {"record_id":f"r{i}","parent_id":parent,"wire_sha256":p.digest("wire"+str(i)),
             "admitted_ns":t,"expires_ns":t+(40 if n else 10),"closed_observed":True,
             "offered":[],"runs":{}}
        for j in range(n):
            r["offered"].append({
                "query_id":f"q{j}", "arrived_ns":t+4+16*j, "query_sha256":p.digest([i,j]),
                "oracle_answer_sha256":p.digest(["answer",i,j]),
            })
        for a in p.ARMS:
            is_big = a == "expanded"
            prepare = 3 if is_big else 0
            run = {"prepared_ns":t+prepare,"promotion_cpu_ns":prepare,
                   "implementation_sha256":lock["implementation_sha256"][a],
                   "runtime_configuration_sha256":cohort["runtime_configuration_sha256"],
                   "wire_sha256":r["wire_sha256"],"responses":[]}
            for q in r["offered"]:
                s = q["arrived_ns"]
                run["responses"].append({"query_id":q["query_id"],"query_sha256":q["query_sha256"],
                                         "offered_ns":s,"answer_sha256":q["oracle_answer_sha256"],
                                         "started_ns":s+1,"done_ns":s+(8 if is_big else 12),
                                         "thread_cpu_ns":6 if is_big else 10})
            r["runs"][a] = run
        rows.append(r)
    return seal({"schema":p.VERSION,"kind":"synthetic_rehearsal","cohort":cohort,
                 "prospective_lock":lock,"records":rows})


def main():
    a, b = build(), build(overlap=True)
    good, overlap = p.audit(a), p.audit(b)
    assert good["fixed_policy_panel_checks_pass"]
    assert overlap["panel_failure_reasons"] == ["EXPANDED_EXCEEDS_RETAINED_PAYLOAD_CAP"]
    v, w = good["observed_panel"], overlap["observed_panel"]
    assert v["offer_count_histogram_including_zero"] == w["offer_count_histogram_including_zero"] == {0:1,2:2}
    assert v["total_thread_cpu_ns"] == w["total_thread_cpu_ns"] == {"compact_wire":40,"expanded":33}
    assert v["retained_payload_peak_B"] == {"compact_wire":34,"expanded":258}
    assert w["retained_payload_peak_B"] == {"compact_wire":68,"expanded":516}
    assert not p.audit(a, p.receipt_fingerprint(a))["recommend_expansion"]

    invalid = {}
    for label, edit in (
        ("archive_aggregate", lambda x: x.pop("schema")),
        ("hidden_zero_offer_admission", lambda x: x["records"].pop()),
        ("unknown_warm_in", lambda x: x["cohort"].update(start_empty_verified=False)),
        ("right_censored", lambda x: x["cohort"].update(tail_observed_complete=False)),
        ("answer_defined_offered", lambda x: x["cohort"].update(offered_source_independent_of_implementation=False)),
        ("dropped_offered_reply", lambda x: x["records"][0]["runs"]["expanded"]["responses"].pop()),
        ("same_query_id_different_offer_time", lambda x: x["records"][0]["runs"]["expanded"]["responses"][0].update(offered_ns=15)),
        ("altered_shared_offer", lambda x: x["records"][0]["offered"][0].update(arrived_ns=15)),
        ("different_input_wire", lambda x: x["records"][0]["runs"]["expanded"].update(wire_sha256=p.digest("other wire"))),
        ("different_runtime_config", lambda x: x["records"][0]["runs"]["expanded"].update(runtime_configuration_sha256=p.digest("other runtime"))),
        ("output_difference", lambda x: x["records"][0]["runs"]["expanded"]["responses"][0].update(answer_sha256=p.digest("wrong"))),
        ("uncharged_promotion", lambda x: x["records"][0]["runs"]["expanded"].update(promotion_cpu_ns=0)),
        ("started_before_promotion", lambda x: x["records"][0]["runs"]["expanded"].update(prepared_ns=16)),
        ("promise_not_prefrozen", lambda x: x["prospective_lock"].update(frozen_at_ns=9)),
        ("fake_clock", lambda x: x["cohort"].update(clock="capture TTI index")),
    ):
        z = deepcopy(a)
        edit(z)
        if label == "promise_not_prefrozen":
            seal(z)
        result = p.audit(z)
        assert result["decision"] == "BLOCKED_MISSING_OR_INVALID_RECEIPT", (label,result)
        assert not result["recommend_expansion"]
        invalid[label] = result["reason"]

    scope = deepcopy(a)
    scope["kind"] = "matched_target_service"
    assert p.audit(scope)["decision"] == "BLOCKED_UNATTESTED_TARGET_RECEIPT"
    invalid["synthetic_relabel_without_out_of_band_approval"] = p.audit(scope)["decision"]
    z = deepcopy(a)
    z["prospective_lock"]["limits"]["max_offers_per_record"] = 1
    assert p.audit(seal(z))["panel_failure_reasons"] == ["OFFER_COUNT_OUTSIDE_DECLARED_SCOPE"]
    z = deepcopy(a)
    z["prospective_lock"]["limits"]["max_offer_wall_ns"] = 7
    assert p.audit(seal(z))["panel_failure_reasons"] == ["EXPANDED_MISSES_OFFER_TO_ANSWER_DEADLINE"]

    # Turn in one low-CPU response but expose measured wait for promotion; do
    # not replace arrival→completion by service-only done→started.
    z = deepcopy(a)
    run = z["records"][0]["runs"]["expanded"]
    run["prepared_ns"] = 22
    run["responses"][0].update(started_ns=22,done_ns=28)
    gated = p.audit(z)
    assert gated["observed_panel"]["total_thread_cpu_ns"]["expanded"] == 33
    assert gated["observed_panel"]["max_offer_to_answer_wall_ns"]["expanded"] == 14
    assert gated["panel_failure_reasons"] == ["EXPANDED_MISSES_OFFER_TO_ANSWER_DEADLINE"]

    archive = p.audit(json.loads(Path(__file__).with_name("archive-audit.json").read_text()))
    assert archive["decision"] == "BLOCKED_MISSING_OR_INVALID_RECEIPT"
    print(json.dumps({
        "synthetic_overlap_case":overlap,
        "synthetic_serial_case":good,
        "synthetic_prepare_wait_fails_wall_deadline":gated,
        "fail_closed_invalid_receipts":invalid,
        "blocked_public_archive":archive,
        "all_checks_passed":True,
    },indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
