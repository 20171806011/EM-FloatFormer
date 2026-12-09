#!/usr/bin/env python3
"""Read only pinned public aggregate documents. No output examples or RF."""
import hashlib
import json
from datetime import datetime
from pathlib import Path

base = Path(__file__).resolve().parent
def j(p):
    return json.loads((base / "source" / (p + ".json")).read_text())

pins = {}
for line in (base / "source.sha256").read_text().splitlines():
    h, p = line.split("  ")
    b = (base / p).read_bytes()
    assert hashlib.sha256(b).hexdigest() == h
    pins[p] = len(b)
assert len(pins) == 11
protocol = (base / "source/microbench_protocol.md").read_text()
ledger = j("microbench_summary")
assert ledger["both_launches_lower_total_CPU_Q"] == [2, 4, 8, 32]
assert "engineering" in protocol.lower() and "round-robin" in protocol
manifest = j("native_manifest")
timestamp = datetime.fromisoformat(manifest["created_utc"])
assert timestamp.tzinfo is not None and len(manifest["artifacts"]) == 16
verdict, adjud = j("native_verdict"), j("native_adjudication")
gate = adjud["gate1_blind_adjudication"]
native_burst = verdict["three_independent_verdicts"]["verdict_2_real_sdr_forward_gain"][
    "sub_verdicts"]["ofdm_435_natural"]
assert gate["n"] == 256 and len(gate["all_13_arms_blind"]) == 13
assert native_burst["first_burst_abstain_tti"] == 655
assert adjud["sealed_holdouts_status"]["gate2_causal_multi_query_128"] == "REMAINS_SEALED"
q13 = j("revision_scope")
q13_protocol = (base / "source/revision_protocol.md").read_text()
assert "85 distinct-route paired rows" in q13_protocol and "query updated and unchanged records separately" in q13_protocol
assert {m: v["queries"] for m,v in q13["replays"].items()} == {
    "concurrent_subset": 80, "serial_subset": 80, "serial_repeat": 80}
brams = j("brams_ladder")
assert brams["role_request_counts"] == dict(collision=2, history=16, snapshot=8, supplied=9)
powder = j("powder_aggregate")
powder_counts = [[x["parent_count"], x["suffix_records"]] for x in powder["campaigns"].values()]
assert powder_counts == [[3,140], [10,722]]
assert "not live retake" in powder["scope"]
assert "not a detector trained on radio" in (base / "source/long_cache.md").read_text()
print(json.dumps({
    "result": "BLOCKED_NO_OFFERED_BURST_AND_MATCHED_LATENCY_RECEIPT",
    "scope": "11 commit-pinned, hash-checked public aggregate/protocol texts; not a universal repository absence claim",
    "bytes": sum(pins.values()), "n_public_files": len(pins),
    "evidence": {
        "cpu": {"observed_fixed_query_counts": [1,2,4,8,32], "examined_first_total_cpu_median_win_q": 2,
                "reuse": "fixture-equivalence and fixed round-robin CPU profiles only",
                "not_deployment": "no exogenous arrival process, admission lifetimes or target service clock"},
        "native_stage10": {"gate1_cases": gate["n"], "arms": 13, "public_manifest_items": len(manifest["artifacts"]),
            "manifest_created_utc": manifest["created_utc"], "gate2_status": "REMAINS_SEALED",
            "reuse": "wire/model/operator and scored batch scope",
            "not_deployment": "emission/adjudication timestamp is bundle metadata; cases/ablations are not an offered traffic cohort; RF burst tti=655 is measurement chronology"},
        "q13": {"scripted_episodes": 85, "logit_replay_queries_per_subtest": 80,
                "reuse": "two scripted question roles and reproducibility diagnostics",
                "not_deployment": "named serial/concurrent subsets describe experimental repetitions, not real arrival, retire, preparation or wall clocks"},
        "brams_ladder": {"scripted_requests": sum(brams["role_request_counts"].values()),
                         "reuse": "preregistered controls", "not_deployment": "synthetic role counts do not measure revisits"},
        "powder": {"parents_and_suffix_by_campaign": powder_counts,
                   "reuse": "recorded acquisition order, whole-parent grouping and old-state read budget",
                   "not_deployment": "one issued forecast per target/source under an engineered replay; not user request load or equated Stage 10 decoder"},
        "q5_long_cache": {"reuse": "formal separation of retention/streaming peak",
                          "not_deployment": "numbered synthetic waveform windows are not query arrivals"},
    },
    "minimum_next_receipt": ["scope-locked admitted record lifecycle including zero requests, censoring and warm-in",
                             "same exogenous offered query times and IDs in both arms",
                             "paired correct output, promotion boundary/CPU and offer-to-completion wall clocks",
                             "authenticated target stack/trace binding and actual payload lifetimes"],
    "sealed_data_read": False, "new_host_or_rf_run": False
}, indent=2, sort_keys=True))
