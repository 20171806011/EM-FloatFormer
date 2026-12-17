#!/usr/bin/env python3
"""Scope-limited Q19 closed-burst deployment gate; no hardware or traffic I/O."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
import re
from pathlib import Path

ARMS = "compact_wire", "expanded"
SIZE = {"compact_wire":34, "expanded":258}
VERSION = "emff.q19.closed-burst.v1"
UNITS = "retained-packet-payload-only"
CLOCK = "monotonic-ns-relative-to-replay-origin"
DIGEST = re.compile(r"^[0-9a-f]{64}$")
ID = re.compile(r"^[A-Za-z0-9_.-]{1,100}$")

class Invalid(ValueError):
    pass

def must(ok, msg):
    if not ok:
        raise Invalid(msg)

def integer(x, name):
    must(type(x) is int and x >= 0, "invalid " + name)
    return x

def hash_ok(x):
    return isinstance(x, str) and bool(DIGEST.fullmatch(x)) and x != "0"*64

def identify(x):
    return isinstance(x, str) and bool(ID.fullmatch(x))

def json_bytes(x):
    return json.dumps(x, sort_keys=True, separators=(",",":"), ensure_ascii=True).encode("ascii")

def digest(x):
    return hashlib.sha256(json_bytes(x)).hexdigest()

def receipt_fingerprint(x):
    return digest(x)

def inventory_view(rows):
    return [{k:r[k] for k in ("record_id", "parent_id", "wire_sha256", "admitted_ns",
                              "expires_ns", "closed_observed")} |
             {"offered":[{k:q[k] for k in ("query_id", "arrived_ns", "query_sha256")}
                         for q in r["offered"]]} for r in rows]

def oracle_view(rows):
    return [{"record_id":r["record_id"], "wire_sha256":r["wire_sha256"],
             "answers":[{k:q[k] for k in ("query_id", "query_sha256", "oracle_answer_sha256")}
                        for q in r["offered"]]} for r in rows]

def no_duplicate_json(pairs):
    out = {}
    for k, v in pairs:
        must(k not in out, "duplicate JSON field: " + k)
        out[k] = v
    return out

def event_peak(events):
    # Intervals are [start,end): batched net deltas at same timestamp, never
    # a phantom double occupancy at a replacement or expiry/new admission.
    now = highest = 0
    for _, net in sorted(events.items()):
        now += net
        must(now >= 0, "negative occupancy")
        highest = max(highest, now)
    must(now == 0, "unclosed occupancy")
    return highest

def interval(events, start, end, size):
    if start < end:
        events[start] += size
        events[end] -= size

def joined(responses, where):
    out = {}
    must(isinstance(responses, list), "responses not list: " + where)
    for one in responses:
        ident = one["query_id"]
        must(identify(ident) and ident not in out, "duplicate/invalid offered key: " + where)
        out[ident] = one
    return out

def p95(vals):
    # Empirical nearest rank only; no population or per-parent inference.
    return sorted(vals)[(95*len(vals) + 99)//100-1]

def audit(x, approved=None):
    try:
        return _audit(x, approved)
    except (Invalid, KeyError, TypeError, AttributeError, IndexError) as e:
        return {"decision":"BLOCKED_MISSING_OR_INVALID_RECEIPT", "reason":str(e),
                "recommend_expansion":False}

def _audit(x, approved):
    must(x["schema"] == VERSION, "not a closed-burst receipt")
    kind = x["kind"]
    must(kind in ("synthetic_rehearsal", "matched_target_service"), "inadmissible source type")
    lock, cohort = x["prospective_lock"], x["cohort"]
    must(x["prospective_lock_sha256"] == digest(lock), "lock digest mismatch")
    must(lock["arms"] == list(ARMS), "unknown or selective treatment arms")
    must(lock["decision_rule"] == "expand_all_fixed_at_packet_commit", "retrospective routing forbidden")
    must(lock["payload_scope"] == UNITS and cohort["clock"] == CLOCK, "unsupported accounting or clock")
    must(cohort["offered_source_independent_of_implementation"] is True,
         "response-derived or endogenous offered workload")
    must(cohort["start_empty_verified"] is True, "unmeasured warm-in")
    must(cohort["admission_inventory_complete"] is True and cohort["tail_observed_complete"] is True,
         "missing or right-censored lifetimes")
    must(cohort["same_offered_schedule_replayed"] is True, "not matched offer schedule")
    must(cohort["separate_oracle"] is True, "candidate text cannot self-certify correctness")
    hashes = [cohort[k] for k in ("offered_owner_manifest_sha256", "oracle_manifest_sha256",
                                  "runtime_configuration_sha256", "source_scope_sha256")]
    must(all(map(hash_ok, hashes)) and len(set(hashes)) == len(hashes), "invalid or aliased receipt origins")
    implementations = lock["implementation_sha256"]
    must(set(implementations) == set(ARMS) and all(map(hash_ok, implementations.values()))
         and len(set(implementations.values())) == 2, "unidentified or identical implementations")
    must(lock["stage_budgets_frozen"] is True, "limits were not frozen")
    start, stop, drain = [integer(cohort[k], k) for k in
                          ("admission_start_ns", "admission_stop_ns", "drained_through_ns")]
    must(integer(lock["frozen_at_ns"], "policy freeze") <= start < stop <= drain,
         "policy not frozen before scope or invalid monitoring interval")
    limits = lock["limits"]
    qcap, mcap, wallcap = [integer(limits[k], k) for k in
                           ("max_offers_per_record", "max_retained_payload_B", "max_offer_wall_ns")]
    must(qcap > 0 and mcap >= 34 and wallcap > 0, "degenerate declared limits")

    rows = x["records"]
    must(isinstance(rows, list) and len(rows) == integer(cohort["admissions"], "admissions") > 0,
         "missing admitted records")
    must(cohort["offered_owner_manifest_sha256"] == digest(inventory_view(rows)),
         "offered owner inventory digest mismatch")
    must(cohort["oracle_manifest_sha256"] == digest(oracle_view(rows)),
         "independent oracle manifest digest mismatch")
    hits, events, wall, cpu = Counter(), {a:defaultdict(int) for a in ARMS}, {a:[] for a in ARMS}, Counter()
    promotion_cpu, comparison, used = Counter(), Counter(), set()
    parent_stats = {}
    for r in rows:
        key, parent = r["record_id"], r["parent_id"]
        must(identify(key) and identify(parent) and key not in used, "bad/duplicate record lineage")
        used.add(key)
        must(hash_ok(r["wire_sha256"]), "unidentified input packet hash")
        lo = integer(r["admitted_ns"], "admission")
        hi = integer(r["expires_ns"], "expiry")
        must(start <= lo < stop and lo < hi <= drain and r["closed_observed"] is True,
             "record not in complete offered/retired cohort")
        offers = joined(r["offered"], "offered")
        hits[len(offers)] += 1
        p = parent_stats.setdefault(parent, dict(admitted=0, zero_offer=0, query_offers=0,
                                                 compact_cpu_ns=0, expanded_cpu_ns=0))
        p["admitted"] += 1
        p["zero_offer"] += not bool(offers)
        p["query_offers"] += len(offers)
        for offer in offers.values():
            must(lo <= integer(offer["arrived_ns"], "query arrival") < hi, "query outside retention")
            must(hash_ok(offer["query_sha256"]) and hash_ok(offer["oracle_answer_sha256"]),
                 "unidentified query or oracle")
        must(set(r["runs"]) == set(ARMS), "missing alternative measurement")
        matched_wall = {}
        for a in ARMS:
            run = r["runs"][a]
            must(run["implementation_sha256"] == implementations[a] and
                 run["runtime_configuration_sha256"] == cohort["runtime_configuration_sha256"]
                 and run["wire_sha256"] == r["wire_sha256"],
                 "not comparable target path")
            ready, prep = [integer(run[k], k) for k in ("prepared_ns", "promotion_cpu_ns")]
            must(lo <= ready < hi and prep <= ready-lo and
                 ((a == "compact_wire" and ready == lo and prep == 0)
                  or (a == "expanded" and ready > lo and prep > 0)),
                 "missing or inconsistent preparation charge")
            interval(events[a], lo, ready, 34)
            interval(events[a], ready, hi, SIZE[a])
            cpu[a] += prep
            promotion_cpu[a] += prep
            per_rec_cpu = prep
            rr = joined(run["responses"], a)
            must(rr.keys() == offers.keys(), "not exactly all offered query responses")
            delays = {}
            for k, resp in rr.items():
                q = offers[k]
                must(resp["query_sha256"] == q["query_sha256"], "different query")
                must(integer(resp["offered_ns"], "arm offer echo") == q["arrived_ns"],
                     "different offered clock boundary")
                started, done, spent = [integer(resp[f], f) for f in
                                        ("started_ns", "done_ns", "thread_cpu_ns")]
                must(max(q["arrived_ns"], ready) <= started < done <= hi and 0 < spent <= done-started,
                     "impossible completion, hidden preparation or unmatched clock")
                must(resp["answer_sha256"] == q["oracle_answer_sha256"], "output not same canonical oracle answer")
                wall[a].append(done-q["arrived_ns"])
                delays[k] = done-q["arrived_ns"]
                cpu[a] += spent
                per_rec_cpu += spent
            p["compact_cpu_ns" if a == "compact_wire" else "expanded_cpu_ns"] += per_rec_cpu
            matched_wall[a] = delays
        for query in offers:
            delta = matched_wall["expanded"][query]-matched_wall["compact_wire"][query]
            comparison["expanded_faster" if delta<0 else "expanded_slower" if delta>0 else "tie"] += 1

    n = len(wall["compact_wire"])
    must(n == len(wall["expanded"]) == integer(cohort["offers"], "offered count") > 0,
         "missing offered count or no offered queries; do not infer benefit")
    must(integer(cohort["zero_offer_records"], "zero offers") == hits[0] and cohort["parents"] == sorted(parent_stats),
         "missing zero-use records or parent inventory mismatch")
    peaks = {a:event_peak(events[a]) for a in ARMS}
    scope = receipt_fingerprint(x)
    reasons = []
    if max(hits) > qcap:
        reasons.append("OFFER_COUNT_OUTSIDE_DECLARED_SCOPE")
    if peaks["expanded"] > mcap:
        reasons.append("EXPANDED_EXCEEDS_RETAINED_PAYLOAD_CAP")
    if max(wall["expanded"]) > wallcap:
        reasons.append("EXPANDED_MISSES_OFFER_TO_ANSWER_DEADLINE")
    if cpu["expanded"] >= cpu["compact_wire"]:
        reasons.append("NO_STRICT_TOTAL_CPU_GAIN_INCLUDING_PROMOTION")
    stats = {
        "retained_payload_peak_B":peaks, "promote_thread_cpu_ns":dict(promotion_cpu),
        "total_thread_cpu_ns":dict(cpu), "max_offer_to_answer_wall_ns":{a:max(wall[a]) for a in ARMS},
        "p95_offer_to_answer_wall_ns":{a:p95(wall[a]) for a in ARMS},
        "baseline_payload_cap_pass":peaks["compact_wire"]<=mcap,
        "baseline_wall_deadline_pass":max(wall["compact_wire"])<=wallcap,
        "offer_count_histogram_including_zero":dict(sorted(hits.items())),
        "paired_wall_directions":dict(comparison), "per_parent":parent_stats,
    }
    if kind == "synthetic_rehearsal":
        decision = "BLOCKED_SYNTHETIC_NOT_TRAFFIC"
    elif not hash_ok(approved) or approved != scope:
        decision = "BLOCKED_UNATTESTED_TARGET_RECEIPT"
    elif reasons:
        decision = "NO_EXPANSION_IN_RECEIPTED_SCOPE"
    else:
        decision = "EXPANSION_ELIGIBLE_ON_RECEIPTED_PANEL_ONLY"
    return {"decision":decision,
            "recommend_expansion":decision=="EXPANSION_ELIGIBLE_ON_RECEIPTED_PANEL_ONLY",
            "fixed_policy_panel_checks_pass":not reasons, "panel_failure_reasons":reasons,
            "canonical_receipt_sha256":scope, "limits":limits, "observed_panel":stats,
            "selection_unit":"never per-record by its realized future revisit count"}

def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("file")
    a.add_argument("--approved-sha256",
                   help="Independently authenticated canonical receipt hash; not calculated by the submitter")
    args = a.parse_args()
    try:
        x = json.loads(Path(args.file).read_text(), object_pairs_hook=no_duplicate_json)
    except (ValueError, OSError) as e:
        result = {"decision":"BLOCKED_MISSING_OR_INVALID_RECEIPT", "reason":str(e),
                  "recommend_expansion":False}
    else:
        result = audit(x, args.approved_sha256)
    print(json.dumps(result, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
