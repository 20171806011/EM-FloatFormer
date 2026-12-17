#!/usr/bin/env python3
"""Independent standard-library receipt verifier. No replay of tensor arithmetic."""
import hashlib
import json
import math
from pathlib import Path
import struct
import sys

FAULTS = set("""alias_live alias_quiet bad_history_flag bad_recurrent_type carry checkpoint_stop
common_cursor common_mask common_read common_read_branch completed_sibling conv cursor
duplicate_prefix encoder_on_absent end_cursor key mask mask_alias masked_v metric_nan
native_spoof nonfinite_active nonfinite_logits nonfinite_value partial_active pos recurrent
replaced_equal_storage signed_zero state_map_alias transient truncated_key unknown_slot value""".split())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(obj):
    text = json.dumps(obj, allow_nan=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def ints(xs):
    return hashlib.sha256(struct.pack("<" + "q" * len(xs), *xs)).hexdigest()


def hashed(value):
    return len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def frame(row, start, end, xhash):
    require((row["start"], row["cursor"]) == (start, end), "clock")
    require(row["mask_sha256"] == ints([1] * end), "mask")
    require(row["position_sha256"] == ints(range(start, end)), "position")
    require(row["input_sha256"] == xhash and hashed(row["logits_sha256"]), "input or logits")
    require(type(row["token"]) is int and 0 <= row["token"] < 2048, "selected token")
    shapes = {"3.keys": [1, 2, end, 16], "3.values": [1, 2, end, 16]}
    for i in range(3):
        shapes[f"{i}.conv"], shapes[f"{i}.recurrent"] = [1, 64, 4], [1, 4, 8, 8]
    slots = row["slots"]
    require(slots.keys() == shapes.keys() and row["cache_sha256"] == digest(slots), "all slots")
    for name, item in slots.items():
        rec = name.endswith(".recurrent")
        dt = "torch.float32" if rec else "torch.bfloat16"
        source = "own_kv_length" if name.startswith("3.") else "global_only"
        nbytes = math.prod(shapes[name]) * (4 if rec else 2)
        require(item["shape"] == shapes[name] and item["dtype"] == dt and hashed(item["sha256"])
                and len(item["stride"]) == len(shapes[name]) and item["cursor_source"] == source
                and item["logical_bytes"] == nbytes <= item["storage_bytes"], "state ABI")


def metric(m, split=None):
    logits = split is not None
    first = m["first_byte"]
    require(m["exact"] is (first is None) and
            (first is None or (type(first) is int and first >= 0)), "first difference")
    rms, peak = m["ref_rms"], m["max_abs"]
    require(rms >= 0 and peak >= 0 and (not m["exact"] or peak == 0), "absolute metric")
    require(m["peak_over_ref_rms"] == (peak / rms if rms else None), "RMS ratio")
    rel, cos = m["relative_l2"], m["cosine"]
    require((cos is None or -1 <= cos <= 1) and
            ((rms and rel is not None and rel >= 0) or (rms == 0 and rel is None)), "metric domain")
    limit = (1/32, .999, .5) if logits else (1/16, .998, 1)
    result = (peak <= 2**-16 if rms < 2**-16 else
              (rel <= limit[0] and cos is not None and cos >= limit[1] and peak/rms <= limit[2]))
    if logits:
        require(split["token"] == m["split_token"] and split["logits_sha256"] == m["split_sha256"]
                and hashed(m["reference_sha256"]) and 0 <= m["reference_token"] < 2048,
                "numerical split vs O")
        require(m["exact"] is (m["reference_sha256"] == m["split_sha256"]), "logit exactness")
        require(m["same_argmax"] is (m["reference_token"] == m["split_token"]), "selection")
        require(m["margin"] >= 0 and m["reference_tied"] is (m["margin"] == 0) and
                m["strict_margin"] is (m["margin"] > 2 * peak), "strict margin")
        result = result and m["same_argmax"]
    require(m["diagnostic_pass"] is result, "legacy screen")


def schedule(free_lengths):
    """Reconstruct all calls in order, not just the number of forwards."""
    events = []

    def add(path, op, start=0, end=0):
        events.append((path, op, start, end))

    def text(path, length):
        for i in range(length):
            add(path, "text." + str(i), 3+i if i else 0, 4+i)

    for path in ("bypass.text", "bypass.no_iq", "bypass.all_dark"):
        if path != "bypass.text":
            add(path, "frontend")
        text(path, 4)
    add("bypass.valid_zero", "frontend")
    add("signal", "frontend")

    def branch(tag, q, single=True):
        path = tag + "." + q
        n = {"A": 121, "B": 126}[q]

        def compare(part, end):
            if tag == "N":
                for ref in ("whole", "uncached"):
                    add(path, "embed." + part)
                    add(path, ref + "." + part, 0, end)

        if single:
            add(path, "prefill", 0, 116)
            if tag == "S":
                add(path, "clone", 116, 116)
        add(path, "question." + q, 116, n)
        compare("question", n)
        add(path, "clone", n, n)
        for kind in ("forced", "free"):
            for i in range(2):
                add(path, kind + "." + str(i), n+i, n+i+1)
                if kind == "forced" or i+1 < free_lengths[q]:
                    compare(("fixed." if kind == "forced" else "free.") + str(i), n+i+1)

    for q in "AB":
        branch("R", q)
        branch("Rprime", q)
    for q in "AB":
        branch("S", q)
    for order in ("AB", "BA", "ATB"):
        add(order, "prefill", 0, 116)
        add(order, "clone", 116, 116)
        add(order, "clone", 116, 116)
        for label in order:
            if label == "T":
                text("ATB.T", 2)
            else:
                branch(order, label, False)
    for q in "AB":
        branch("N", q)
    return events


def verify(r):
    require(r["schema"] == "emff-e2/v1" and r["status"] == "CPU_FIXTURE_ONLY" and r["fixture"] is True
            and r["real_4b_verified"] is False and r["gpu_used"] is False
            and r["runtime_allocated"] is False and r["stage_C"] == "NOT_EVALUATED"
            and r["training_steps"] == 0 and r["seed"] == 613 and r["parameters"] == 13597584
            and r["torch"] == "2.14.1+cpu" and r["transformers"] == "5.24.0"
            and r["frontend"] == "SYNTHETIC_SHAPE_ONLY" and hashed(r["frozen_state_sha256"]), "scope")
    require(r["pages"] == r["local_signal_encodes"] == 1 and r["factory_signal_encodes"] == 0
            and r["prefix_from_caller"] is False and hashed(r["prefix_sha256"]), "encoding scope")
    require(set(r["faults"]) == FAULTS and all(r["faults"].values()), "fault evidence")
    b = r["bypass"]
    require(len(b["text"]) == 4 and b["visible_zero_slots"] == 116
            and b["text_sha256"] == digest(b["text"]), "text baseline")
    for i, row in enumerate(b["text"]):
        source = [1, 2, 3, 4] if not i else [b["text"][i-1]["token"]]
        frame(row, 3+i if i else 0, 4+i, ints(source))
    for case in ("no_iq", "all_dark"):
        require(b[case] == dict(trace_sha256=b["text_sha256"], slots=0, encoder_calls=0), "bypass")
    frame(r["root"], 0, 116, r["prefix_sha256"])
    require(r["root_prefills"] == 11 and r["boundaries"] > 0 and r["protected_rechecks"] > 0,
            "root schedule")
    expected_paths = {"ATB.T": digest(b["text"][:2])}
    all_metrics, fixed, free_lengths, differences = [], [], {}, {}
    for q, question in [("A", range(5, 10)), ("B", range(10, 20))]:
        ref = r["references"][q]
        n = 116 + len(question)
        require(len(ref) == 5, "O branch")
        frame(ref[0], 116, n, ints(question))
        for i, token in enumerate([799, 1330, ref[0]["token"], ref[3]["token"]]):
            frame(ref[i+1], n+i%2, n+i%2+1, ints([token]))
        for tag in ("Rprime", "S", "AB", "BA", "ATB", "N"):
            expected_paths[tag + "." + q] = digest(ref)
        item = r["numerical"][q]
        require(len(item["fixed"]) == 3 and item["free"][0] == item["fixed"][0]
                and item["split_choices"] == [ref[i]["token"] for i in (0, 3, 4)], "N context")
        fixed.extend(item["fixed"])
        for track, indices in (("fixed", (0, 1, 2)), ("free", (0, 3, 4))):
            for i, x in enumerate(item[track]):
                require(x["cursor"] == n+i and x["states"].keys() == ref[0]["slots"].keys(),
                        "N state coverage")
                for kind in ("whole", "uncached"):
                    metric(x[kind], ref[indices[i]])
                    all_metrics.append(x[kind])
                for m in x["states"].values():
                    metric(m)
                    all_metrics.append(m)
        first = next((i for i, x in enumerate(item["free"])
                      if not (x["whole"]["same_argmax"] and x["uncached"]["same_argmax"])), None)
        require(item["first_free_difference"] == first and
                len(item["free"]) == (3 if first is None else first+1), "free horizon")
        free_lengths[q], differences[q] = len(item["free"]), first
    require(r["exact_pass"] is True and r["same_partition_sha256"] == expected_paths, "O paths")
    require(r["free_choice_agreement"] is all(v is None for v in differences.values())
            and r["cross_partition_exact"] is all(x["exact"] for x in all_metrics)
            and r["numerical_diagnostic_pass"] is all(x["diagnostic_pass"] for x in all_metrics),
            "N summary")
    ops = r["operations"]
    sequence = [(x["path"], x["operation"], x["start"], x["end"]) for x in ops]
    require(all(x["seconds"] > 0 for x in ops) and sequence == schedule(free_lengths)
            and r["checkpoint_events"] == 2*len(ops), "event coverage")
    states = [m for x in fixed for m in x["states"].values()]
    return dict(status=r["status"], stage_C=r["stage_C"], real_4b_verified=False, parameters=r["parameters"],
                fixture_evidence_sha256=digest(dict(r, operations=sequence)),
                fault_rejections=len(r["faults"]), operations=len(ops), checkpoints=r["checkpoint_events"],
                prefill_count=r["root_prefills"], clones=sum(op == "clone" for _, op, _, _ in sequence),
                host_forwards_excluding_faults=sum(op not in ("clone", "frontend") and not op.startswith("embed.")
                                                  for _, op, _, _ in sequence),
                boundaries=r["boundaries"], protected_rechecks=r["protected_rechecks"],
                root_logical_bytes=sum(v["logical_bytes"] for v in r["root"]["slots"].values()),
                exact_O=True, bypass_exact=True, valid_zero_slots=116,
                fixed_cursors=[x["cursor"] for x in fixed], fixed_positions=len(fixed),
                N_fixed_whole_exact=sum(x["whole"]["exact"] for x in fixed),
                N_fixed_whole_same_argmax=sum(x["whole"]["same_argmax"] for x in fixed),
                N_fixed_whole_strict_margin=sum(x["whole"]["strict_margin"] for x in fixed),
                N_fixed_no_cache_exact=sum(x["uncached"]["exact"] for x in fixed),
                N_fixed_max_relative_l2=max(x["whole"]["relative_l2"] for x in fixed),
                N_fixed_state_differences=sum(not m["exact"] for m in states),
                N_fixed_state_slots=len(states), N_first_free_difference=differences,
                N_cross_partition_exact=r["cross_partition_exact"],
                N_legacy_screen=r["numerical_diagnostic_pass"])


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


if __name__ == "__main__":
    require(len(sys.argv) <= 2, "verify.py [receipt.json]")
    raw = Path(sys.argv[1]).read_bytes() if len(sys.argv) > 1 else sys.stdin.buffer.read()
    data = json.loads(raw, object_pairs_hook=unique)
    print(json.dumps(verify(data), allow_nan=False, indent=2, sort_keys=True))
