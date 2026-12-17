"""Offline independent verifier of the *synthetic CPU* E3 journal and E2 summaries.

Checks recorded evidence, not raw floating point tensors or trusted billing.
A self-contained journal is not signed and cannot prove its producer's identity.
The code reads only the listed files in the isolated, locally generated fixture.
"""
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import struct
import sys


def need(ok, tag):
    if not ok:
        raise ValueError(tag)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def strict(raw):
    x = json.loads(raw)
    need(canon(x) + b"\n" == raw, "noncanonical or truncated JSON")
    return x


def read(folder):
    need(folder.is_dir() and not folder.is_symlink(), "invalid journal directory")
    events, files, active, paired = [], {}, [], 0
    previous = "0" * 64
    data = folder / "events.ndjson"
    need(not data.is_symlink() and data.is_file(), "event log")
    for idx, raw in enumerate(data.read_bytes().splitlines(keepends=True)):
        e = strict(raw)
        need(e["seq"] == idx and e["previous"] == previous, "event chain")
        previous = sha(raw)
        events.append(e)
        if idx == 0:
            need(e["kind"] == "fixture_init", "not an offline fixture")
        elif e["kind"] == "before":
            need(e["memory"] is None, "fixture GPU claim")
            active.append((e["path"], e["op"]))
        elif e["kind"] == "after":
            need(active and active.pop() == (e["path"], e["operation"]), "unbalanced operation")
            need(type(e["elapsed_ns"]) is int and e["elapsed_ns"] > 0 and
                 e["start_memory"] is e["end_memory"] is e["gpu_peak_bytes"] is None, "CPU clock")
            paired += 1
        elif e["kind"] == "durable":
            name = e["file"]
            path = folder / name
            need(Path(name).name == name and name.endswith(".json") and name not in files
                 and path.is_file() and not path.is_symlink(), "nonisolated journal receipt")
            b = path.read_bytes()
            need(sha(b) == e["sha256"], "snapshot pin")
            files[name] = strict(b)
        else:
            raise ValueError("unknown event kind")
    need(not active and {p.name for p in folder.iterdir()} == set(files) | {"events.ndjson"},
         "unfinished operation or untracked receipt")
    return events, files, paired


def clock(row, start, end):
    # Independently hash the dense mask and the actual absolute positions.
    need(row["start"] == start and row["cursor"] == end and
         row["mask_sha256"] == sha(struct.pack("<q", 1) * end) and
         row["position_sha256"] == sha(struct.pack("<" + "q"*(end-start), *range(start, end))),
         "independent clock/visibility")
    layout = {f"{i}.conv": ([1, 64, 4], "torch.bfloat16") for i in range(3)}
    layout.update({f"{i}.recurrent": ([1, 4, 8, 8], "torch.float32") for i in range(3)})
    layout.update({f"3.{k}": ([1, 2, end, 16], "torch.bfloat16") for k in ("keys", "values")})
    need(set(row["slots"]) == set(layout) and sha(canon(row["slots"])) == row["cache_sha256"],
         "cache digest or slot names")
    for k, t in row["slots"].items():
        shape, dtype = layout[k]
        need(t["shape"] == shape and t["dtype"] == dtype and
             t["logical_bytes"] == math.prod(shape) * (4 if dtype == "torch.float32" else 2) and
             t["storage_bytes"] >= t["logical_bytes"] and
             t["cursor_source"] == ("own_kv_length" if k.startswith("3.") else "global_only"),
             "wrong four-layer geometry")


def screen(row, logits):
    # Reclassify measured quantities, not the generating tensor arithmetic.
    floor = 2**-16
    rel, cos, peak = (1/32, .999, .5) if logits else (1/16, .998, 1)
    need(row["max_abs"] >= 0 and row["ref_rms"] >= 0 and
         row["peak_over_ref_rms"] == (row["max_abs"]/row["ref_rms"] if row["ref_rms"] else None)
         and (row["relative_l2"] is None or row["relative_l2"] >= 0)
         and (row["cosine"] is None or -1 <= row["cosine"] <= 1) and
         (not row["exact"] or row["max_abs"] == 0), "invalid N metric")
    ok = (row["max_abs"] <= floor if row["ref_rms"] < floor else
          row["relative_l2"] <= rel and row["cosine"] is not None
          and row["cosine"] >= cos and row["peak_over_ref_rms"] <= peak)
    need(row["exact"] is (row["first_byte"] is None), "missing first differing byte")
    if logits:
        equal = row["split_token"] == row["reference_token"]
        need(row["same_argmax"] is equal and
             row["strict_margin"] is (row["margin"] > 2*row["max_abs"]) and
             row["exact"] is (row["reference_sha256"] == row["split_sha256"]), "margin/choice")
        ok = ok and equal
    need(row["diagnostic_pass"] is ok, "wrong N screen")
    return ok


def paired(a, p):
    need(a["schema"] == "emff-e2/v1" and a["fixture"] is True and a["pages"] == p and
         a["real_4b_verified"] is False and a["exact_pass"] is True and
         a["factory_signal_encodes"] == 1 and a["local_signal_encodes"] == 0 and
         a["protected_rechecks"] > 0 and a["root_prefills"] == 11, "E2 handshake")
    width = 116*p
    clock(a["root"], 0, width)
    need(a["root"]["input_sha256"] == a["prefix_sha256"], "prefix not bound")
    if p == 1:
        bypass = a["bypass"]
        need(len(bypass["text"]) == 4 and bypass["visible_zero_slots"] == 116 and
             bypass["text_sha256"] == sha(canon(bypass["text"])), "text control")
        for k in ("all_dark", "no_iq"):
            need(bypass[k] == dict(slots=0, encoder_calls=0, trace_sha256=bypass["text_sha256"]),
                 "bypass did not preserve exact text trace")
        for i, row in enumerate(bypass["text"]):
            clock(row, 0 if not i else 3+i, 4+i)
    else:
        need(a["bypass"] is None, "bypass scope")
    counts = Counter(op["operation"] for op in a["operations"])
    need(counts["clone"] == 22 and counts["prefill"] == 11 and
         all(op["seconds"] > 0 for op in a["operations"]), "paired operations")
    n_ok, n_exact, free_ok = [], [], []
    fixed_logits, states = [], []
    for q, n in (("A", width+5), ("B", width+10)):
        rows = a["references"][q]
        need(len(rows) == 5, "reference trace length")
        for row, (s, t) in zip(rows, [(width,n),(n,n+1),(n+1,n+2),(n,n+1),(n+1,n+2)], strict=True):
            clock(row, s, t)
        for plan in ("Rprime", "S", "AB", "BA", "ATB", "N"):
            need(a["same_partition_sha256"][plan+"."+q] == sha(canon(rows)), "O path mismatch")
        notes = a["numerical"][q]
        diff = notes["first_free_difference"]
        need(diff is None or (type(diff) is int and 0 <= diff <= 2), "free horizon")
        free_ok.append(diff is None)
        need(len(notes["fixed"]) == 3 and len(notes["free"]) == (3 if diff is None else diff+1)
             and notes["fixed"][0] == notes["free"][0] and
             notes["split_choices"] == [rows[i]["token"] for i in (0,3,4)], "choice history")
        for track in ("fixed", "free"):
            for j, rec in enumerate(notes[track]):
                row = rows[j if track == "fixed" or j == 0 else j+2]
                need(rec["cursor"] == n+j and set(rec["states"]) == set(row["slots"]), "N alignment")
                if track == "free":
                    agree = rec["whole"]["same_argmax"] and rec["uncached"]["same_argmax"]
                    need(agree is (j != diff), "free first difference")
                for name in ("whole", "uncached"):
                    logit = rec[name]
                    need(logit["split_sha256"] == row["logits_sha256"]
                         and logit["split_token"] == row["token"], "split reference identity")
                    n_ok.append(screen(logit, True))
                    n_exact.append(logit["exact"])
                for vector in rec["states"].values():
                    n_ok.append(screen(vector, False))
                    n_exact.append(vector["exact"])
                if track == "fixed":
                    fixed_logits.append(rec["whole"])
                    states.extend(rec["states"].values())
    need(a["numerical_diagnostic_pass"] is all(n_ok) and a["cross_partition_exact"] is all(n_exact)
         and a["free_choice_agreement"] is all(free_ok), "N aggregate")
    return dict(fixed_positions=len(fixed_logits), exact_logits=sum(t["exact"] for t in fixed_logits),
                strict_margins=sum(t["strict_margin"] for t in fixed_logits),
                max_relative_l2=max(t["relative_l2"] for t in fixed_logits),
                differing_states=sum(not s["exact"] for s in states), state_observations=len(states),
                screen=all(n_ok), free_agreement=all(free_ok))


def validate(events, files, operations):
    summary = files["summary.json"]
    pages = [1, 4, 8, 16] if events[0]["expand"] else [1]
    expected = ["e1_fixture.json", "frozen.json"]
    for p in pages:
        expected += [f"{prefix}{p:02}{suffix}.json" for prefix, suffix in
                     (("begin_", ""), ("p", "_paired"), ("p", "_before_W"),
                      ("p", "_after_W"), ("page_", ""))]
    expected += ["summary.json"]
    need(list(files) == expected and events[-1].get("file") == "summary.json", "missing or reordered pages")
    need(summary["status"] == "CPU_FIXTURE_OBSERVED" and summary["stage_C"] == "NOT_EVALUATED"
         and summary["real_4b_verified"] is summary["native_l4"] is False and
         summary["pages_observed"] == pages and summary["operations"] == operations and
         summary["gpu_peak_bytes"] is None and summary["live_meter"] is None and
         summary["optimizer_steps"] == summary["cu_incurred"] == 0 and summary["open_boundaries"] == [],
         "wrong accounting scope")
    e1 = files["e1_fixture.json"]
    baseline = dict(files["frozen.json"])
    need(baseline.pop("origin") == summary["frontend"] and e1["fixture_profile"] == "e2" and
         e1["status"] == "CPU_SYNTHETIC_ONLY" and e1["before_sha256"] ==
         e1["after_sha256"] == baseline["host_sha256"] and e1["raw_keys"] == 91
         and e1["runtime_keys"] == 76, "host identity")
    saved = {e["file"]: e["seq"] for e in events if e["kind"] == "durable"}
    results = []
    for i, p in enumerate(pages):
        name = f"p{p:02}"
        paired_log = files[name+"_paired.json"]
        before = files[name+"_before_W.json"]
        after = files[name+"_after_W.json"]
        page = files[f"page_{p:02}.json"]
        need(files[f"begin_{p:02}.json"] == {"pages": p, "prior": pages[:i]} and
             page["engineering_pass"] is page["fixture"] is page["exact_O"] is True and
             page["slots"] == 116*p and page["pages"] == p and page["signal_encodes"] == 1 and
             page["root_logical_cache_bytes"] == 4608 + 128*116*p, "page provenance")
        need(page["freeze_before"] == page["freeze_after"] == before["freeze"] == baseline and
             before["W_attempted"] is False and before["paired_sha256"] == sha(canon(paired_log)) and
             page["prefix_sha256"] == before["prefix_sha256"] == paired_log["prefix_sha256"],
             "W boundary or host drift")
        rec = paired(paired_log, p)
        need(page["N_screen"] is rec["screen"] and page["free_agreement"] is rec["free_agreement"]
             and page["N_byte_equal"] is paired_log["cross_partition_exact"] and
             page["native_numeric_screen_would_progress"] is (rec["screen"] and rec["free_agreement"]),
             "page numerical report")
        need(page["controls"] == before["controls"] and set(page["controls"]) ==
             {"full","sham","power_only","metadata_only"}, "controls")
        for mode, r in page["controls"].items():
            full = mode == "full"
            need(r["passed"] is True and r["encoder_calls"] == (2 if full else 0) and
                 r["observed_forwards"] == (2 if full else 4) and len(set(r["source_sha256"])) == 2,
                 "twin scope")
            for key in ("packet_sha256", "trajectory_sha256", "first_cache_sha256", "first_logits_sha256"):
                need(len(r[key]) == 2, "incomplete twin")
                # The positive control must change the packet and cache, not
                # necessarily the readout. All negative controls include logits.
                if key != "first_logits_sha256" or not full:
                    need((len(set(r[key])) == 1) is (not full), "twin relation")
        g = after["gradient"]
        need(g == page["gradient"] and g["W_grad_shape"] == [2560,17] and
             g["optimizer_steps"] == g["host_grads"] == g["non_W_grads"] == 0 and
             g["cache"] is False and g["grad_l2"] > 0 and 0 < g["grad_nonzero"] <= 43_520,
             "W-only evidence")
        interval = events[saved[name+"_before_W.json"]+1:saved[name+"_after_W.json"]]
        need([(e["kind"], e["path"], e.get("op", e.get("operation"))) for e in interval] ==
             [(kind, f"p{p}.W", op) for op in ("uncached_forward","backward_once")
              for kind in ("before", "after")], "W order")
        for e, field in ((interval[1],"forward"), (interval[3],"backward")):
            need(g[field]["elapsed_ns"] == e["elapsed_ns"], "W timing mismatch")
        results.append(dict(pages=p, slots=116*p, exact_O=True, W_grad_l2=g["grad_l2"],
                            W_nonzero=g["grad_nonzero"], elapsed_ns=page["measurements"]["page"]["elapsed_ns"],
                            **rec))
    return dict(status="CPU_ONLY", frontend=summary["frontend"], durable_records=len(files),
                event_count=len(events), operations=operations, pages=results, GPU_peak_bytes=None)


def verify(folder):
    return validate(*read(folder))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: serial.py CPU_FIXTURE_DIR")
    print(json.dumps(verify(Path(sys.argv[1])), sort_keys=True, indent=2))
