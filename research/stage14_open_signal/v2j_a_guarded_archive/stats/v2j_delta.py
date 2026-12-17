#!/usr/bin/env python3
"""Offline V2-J A statistics supplement. Python >=3.11. No model/generator/Git imports.
Reuses the owner-pinned 8c9a9fb replay's reference panel; never starts a fit.
The only new scores accepted are from a complete, separately sealed run.
"""
import argparse
import hashlib
import json
import math
import sys
from collections import Counter
from pathlib import Path

BASE = "1619bded35762e98aa66f8712908e0dc6be211cf"
AUX = "8c9a9fb69bbfb8146989dcad45344232d9b016fd"
SOURCE = "research/stage14_open_signal/results_phase2_v2/"
PINS = {
    "screen": ("phase2_v2i_s3_s4_screen_cpu_audit.json",
               "f714e93a7762abb3f15f81c2f05e22d926b87daef9c75b14537880eedffdf93a"),
    "confirm5": ("phase2_v2i_5seed_confirm_cpu_audit.json",
                 "44155c05ea3b26ec5fdb4dee61ac702c6051d281f37f5f06fc20a9d1824a6090"),
    "H": ("phase2_v2h_s1_s2_full116_cpu_audit.json",
          "7890532838c56d207d2f499adc708a58b60a82732a45ba8ddf2c71ce749dc923"),
    "F": ("phase2_v2f_4ep_role_cpu_audit.json",
          "d2a68cb5bc7c35f35c3b793a2b544912237acc3cce30c691eceedba2e99c6673"),
    "E": ("phase2_v2e_116tok_4ep_cpu_audit.json",
          "50bf0a0529436bf11f0ccdd5a9d3599d67022a754fbf59a488e72bf32451ad02"),
    "RF": ("phase2_v2f_mixed_rf_and_contracts_audit.json",
           "8e706087b232e6508d307b0239bf12c6bbb7b67eacd295bdb6e0dbca97a11898"),
}
T, F = "onset_and_offset", "open_signed_frequency"
AMP, C5 = "amplitude_ordering", "continuous_c5_phase"
TRAIN, P, ID, H = "phase2_probe_train", "phase2_promotion", "in_dist_same_regime", "phase2_heldout_tpl"
E, C25, S1, S2, S3 = "v2e_unified", "v2f_ext_c_g025", "v2h_s1", "v2h_s2", "v2i_s3"
Q = ("fp32", "bf16")
ROLES = (AMP, C5)
FULL, SHORT, DIRECT = "full116", "first92", "direct"
SPLITS = {T: (P, ID, H), F: (P, ID), AMP: (P, H), C5: (P, H)}
SEEDS = (2241900, 2242900, 2243900, 2244900, 2245900)
DATA = {TRAIN: 2241000, P: 2341000, ID: 2241500, H: 2441000}
N = 512
POLICY = dict(decision="NO_GO", classification="DIAGNOSTIC_HISTORY_ONLY",
              selected_arm=None, phase3a_admitted=False, gpu_spend_usd=0,
              independent_parent_confirmation=False)
CFG = dict(absorb=True, zero_bias=False, no_decay_1d=False, pool_factor=1.0, warmup=0)


def check(ok, why):
    if not ok:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(x):
    return sha(json.dumps(x, sort_keys=True, allow_nan=False, separators=(",", ":")).encode())


def strict(data):
    def unique(pairs):
        d = dict(pairs)
        check(len(d) == len(pairs), "duplicate JSON key")
        return d

    def finite(v):
        n = float(v)
        check(math.isfinite(n), "non-finite JSON number")
        return n

    return json.loads(data, object_pairs_hook=unique, parse_float=finite, parse_constant=finite)


def load(history):
    docs, files = {}, {}
    for label, (name, pin) in PINS.items():
        path = history / name
        check(path.is_file() and not path.is_symlink(), "missing or linked input: " + name)
        b = path.read_bytes()
        check(sha(b) == pin, "need exact Git blob, not text checkout: " + name)
        d = json.loads(b)
        check(d["status"] == "COMPLETE" and d["classification"] == POLICY["classification"], name)
        docs[label] = d
        info = dict(file=SOURCE+name, bytes=len(b), sha256=pin,
                    git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\x00"+b).hexdigest())
        if label not in ("screen", "confirm5"):
            check(b.endswith(b"\n") and b.count(b"\n") == 1 and b"\r" not in b, "legacy newline")
            info["receipt_crlf_sha256"] = sha(b[:-1]+b"\r\n")
        files[label] = info
    s, c = docs["screen"], docs["confirm5"]
    for field in ("head", "source_sha256", "checkpoint_sha256", "U_sha256", "beta_r",
                  "reference_sha256", "torch_version", "factored_parity"):
        check(s[field] == c[field], "incompatible " + field)
    check(c["reference_sha256"] == {x["file"].split("/")[-1]: x["receipt_crlf_sha256"]
                                    for x in files.values() if "receipt_crlf_sha256" in x}, "legacy link")
    check(c["screen_sha256"] == PINS["screen"][1] and c["W_ARM"] == s["screen_winner"] == S3, "screen link")
    check(len(c["source_sha256"]) == 31 and c["head"] == "752cc0fb4d07cda18037d384f1cf9a86aa44be0e",
          "execution provenance")
    for d in (s, c):
        check(d["protocol"]["seeds"] == DATA and d["protocol"]["order"] == "member_0 then member_1"
              and d["protocol"]["role_seed"] == SEEDS[0] and d["protocol"]["full116_config"] == CFG
              and d["execution_audit"]["exit_code"] == 0, "historical receipt")
    return docs, files


def views(ep):
    return (FULL, SHORT, DIRECT) if ep == T else (FULL, SHORT)


def tag(view, seed, arm=C25):
    return f"{view}_qr_plus_{arm}_s{seed}"


def ledger():
    return {ep+"/"+tag(v, seed): ("reused_confirm5" if ep in ROLES and v == FULL else "new")
            for ep in SPLITS for v in views(ep) for seed in SEEDS}


def slice_identity(ep, split, sl):
    """Whole ordered digest plus i, not a purported globally identifiable parent ID."""
    n = 2048 if split == TRAIN else N
    check(sl["pairs"] == n and sl["seed"] == DATA[split] and sl["signature_disjoint"] is True
          and sl["split"] == (TRAIN if split == ID else split), ep+"/"+split+": slice")
    keys = ["sha256_x", "coord_sha256", "pairs", "seed", "split", "interval_columns_10_14_exact_zero"]
    check(sl["interval_columns_10_14_exact_zero"] is (ep in (T, F)), ep+": query")
    if split == TRAIN:
        if ep in ROLES:
            keys.append("roles")
    else:
        keys.extend(("targets", "templates", "strata"))
        check(len(sl["targets"]) == 2*N and len(sl["templates"]) == len(sl["strata"]) == N
              and sorted(Counter(sl["strata"]).values()) == [64]*8, "incomplete ordered slice")
        if ep in ROLES:
            keys.append("earlier_first")
            check(len(sl["earlier_first"]) == 2*N, "role order")
    return digest([ep, split, {k: sl[k] for k in keys}, sl["H_sha256"][C25]])


def bitset(xs, n=N):
    check(len(xs) == n and all(type(x) is int and x in (0, 1) for x in xs), "bad pass vector")
    return frozenset(i for i, x in enumerate(xs) if x)


def compare(x, y, n=N):
    return dict(n=n, candidate=len(x), reference=len(y), won=len(x-y), lost=len(y-x), delta=len(x)-len(y))


def wbl(rows, seeds):
    """rows: seed -> (fp32 pair-index set, bf16 pair-index set), exact ordered seed coverage."""
    check(len(rows) == len(seeds) and set(rows) == set(seeds) and len(seeds) > 0, "unmatched seed set")
    fp, bf = zip(*(rows[s] for s in seeds), strict=True)
    b = frozenset.intersection(*bf)
    l = frozenset.union(*(x-y for x, y in zip(fp, bf, strict=True)))
    out = dict(worst_W={q: min(map(len, vals)) for q, vals in zip(Q, (fp, bf), strict=True)},
               B=len(b), B_fp32=len(frozenset.intersection(*fp)), L=len(l),
               L_pair_indices=sorted(l), per_seed_W={s: list(map(len, rows[s])) for s in seeds})
    return out, b, l


def role_comp(candidates, references, seeds):
    x, xb, xl = wbl({s: candidates[s] for s in seeds}, seeds)
    y, yb, yl = wbl(references, seeds)
    diffs = {q: [x["worst_W"][q], y["worst_W"][q]] for q in Q}
    deficits = [f"W_{q}" for q, (a, b) in diffs.items() if a < b]
    if len(xb) < len(yb):
        deficits.append("B")
    if len(xl) > len(yl):
        deficits.append("L")
    return dict(matched_seeds=list(seeds), worst_W_candidate_reference=diffs, B=compare(xb, yb),
                L=compare(xl, yl), deficits=deficits, passed=not deficits)


def role_references(d, ep, split):
    c = d["confirm5"]["endpoints"][ep]
    h = d["H"]["endpoints"][ep]
    f = d["F"]["endpoints"][ep]
    for sl in (TRAIN, split):
        check(len({slice_identity(ep, sl, row["slices"][sl]) for row in (c, h, f)}) == 1, "role slices")
    refs = {}
    for arm, seeds in ((C25, SEEDS), (S3, SEEDS), (S1, SEEDS[:2]), (S2, SEEDS[:2]), (E, SEEDS[:1])):
        rows = refs[arm] = {}
        for seed in seeds:
            if arm == E:
                rec = f["part_b"]["full116_qr_plus_v2e_A"]
                check(d["F"]["protocol"]["fit_seed"] == seed, "E archive fit seed")
            else:
                rec = (c if arm in (C25, S3) else h)[FULL][tag(FULL, seed, arm)]
                check(rec["seed"] == seed and rec["variant"] == arm, "role run identity")
            fit = rec["fit"]
            check(rec["design"] == "A" and fit["total_steps"] == 1280
                  and fit["role_sha256"] == c["slices"][TRAIN]["roles"]["digest"], "role budget")
            if arm in (C25, S3):
                check(fit["seed"] == seed and fit["config"] == "S_absorb" and fit["cfg_flags"] == CFG,
                      "role protocol")
            rows[seed] = tuple(bitset(rec["scores"][split][q]["worst_orientation_bits"]) for q in Q)
    return refs


def retrospective_roles(d):
    out = {}
    for ep in ROLES:
        for split in SPLITS[ep]:
            refs = role_references(d, ep, split)
            rows = refs[C25]
            summary = wbl(rows, SEEDS)[0]
            comps = {arm: role_comp(rows, v, tuple(v)) for arm, v in refs.items()}
            floor = min(*summary["worst_W"].values(), summary["B"])*10 >= 9*N
            out[ep+"/"+split] = dict(**summary, absolute_floor=floor, comparisons=comps,
                strict_old_panel_pass=floor and all(comps[a]["passed"] for a in (C25, S1, S2, E)),
                host_role_guard_pass=floor and all(comps[a]["passed"] for a in (S3, S1, S2, E)))
    return out

def retrospective_mixed(d):
    """Supplement the five-file replay with the missing RF archive and original 42 cells."""
    c = d["confirm5"]["v2i_go_nogo_summary"]["mixed_rf"]
    out = {}
    rows = zip(*(d[k]["mixed_rf"] for k in ("screen", "H", "RF")), strict=True)
    for i, (s, h, f) in enumerate(rows):
        check(s["seed"] == 28010+i and s["N"] == 128, "RF identity")
        for k in ("kind", "db", "seed", "sha256_x", "targets"):
            check(s[k] == h[k] == f[k], "RF page order")
        for a in (S1, S2, C25):
            check(s["arms"][a] == h["arms"][a], "RF re-use")
        check(s["arms"][C25] == f["arms"][C25], "C25 RF re-use")
        for metric in {"edge": ("band", "smooth"), "dual": ("two", "two_5pct")}.get(s["kind"], ()):
            for pert in "QUR":
                key = f"{s['kind']}/{s['db']}/{metric}/{pert}"
                b = {a: bitset(s["arms"][a][pert]["bits"][metric], 128) for a in (S3, S1, S2, C25)}
                strong = pert == "R"
                for arm in (S3, C25):
                    comp = {a: compare(b[arm], b[a], 128) for a in (C25, S1, S2)}
                    p = None
                    if strong and metric == "band":
                        w, l = comp[S1]["won"], comp[S1]["lost"]
                        p = sum(math.comb(w+l, j) for j in range(l+1)) / 2**(w+l)
                    passed = not strong or (comp[C25]["delta"] >= 0 and (p is None or 60*p <= 1))
                    result = dict(comparisons=comp, strong=strong, s1_one_sided_p=p, passed=passed)
                    if arm == S3:
                        check(result == c[key], "RF summary mismatch "+key)
                    else:
                        out[key] = result
    check(set(out) == set(c) and len(out) == 42 and sum(x["strong"] for x in out.values()) == 14, "RF cells")
    return out


def historic_vectors(d, ep, view, split, q):
    check(ep == T or (ep == F and view == FULL and split == P), "no historical comparator")
    h, f, e = [d[k]["endpoints"][ep] for k in ("H", "F", "E")]
    if view == DIRECT:
        refs = {E: f["part_a"][E], C25: f["part_a"][C25], S1: h[DIRECT][S1], S2: h[DIRECT][S2]}
    else:
        refs = {E: e["arms"]["full116_qr_plus_v2e"], C25: f["part_b"][f"full116_qr_plus_{C25}_B"],
                S1: h[FULL][tag(FULL, SEEDS[0], S1)], S2: h[FULL][tag(FULL, SEEDS[0], S2)]}
    return {a: bitset(row["scores"][split][q]["pair_pass"]) for a, row in refs.items()}


def anchors(d):
    old = d["confirm5"]["v2i_go_nogo_summary"]["timing_frequency"]
    anchors = {}
    for key, item in old.items():
        ep, view, split, q = key.split("/")
        counts = {a: len(v) for a, v in historic_vectors(d, ep, view, split, q).items()}
        top = sorted(counts, key=lambda k: (-counts[k], k))[:2]
        check(top == item["strongest_two"] and counts == {a: v["reference"] for a, v in item["comparisons"].items()},
              "historical panel mismatch")
        loss = 2*N//100 if ep == T else 0
        anchors[key] = dict(reference_count=counts, strongest_two=top,
                            minima={a: counts[a]-loss for a in top}, floor=max(counts.values())-loss)
    check(len(anchors) == 14, "historical 14")
    return anchors


def freeze(d, files):
    s, c = d["screen"], d["confirm5"]
    v = c["v2i_go_nogo_summary"]
    failures = [k+"/"+key for k in ("role", "timing_frequency", "mixed_rf")
                for key, val in v[k].items() if not val["passed"]]
    check(v["failed_cells"] == failures and len(failures) == 11 and v["decision"] == v["diagnostic_decision"] ==
          "NO_GO" and v["independent_parent_confirmation"] is False, "original V2-I changed")
    cells = {ep+"/"+split: slice_identity(ep, split, sl)
             for ep, row in s["endpoints"].items() for split, sl in row["slices"].items()}
    mixed = retrospective_mixed(d)
    roles = retrospective_roles(d)
    return dict(schema="v2j_a_stat_frozen_v1", **POLICY, base=BASE, auxiliary_replay=AUX,
                archive_heads={"V2-I": c["head"]}, archive_files=files, archive_source_sha256=c["source_sha256"],
                confirm5_reuse_sha256={ep: {tag(FULL, seed): digest(c["endpoints"][ep][FULL][tag(FULL, seed)])
                                              for seed in SEEDS} for ep in ROLES},
                archive_checkpoints=c["checkpoint_sha256"], U_sha256=c["U_sha256"], beta_r=c["beta_r"],
                original_v2i=dict(candidate=S3, failed_cells=failures, diagnostic_decision="NO_GO"),
                new_fit_status="NOT_RUN", new_fit_count=0, planned_slots=ledger(), planned_updates=44800,
                fit_seeds=list(SEEDS), data_seeds=DATA, splits=SPLITS, ordered_slice_identity=cells,
                unit="Within ordered slice digest only: i and i+512, zero based. No parent-id column.",
                role_axis="W = fwd AND rev on both members, B = all seeds BF16, L = any same-seed FP32 AND NOT BF16",
                comparison="candidate minus reference; won/lost = candidate-only/reference-only bits. For L, positive is worse.",
                role_floor=461, matched_role_reference_seeds={S3:SEEDS, S1:SEEDS[:2], S2:SEEDS[:2], E:SEEDS[:1]},
                historical_comparator_fit_seed=SEEDS[0], frequency_ID_historical_comparator=None,
                scalar_axis="W = both members (no role), B/L as above; no additional B/L threshold",
                old_panel="V2-I 14 scalar cells at seed 2241900 incl direct; C25 role/R self-control is not new evidence",
                host_panel="Each full116 fit vs both fixed top historical counts. Only 2241900 has matching historical fit seed.",
                diagnostic_only=["direct TIMING (required)", "FREQ ID (no historical comparator)",
                                 "paired full116 versus independently fitted first92"],
                missing="Stop on incomplete, dropped, non-finite, duplicate, misaligned or failed fit. Never impute.",
                C25_retrospective_roles=roles, C25_retrospective_mixed=mixed,
                frozen_scalar_anchors=anchors(d))


def decode(ep, rec, targets, sign=1):
    """Decode new records only. Fixed tolerance is inclusive; no symmetry postprocessing."""
    y = rec["outputs"]
    check(len(y) == len(targets) == 2*N, "missing member")
    ok = []
    for pred, target in zip(y, targets, strict=True):
        check(len(pred) == (2 if ep in (T, C5) else 1)
              and all(type(x) in (int, float) and math.isfinite(x) for x in pred), "bad member output")
        if ep == T:
            hit = max(abs(v*8192-t) for v, t in zip(pred, target, strict=True)) <= 128
        elif ep == F:
            hit = pred[0]*target > 0 and abs(pred[0]-target) <= 1/64
        elif ep == AMP:
            hit = (pred[0] >= 0) == (sign*target == 1)
        else:
            hit = abs(math.remainder(math.atan2(pred[1], pred[0])-sign*target, math.tau)) <= math.pi/4
        ok.append(hit)
    ids = frozenset(i for i in range(N) if ok[i] and ok[i+N])
    check(bitset(rec["pair_pass"]) == ids and rec["pair_count"] == N and
          rec["member_count"] == sum(ok) and rec["both_correct_count"] == len(ids), "bad pair summary")
    return ids


def new_bits(ep, rec, sl):
    if ep not in ROLES:
        return decode(ep, rec, sl["targets"])
    for part in (rec, rec["query_only_baseline"], rec["chronological_baseline"]):
        f = decode(ep, part["fwd"], sl["targets"])
        r = decode(ep, part["rev"], sl["targets"], -1)
        check(f & r == bitset(part["worst_orientation_bits"]) and len(f & r) ==
              part["worst_orientation_both_correct"] and len(f) == part["fwd_both_correct"]
              and len(r) == part["rev_both_correct"], "bad role W")
    q = rec["query_only_baseline"]
    for k in ("fwd", "rev"):
        y = q[k]["outputs"]
        check(y[:N] == y[N:] and q[k]["both_correct_count"] == 0, "bad query-only control")
    ch = rec["chronological_baseline"]
    expected = [rec["fwd" if early else "rev"]["outputs"][j] for j, early in enumerate(sl["earlier_first"])]
    check(ch["fwd"]["outputs"] == ch["rev"]["outputs"] == expected, "bad chronological control")
    if ep == AMP:
        check(ch["worst_orientation_both_correct"] == 0, "AMP control")
    return bitset(rec["worst_orientation_bits"])


def missing(j):
    absent = {}
    for ep in SPLITS:
        row = j.get("endpoints", {}).get(ep, {})
        for view in views(ep):
            for seed in SEEDS:
                t = tag(view, seed)
                run = row.get(view, {}).get(t, {})
                if run.get("fit", {}).get("total_steps") != 1280:
                    absent[ep+"/"+t] = "missing, failed or unfinished fit"
                else:
                    gaps = [s+"/"+q for s in SPLITS[ep] for q in Q if not run.get("scores", {}).get(s, {}).get(q)]
                    if gaps:
                        absent[ep+"/"+t] = gaps
    return absent

def receipt(j, d, freeze_doc):
    check(j["schema"] == "phase2_v2j_a_v1" and j["status"] == "COMPLETE"
          and j["baseline_head"] == BASE, "unsealed or wrong run")
    check(all(j[k] == v for k, v in POLICY.items()) and j["selected_arm"] is None
          and j["independent_parent_confirmation"] is False and j["phase3a_admitted"] is False, "policy")
    check(not any(j.get(k) for k in ("failed_fits", "dropped_fits", "progress", "errors")), "run errors")
    q = j["protocol"]
    budget = dict(new_fits=35, total_updates=44800, full116_fits=10, first92_fits=20,
                  direct_fits=5, reused_full116=10, encoder_updates=0, independent_seeds=0, task_heads=0,
                  seeds=DATA, fit_seeds=list(SEEDS), role_seed=SEEDS[0], train_pairs=2048, eval_pairs=N,
                  batch_size=128, epochs=40, steps_per_fit=1280, optimizer="FP32 AdamW",
                  lr=.001, eps=1e-8, weight_decay=.01, clip_grad_norm=1.0, schedule="cosine to 0.00005",
                  calibration="train only", full116_config=CFG, first92_config=CFG,
                  direct_config="legacy_external_alpha", views={FULL:116, SHORT:92, DIRECT:24})
    check(all(q[k] == v for k, v in budget.items()), "budget mismatch")
    actual = [(x["endpoint"], x["view"], x["seed"]) for x in q["new_fit_plan"]]
    intended = {(ep, view, seed) for ep in SPLITS for view in views(ep) for seed in SEEDS
                if not (ep in ROLES and view == FULL)}
    check(len(actual) == 35 and set(actual) == intended, "repeated or missing fit plan entry")
    a = j["execution_audit"]
    limit = 2999984128
    check(a["exit_code"] == 0 and a["attached_suspended"] is True and a["active_process_limit"] == 1
          and a["PeakWorkingSetSize"] > 0
          and a["process_and_job_commit_limit_bytes"] == limit
          and 0 < a["PeakJobMemoryUsed"] <= limit and 0 < a["PeakPagefileUsage"] <= limit
          and 0 < a["wall_time_s"] <= a["wall_limit_s"], "worker receipt")
    check(len(j["head"]) == 40 and all(c in "0123456789abcdef" for c in j["head"]), "execution head")
    check(set(j["reference_sha256"]) == {name for name, _ in PINS.values()}, "reference inventory")
    for lab, (name, pin) in PINS.items():
        source = freeze_doc["archive_files"][lab]
        check(j["reference_sha256"][name] in (pin, source.get("receipt_crlf_sha256", pin)), "reference "+lab)
    for k in ("checkpoint_sha256", "U_sha256", "beta_r"):
        check(j[k] == d["screen"][k], "run "+k)
    check(set(j["endpoints"]) == set(SPLITS), "endpoint inventory")


def evaluate_record(ep, view, seed, run, row, archived):
    if view == FULL and ep in ROLES:
        check(digest(run) == digest(archived[FULL][tag(FULL, seed)]), "confirm5 reuse mismatch")
    check(run["seed"] == seed and run["variant"] == C25 and set(run["scores"]) == set(SPLITS[ep]),
          "fit/split identity")
    fit = run["fit"]
    for block in (run, fit):
        check(not any(block.get(k) for k in ("failed", "dropped", "error", "failure"))
              and block.get("status", "COMPLETE") == "COMPLETE", "failed or dropped run")
    design = "LEGACY_DIRECT" if view == DIRECT else "A" if ep in ROLES else "B"
    config = "legacy_external_alpha" if view == DIRECT else "S_absorb"
    nparams = 80706 if view == DIRECT else 232322 if ep in (T, C5) else 232193
    check(run["design"] == design and fit["config"] == config and fit["total_steps"] == 1280
          and fit["n_params"] == nparams and math.isfinite(fit["train_final_loss"])
          and fit["calib"]["calib_split_id"] == TRAIN and fit["seed"] == seed, "fit metadata")
    if view != DIRECT:
        check(fit["cfg_flags"] == CFG and fit["coord_scale"] == 1.0, "absorption")
    elif seed == SEEDS[0]:
        check(run["factorial"]["seed"] == 6100026 and run["factorial"]["pairs_per_cell"] == 64,
              "missing legacy factorial")
    if ep in ROLES:
        check(fit["role_sha256"] == archived["slices"][TRAIN]["roles"]["digest"], "role schedule")
    result = {}
    for split in SPLITS[ep]:
        scores = run["scores"][split]
        check(set(scores) == set(Q), "precision inventory")
        result[split] = tuple(new_bits(ep, scores[q], row["slices"][split]) for q in Q)
    return result


def paired(rows116, rows92):
    _, b1, l1 = wbl(rows116, SEEDS)
    _, b0, l0 = wbl(rows92, SEEDS)
    return dict(B=compare(b1, b0), L=compare(l1, l0),
                W={s: {q: compare(rows116[s][i], rows92[s][i]) for i, q in enumerate(Q)} for s in SEEDS})


def gate(ep, cand, ref):
    return (100*(cand-ref) >= -2*N) if ep == T else cand >= ref


def scalar_panel(d, frozen, ep, view, split, rows):
    out = {}
    for index, q in enumerate(Q):
        key = "/".join((ep, view, split, q))
        a = frozen["frozen_scalar_anchors"][key]
        refs = historic_vectors(d, ep, view, split, q)
        item = out[key] = {}
        for seed in SEEDS:
            y = rows[seed][index]
            comp = {arm: compare(y, z) for arm, z in refs.items()}
            passed = {arm: gate(ep, len(y), len(refs[arm])) for arm in a["strongest_two"]}
            check(all(passed.values()) == (len(y) >= a["floor"]), "rounding error")
            item[str(seed)] = dict(matched_fit_seed=seed == SEEDS[0], old_fit_seed=SEEDS[0],
                                   comparisons=comp, leading_two_pass=passed, passed=all(passed.values()))
    return out


def score(j, d, frozen):
    receipt(j, d, frozen)
    stats, comparison, tests = {}, {}, {}
    for ep, splits in SPLITS.items():
        raw = j["endpoints"][ep]
        check(set(raw["slices"]) == {TRAIN, *splits}, ep+": slice inventory")
        for s in (TRAIN, *splits):
            check(slice_identity(ep, s, raw["slices"][s]) == frozen["ordered_slice_identity"][ep+"/"+s],
                  ep+"/"+s+": slice mismatch")
        if ep in ROLES:
            check(raw["reused_confirm5"] == [tag(FULL, seed) for seed in SEEDS], "role reuse inventory")
        check(all(not raw.get(view) for view in (FULL, SHORT, DIRECT) if view not in views(ep)), "extraneous view")
        cells = {}
        for view in views(ep):
            check(set(raw[view]) == {tag(view, seed) for seed in SEEDS}, ep+"/"+view+": run inventory")
            for seed in SEEDS:
                run = raw[view][tag(view, seed)]
                try:
                    values = evaluate_record(ep, view, seed, run, raw, d["confirm5"]["endpoints"].get(ep))
                except (ValueError, KeyError, TypeError) as e:
                    raise ValueError(f"{ep}/{view}/{seed}: {e}") from e
                for split in splits:
                    cells.setdefault((view, split), {})[seed] = values[split]
        for (view, split), rows in cells.items():
            stats[ep+"/"+view+"/"+split] = wbl(rows, SEEDS)[0]
            if view == FULL:
                comparison[ep+"/"+split] = paired(rows, cells[(SHORT, split)])
            if ep not in ROLES and view != SHORT and not (ep == F and split == ID):
                tests.update(scalar_panel(d, frozen, ep, view, split, rows))
    check(len(stats) == 21 and len(comparison) == 9 and len(tests) == 14, "wrong result panel")
    roles = frozen["C25_retrospective_roles"]
    role_strict = [k for k, x in roles.items() if not x["strict_old_panel_pass"]]
    role_host = [k for k, x in roles.items() if not x["host_role_guard_pass"]]
    mixed = [k for k, x in frozen["C25_retrospective_mixed"].items() if not x["passed"]]
    first = [k for k, results in tests.items() if not results[str(SEEDS[0])]["passed"]]
    host = [k+"/"+s for k, results in tests.items() if "/full116/" in k
            for s, x in results.items() if not x["passed"]]
    direct = [k+"/"+s for k, results in tests.items() if "/direct/" in k
              for s, x in results.items() if not x["passed"]]
    return dict(**POLICY, status="SCORED_HISTORY_ONLY", execution_head=j["head"], new_fits=35,
                reused_fits=10, original_v2i=frozen["original_v2i"], WBL=stats,
                comparison_116_relative_to_92=comparison, scalar_tests=tests,
                C25_strict_old_panel_failures=dict(roles=role_strict, mixed=mixed, timing_frequency_seed1=first),
                C25_host_primary_failures=dict(roles=role_host, mixed=mixed, full116=host),
                direct_diagnostic_threshold_misses=direct, freq_ID_historical_comparator=None)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("history", type=Path, help="directory with the six raw, pinned Git blobs")
    p.add_argument("--candidate", type=Path, help="sealed A run; omit for historical freeze")
    p.add_argument("--execution-head", help="independently pinned execution Git commit required for a sealed result")
    p.add_argument("--frozen", type=Path, help="the pre-fit frozen output, required with --candidate")
    args = p.parse_args()
    try:
        d, files = load(args.history)
        frozen = freeze(d, files)
        if args.candidate is None:
            check(args.frozen is None, "no candidate supplied")
            result = frozen
        else:
            check(args.frozen is not None and digest(strict(args.frozen.read_bytes())) == digest(frozen),
                  "frozen statistical panel absent or changed")
            raw = args.candidate.read_bytes()
            j = strict(raw)
            gaps = missing(j)
            if j.get("status") != "COMPLETE" or gaps:
                result = dict(**POLICY, status="NOT_EVALUABLE", reason="unsealed or incomplete result",
                              missing_slots=gaps, run_status=j.get("status"),
                              failed_fits=j.get("failed_fits"), dropped_fits=j.get("dropped_fits"))
                print(json.dumps(result, indent=2, allow_nan=False))
                return 2
            check(args.execution_head and args.execution_head == j["head"], "execution head absent or changed")
            result = score(j, d, frozen)
            result.update(candidate_sha256=sha(raw), statistical_panel_digest=digest(frozen))
        print(json.dumps(result, indent=2, allow_nan=False))
        return 0
    except (ValueError, KeyError, TypeError, OSError, IndexError, OverflowError, AttributeError) as exc:
        print(json.dumps(dict(**POLICY, status="NOT_EVALUABLE", reason=str(exc)), allow_nan=False))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

