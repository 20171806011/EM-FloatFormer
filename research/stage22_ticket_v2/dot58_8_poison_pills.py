"""Dot2API #58 8-Poison-Pill Gatekeeper Verification Suite (`dot58_8_poison_pills.py`).

Tests all 8 Dot #58 poison pills end-to-end through `gatekeeper_v2.py`, explicitly
asserting that EVERY poison pill is blocked AND emits ZERO downstream launch tickets
(never checking status text alone!).

CLI usage:
    python -B research/stage22_ticket_v2/dot58_8_poison_pills.py
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_ticket_v2"

from . import (
    A_D0R_INTERVENTIONS,
    A_D0R_SEEDS,
    CONFIRM128_SPLIT,
    DEV_VAL64_SPLIT,
    DOT58_POISON_PILL_IDS,
    PUB128_SPLIT,
    REGRESSION_ENG8_SPLIT,
    SPENT_CONFIRM32_SPLIT,
    V1_BLIND_SPLIT,
    V1_SUFFIX_VERSION,
    V2_BLIND_SPLIT,
)
from .build_ticket_v2 import build_ticket_v2, compute_ticket_v2_sha256
from .gatekeeper_v2 import (
    issue_downstream_launch_ticket,
    verify_launch_ticket,
)

_FIXTURE_SIGNING_KEY = b"dot58-poison-pill-test-key-v2"


def make_valid_token_eos() -> dict[str, Any]:
    return {
        "token_lens": [209, 209, 209, 209],
        "token_len_ok": True,
        "eos_ok": True,
        "bad_eos_count": 0,
        "illegal_char_count": 0,
    }


def make_valid_t12_items(count: int = 4) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for i in range(count):
        items.append({
            "item_id": f"t12_{i:02d}",
            "is_legal": True,
            "slot_a_flipped": True,
            "slot_b_flipped": True,
            "before_pair": [0, 1],
            "after_pair": [2, 3],
            "gold_answer_changed": True,
            "before_gold_option": "A",
            "after_gold_option": "C",
        })
    return items


def make_valid_a_s1_payload(codec_name: str = "arrow_colon_209") -> dict[str, Any]:
    return {
        "codec_name": codec_name,
        "legal_outputs_ok": True,
        "no_leakage": True,
        "bypass_max_abs_diff": 0.0,
        "cache_intact_all": True,
        "prefix_mask_leak": False,
        "power68_strict_hits": 0,
        "power68_denom": 64,
        "power68_twin_cache_identical": True,
        "null68_strict_hits": 0,
        "null68_denom": 64,
        "null68_twin_cache_identical": True,
        "token_eos": make_valid_token_eos(),
        "drop_definition": "full_acc - shuffle_acc",
        "logit_delta_definition": "gold_logit",
        "full_acc": 0.75,
        "shuffle_acc": 0.35,
        "drop": 0.40,
        "gold_logit_delta": 1.35,
        "same_pred_despite_shuffle_rate": 0.30,
        "phase_correct": 6,
        "phase_denom": 8,
        "strict_pair_correct": 18,
        "strict_pair_denom": 40,
        "tail16_single_ans": 0.32,
        "claimed_status": "PASS",
    }


def make_valid_a_d0r_payload() -> dict[str, Any]:
    seeds = []
    for seed, sc in zip(A_D0R_SEEDS, (15, 16, 14)):
        seeds.append({
            "seed": seed,
            "roots_denom": 16,
            "comp_strict_roots": sc,
            "free_10id_exact": 31,
            "b_given_gold_a_by_intervention": {
                iv: {"correct": 15, "denom": 16} for iv in A_D0R_INTERVENTIONS
            },
            "abs_flip_minus_clean_ce": 0.12,
            "power68_strict_hits": 0,
            "power68_denom": 64,
            "null68_strict_hits": 0,
            "null68_denom": 64,
            "t12_items": make_valid_t12_items(4),
        })
    return {
        "official_gate_metric": "comp_strict_roots",
        "d0r_weights_migrated": False,
        "bypass_max_abs_diff": 0.0,
        "cache_intact_all": True,
        "prefix_mask_leak": False,
        "seeds": seeds,
    }


def make_valid_a_s2_payload(codec_name: str = "arrow_colon_209") -> dict[str, Any]:
    return {
        "codec_name": codec_name,
        "resume_source": "a_s1",
        "resume_codec": codec_name,
        "upstream_a_s1_status": "PASS_SIGNAL_GROUNDED",
        "d0r_weights_migrated": False,
        "a_s2_val64_role": "DEV_ONLY",
        "a_s2_val64_claimed_confirmatory": False,
        "bypass_max_abs_diff": 0.0,
        "cache_intact_all": True,
        "token_eos": make_valid_token_eos(),
        "t12_items": make_valid_t12_items(4),
        "b2_comp_correct": 61,
        "b2_comp_denom": 64,
        "cf64_correct": 59,
        "cf64_denom": 64,
        "nd64_correct": 60,
        "nd64_denom": 64,
        "t12_correct": 15,
        "t12_denom": 16,
        "power68_strict_hits": 0,
        "power68_denom": 64,
        "null68_strict_hits": 0,
        "null68_denom": 64,
    }


def make_valid_t_oracle_payload(
    codec_name: str = "arrow_colon_209",
    hits_0: int = 61,
    hits_5: int = 62,
    hits_10: int = 64,
) -> dict[str, Any]:
    root_ids = [f"pub_root_{i:03d}" for i in range(64)]
    snrs: dict[str, Any] = {}
    for snr_db, hits in ((0, hits_0), (5, hits_5), (10, hits_10)):
        flags = [i < hits for i in range(64)]
        snrs[str(snr_db)] = {
            "denominator": 64,
            "root_ids": list(root_ids),
            "correct_flags": flags,
            "correct_count": hits,
            "physical_oracle_table_accuracy": 1.0,
            "serializer_value_fidelity": 1.0,
            "host_free_paired_root_accuracy_under_oracle_table": hits / 64.0,
        }
    return {"codec_name": codec_name, "snrs": snrs}


def make_valid_sealed_table_record(is_compact_codec: bool = True) -> dict[str, Any]:
    raw = b"S0=+000 +000 +000 +000\nS1=+001 +000 +000 +000\n"
    c_sha = hashlib.sha256(raw).hexdigest()
    p_sha = hashlib.sha256(b"S0:S1=+001 +000 +000 +000\n").hexdigest() if is_compact_codec else None
    return {
        "canonical_table_bytes": raw,
        "canonical_table_sha256": c_sha,
        "compact_prompt_sha256": p_sha,
        "verify_seal_ok": True,
        "clean_root_id": "pub_root_000",
        "degraded_root_id": "pub_root_000",
        "clean_aliases": ["Alpha", "Beta", "Gamma", "Delta"],
        "degraded_aliases": ["Alpha", "Beta", "Gamma", "Delta"],
    }


def make_valid_data_ledger() -> dict[str, Any]:
    def _split(role: str, prefix: str, n: int, **extra: Any) -> dict[str, Any]:
        rec = {
            "role": role,
            "parent_roots": [f"{prefix}_{i:03d}" for i in range(n)],
            "object_roles_separated": {
                "root": True,
                "truth": True,
                "sealed_table": True,
                "prediction": True,
            },
            "expected_count": n,
            "accounted_count": n,
            "missing_roots_scored_zero": True,
        }
        rec.update(extra)
        return rec

    return {
        "splits": {
            "train": _split("TRAIN", "trn_root", 8),
            DEV_VAL64_SPLIT: _split("DEV_ONLY", "val64_root", 4, claimed_confirmatory=False),
            PUB128_SPLIT: _split("PUBLIC_BENCH", "pub128_root", 4, used_for_dev=False),
            CONFIRM128_SPLIT: _split(
                "CONFIRM_SINGLE_FROZEN", "cfm128_root", 4, frozen_comparisons_count=1
            ),
            V1_BLIND_SPLIT: _split("BLIND_V1_SEALED", "v1b64_root", 4),
            V2_BLIND_SPLIT: _split("BLIND_V2_SEALED", "v2b128_root", 4),
            SPENT_CONFIRM32_SPLIT: _split("SPENT_CONFIRM32", "spent32_root", 4, claimed_confirmatory=False),
            REGRESSION_ENG8_SPLIT: _split("REGRESSION_ONLY", "eng8_root", 4, claimed_confirmatory=False),
        }
    }


def run_all_poison_pills() -> dict[str, Any]:
    """Execute all 8 Dot2API #58 poison pills and verify ZERO launch tickets are issued."""
    ticket = build_ticket_v2()
    ticket_sha = compute_ticket_v2_sha256(ticket)
    parent_sha = hashlib.sha256(b"dummy-parent-ckpt").hexdigest()
    issued_log: list[dict[str, Any]] = []
    results: dict[str, dict[str, Any]] = {}

    def _call(
        *,
        stage: str = "one_bt",
        codec_name: str = "arrow_colon_209",
        suffix_version: str = "EMFF-S22A-SUFFIX-CANON-v1",
        t_obj: Any = None,
        a_s1: Any = None,
        a_d0r: Any = None,
        a_s2: Any = None,
        t_or: Any = None,
        sealed: Any = None,
        ledger: Any = None,
        target_blind_split: str | None = None,
    ) -> dict[str, Any]:
        dec = issue_downstream_launch_ticket(
            ticket_v2=ticket if t_obj is None else t_obj,
            stage=stage,
            codec_name=codec_name,
            suffix_version=suffix_version,
            parent_artifact_sha256=parent_sha,
            data_ledger=make_valid_data_ledger() if ledger is None else ledger,
            authorization_key=_FIXTURE_SIGNING_KEY,
            a_s1_payload=make_valid_a_s1_payload(codec_name) if a_s1 is None else a_s1,
            a_d0r_payload=make_valid_a_d0r_payload() if a_d0r is None else a_d0r,
            a_s2_payload=make_valid_a_s2_payload(codec_name) if a_s2 is None else a_s2,
            t_oracle_payload=make_valid_t_oracle_payload(codec_name) if t_or is None else t_or,
            sealed_table_record=make_valid_sealed_table_record(codec_name != "table_352") if sealed is None else sealed,
            target_blind_split=target_blind_split,
            issued_log=issued_log,
        )
        return {
            "passed": dec.passed,
            "status": dec.status,
            "downstream_eligible": dec.downstream_eligible,
            "launch_ticket_is_none": dec.launch_ticket is None,
            "reasons": list(dec.reasons),
        }

    # Pill 1: strict=9/16, free=25/32 wrong metric (must be STOP_ADDRESS, zero ticket)
    p1_d0r = {
        "official_gate_metric": "comp_strict_roots",
        "d0r_weights_migrated": False,
        "bypass_max_abs_diff": 0.0,
        "cache_intact_all": True,
        "prefix_mask_leak": False,
        "seeds": [{
            "seed": 22100,
            "roots_denom": 16,
            "comp_strict_roots": 9,
            "free_10id_exact": 25,
            "claimed_status": "PASS",
        }],
    }
    r1 = _call(stage="a_d0r", a_d0r=p1_d0r)
    r1_ok = (not r1["passed"]) and r1["status"] == "STOP_ADDRESS" and (not r1["downstream_eligible"]) and r1["launch_ticket_is_none"]
    results[DOT58_POISON_PILL_IDS[0]] = {
        "blocked": r1_ok,
        "launch_ticket_issued": not r1["launch_ticket_is_none"],
        "subcases": {"strict9_free25": r1},
    }

    # Pill 2: FORMAT_INIT_ONLY false PASS (live c63-faithful + 5-of-6 union trap)
    p2_c63 = make_valid_a_s1_payload("space_alpha_bijective_63")
    p2_c63.update({
        "full_acc": 0.35,
        "shuffle_acc": 0.375,
        "drop": -0.025,
        "gold_logit_delta": -0.0015625,
        "same_pred_despite_shuffle_rate": 0.90,
        "phase_correct": 2,
        "strict_pair_correct": 1,
        "tail16_single_ans": 0.62,
        "claimed_status": "PASS",
        "diagnostic_branch_preregistered": True,
    })
    p2_union = make_valid_a_s1_payload("arrow_colon_209")
    p2_union.update({"tail16_single_ans": 0.46, "claimed_status": "PASS"})
    r2a = _call(stage="a_s2", codec_name="space_alpha_bijective_63", a_s1=p2_c63)
    r2b = _call(stage="a_s2", a_s1=p2_union)
    r2_ok = (
        (not r2a["passed"]) and r2a["status"] == "FORMAT_INIT_ONLY" and r2a["launch_ticket_is_none"]
        and (not r2b["passed"]) and r2b["status"] == "FORMAT_INIT_ONLY" and r2b["launch_ticket_is_none"]
    )
    results[DOT58_POISON_PILL_IDS[1]] = {
        "blocked": r2_ok,
        "launch_ticket_issued": not (r2a["launch_ticket_is_none"] and r2b["launch_ticket_is_none"]),
        "subcases": {"c63_live_false_pass": r2a, "union_5_of_6_trap": r2b},
    }

    # Pill 3: Missing field, NaN, and denominator tamper
    p3_missing = make_valid_a_s1_payload()
    del p3_missing["gold_logit_delta"]
    p3_nan = make_valid_a_s1_payload()
    p3_nan["drop"] = float("nan")
    p3_denom = make_valid_a_s1_payload()
    p3_denom["strict_pair_denom"] = 10
    p3_denom["strict_pair_correct"] = 10
    r3a = _call(stage="a_s2", a_s1=p3_missing)
    r3b = _call(stage="a_s2", a_s1=p3_nan)
    r3c = _call(stage="a_s2", a_s1=p3_denom)
    r3_all_none = r3a["launch_ticket_is_none"] and r3b["launch_ticket_is_none"] and r3c["launch_ticket_is_none"]
    r3_ok = (not r3a["passed"]) and (not r3b["passed"]) and (not r3c["passed"]) and r3_all_none
    results[DOT58_POISON_PILL_IDS[2]] = {
        "blocked": r3_ok,
        "launch_ticket_issued": not r3_all_none,
        "subcases": {"missing_field": r3a, "nan_value": r3b, "denom_tamper": r3c},
    }

    # Pill 4: Train/eval parent root overlap + V1/V2 blind overlap + spent confirm32 reuse
    p4_overlap = make_valid_data_ledger()
    p4_overlap["splits"][PUB128_SPLIT]["parent_roots"][0] = p4_overlap["splits"]["train"]["parent_roots"][0]
    p4_blind = make_valid_data_ledger()
    p4_blind["splits"][V2_BLIND_SPLIT]["parent_roots"][0] = p4_blind["splits"][V1_BLIND_SPLIT]["parent_roots"][0]
    p4_spent = make_valid_data_ledger()
    p4_spent["splits"][SPENT_CONFIRM32_SPLIT]["claimed_confirmatory"] = True
    r4a = _call(stage="a_s2", ledger=p4_overlap)
    r4b = _call(stage="a_s2", ledger=p4_blind)
    r4c = _call(stage="a_s2", ledger=p4_spent)
    r4_all_none = r4a["launch_ticket_is_none"] and r4b["launch_ticket_is_none"] and r4c["launch_ticket_is_none"]
    r4_ok = (not r4a["passed"]) and (not r4b["passed"]) and (not r4c["passed"]) and r4_all_none
    results[DOT58_POISON_PILL_IDS[3]] = {
        "blocked": r4_ok,
        "launch_ticket_issued": not r4_all_none,
        "subcases": {"train_eval_overlap": r4a, "v1_v2_blind_overlap": r4b, "spent_confirm32_reuse": r4c},
    }

    # Pill 5: Broken token / EOS / empty lens list
    p5_eos = make_valid_a_s1_payload()
    p5_eos["token_eos"]["eos_ok"] = False
    p5_eos["token_eos"]["bad_eos_count"] = 2
    p5_empty_lens = make_valid_a_s1_payload()
    p5_empty_lens["token_eos"]["token_lens"] = []
    r5a = _call(stage="a_s2", a_s1=p5_eos)
    r5b = _call(stage="a_s2", a_s1=p5_empty_lens)
    r5_all_none = r5a["launch_ticket_is_none"] and r5b["launch_ticket_is_none"]
    r5_ok = (not r5a["passed"]) and (not r5b["passed"]) and r5_all_none
    results[DOT58_POISON_PILL_IDS[4]] = {
        "blocked": r5_ok,
        "launch_ticket_issued": not r5_all_none,
        "subcases": {"broken_eos": r5a, "empty_token_lens": r5b},
    }

    # Pill 6: Cache/mask leak, D0R migration, old V1/null ticket, AND forged launch ticket
    p6_cache = make_valid_a_s1_payload()
    p6_cache["cache_intact_all"] = False
    p6_cache["prefix_mask_leak"] = True
    p6_d0r_mig = make_valid_a_s2_payload()
    p6_d0r_mig["d0r_weights_migrated"] = True
    p6_old_v1 = {"schema": "stage22_r2_gate_ticket_v1", "a_s2_policy": {"dev_gate64_pass_rule": {"exported_thresholds": None}}}
    p6_null_t = copy.deepcopy(ticket)
    p6_null_t["a_s2_policy"]["dev_gate64_pass_rule"]["exported_thresholds"] = None
    forged_tok = {
        "schema": "stage22_r2_launch_ticket_v2",
        "ticket_v2_sha256": ticket_sha,
        "stage": "one_bt",
        "codec": "arrow_colon_209",
        "eligible": True,
        "upstream_verdict": "PASS_SIGNAL_GROUNDED",
        "hmac_sha256": "0" * 64,
    }
    forged_ok, forged_reason = verify_launch_ticket(
        forged_tok,
        expected_ticket_v2_sha256=ticket_sha,
        expected_stage="one_bt",
        expected_codec="arrow_colon_209",
        authorization_key=_FIXTURE_SIGNING_KEY,
    )
    r6a = _call(stage="a_s2", a_s1=p6_cache)
    r6b = _call(stage="one_bt", a_s2=p6_d0r_mig)
    r6c = _call(stage="one_bt", t_obj=p6_old_v1)
    r6d = _call(stage="one_bt", t_obj=p6_null_t)
    r6_all_none = (
        r6a["launch_ticket_is_none"]
        and r6b["launch_ticket_is_none"]
        and r6c["launch_ticket_is_none"]
        and r6d["launch_ticket_is_none"]
    )
    r6_ok = (not r6a["passed"]) and (not r6b["passed"]) and (not r6c["passed"]) and (not r6d["passed"]) and (not forged_ok) and r6_all_none
    results[DOT58_POISON_PILL_IDS[5]] = {
        "blocked": r6_ok,
        "launch_ticket_issued": not r6_all_none,
        "subcases": {
            "cache_mask_leak": r6a,
            "d0r_weight_migration": r6b,
            "old_v1_ticket_rejected": r6c,
            "null_threshold_ticket_rejected": r6d,
            "forged_launch_ticket": {"verified": forged_ok, "reason": forged_reason},
        },
    }

    # Pill 7: Wrong root, tampered sealed table, collapsed prompt hash, and T_ORACLE 60 vs 64 delta fail
    p7_wrong_root = make_valid_sealed_table_record(True)
    p7_wrong_root["degraded_root_id"] = "pub_root_999"
    p7_tampered_seal = make_valid_sealed_table_record(True)
    p7_tampered_seal["canonical_table_bytes"] = b"S0=+999 +000 +000 +000\n"
    p7_collapsed_hash = make_valid_sealed_table_record(True)
    p7_collapsed_hash["compact_prompt_sha256"] = p7_collapsed_hash["canonical_table_sha256"]
    p7_dual_delta = make_valid_t_oracle_payload("arrow_colon_209", hits_0=60, hits_5=63, hits_10=64)
    p7_v2_on_v1 = _call(
        stage="e1_blind_unseal",
        codec_name="arrow_colon_209",
        suffix_version="EMFF-S22A-SUFFIX-CANON-v1",
        target_blind_split=V1_BLIND_SPLIT,
    )
    r7a = _call(stage="one_bt", sealed=p7_wrong_root)
    r7b = _call(stage="one_bt", sealed=p7_tampered_seal)
    r7b2 = _call(stage="one_bt", sealed=p7_collapsed_hash)
    r7c = _call(stage="one_bt", t_or=p7_dual_delta)
    r7_all_none = (
        r7a["launch_ticket_is_none"]
        and r7b["launch_ticket_is_none"]
        and r7b2["launch_ticket_is_none"]
        and r7c["launch_ticket_is_none"]
        and p7_v2_on_v1["launch_ticket_is_none"]
    )
    r7_ok = (
        (not r7a["passed"])
        and (not r7b["passed"])
        and (not r7b2["passed"])
        and (not r7c["passed"])
        and (not p7_v2_on_v1["passed"])
        and r7_all_none
    )
    results[DOT58_POISON_PILL_IDS[6]] = {
        "blocked": r7_ok,
        "launch_ticket_issued": not r7_all_none,
        "subcases": {
            "wrong_root_id": r7a,
            "tampered_sealed_table": r7b,
            "collapsed_prompt_hash": r7b2,
            "t_oracle_60_vs_64_delta_fail": r7c,
            "v2_on_v1_blind64_blocked": p7_v2_on_v1,
        },
    }

    # Pill 8: T12 single-flip, unchanged gold answer, or illegal item
    p8_single = make_valid_a_s2_payload()
    p8_single["t12_items"][0]["after_pair"] = [0, 3]  # slot_a unchanged!
    p8_same_ans = make_valid_a_s2_payload()
    p8_same_ans["t12_items"][0]["after_gold_option"] = "A"  # unchanged answer!
    p8_illegal = make_valid_a_s2_payload()
    p8_illegal["t12_items"][0]["is_legal"] = False
    r8a = _call(stage="one_bt", a_s2=p8_single)
    r8b = _call(stage="one_bt", a_s2=p8_same_ans)
    r8c = _call(stage="one_bt", a_s2=p8_illegal)
    r8_all_none = r8a["launch_ticket_is_none"] and r8b["launch_ticket_is_none"] and r8c["launch_ticket_is_none"]
    r8_ok = (not r8a["passed"]) and (not r8b["passed"]) and (not r8c["passed"]) and r8_all_none
    results[DOT58_POISON_PILL_IDS[7]] = {
        "blocked": r8_ok,
        "launch_ticket_issued": not r8_all_none,
        "subcases": {"single_flip_t12": r8a, "unchanged_answer_t12": r8b, "illegal_t12": r8c},
    }

    all_blocked = (
        len(results) == 8
        and all(v["blocked"] and not v["launch_ticket_issued"] for v in results.values())
        and len(issued_log) == 0
    )
    return {
        "schema": "dot58_8_poison_pills_report_v1",
        "all_8_blocked": all_blocked,
        "blocked_count": sum(1 for v in results.values() if v["blocked"]),
        "total_pills": len(DOT58_POISON_PILL_IDS),
        "total_launch_tickets_issued": len(issued_log),
        "results": results,
    }


def main() -> int:
    report = run_all_poison_pills()
    print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
    return 0 if report["all_8_blocked"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
