"""Privacy-sanitized archiver for live Colab L4 `compact63` negative-control receipts.

Reads raw `c63_a_s1/a_s1_receipt.json` and `c63_a_d0r/a_d0r_receipt.json`, strips
verbose per-step `history` bloat plus any host paths, usernames, emails, CJK machine
identifiers, or non-finite numbers, applies the hardened Round-2 gate classifiers from
`poison_pill_suite.py`, and writes strictly finite pure-LF JSON receipts under
`research/stage22_r2_audit/c63_negative_control_receipts/`.

In clean CI clones without external live artifacts, `--check` validates the committed
sanitized receipts for schema completeness, exact numerical consistency, privacy
hygiene, and strict JSON finiteness.
"""
from __future__ import annotations

import argparse
import json
import math
import os
from pathlib import Path
import re
import statistics
import sys
from typing import Any, Mapping

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_r2_audit"

from . import (
    BASELINE_352_A_D0R_WALL_SECONDS,
    BASELINE_352_A_S1_WALL_SECONDS,
    S22_R2_AUDIT_SPEC_ID,
)
from .build_split_registry_v2 import check_finite_json, sha256_hex, write_json_lf
from .poison_pill_suite import classify_a_d0r_gate, evaluate_a_s1_gate

DEFAULT_OUT_DIR = Path(__file__).resolve().parent / "c63_negative_control_receipts"

PRIVACY_PATTERNS: dict[str, re.Pattern[str]] = {
    "drive_path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
    "private_dir": re.compile(r"(?i)/(?:users|home|private/var|mnt/data|windows/temp|content|gdrive)/"),
    "network_share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
    "email": re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
    "credential": re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
    "cjk_identifier": re.compile(r"[\u4e00-\u9fff]+"),
}


def find_privacy_leaks(obj: Any, *, check_local_user: bool = True) -> list[str]:
    """Return list of privacy/hygiene leak descriptions found in a JSON-serializable object."""
    text = json.dumps(obj, ensure_ascii=False, allow_nan=False)
    normalized = text.replace("\\", "/")
    leaks: list[str] = []
    for label, pat in PRIVACY_PATTERNS.items():
        if pat.search(normalized):
            leaks.append(label)
    if check_local_user:
        local_user = os.environ.get("USERNAME", "")
        if len(local_user) >= 4 or (local_user and not local_user.isascii()):
            if re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", text, re.I):
                leaks.append("local_username")
    return leaks


def _safe_float(value: Any, name: str) -> float:
    fval = float(value)
    if not math.isfinite(fval):
        raise ValueError(f"Non-finite float for {name}: {value!r}")
    return fval


def _sanitize_history_summary(history: list[Mapping[str, Any]], *, include_atomic_tasks: bool) -> dict[str, Any]:
    if not history:
        raise ValueError("Receipt history is empty")
    clipped = sum(1 for row in history if _safe_float(row["grad_norm_preclip"], "grad_norm_preclip") > 1.0)
    tail16 = history[-16:]
    tail16_clipped = sum(1 for row in tail16 if _safe_float(row["grad_norm_preclip"], "grad_norm_preclip") > 1.0)
    nonfinite_total = sum(int(row["nonfinite_grad_count"]) for row in history)
    max_preclip = max(_safe_float(row["grad_norm_preclip"], "grad_norm_preclip") for row in history)
    tail16_single_ans = [
        _safe_float(row["loss_by_output_field"]["single_ans"], "single_ans")
        for row in tail16
        if row.get("loss_by_output_field", {}).get("single_ans") is not None
    ]
    summary: dict[str, Any] = {
        "n_steps": len(history),
        "clipped_steps_gt_1p0": clipped,
        "clipped_fraction": clipped / float(len(history)),
        "tail16_clipped_steps_gt_1p0": tail16_clipped,
        "nonfinite_grad_count_total": nonfinite_total,
        "max_grad_norm_preclip": max_preclip,
        "step_1_loss": _safe_float(history[0]["loss"], "step_1_loss"),
        "final_step_loss": _safe_float(history[-1]["loss"], "final_step_loss"),
        "step_1_lr": _safe_float(history[0]["lr"], "step_1_lr"),
        "final_step_lr": _safe_float(history[-1]["lr"], "final_step_lr"),
        "tail16_single_ans_loss_mean": statistics.fmean(tail16_single_ans) if tail16_single_ans else None,
        "tail16_single_ans_loss_final": tail16_single_ans[-1] if tail16_single_ans else None,
    }
    if include_atomic_tasks:
        sign_vals = [_safe_float(r["grad_norm_by_task"]["SIGN"], "SIGN") for r in history]
        phase_vals = [_safe_float(r["grad_norm_by_task"]["PHASE"], "PHASE") for r in history]
        final_tasks = history[-1]["grad_norm_by_task"]
        sign_final = _safe_float(final_tasks["SIGN"], "SIGN_final")
        jump_final = _safe_float(final_tasks["JUMP"], "JUMP_final")
        summary["all_steps_median_grad_norm_sign"] = statistics.median(sign_vals)
        summary["all_steps_median_grad_norm_phase"] = statistics.median(phase_vals)
        summary["tail16_median_grad_norm_sign"] = statistics.median(sign_vals[-16:])
        summary["tail16_median_grad_norm_phase"] = statistics.median(phase_vals[-16:])
        summary["final_grad_norm_by_task"] = {k: _safe_float(v, f"final_{k}") for k, v in sorted(final_tasks.items())}
        summary["final_jump_to_sign_ratio"] = jump_final / sign_final if sign_final > 0.0 else None
    else:
        summary["step_128_loss"] = _safe_float(history[127]["loss"], "step_128_loss") if len(history) >= 128 else None
        summary["final_grad_norm_by_task"] = {
            k: _safe_float(v, f"final_{k}") for k, v in sorted(history[-1]["grad_norm_by_task"].items())
        }
        summary["final_loss_by_output_field"] = {
            k: (_safe_float(v, f"loss_{k}") if v is not None else None)
            for k, v in sorted(history[-1]["loss_by_output_field"].items())
        }
    return summary


def sanitize_c63_a_s1(raw: Mapping[str, Any], *, source_sha256: str, source_bytes: int) -> dict[str, Any]:
    """Extract compact, privacy-sanitized, finite telemetry & R2 verdict for `c63_a_s1`."""
    audit = raw["val_anti_shortcut_audit"]
    full = audit["full_pair_metrics"]
    shuf = audit["matched_signal_shuffle"]
    bypass = audit["deceptive_text_bypass"]
    alias_eq = audit["alias_equivariance"]
    opt_eq = audit["option_remap_equivariance"]
    hist_summary = _sanitize_history_summary(list(raw["history"]), include_atomic_tasks=True)

    wall_seconds = _safe_float(raw["wall_seconds"], "wall_seconds")
    speedup = BASELINE_352_A_S1_WALL_SECONDS / wall_seconds

    hardened = evaluate_a_s1_gate(
        bypass_max_abs_diff=_safe_float(bypass["max_abs_diff"], "bypass_max_abs_diff"),
        cache_intact_all=bool(audit["cache_intact_all"]),
        power_68_strict_count=int(audit["POWER_68"]["strict_pair_count"]),
        null_68_strict_count=int(audit["NULL_68"]["strict_pair_count"]),
        signal_causal_drop=_safe_float(shuf["signal_causal_drop"], "signal_causal_drop"),
        gold_logit_delta=_safe_float(audit["gold_logit_delta"], "gold_logit_delta"),
        same_pred_despite_shuffle_rate=_safe_float(
            shuf["same_pred_despite_shuffle_rate"], "same_pred_despite_shuffle_rate"
        ),
        phase_strict_count=int(full["by_flow"]["PHASE"]["strict_pair"]),
        strict_pair_count=int(full["strict_pair_count"]),
        tail16_single_ans_loss=_safe_float(hist_summary["tail16_single_ans_loss_mean"], "tail16_single_ans"),
        alias_equivariance=_safe_float(alias_eq["semantic_equivariance_rate"], "alias_eq"),
        option_remap_equivariance=_safe_float(opt_eq["semantic_equivariance_rate"], "opt_eq"),
        n_phase=int(full["by_flow"]["PHASE"]["n"]),
        n_pairs=int(full["n_pairs"]),
    )

    sanitized: dict[str, Any] = {
        "alphabet_sha256": str(raw["alphabet_sha256"]),
        "archive_role": "LIVE_L4_NEGATIVE_CONTROL_SANITIZED",
        "audit_spec_id": S22_R2_AUDIT_SPEC_ID,
        "baseline_352_wall_seconds": BASELINE_352_A_S1_WALL_SECONDS,
        "baseline_signal_tokens": int(raw["baseline_signal_tokens"]),
        "checkpoint_lora_sha256": str(raw["checkpoint_lora_sha256"]),
        "codec_disposition": "OOD_CLIFF_DISQUALIFIED_FOR_1BT",
        "codec_name": str(raw["codec_name"]),
        "compact_serializer_audit": {
            k: int(v) for k, v in sorted(raw["compact_serializer_audit"].items())
        },
        "controls": {
            "NULL_68": {
                "ctrl_twin_identical_all": bool(audit["NULL_68"]["ctrl_twin_identical_all"]),
                "strict_pair_acc": _safe_float(audit["NULL_68"]["strict_pair_acc"], "null68_acc"),
                "strict_pair_count": int(audit["NULL_68"]["strict_pair_count"]),
            },
            "POWER_68": {
                "ctrl_twin_identical_all": bool(audit["POWER_68"]["ctrl_twin_identical_all"]),
                "strict_pair_acc": _safe_float(audit["POWER_68"]["strict_pair_acc"], "power68_acc"),
                "strict_pair_count": int(audit["POWER_68"]["strict_pair_count"]),
            },
            "cache_intact_all": bool(audit["cache_intact_all"]),
            "deceptive_text_bypass_max_abs_diff": _safe_float(bypass["max_abs_diff"], "bypass_diff"),
            "deceptive_text_bypass_passed": bool(bypass["passed"]),
            "prefix_hash_invariance_passed": bool(audit["prefix_hash_invariance"]["passed"]),
        },
        "domain_prefix": str(raw["domain_prefix"]),
        "expected_signal_tokens": int(raw["expected_signal_tokens"]),
        "false_green_diagnosed": str(raw["status"]) == "PASS" and not hardened["passed"],
        "hardened_r2_verdict": hardened,
        "history_bloat_stripped": True,
        "history_summary": hist_summary,
        "is_mock": bool(raw["is_mock"]),
        "locked_train_config": dict(raw["locked_train_config"]),
        "matched_baseline_spec_id": str(raw["matched_baseline_spec_id"]),
        "metrics": {
            "alias_equivariance": _safe_float(alias_eq["semantic_equivariance_rate"], "alias_eq"),
            "by_flow": {
                flow: {k: int(v) for k, v in sorted(vals.items())}
                for flow, vals in sorted(full["by_flow"].items())
            },
            "first_id_flip_rate": _safe_float(full["first_id_flip_rate"], "first_id_flip_rate"),
            "gold_logit_delta": _safe_float(audit["gold_logit_delta"], "gold_logit_delta"),
            "n_pairs": int(full["n_pairs"]),
            "option_remap_equivariance": _safe_float(opt_eq["semantic_equivariance_rate"], "opt_eq"),
            "orig_side0_acc": _safe_float(shuf["orig_side0_acc"], "orig_side0_acc"),
            "same_pred_despite_shuffle_rate": _safe_float(
                shuf["same_pred_despite_shuffle_rate"], "same_pred"
            ),
            "shuffled_acc": _safe_float(shuf["shuffled_acc"], "shuffled_acc"),
            "side0_count": int(full["side0_count"]),
            "side1_count": int(full["side1_count"]),
            "signal_causal_drop": _safe_float(shuf["signal_causal_drop"], "signal_causal_drop"),
            "strict_pair_acc": _safe_float(full["strict_pair_acc"], "strict_pair_acc"),
            "strict_pair_count": int(full["strict_pair_count"]),
        },
        "raw_legacy_status": str(raw["status"]),
        "signal_compression_ratio": _safe_float(raw["signal_compression_ratio"], "compression"),
        "source_bytes": int(source_bytes),
        "source_sha256": str(source_sha256),
        "spec_id": str(raw["spec_id"]),
        "speedup_vs_352_wall": speedup,
        "stage": str(raw["stage"]),
        "total_steps": int(raw["total_steps"]),
        "wall_seconds": wall_seconds,
    }
    check_finite_json(sanitized, "c63_a_s1_sanitized")
    leaks = find_privacy_leaks(sanitized)
    if leaks:
        raise ValueError(f"Privacy leak remained in c63_a_s1_sanitized: {leaks}")
    return sanitized


def sanitize_c63_a_d0r(raw: Mapping[str, Any], *, source_sha256: str, source_bytes: int) -> dict[str, Any]:
    """Extract compact, privacy-sanitized, finite telemetry & R2 verdict for `c63_a_d0r`."""
    hist_summary = _sanitize_history_summary(list(raw["history"]), include_atomic_tasks=False)
    c128 = raw["checks"]["128"]
    c256 = raw["checks"]["256"]
    d128 = c128["b2_comp_field_diagnostics_only"]
    d256 = c256["b2_comp_field_diagnostics_only"]
    wall_seconds = _safe_float(raw["wall_seconds"], "wall_seconds")

    hardened = classify_a_d0r_gate(
        b2_comp_strict_roots=int(c256["B2"]["comp_strict_roots"]),
        n_roots=int(c256["B2"]["n_roots"]),
        b1_strict_roots=int(c256["B1"]["strict_roots"]),
        b_abst_strict_roots=int(c256["B_ABST"]["strict_roots"]),
        b2_jump_strict_roots=int(c256["B2"]["jump_strict_roots"]),
        free_10id_exact=_safe_float(d256["FREE_10ID_exact"], "FREE_10ID_exact"),
        a_exact=_safe_float(d256["A_exact"], "A_exact"),
        b_exact_given_gold_a=_safe_float(d256["B_exact_given_gold_A"], "B_exact_given_gold_A"),
        s_exact_given_gold_ab=_safe_float(d256["S_exact_given_gold_AB"], "S_exact_given_gold_AB"),
        r_exact_given_gold_prefix=_safe_float(d256["R_exact_given_gold_prefix"], "R_exact_given_gold_prefix"),
        l_exact_given_gold_prefix=_safe_float(d256["L_exact_given_gold_prefix"], "L_exact_given_gold_prefix"),
        format_exact=_safe_float(d256["FORMAT_exact"], "FORMAT_exact"),
        pipes_exact=_safe_float(d256["PIPES_exact_given_gold_prefix"], "PIPES_exact_given_gold_prefix"),
        eos_exact=_safe_float(d256["EOS_exact_given_gold_prefix"], "EOS_exact_given_gold_prefix"),
        pass_thresh=int(raw["pass_threshold"]),
    )

    def _compact_checkpoint(chk: Mapping[str, Any], diag: Mapping[str, Any]) -> dict[str, Any]:
        return {
            "B1_strict_roots": int(chk["B1"]["strict_roots"]),
            "B1_n_roots": int(chk["B1"]["n_roots"]),
            "B1_legal_rate": _safe_float(chk["B1"]["legal_rate"], "B1_legal_rate"),
            "B1_query_acc": _safe_float(chk["B1"]["query_acc"], "B1_query_acc"),
            "B_ABST_strict_roots": int(chk["B_ABST"]["strict_roots"]),
            "B_ABST_n_roots": int(chk["B_ABST"]["n_roots"]),
            "B_ABST_legal_rate": _safe_float(chk["B_ABST"]["legal_rate"], "B_ABST_legal_rate"),
            "B_ABST_query_acc": _safe_float(chk["B_ABST"]["query_acc"], "B_ABST_query_acc"),
            "B2_jump_strict_roots": int(chk["B2"]["jump_strict_roots"]),
            "B2_jump_legal_rate": _safe_float(chk["B2"]["jump_legal_rate"], "B2_jump_legal_rate"),
            "B2_comp_strict_roots": int(chk["B2"]["comp_strict_roots"]),
            "B2_n_roots": int(chk["B2"]["n_roots"]),
            "cache_intact_all": bool(chk["cache_intact_all"]),
            "joint_root_strict": int(chk["joint_root"]["strict_roots"]),
            "n_queries": int(diag["n_queries"]),
            "legacy_official_gate_metric": str(diag["official_gate_metric"]),
            "counts": {k: int(v) for k, v in sorted(diag["counts"].items())},
            "rates": {
                k: _safe_float(diag[k], k)
                for k in (
                    "A_exact",
                    "B_exact_given_gold_A",
                    "S_exact_given_gold_AB",
                    "R_exact_given_gold_prefix",
                    "L_exact_given_gold_prefix",
                    "PIPES_exact_given_gold_prefix",
                    "EOS_exact_given_gold_prefix",
                    "FORMAT_exact",
                    "FREE_10ID_exact",
                )
            },
            "free_run_first_error_codes": {
                k: int(v) for k, v in sorted(diag["free_run_first_error_codes"].items())
            },
            "by_structural_class": {
                cls: {k: int(v) for k, v in sorted(vals.items())}
                for cls, vals in sorted(diag["by_structural_class"].items())
            },
        }

    sanitized: dict[str, Any] = {
        "alphabet_sha256": str(raw["alphabet_sha256"]),
        "archive_role": "LIVE_L4_NEGATIVE_CONTROL_SANITIZED",
        "audit_spec_id": S22_R2_AUDIT_SPEC_ID,
        "baseline_352_wall_seconds": BASELINE_352_A_D0R_WALL_SECONDS,
        "baseline_signal_tokens": int(raw["baseline_signal_tokens"]),
        "clean_only_loophole_diagnosis": {
            "b_given_gold_a_clean_count": int(d256["counts"]["B_exact_given_gold_A"]),
            "b_given_gold_a_clean_n": int(d256["n_queries"]),
            "b_given_gold_a_clean_rate": _safe_float(d256["B_exact_given_gold_A"], "b_gold_a_256"),
            "cf64_evaluated": False,
            "finding": (
                "B|gold_A=32/32 (100%) on CLEAN-only evaluation coexists with B1=0/16, "
                "B_ABST=0/16, B2-jump=0/16, B2-comp=1/16, FREE=9/32, ERR_A=23/32 — "
                "empirically demonstrating the CLEAN-only 3:1 memorization loophole "
                "when include_cf64=False."
            ),
            "include_cf64_in_legacy_runner": False,
            "legacy_official_gate_metric_bug": str(d256["official_gate_metric"]),
        },
        "codec_disposition": "OOD_CLIFF_DISQUALIFIED_FOR_1BT",
        "codec_name": str(raw["codec_name"]),
        "compact_serializer_audit": {
            k: int(v) for k, v in sorted(raw["compact_serializer_audit"].items())
        },
        "d0r_weights_migrated": bool(raw["d0r_weights_migrated"]),
        "deceptive_text_bypass_max_abs_diff": _safe_float(
            raw["deceptive_text_bypass"]["max_abs_diff"], "bypass_diff"
        ),
        "deceptive_text_bypass_passed": bool(raw["deceptive_text_bypass"]["passed"]),
        "diag_step": int(raw["diag_step"]),
        "domain_prefix": str(raw["domain_prefix"]),
        "expected_signal_tokens": int(raw["expected_signal_tokens"]),
        "gate_step": int(raw["gate_step"]),
        "hardened_r2_verdict": hardened,
        "history_bloat_stripped": True,
        "history_summary": hist_summary,
        "is_mock": bool(raw["is_mock"]),
        "legacy_verdict_passed": bool(raw["verdict"]["passed"]),
        "locked_train_config": dict(raw["locked_train_config"]),
        "matched_baseline_spec_id": str(raw["matched_baseline_spec_id"]),
        "pass_threshold": int(raw["pass_threshold"]),
        "raw_legacy_status": str(raw["status"]),
        "signal_compression_ratio": _safe_float(raw["signal_compression_ratio"], "compression"),
        "source_a_s1_lora_sha256": str(raw["source_a_s1_lora_sha256"]),
        "source_bytes": int(source_bytes),
        "source_sha256": str(source_sha256),
        "spec_id": str(raw["spec_id"]),
        "speedup_vs_352_wall": BASELINE_352_A_D0R_WALL_SECONDS / wall_seconds,
        "stage": str(raw["stage"]),
        "step_128": _compact_checkpoint(c128, d128),
        "step_256": _compact_checkpoint(c256, d256),
        "wall_seconds": wall_seconds,
    }
    check_finite_json(sanitized, "c63_a_d0r_sanitized")
    leaks = find_privacy_leaks(sanitized)
    if leaks:
        raise ValueError(f"Privacy leak remained in c63_a_d0r_sanitized: {leaks}")
    return sanitized


def build_summary(
    s1: Mapping[str, Any],
    d0r: Mapping[str, Any],
    *,
    s1_sanitized_sha256: str,
    d0r_sanitized_sha256: str,
) -> dict[str, Any]:
    s256 = d0r["step_256"]
    summary: dict[str, Any] = {
        "audit_spec_id": S22_R2_AUDIT_SPEC_ID,
        "codec_name": "space_alpha_bijective_63",
        "codec_disposition": "OOD_CLIFF_DISQUALIFIED_FOR_1BT",
        "lineage_lora_sha256_match": (
            s1["checkpoint_lora_sha256"] == d0r["source_a_s1_lora_sha256"]
        ),
        "c63_a_s1": {
            "source_sha256": s1["source_sha256"],
            "sanitized_sha256": s1_sanitized_sha256,
            "strict_pair": f"{s1['metrics']['strict_pair_count']}/{s1['metrics']['n_pairs']}",
            "signal_causal_drop": s1["metrics"]["signal_causal_drop"],
            "gold_logit_delta": s1["metrics"]["gold_logit_delta"],
            "wall_seconds": s1["wall_seconds"],
            "speedup_vs_352_wall": s1["speedup_vs_352_wall"],
            "raw_legacy_status": s1["raw_legacy_status"],
            "hardened_r2_status": s1["hardened_r2_verdict"]["status"],
            "equivariance_status": s1["hardened_r2_verdict"]["equivariance_status"],
            "false_green_diagnosed": s1["false_green_diagnosed"],
        },
        "c63_a_d0r": {
            "source_sha256": d0r["source_sha256"],
            "sanitized_sha256": d0r_sanitized_sha256,
            "B1": f"{s256['B1_strict_roots']}/{s256['B1_n_roots']}",
            "B_ABST": f"{s256['B_ABST_strict_roots']}/{s256['B_ABST_n_roots']}",
            "B2_jump": f"{s256['B2_jump_strict_roots']}/{s256['B2_n_roots']}",
            "B2_comp": f"{s256['B2_comp_strict_roots']}/{s256['B2_n_roots']}",
            "FREE_10ID_exact": f"{s256['counts']['FREE_10ID_exact']}/{s256['n_queries']}",
            "ERR_A": f"{s256['free_run_first_error_codes'].get('ERR_A', 0)}/{s256['n_queries']}",
            "B_given_gold_A": f"{s256['counts']['B_exact_given_gold_A']}/{s256['n_queries']}",
            "clean_only_cf64_evaluated": d0r["clean_only_loophole_diagnosis"]["cf64_evaluated"],
            "wall_seconds": d0r["wall_seconds"],
            "speedup_vs_352_wall": d0r["speedup_vs_352_wall"],
            "raw_legacy_status": d0r["raw_legacy_status"],
            "hardened_r2_status": d0r["hardened_r2_verdict"]["status"],
        },
        "privacy_hygiene_verified": True,
        "history_bloat_stripped": True,
    }
    check_finite_json(summary, "c63_negative_control_summary")
    leaks = find_privacy_leaks(summary)
    if leaks:
        raise ValueError(f"Privacy leak remained in summary: {leaks}")
    return summary


def archive_from_paths(s1_path: Path, d0r_path: Path, out_dir: Path = DEFAULT_OUT_DIR) -> dict[str, str]:
    s1_raw_bytes = s1_path.read_bytes()
    d0r_raw_bytes = d0r_path.read_bytes()
    s1_raw = json.loads(s1_raw_bytes.decode("utf-8"))
    d0r_raw = json.loads(d0r_raw_bytes.decode("utf-8"))

    s1_san = sanitize_c63_a_s1(s1_raw, source_sha256=sha256_hex(s1_raw_bytes), source_bytes=len(s1_raw_bytes))
    d0r_san = sanitize_c63_a_d0r(d0r_raw, source_sha256=sha256_hex(d0r_raw_bytes), source_bytes=len(d0r_raw_bytes))

    out_dir.mkdir(parents=True, exist_ok=True)
    s1_sha = write_json_lf(out_dir / "c63_a_s1_sanitized.json", s1_san)
    d0r_sha = write_json_lf(out_dir / "c63_a_d0r_sanitized.json", d0r_san)
    summary = build_summary(s1_san, d0r_san, s1_sanitized_sha256=s1_sha, d0r_sanitized_sha256=d0r_sha)
    sum_sha = write_json_lf(out_dir / "c63_negative_control_summary.json", summary)
    return {
        "c63_a_s1_sanitized.json": s1_sha,
        "c63_a_d0r_sanitized.json": d0r_sha,
        "c63_negative_control_summary.json": sum_sha,
    }


def check_sanitized_dir(out_dir: Path = DEFAULT_OUT_DIR) -> dict[str, Any]:
    s1_path = out_dir / "c63_a_s1_sanitized.json"
    d0r_path = out_dir / "c63_a_d0r_sanitized.json"
    sum_path = out_dir / "c63_negative_control_summary.json"
    for p in (s1_path, d0r_path, sum_path):
        if not p.exists():
            raise FileNotFoundError(f"Missing sanitized receipt: {p}")
    s1_bytes = s1_path.read_bytes()
    d0r_bytes = d0r_path.read_bytes()
    sum_bytes = sum_path.read_bytes()
    for name, b in ((s1_path.name, s1_bytes), (d0r_path.name, d0r_bytes), (sum_path.name, sum_bytes)):
        if b"\r" in b:
            raise ValueError(f"CRLF detected in {name}")
        if b.startswith(b"\xef\xbb\xbf"):
            raise ValueError(f"UTF-8 BOM detected in {name}")

    s1 = json.loads(s1_bytes.decode("utf-8"))
    d0r = json.loads(d0r_bytes.decode("utf-8"))
    summary = json.loads(sum_bytes.decode("utf-8"))
    for name, obj in ((s1_path.name, s1), (d0r_path.name, d0r), (sum_path.name, summary)):
        check_finite_json(obj, name)
        leaks = find_privacy_leaks(obj)
        if leaks:
            raise ValueError(f"Privacy leaks in {name}: {leaks}")
        if "history" in obj:
            raise ValueError(f"Raw history bloat not stripped from {name}")

    expected_summary = build_summary(
        s1,
        d0r,
        s1_sanitized_sha256=sha256_hex(s1_bytes),
        d0r_sanitized_sha256=sha256_hex(d0r_bytes),
    )
    if summary != expected_summary:
        raise ValueError("c63_negative_control_summary.json does not match sanitized receipts")

    return {"passed": True, "files_checked": 3, "lineage_match": summary["lineage_lora_sha256_match"]}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Sanitize and archive live c63 negative-control receipts.")
    parser.add_argument("--s1-path", type=Path, default=None)
    parser.add_argument("--d0r-path", type=Path, default=None)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--check", action="store_true", help="Verify committed sanitized receipts.")
    args = parser.parse_args(argv)

    if args.check:
        report = check_sanitized_dir(args.out_dir)
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0

    if args.s1_path is None or args.d0r_path is None:
        parser.error("Provide both --s1-path and --d0r-path, or use --check")
    digests = archive_from_paths(args.s1_path, args.d0r_path, args.out_dir)
    print(json.dumps(digests, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
