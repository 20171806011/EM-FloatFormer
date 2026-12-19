"""Six-Package Checkpoint E1 Assembler & Fail-Closed Auditor (`e1_six_package_bundler.py`).

Assembles and audits all 6 Dot2API #58 Checkpoint E1 packages:
  1. `pkg_1_gate_ticket_and_poison_pills`: signed non-null `R2_GATE_TICKET_V2.json`,
     all 8 poison pills blocking downstream tickets, and legacy v1 rejection receipt.
  2. `pkg_2_role_and_data_split_ledger`: disjoint split registry (train/dev/pub128/
     confirm128/V1 blind64/V2 blind), spent `confirm32`, `ENG-8` regression-only,
     root/truth/table/prediction role definitions, missing-root zero-score policy.
  3. `pkg_3_track_1a_run_tickets_and_isolation`: `A-S1` `PASS_SIGNAL_GROUNDED`,
     `A-D0R` per-seed strict + counterfactual free suffix + D0R isolation, `A-S2`
     same-codec `A-S1` warm-start + `T1/T2/T12` balance + unique checkpoint, and
     batch-gradient / cache / backend parity receipt.
  4. `pkg_4_track_1bt_pub128_glrt_hol`: frozen strong-host `1B-T pub128`, decoupled
     pre-render table seal vs rendered prompt hash, alias-free CFO admission (`<pi/256`),
     calibrated GLRT controls, `1B-T-HOL` A-D with raw-G0 defect readout, wrong-root /
     power / null controls, uncovered & abstention ledger, primary contrast & clean NI.
  5. `pkg_5_reproducible_stats_replay_lean_ci`: reproducible effect / denominator /
     direction / family-correction report (`1C` cannot substitute for `1A`/`1B`),
     public replay manifest, and per-item Cloud-CI Lean URLs/axioms/assumptions.
  6. `pkg_6_oneshot_scorer_dryrun_signoff`: non-blind one-shot scorer dry-run
     confirming frozen system/entrypoint/permissions & missing-item HOLD behavior,
     plus independent sign-off manifest (`>= 2` roles, frozen gates, V2 independent seal).

If ANY single required file, required field, finite-number invariant, cross-package
cryptographic link, or gate threshold fails or is missing, emits:
    `HOLD_E1 / HOLD_BLIND`
and keeps `blind64` strictly `HOLD_BLIND_SEALED_UNTOUCHED`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import shutil
import sys
from typing import Any, Mapping, Sequence

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_waveb_runner"

from . import (
    BLIND64_HOLD_STATUS,
    CFO_TWO_HALF_SAFE_HALF_WIDTH_RAD,
    DISQUALIFIED_1BT_CODECS,
    E1_HOLD_VERDICT,
    E1_PACKAGE_NAMES,
    E1_READY_VERDICT,
    WAVEB_SPEC_ID,
)
from .waveb_l4_orchestrator import (
    assert_all_finite,
    assert_no_nulls,
    is_valid_sha256_hex,
    load_hmac_secret,
    load_json_strict,
    sha256_file,
    verify_poison_pill_receipt,
    verify_r2_gate_ticket_v2,
    write_json_lf_atomic,
)

# Exact required files per Dot2API #58 E1 package.
PACKAGE_REQUIRED_FILES: dict[str, tuple[str, ...]] = {
    "pkg_1_gate_ticket_and_poison_pills": (
        "R2_GATE_TICKET_V2.json",
        "poison_pill_receipt.json",
        "legacy_v1_rejection_receipt.json",
    ),
    "pkg_2_role_and_data_split_ledger": (
        "split_registry_e1.json",
        "role_schema_and_missing_root_policy.json",
        "root_isolation_audit.json",
    ),
    "pkg_3_track_1a_run_tickets_and_isolation": (
        "a_s1_ticket.json",
        "a_d0r_ticket.json",
        "a_s2_ticket.json",
        "parity_and_cache_equiv_receipt.json",
    ),
    "pkg_4_track_1bt_pub128_glrt_hol": (
        "pub128_eval_receipt.json",
        "cfo_admission_receipt.json",
        "glrt_calibration_receipt.json",
        "hol_1bt_receipt.json",
    ),
    "pkg_5_reproducible_stats_replay_lean_ci": (
        "reproducible_stats_report.json",
        "public_replay_manifest.json",
        "lean_ci_urls.json",
    ),
    "pkg_6_oneshot_scorer_dryrun_signoff": (
        "oneshot_scorer_dryrun_receipt.json",
        "independent_signoff_manifest.json",
    ),
}

ALLOWED_LEAN_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})
REQUIRED_SPLITS: tuple[str, ...] = (
    "train",
    "dev",
    "stage22_1bt_pub128",
    "stage22_r2_atomic_confirm128",
    "stage22_blind64",
    "stage22_blind128_v2",
    "stage22_atomic_confirm32",
    "eng_8_reg",
)
REQUIRED_1BT_ARMS: frozenset[str] = frozenset(
    {"RuleHost", "T_ORACLE", "T_EM2", "T_EDGE", "T_SINGER", "T_RAW_F", "T_B0_PHYS", "T_B0_PHYS_CAL"}
)
REQUIRED_GLRT_CONTROLS: frozenset[str] = frozenset(
    {"null", "bimodal", "wrong_root", "correlated_noise", "aliasing"}
)


def _is_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _is_num(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(float(v))


def _load_package_files(
    source_root: Path,
    pkg_name: str,
) -> tuple[dict[str, dict[str, Any]], dict[str, str], list[str], list[str]]:
    """Load and strict-validate JSON files for one E1 package."""
    pkg_dir = source_root / pkg_name
    loaded: dict[str, dict[str, Any]] = {}
    file_shas: dict[str, str] = {}
    missing: list[str] = []
    errors: list[str] = []

    if not pkg_dir.is_dir():
        for fname in PACKAGE_REQUIRED_FILES[pkg_name]:
            missing.append(f"{pkg_name}/{fname}")
        return loaded, file_shas, missing, [f"Missing package directory: {pkg_name}"]

    for fname in PACKAGE_REQUIRED_FILES[pkg_name]:
        fpath = pkg_dir / fname
        rel = f"{pkg_name}/{fname}"
        if not fpath.is_file():
            missing.append(rel)
            continue
        try:
            data = load_json_strict(fpath)
            assert_all_finite(data, rel)
            loaded[fname] = data
            file_shas[rel] = sha256_file(fpath)
        except Exception as exc:
            errors.append(f"Invalid JSON artifact {rel}: {exc}")

    return loaded, file_shas, missing, errors


def _require_no_nulls(data: Mapping[str, Any], label: str, errors: list[str]) -> bool:
    try:
        assert_no_nulls(data, label)
        return True
    except ValueError as exc:
        errors.append(str(exc))
        return False


def _audit_pkg_1(
    source_root: Path,
    loaded: dict[str, dict[str, Any]],
    missing: list[str],
    errors: list[str],
    *,
    hmac_secret: bytes | None,
    expected_key_id: str | None,
) -> dict[str, Any]:
    ticket_sha: str | None = None
    ticket_path = source_root / "pkg_1_gate_ticket_and_poison_pills" / "R2_GATE_TICKET_V2.json"
    if "R2_GATE_TICKET_V2.json" in loaded:
        t_res = verify_r2_gate_ticket_v2(
            ticket_path,
            hmac_secret=hmac_secret,
            expected_key_id=expected_key_id,
        )
        ticket_sha = t_res["ticket_sha256"]
        if not t_res["passed"]:
            errors.extend(f"pkg1.R2_GATE_TICKET_V2.json: {e}" for e in t_res["errors"])

    if "poison_pill_receipt.json" in loaded:
        ok, pp_errs = verify_poison_pill_receipt(
            loaded["poison_pill_receipt.json"],
            expected_ticket_sha256=ticket_sha,
        )
        if not ok:
            errors.extend(f"pkg1.poison_pill_receipt.json: {e}" for e in pp_errs)

    if "legacy_v1_rejection_receipt.json" in loaded:
        leg = loaded["legacy_v1_rejection_receipt.json"]
        if _require_no_nulls(leg, "pkg1.legacy_v1_rejection_receipt.json", errors):
            if leg.get("legacy_schema") != "stage22_r2_gate_ticket_v1":
                errors.append("pkg1.legacy_v1_rejection_receipt.json: legacy_schema must be stage22_r2_gate_ticket_v1")
            if leg.get("rejected") is not True:
                errors.append("pkg1.legacy_v1_rejection_receipt.json: rejected must be True")
            if leg.get("launch_authorized") is not False:
                errors.append("pkg1.legacy_v1_rejection_receipt.json: launch_authorized must be False")
            if leg.get("downstream_ticket_issued") is not False:
                errors.append("pkg1.legacy_v1_rejection_receipt.json: downstream_ticket_issued must be False")

    return {"ticket_sha256": ticket_sha}


def _audit_pkg_2(
    loaded: dict[str, dict[str, Any]],
    errors: list[str],
) -> None:
    if "split_registry_e1.json" in loaded:
        reg = loaded["split_registry_e1.json"]
        if _require_no_nulls(reg, "pkg2.split_registry_e1.json", errors):
            splits = reg.get("splits")
            if not isinstance(splits, dict):
                errors.append("pkg2.split_registry_e1.json: splits must be a dict")
            else:
                missing_splits = [s for s in REQUIRED_SPLITS if s not in splits]
                if missing_splits:
                    errors.append(f"pkg2.split_registry_e1.json: missing splits {missing_splits}")
                # Check explicit pairwise root disjointness when root lists are provided
                root_sets: dict[str, set[str]] = {}
                for sname, sinfo in splits.items():
                    if isinstance(sinfo, dict) and isinstance(sinfo.get("parent_root_ids"), list):
                        root_sets[sname] = set(str(x) for x in sinfo["parent_root_ids"])
                names = sorted(root_sets.keys())
                for i in range(len(names)):
                    for j in range(i + 1, len(names)):
                        ov = sorted(root_sets[names[i]] & root_sets[names[j]])
                        if ov:
                            errors.append(
                                f"pkg2.split_registry_e1.json: root overlap between {names[i]} and {names[j]}: {ov[:3]}"
                            )
            if reg.get("pairwise_parent_root_overlap_count") != 0:
                errors.append("pkg2.split_registry_e1.json: pairwise_parent_root_overlap_count must be 0")
            if reg.get("confirm32_status") != "SPENT":
                errors.append("pkg2.split_registry_e1.json: confirm32_status must be 'SPENT'")
            if reg.get("eng8_role") != "REGRESSION_ONLY":
                errors.append("pkg2.split_registry_e1.json: eng8_role must be 'REGRESSION_ONLY'")
            if reg.get("v1_blind64_status") != "SEALED_UNTOUCHED":
                errors.append("pkg2.split_registry_e1.json: v1_blind64_status must be 'SEALED_UNTOUCHED'")
            if reg.get("v2_blind_disjoint_from_v1") is not True:
                errors.append("pkg2.split_registry_e1.json: v2_blind_disjoint_from_v1 must be True")
            if reg.get("blind64_read_by_v2_selection") is not False:
                errors.append("pkg2.split_registry_e1.json: blind64_read_by_v2_selection must be False")

    if "role_schema_and_missing_root_policy.json" in loaded:
        pol = loaded["role_schema_and_missing_root_policy.json"]
        if _require_no_nulls(pol, "pkg2.role_schema_and_missing_root_policy.json", errors):
            roles = pol.get("roles")
            req_roles = {"root", "truth", "table", "prediction"}
            if not isinstance(roles, dict) or not req_roles.issubset(roles.keys()):
                errors.append(f"pkg2.role_schema_and_missing_root_policy.json: roles must include {sorted(req_roles)}")
            for rk in ("missing_root_scoring_policy", "timeout_scoring_policy", "over_read_policy"):
                if pol.get(rk) != "SCORE_ZERO_KEEP_IN_DENOMINATOR":
                    errors.append(
                        f"pkg2.role_schema_and_missing_root_policy.json: {rk} must be 'SCORE_ZERO_KEEP_IN_DENOMINATOR'"
                    )
            if pol.get("silent_root_drop_allowed") is not False:
                errors.append("pkg2.role_schema_and_missing_root_policy.json: silent_root_drop_allowed must be False")

    if "root_isolation_audit.json" in loaded:
        iso = loaded["root_isolation_audit.json"]
        if _require_no_nulls(iso, "pkg2.root_isolation_audit.json", errors):
            if iso.get("all_pairs_disjoint") is not True:
                errors.append("pkg2.root_isolation_audit.json: all_pairs_disjoint must be True")
            if iso.get("overlap_violations") != []:
                errors.append("pkg2.root_isolation_audit.json: overlap_violations must be empty list")
            if not _is_int(iso.get("checked_pairs")) or int(iso["checked_pairs"]) < 10:
                errors.append("pkg2.root_isolation_audit.json: checked_pairs must be >= 10")
            if not is_valid_sha256_hex(iso.get("audit_sha256")):
                errors.append("pkg2.root_isolation_audit.json: invalid audit_sha256")


def _audit_pkg_3(
    loaded: dict[str, dict[str, Any]],
    errors: list[str],
) -> dict[str, Any]:
    ctx: dict[str, Any] = {
        "a_s1_codec": None,
        "a_s1_ckpt_sha": None,
        "a_d0r_ckpt_sha": None,
        "a_s2_codec": None,
        "frozen_ckpt_sha": None,
    }

    if "a_s1_ticket.json" in loaded:
        s1 = loaded["a_s1_ticket.json"]
        if _require_no_nulls(s1, "pkg3.a_s1_ticket.json", errors):
            if s1.get("status") != "PASS_SIGNAL_GROUNDED":
                errors.append(f"pkg3.a_s1_ticket.json: status must be 'PASS_SIGNAL_GROUNDED', got {s1.get('status')!r}")
            codec = s1.get("codec_name")
            if not isinstance(codec, str) or not codec or codec in DISQUALIFIED_1BT_CODECS:
                errors.append(f"pkg3.a_s1_ticket.json: invalid or disqualified codec_name {codec!r}")
            ctx["a_s1_codec"] = codec
            for k, lo in (("drop", 0.30), ("gold_logit_delta", 1.0)):
                if not _is_num(s1.get(k)) or float(s1[k]) < lo:
                    errors.append(f"pkg3.a_s1_ticket.json: {k} must be >= {lo}")
            if not _is_num(s1.get("same_pred_despite_shuffle_rate")) or float(s1["same_pred_despite_shuffle_rate"]) >= 0.50:
                errors.append("pkg3.a_s1_ticket.json: same_pred_despite_shuffle_rate must be < 0.50")
            if not _is_int(s1.get("phase_hits")) or int(s1["phase_hits"]) < 5 or s1.get("phase_total") != 8:
                errors.append("pkg3.a_s1_ticket.json: requires phase_hits >= 5 out of 8")
            if not _is_int(s1.get("strict_hits")) or int(s1["strict_hits"]) < 10 or s1.get("strict_total") != 40:
                errors.append("pkg3.a_s1_ticket.json: requires strict_hits >= 10 out of 40")
            if not _is_num(s1.get("tail16_single_ans")) or float(s1["tail16_single_ans"]) > 0.45:
                errors.append("pkg3.a_s1_ticket.json: tail16_single_ans must be <= 0.45")
            if not _is_num(s1.get("bypass_max_abs_diff")) or float(s1["bypass_max_abs_diff"]) != 0.0:
                errors.append("pkg3.a_s1_ticket.json: bypass_max_abs_diff must be 0.0")
            if s1.get("cache_intact") is not True:
                errors.append("pkg3.a_s1_ticket.json: cache_intact must be True")
            if s1.get("power_68_strict") != 0 or s1.get("null_68_strict") != 0:
                errors.append("pkg3.a_s1_ticket.json: power_68_strict and null_68_strict must be 0")
            if not is_valid_sha256_hex(s1.get("checkpoint_lora_sha256")):
                errors.append("pkg3.a_s1_ticket.json: invalid checkpoint_lora_sha256")
            else:
                ctx["a_s1_ckpt_sha"] = s1["checkpoint_lora_sha256"]

    if "a_d0r_ticket.json" in loaded:
        d0r = loaded["a_d0r_ticket.json"]
        if _require_no_nulls(d0r, "pkg3.a_d0r_ticket.json", errors):
            if d0r.get("root_gate_metric") != "comp_strict_roots":
                errors.append("pkg3.a_d0r_ticket.json: root_gate_metric must be 'comp_strict_roots'")
            if d0r.get("d0r_weights_migrated_to_s2") is not False:
                errors.append("pkg3.a_d0r_ticket.json: d0r_weights_migrated_to_s2 must be False")
            if not is_valid_sha256_hex(d0r.get("d0r_checkpoint_sha256")):
                errors.append("pkg3.a_d0r_ticket.json: invalid d0r_checkpoint_sha256")
            else:
                ctx["a_d0r_ckpt_sha"] = d0r["d0r_checkpoint_sha256"]
            seeds = d0r.get("seeds")
            if not isinstance(seeds, list) or len(seeds) < 3:
                errors.append("pkg3.a_d0r_ticket.json: requires >= 3 seeds")
            else:
                pooled_strict = 0
                pooled_n = 0
                for idx, entry in enumerate(seeds):
                    if not isinstance(entry, dict):
                        errors.append(f"pkg3.a_d0r_ticket.json: seeds[{idx}] must be dict")
                        continue
                    sr = entry.get("strict_roots")
                    nr = entry.get("n_roots")
                    if not _is_int(sr) or not _is_int(nr) or nr != 16:
                        errors.append(f"pkg3.a_d0r_ticket.json: seeds[{idx}] requires integer strict_roots with n_roots==16")
                        continue
                    if sr < 13:
                        errors.append(f"pkg3.a_d0r_ticket.json: seeds[{idx}] strict_roots={sr} < 13")
                    pooled_strict += sr
                    pooled_n += nr
                    for bk in ("b_given_gold_a_t1", "b_given_gold_a_t2", "b_given_gold_a_t12"):
                        if not _is_int(entry.get(bk)) or int(entry[bk]) < 15:
                            errors.append(f"pkg3.a_d0r_ticket.json: seeds[{idx}].{bk} must be >= 15")
                    if not _is_num(entry.get("abs_flip_minus_clean_ce")) or float(entry["abs_flip_minus_clean_ce"]) > 0.25:
                        errors.append(f"pkg3.a_d0r_ticket.json: seeds[{idx}].abs_flip_minus_clean_ce must be <= 0.25")
                    if entry.get("free_suffix_cf_checked") is not True:
                        errors.append(f"pkg3.a_d0r_ticket.json: seeds[{idx}].free_suffix_cf_checked must be True")
                    if entry.get("legal_wrong_a_recomputed_ok") is not True:
                        errors.append(f"pkg3.a_d0r_ticket.json: seeds[{idx}].legal_wrong_a_recomputed_ok must be True")
                    if "t1_t2_t12_joint_root_score" not in entry or not _is_num(entry["t1_t2_t12_joint_root_score"]):
                        errors.append(f"pkg3.a_d0r_ticket.json: seeds[{idx}] missing finite t1_t2_t12_joint_root_score")
                if pooled_n > 0 and pooled_strict * 48 < 44 * pooled_n:
                    errors.append(
                        f"pkg3.a_d0r_ticket.json: pooled strict {pooled_strict}/{pooled_n} below 44/48 rate"
                    )
            ctrls = d0r.get("controls")
            if not isinstance(ctrls, dict):
                errors.append("pkg3.a_d0r_ticket.json: missing controls object")
            elif ctrls.get("power_68_strict") != 0 or ctrls.get("null_68_strict") != 0 or ctrls.get("twin_cache_identical") is not True:
                errors.append("pkg3.a_d0r_ticket.json: controls failed")

    if "a_s2_ticket.json" in loaded:
        s2 = loaded["a_s2_ticket.json"]
        if _require_no_nulls(s2, "pkg3.a_s2_ticket.json", errors):
            codec = s2.get("codec_name")
            ctx["a_s2_codec"] = codec
            if not isinstance(codec, str) or not codec or codec in DISQUALIFIED_1BT_CODECS:
                errors.append(f"pkg3.a_s2_ticket.json: invalid or disqualified codec_name {codec!r}")
            if ctx["a_s1_codec"] is not None and codec != ctx["a_s1_codec"]:
                errors.append("pkg3.a_s2_ticket.json: codec_name must match a_s1_ticket.codec_name")
            if s2.get("resumed_from_stage") != "a_s1" or s2.get("resumed_from_a_d0r") is not False or s2.get("d0r_weights_migrated") is not False:
                errors.append("pkg3.a_s2_ticket.json: A-S2 must warm-start solely from matching-codec A-S1, never A-D0R")
            src_sha = s2.get("source_a_s1_lora_sha256")
            if not is_valid_sha256_hex(src_sha):
                errors.append("pkg3.a_s2_ticket.json: invalid source_a_s1_lora_sha256")
            else:
                if ctx["a_s1_ckpt_sha"] is not None and src_sha != ctx["a_s1_ckpt_sha"]:
                    errors.append("pkg3.a_s2_ticket.json: source_a_s1_lora_sha256 mismatches a_s1_ticket")
                if ctx["a_d0r_ckpt_sha"] is not None and src_sha == ctx["a_d0r_ckpt_sha"]:
                    errors.append("pkg3.a_s2_ticket.json: D0R isolation violation (source SHA matches A-D0R ckpt)")
            req_s2 = (
                ("b2_comp_strict_roots", 60, "b2_comp_n_roots", 64),
                ("cf64_strict_roots", 58, "cf64_n_roots", 64),
                ("nd64_strict_roots", 58, "nd64_n_roots", 64),
                ("t12_strict_roots", 14, "t12_n_roots", 16),
            )
            for hk, hmin, nk, nexp in req_s2:
                if not _is_int(s2.get(hk)) or int(s2[hk]) < hmin or s2.get(nk) != nexp:
                    errors.append(f"pkg3.a_s2_ticket.json: requires {hk} >= {hmin} out of {nexp}")
            ops = s2.get("b2_comp_op_counts")
            if not isinstance(ops, dict) or any((not _is_int(ops.get(k))) or int(ops[k]) <= 0 for k in ("T1", "T2", "T12")):
                errors.append("pkg3.a_s2_ticket.json: b2_comp_op_counts must have positive counts for T1, T2, and T12")
            if s2.get("ctrl_power_68_strict") != 0 or s2.get("ctrl_null_68_strict") != 0 or not _is_int(s2.get("ctrl_n")) or int(s2["ctrl_n"]) < 64:
                errors.append("pkg3.a_s2_ticket.json: control counts failed (requires 0/64+)")
            if s2.get("wsd_selector_split_disjoint_from_confirm") is not True:
                errors.append("pkg3.a_s2_ticket.json: wsd_selector_split_disjoint_from_confirm must be True")
            if not isinstance(s2.get("per_seed_strict_and_cf_records"), list) or not s2["per_seed_strict_and_cf_records"]:
                errors.append("pkg3.a_s2_ticket.json: missing per_seed_strict_and_cf_records")
            fsha = s2.get("unique_frozen_checkpoint_sha256")
            if not is_valid_sha256_hex(fsha):
                errors.append("pkg3.a_s2_ticket.json: invalid unique_frozen_checkpoint_sha256")
            else:
                ctx["frozen_ckpt_sha"] = fsha

    if "parity_and_cache_equiv_receipt.json" in loaded:
        par = loaded["parity_and_cache_equiv_receipt.json"]
        if _require_no_nulls(par, "pkg3.parity_and_cache_equiv_receipt.json", errors):
            if not _is_num(par.get("bypass_max_abs_diff")) or float(par["bypass_max_abs_diff"]) != 0.0:
                errors.append("pkg3.parity_and_cache_equiv_receipt.json: bypass_max_abs_diff must be 0.0")
            if not _is_num(par.get("batch_vs_serial_grad_cos")) or float(par["batch_vs_serial_grad_cos"]) < 0.9999:
                errors.append("pkg3.parity_and_cache_equiv_receipt.json: batch_vs_serial_grad_cos must be >= 0.9999")
            for bk in (
                "grad_norm_ratio_within_tol",
                "per_layer_parity_ok",
                "zero_grad_rules_match",
                "target_mask_identical",
                "optimizer_single_step_within_tol",
                "right_padding_serial_equiv_ok",
                "cache_serial_equiv_ok",
                "backend_tuple_locked",
            ):
                if par.get(bk) is not True:
                    errors.append(f"pkg3.parity_and_cache_equiv_receipt.json: {bk} must be True")
            if not par.get("backend_tuple"):
                errors.append("pkg3.parity_and_cache_equiv_receipt.json: backend_tuple must be non-empty")
            bw0 = par.get("base_frozen_weights_sha256_start")
            bw1 = par.get("base_frozen_weights_sha256_end")
            if not is_valid_sha256_hex(bw0) or not is_valid_sha256_hex(bw1) or bw0 != bw1:
                errors.append("pkg3.parity_and_cache_equiv_receipt.json: frozen base weight SHA mismatch or invalid")

    return ctx


def _audit_pkg_4(
    loaded: dict[str, dict[str, Any]],
    errors: list[str],
    *,
    pkg3_ctx: Mapping[str, Any],
) -> None:
    if "pub128_eval_receipt.json" in loaded:
        ev = loaded["pub128_eval_receipt.json"]
        if _require_no_nulls(ev, "pkg4.pub128_eval_receipt.json", errors):
            if ev.get("base_split") != "stage22_1bt_pub128" or ev.get("n_roots") != 128:
                errors.append("pkg4.pub128_eval_receipt.json: requires base_split='stage22_1bt_pub128' and n_roots=128")
            hsha = ev.get("frozen_host_checkpoint_sha256")
            if not is_valid_sha256_hex(hsha):
                errors.append("pkg4.pub128_eval_receipt.json: invalid frozen_host_checkpoint_sha256")
            elif pkg3_ctx.get("frozen_ckpt_sha") is not None and hsha != pkg3_ctx["frozen_ckpt_sha"]:
                errors.append("pkg4.pub128_eval_receipt.json: frozen_host_checkpoint_sha256 mismatches a_s2_ticket")
            if ev.get("host_trainable_params_after_freeze") != 0 or ev.get("host_frozen_weights_unchanged") is not True:
                errors.append("pkg4.pub128_eval_receipt.json: host must be strictly frozen (0 trainable params)")
            codec = ev.get("codec_name")
            if not isinstance(codec, str) or not codec or codec in DISQUALIFIED_1BT_CODECS:
                errors.append(f"pkg4.pub128_eval_receipt.json: invalid or disqualified codec_name {codec!r}")
            if pkg3_ctx.get("a_s2_codec") is not None and codec != pkg3_ctx["a_s2_codec"]:
                errors.append("pkg4.pub128_eval_receipt.json: codec_name mismatches a_s2_ticket")
            if ev.get("pre_render_seal_separated_from_rendered_sha256") is not True:
                errors.append("pkg4.pub128_eval_receipt.json: pre_render_seal_separated_from_rendered_sha256 must be True")
            c_sha = ev.get("sample_canonical_table_sha256")
            r_sha = ev.get("sample_rendered_prompt_sha256")
            if not is_valid_sha256_hex(c_sha) or not is_valid_sha256_hex(r_sha):
                errors.append("pkg4.pub128_eval_receipt.json: invalid canonical or rendered SHA-256")
            elif codec != "table_352" and c_sha == r_sha:
                errors.append("pkg4.pub128_eval_receipt.json: compact rendered prompt SHA must differ from canonical table SHA")
            arms = ev.get("co_primary_and_diagnostic_arms")
            if not isinstance(arms, dict) or not REQUIRED_1BT_ARMS.issubset(arms.keys()):
                errors.append(f"pkg4.pub128_eval_receipt.json: arms must include {sorted(REQUIRED_1BT_ARMS)}")
            pdc = ev.get("primary_degraded_contrast")
            if not isinstance(pdc, dict) or not _is_num(pdc.get("one_sided_95_lb")) or float(pdc["one_sided_95_lb"]) <= 0.20 or float(pdc.get("delta_min_threshold", -1.0)) != 0.20:
                errors.append("pkg4.pub128_eval_receipt.json: primary_degraded_contrast LB must be > +0.20")
            cni = ev.get("clean_noninferiority")
            if not isinstance(cni, dict) or not _is_num(cni.get("one_sided_95_lb")) or float(cni["one_sided_95_lb"]) <= -0.05 or float(cni.get("margin", -1.0)) != 0.05:
                errors.append("pkg4.pub128_eval_receipt.json: clean_noninferiority LB must be > -0.05 (margin 0.05)")
            if ev.get("root_pairing_verified") is not True or ev.get("n_four_distinct_q_eq_1") is not True:
                errors.append("pkg4.pub128_eval_receipt.json: root pairing or n_four_distinct_q_eq_1 failed")
            if not _is_num(ev.get("c3_triangle_cut_acc")) or float(ev["c3_triangle_cut_acc"]) > 0.33:
                errors.append("pkg4.pub128_eval_receipt.json: c3_triangle_cut_acc must be <= 0.33")
            unc = ev.get("uncovered_and_abstention_ledger")
            if not isinstance(unc, dict) or unc.get("all_accounted_in_denominator") is not True:
                errors.append("pkg4.pub128_eval_receipt.json: uncovered_and_abstention_ledger incomplete")
            ctrls = ev.get("controls")
            if not isinstance(ctrls, dict):
                errors.append("pkg4.pub128_eval_receipt.json: missing controls")
            else:
                if (
                    not _is_int(ctrls.get("ctrl_n")) or int(ctrls["ctrl_n"]) < 128
                    or ctrls.get("power_68_strict") != 0
                    or ctrls.get("null_68_strict") != 0
                    or ctrls.get("wrong_root_strict") != 0
                    or ctrls.get("twin_cache_identical") is not True
                ):
                    errors.append("pkg4.pub128_eval_receipt.json: control audit failed (requires 0/128+)")
            ost = ev.get("oracle_snr_transfer")
            if not isinstance(ost, dict):
                errors.append("pkg4.pub128_eval_receipt.json: missing oracle_snr_transfer")
            else:
                snr10 = ost.get("snr_10db_hits")
                drop0 = ost.get("drop_vs_10db_0")
                drop5 = ost.get("drop_vs_10db_5")
                if (
                    not _is_int(ost.get("snr_0db_hits")) or int(ost["snr_0db_hits"]) < 58
                    or not _is_int(ost.get("snr_5db_hits")) or int(ost["snr_5db_hits"]) < 58
                    or ost.get("snr_0db_n") != 64 or ost.get("snr_5db_n") != 64
                    or not _is_int(drop0) or int(drop0) < 0 or int(drop0) > 3
                    or not _is_int(drop5) or int(drop5) < 0 or int(drop5) > 3
                    or (snr10 is not None and (not _is_int(snr10) or int(snr10) - int(ost["snr_0db_hits"]) > 3 or int(snr10) - int(ost["snr_5db_hits"]) > 3))
                ):
                    errors.append("pkg4.pub128_eval_receipt.json: oracle_snr_transfer failed (>=58/64 and <=3/64 drop vs 10 dB)")

    if "cfo_admission_receipt.json" in loaded:
        cfo = loaded["cfo_admission_receipt.json"]
        if _require_no_nulls(cfo, "pkg4.cfo_admission_receipt.json", errors):
            if cfo.get("phase_branch") != "[-pi, pi)":
                errors.append("pkg4.cfo_admission_receipt.json: phase_branch must be '[-pi, pi)'")
            hw = cfo.get("safe_half_width_rad")
            if not _is_num(hw) or not (0.0 < float(hw) < CFO_TWO_HALF_SAFE_HALF_WIDTH_RAD):
                errors.append("pkg4.cfo_admission_receipt.json: safe_half_width_rad must be strictly < pi/256")
            if cfo.get("alias_free_qualified") is not True:
                errors.append("pkg4.cfo_admission_receipt.json: alias_free_qualified must be True")
            if cfo.get("q4_pi_not_silently_mapped_to_zero") is not True:
                errors.append("pkg4.cfo_admission_receipt.json: q4_pi_not_silently_mapped_to_zero must be True")
            if cfo.get("crt_high_snr_only_tagged") is not True:
                errors.append("pkg4.cfo_admission_receipt.json: crt_high_snr_only_tagged must be True")
            if cfo.get("silent_pi_inversions") != 0:
                errors.append("pkg4.cfo_admission_receipt.json: silent_pi_inversions must be 0")

    if "glrt_calibration_receipt.json" in loaded:
        glrt = loaded["glrt_calibration_receipt.json"]
        if _require_no_nulls(glrt, "pkg4.glrt_calibration_receipt.json", errors):
            for sk in ("complex_variance_convention", "normalization"):
                if not isinstance(glrt.get(sk), str) or not glrt[sk].strip():
                    errors.append(f"pkg4.glrt_calibration_receipt.json: missing {sk}")
            if glrt.get("independent_calibration_performed") is not True:
                errors.append("pkg4.glrt_calibration_receipt.json: independent_calibration_performed must be True")
            ctrls = set(glrt.get("controls_evaluated", [])) if isinstance(glrt.get("controls_evaluated"), list) else set()
            if not REQUIRED_GLRT_CONTROLS.issubset(ctrls):
                errors.append(f"pkg4.glrt_calibration_receipt.json: controls_evaluated missing {sorted(REQUIRED_GLRT_CONTROLS - ctrls)}")
            for rk in ("false_admission_rate", "miss_rate", "coverage"):
                if not _is_num(glrt.get(rk)) or not (0.0 <= float(glrt[rk]) <= 1.0):
                    errors.append(f"pkg4.glrt_calibration_receipt.json: {rk} must be finite in [0, 1]")
            if glrt.get("out_of_regime_status") != "UNCERTIFIED":
                errors.append("pkg4.glrt_calibration_receipt.json: out_of_regime_status must be 'UNCERTIFIED'")
            if glrt.get("claims_alpha_level") is True and not str(glrt.get("tail_bound_or_calibration_model", "")).strip():
                errors.append("pkg4.glrt_calibration_receipt.json: alpha claim requires tail_bound_or_calibration_model")

    if "hol_1bt_receipt.json" in loaded:
        hol = loaded["hol_1bt_receipt.json"]
        if _require_no_nulls(hol, "pkg4.hol_1bt_receipt.json", errors):
            subs = hol.get("subpanels")
            if not isinstance(subs, dict) or not {"A", "B", "C", "D"}.issubset(subs.keys()):
                errors.append("pkg4.hol_1bt_receipt.json: subpanels must include A, B, C, D")
            if hol.get("raw_g0_defect_readout_used") is not True or hol.get("post_em2_g2_logged_separately") is not True:
                errors.append("pkg4.hol_1bt_receipt.json: must use raw G0 defect readout and log post-EM2 G2 separately")
            for sk in ("subpanel_a_pass", "subpanel_b_pass", "subpanel_c_pass", "subpanel_d_pass", "nd_subset_leak_checked_per_query"):
                if hol.get(sk) is not True:
                    errors.append(f"pkg4.hol_1bt_receipt.json: {sk} must be True")
            if hol.get("subpanel_d_silent_pi_inversions") != 0:
                errors.append("pkg4.hol_1bt_receipt.json: subpanel_d_silent_pi_inversions must be 0")


def _audit_pkg_5(
    loaded: dict[str, dict[str, Any]],
    errors: list[str],
) -> None:
    if "reproducible_stats_report.json" in loaded:
        sr = loaded["reproducible_stats_report.json"]
        if _require_no_nulls(sr, "pkg5.reproducible_stats_report.json", errors):
            effects = sr.get("effects")
            if not isinstance(effects, list) or not effects:
                errors.append("pkg5.reproducible_stats_report.json: effects must be a non-empty list")
            else:
                for idx, ef in enumerate(effects):
                    if not isinstance(ef, dict):
                        errors.append(f"pkg5.reproducible_stats_report.json: effects[{idx}] must be dict")
                        continue
                    for fk in ("name", "test_method"):
                        if not isinstance(ef.get(fk), str) or not ef[fk].strip():
                            errors.append(f"pkg5.reproducible_stats_report.json: effects[{idx}].{fk} missing")
                    if ef.get("direction") not in ("higher_is_better", "lower_is_better", "noninferiority"):
                        errors.append(f"pkg5.reproducible_stats_report.json: effects[{idx}].direction invalid")
                    if not _is_int(ef.get("denominator")) or int(ef["denominator"]) <= 0:
                        errors.append(f"pkg5.reproducible_stats_report.json: effects[{idx}].denominator must be > 0")
                    for nk in ("estimate", "numerator", "ci_lower", "ci_upper"):
                        if not _is_num(ef.get(nk)):
                            errors.append(f"pkg5.reproducible_stats_report.json: effects[{idx}].{nk} must be finite")
            fc = sr.get("family_correction")
            if not isinstance(fc, dict) or fc.get("method") not in ("intersection_union", "holm", "bonferroni"):
                errors.append("pkg5.reproducible_stats_report.json: invalid family_correction.method")
            elif not _is_num(fc.get("alpha_family")) or float(fc["alpha_family"]) > 0.05:
                errors.append("pkg5.reproducible_stats_report.json: family_correction.alpha_family must be <= 0.05")
            elif fc.get("method") in ("holm", "bonferroni") and isinstance(fc.get("p_values"), list) and len(fc["p_values"]) == 2:
                pv = sorted(float(x) for x in fc["p_values"] if _is_num(x))
                if len(pv) != 2:
                    errors.append("pkg5.reproducible_stats_report.json: family_correction.p_values must contain 2 finite values")
                elif fc["method"] == "holm" and not (pv[0] <= 0.025 and pv[1] <= 0.05):
                    errors.append("pkg5.reproducible_stats_report.json: holm family_correction failed (requires p1<=0.025, p2<=0.05)")
                elif fc["method"] == "bonferroni" and not (pv[0] <= 0.025 and pv[1] <= 0.025):
                    errors.append("pkg5.reproducible_stats_report.json: bonferroni family_correction failed (requires both<=0.025)")
            if sr.get("query_level_pvalues_in_headlines") is not False:
                errors.append("pkg5.reproducible_stats_report.json: query_level_pvalues_in_headlines must be False")
            if sr.get("fail_closed_exception_audit_passed") is not True:
                errors.append("pkg5.reproducible_stats_report.json: fail_closed_exception_audit_passed must be True")
            if sr.get("track_1c_substituted_for_1a_or_1b") is not False:
                errors.append("pkg5.reproducible_stats_report.json: track_1c_substituted_for_1a_or_1b must be False")

    if "public_replay_manifest.json" in loaded:
        rp = loaded["public_replay_manifest.json"]
        if _require_no_nulls(rp, "pkg5.public_replay_manifest.json", errors):
            cmds = rp.get("replay_commands")
            if not isinstance(cmds, list) or not cmds or not all(isinstance(c, str) and c.strip() for c in cmds):
                errors.append("pkg5.public_replay_manifest.json: replay_commands must be non-empty string list")
            arts = rp.get("replayed_artifacts")
            if not isinstance(arts, list) or not arts:
                errors.append("pkg5.public_replay_manifest.json: replayed_artifacts must be non-empty")
            else:
                for idx, a in enumerate(arts):
                    if not isinstance(a, dict) or a.get("reproduced_exact") is not True or not is_valid_sha256_hex(a.get("sha256")):
                        errors.append(f"pkg5.public_replay_manifest.json: replayed_artifacts[{idx}] failed verification")
            if rp.get("all_finite_json") is not True or rp.get("hygiene_clean") is not True:
                errors.append("pkg5.public_replay_manifest.json: all_finite_json and hygiene_clean must be True")

    if "lean_ci_urls.json" in loaded:
        ln = loaded["lean_ci_urls.json"]
        if _require_no_nulls(ln, "pkg5.lean_ci_urls.json", errors):
            if ln.get("frozen_nondeg_untouched") is not True:
                errors.append("pkg5.lean_ci_urls.json: frozen_nondeg_untouched must be True")
            thms = ln.get("theorems")
            if not isinstance(thms, list) or not thms:
                errors.append("pkg5.lean_ci_urls.json: theorems must be non-empty list")
            else:
                for idx, th in enumerate(thms):
                    if not isinstance(th, dict):
                        errors.append(f"pkg5.lean_ci_urls.json: theorems[{idx}] must be dict")
                        continue
                    if th.get("kind") not in ("theorem", "proposition", "hardware_assumption"):
                        errors.append(f"pkg5.lean_ci_urls.json: theorems[{idx}].kind invalid")
                    if th.get("ci_status") != "VERIFIED_IN_CLOUD_CI":
                        errors.append(f"pkg5.lean_ci_urls.json: theorems[{idx}].ci_status must be VERIFIED_IN_CLOUD_CI")
                    url = th.get("ci_run_url")
                    if not isinstance(url, str) or not url.startswith("https://github.com/") or "/actions/runs/" not in url:
                        errors.append(f"pkg5.lean_ci_urls.json: theorems[{idx}].ci_run_url invalid")
                    ax = th.get("axioms")
                    if not isinstance(ax, list) or not set(ax).issubset(ALLOWED_LEAN_AXIOMS):
                        errors.append(f"pkg5.lean_ci_urls.json: theorems[{idx}].axioms contains forbidden axiom")
                    if th.get("zero_sorry") is not True or th.get("zero_warnings") is not True:
                        errors.append(f"pkg5.lean_ci_urls.json: theorems[{idx}] must have zero_sorry and zero_warnings")
                    if not isinstance(th.get("assumptions"), list) or not th["assumptions"]:
                        errors.append(f"pkg5.lean_ci_urls.json: theorems[{idx}].assumptions must be non-empty list")
                if ln.get("claim_count_verified") != len(thms):
                    errors.append(
                        f"pkg5.lean_ci_urls.json: claim_count_verified={ln.get('claim_count_verified')} != len(theorems)={len(thms)}"
                    )


def _audit_pkg_6(
    loaded: dict[str, dict[str, Any]],
    errors: list[str],
    *,
    pkg3_ctx: Mapping[str, Any],
) -> None:
    if "oneshot_scorer_dryrun_receipt.json" in loaded:
        dr = loaded["oneshot_scorer_dryrun_receipt.json"]
        if _require_no_nulls(dr, "pkg6.oneshot_scorer_dryrun_receipt.json", errors):
            if dr.get("ran_on_blind64") is not False:
                errors.append("pkg6.oneshot_scorer_dryrun_receipt.json: dry-run must NOT touch blind64")
            if dr.get("dryrun_passed") is not True:
                errors.append("pkg6.oneshot_scorer_dryrun_receipt.json: dryrun_passed must be True")
            fsha = dr.get("frozen_checkpoint_sha256")
            if not is_valid_sha256_hex(fsha):
                errors.append("pkg6.oneshot_scorer_dryrun_receipt.json: invalid frozen_checkpoint_sha256")
            elif pkg3_ctx.get("frozen_ckpt_sha") is not None and fsha != pkg3_ctx["frozen_ckpt_sha"]:
                errors.append("pkg6.oneshot_scorer_dryrun_receipt.json: frozen_checkpoint_sha256 mismatches a_s2_ticket")
            for sk in ("frozen_system_id", "frozen_entrypoint"):
                if not isinstance(dr.get(sk), str) or not dr[sk].strip():
                    errors.append(f"pkg6.oneshot_scorer_dryrun_receipt.json: missing {sk}")
            for bk in (
                "permission_boundary_verified",
                "read_once_enforcement_tested",
                "post_unseal_gate_change_forbidden",
                "post_unseal_cherry_pick_forbidden",
                "v2_independent_seal_only",
                "synthetic_missing_item_triggered_hold",
            ):
                if dr.get(bk) is not True:
                    errors.append(f"pkg6.oneshot_scorer_dryrun_receipt.json: {bk} must be True")
            if dr.get("missing_item_verdict") != E1_HOLD_VERDICT:
                errors.append(f"pkg6.oneshot_scorer_dryrun_receipt.json: missing_item_verdict must be {E1_HOLD_VERDICT!r}")

    if "independent_signoff_manifest.json" in loaded:
        so = loaded["independent_signoff_manifest.json"]
        if _require_no_nulls(so, "pkg6.independent_signoff_manifest.json", errors):
            signoffs = so.get("signoffs")
            if not isinstance(signoffs, list) or len(signoffs) < 2:
                errors.append("pkg6.independent_signoff_manifest.json: requires >= 2 independent signoffs")
            else:
                roles_ok: set[str] = set()
                for idx, entry in enumerate(signoffs):
                    if not isinstance(entry, dict):
                        errors.append(f"pkg6.independent_signoff_manifest.json: signoffs[{idx}] must be dict")
                        continue
                    if (
                        entry.get("decision") == E1_READY_VERDICT
                        and entry.get("bundle_scope") == "E1_PRE_UNSEAL_REVIEW"
                        and isinstance(entry.get("signer_id"), str) and entry["signer_id"].strip()
                        and isinstance(entry.get("signed_at_utc"), str) and entry["signed_at_utc"].strip()
                    ):
                        roles_ok.add(str(entry.get("role")))
                if not {"independent_arbiter", "operator"}.issubset(roles_ok):
                    errors.append(
                        "pkg6.independent_signoff_manifest.json: signoffs must include valid independent_arbiter and operator"
                    )
            if so.get("gates_frozen_no_post_unseal_edit") is not True:
                errors.append("pkg6.independent_signoff_manifest.json: gates_frozen_no_post_unseal_edit must be True")
            if so.get("v1_blind64_status") != BLIND64_HOLD_STATUS:
                errors.append(f"pkg6.independent_signoff_manifest.json: v1_blind64_status must be {BLIND64_HOLD_STATUS!r}")
            if so.get("v2_blind_reviewed_independently") is not True:
                errors.append("pkg6.independent_signoff_manifest.json: v2_blind_reviewed_independently must be True")


def _write_bundle_sha256sums(bundle_dir: Path) -> str:
    entries: list[str] = []
    rels = sorted(
        p.relative_to(bundle_dir).as_posix()
        for p in bundle_dir.rglob("*")
        if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts and p.suffix != ".pyc"
    )
    for rel in rels:
        entries.append(f"{sha256_file(bundle_dir / rel)}  {rel}")
    raw = ("\n".join(entries) + "\n").encode("utf-8")
    out = bundle_dir / "SHA256SUMS"
    out.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def audit_and_bundle_e1(
    *,
    source_root: Path,
    out_bundle_dir: Path | None = None,
    hmac_secret: bytes | None = None,
    expected_key_id: str | None = None,
) -> dict[str, Any]:
    """Audit all 6 Dot2API #58 E1 packages and optionally assemble a verified bundle."""
    source_root = Path(source_root)
    package_reports: dict[str, dict[str, Any]] = {}
    all_file_shas: dict[str, str] = {}
    all_missing: list[str] = []
    all_blockers: list[str] = []

    pkg3_ctx: dict[str, Any] = {}
    loaded_by_pkg: dict[str, dict[str, dict[str, Any]]] = {}

    for pkg_name in E1_PACKAGE_NAMES:
        loaded, file_shas, missing, errors = _load_package_files(source_root, pkg_name)
        all_file_shas.update(file_shas)
        loaded_by_pkg[pkg_name] = loaded

        if pkg_name == "pkg_1_gate_ticket_and_poison_pills":
            _audit_pkg_1(
                source_root,
                loaded,
                missing,
                errors,
                hmac_secret=hmac_secret,
                expected_key_id=expected_key_id,
            )
        elif pkg_name == "pkg_2_role_and_data_split_ledger":
            _audit_pkg_2(loaded, errors)
        elif pkg_name == "pkg_3_track_1a_run_tickets_and_isolation":
            pkg3_ctx = _audit_pkg_3(loaded, errors)
        elif pkg_name == "pkg_4_track_1bt_pub128_glrt_hol":
            _audit_pkg_4(loaded, errors, pkg3_ctx=pkg3_ctx)
        elif pkg_name == "pkg_5_reproducible_stats_replay_lean_ci":
            _audit_pkg_5(loaded, errors)
        elif pkg_name == "pkg_6_oneshot_scorer_dryrun_signoff":
            _audit_pkg_6(loaded, errors, pkg3_ctx=pkg3_ctx)

        pkg_passed = (len(missing) == 0) and (len(errors) == 0)
        package_reports[pkg_name] = {
            "passed": pkg_passed,
            "missing_files": missing,
            "errors": errors,
            "verified_files": sorted(file_shas.keys()),
        }
        all_missing.extend(missing)
        all_blockers.extend(errors)

    all_passed = all(rep["passed"] for rep in package_reports.values())
    verdict = E1_READY_VERDICT if all_passed else E1_HOLD_VERDICT

    report: dict[str, Any] = {
        "schema": "stage22_e1_six_package_audit_v1",
        "spec_id": WAVEB_SPEC_ID,
        "verdict": verdict,
        "blind64_status": BLIND64_HOLD_STATUS,
        "ready_for_e1_signoff": all_passed,
        "all_six_packages_passed": all_passed,
        "packages_passed": sum(1 for r in package_reports.values() if r["passed"]),
        "packages_total": len(E1_PACKAGE_NAMES),
        "missing_count": len(all_missing),
        "blocker_count": len(all_blockers),
        "missing_files": sorted(all_missing),
        "blockers": all_blockers,
        "packages": package_reports,
        "file_sha256s": {k: all_file_shas[k] for k in sorted(all_file_shas.keys())},
    }

    if out_bundle_dir is not None:
        out_dir = Path(out_bundle_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        # Copy only verified files present in source_root to preserve exact lineage.
        for rel in sorted(all_file_shas.keys()):
            src = source_root / rel
            dst = out_dir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
        write_json_lf_atomic(out_dir / "e1_audit_report.json", report)
        _write_bundle_sha256sums(out_dir)

    return report


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="e1_six_package_bundler",
        description="Assemble and fail-closed audit all 6 Dot2API #58 Checkpoint E1 packages.",
    )
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--out-bundle-dir", type=Path, default=None)
    parser.add_argument("--hmac-key-file", type=Path, default=None)
    parser.add_argument("--key-id", type=str, default=None)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    secret: bytes | None = None
    if args.hmac_key_file is not None:
        secret = load_hmac_secret(key_file=args.hmac_key_file)
    else:
        try:
            secret = load_hmac_secret()
        except Exception:
            secret = None
    rep = audit_and_bundle_e1(
        source_root=args.source_root,
        out_bundle_dir=args.out_bundle_dir,
        hmac_secret=secret,
        expected_key_id=args.key_id,
    )
    print(
        json.dumps(
            {
                "verdict": rep["verdict"],
                "packages_passed": rep["packages_passed"],
                "missing_count": rep["missing_count"],
                "blocker_count": rep["blocker_count"],
            },
            sort_keys=True,
        ),
        flush=True,
    )
    return 0 if rep["all_six_packages_passed"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
