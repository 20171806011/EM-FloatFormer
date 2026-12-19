"""Post-Q5 Checkpoint E1 Six-Package Assembler & Fail-Closed Hydrator.

Reads sanitized `q0..q5` Wave-B receipts from `--waveb-dir` alongside locked
repository governance artifacts (`R2_GATE_TICKET_V2.json`, `SPLIT_REGISTRY_V2.json`,
`FORMAL_THEOREM_MAP_V2.json`, `glrt_calibration_table.json`, verifier v3.1 audit,
and `PB-v2` real-RF archive audit), validates ALL 6 Dot #58 + Dot #59 Checkpoint E1
packages (`E1-1..E1-6`) strictly fail-closed, and emits:
  - `e1_sixpack_manifest.json` (pure LF, UTF-8 without BOM, finite JSON, zero host paths)
  - `dot_e1_signoff_dossier.md` (ready-to-send sign-off dossier with exact missing-evidence table)

Emits `READY_FOR_E1_SIGNOFF` iff ALL 6 packages pass with live non-mock evidence;
otherwise emits `HOLD_E1`. Unconditionally locks `blind64_status = "SEALED_UNTOUCHED"`,
never accesses real `stage22_blind64`, never mints `stage22_blind128_v2`, and never
invokes local Lean, GPU, or network services.

CLI usage:
    python -B research/stage22_e1_hydrator/hydrate_e1_sixpack.py --waveb-dir <dir> --out-dir <dir> [--allow-hold]
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_e1_hydrator"

from research.stage22_r2_audit.verify_splits_v2 import (
    SplitRegistryVerificationError,
    verify_split_registry_v2,
)
from research.stage22_ticket_v2 import DOT58_POISON_PILL_IDS
from research.stage22_ticket_v2.build_ticket_v2 import validate_ticket_v2_obj
from research.stage22_ticket_v2.dot58_8_poison_pills import run_all_poison_pills

from . import (
    ALLOWED_LEAN_AXIOMS,
    BANNED_CODEC_ALIASES,
    BLIND64_STATUS_LOCKED,
    CERTIFIED_BNB_METHOD,
    CLOUD_LEAN_RUN_ID,
    CLOUD_LEAN_RUN_URL,
    E1_HYDRATOR_SPEC_ID,
    E1_MANIFEST_SCHEMA,
    LEAN_BASELINE_PUBLIC,
    LEAN_HW_ASSUMPTIONS_EXCLUDED,
    LEAN_ROLE_LEMMA_COUNT,
    LEAN_ROLE_PROPOSITION_COUNT,
    LEAN_ROLE_THEOREM_COUNT,
    LEAN_UNWRAP_DELTA_PUBLIC,
    LEAN_VERIFIED_TOTAL_PUBLIC,
    PACKAGE_IDS,
    PB_V2_HONEST_TAG,
    Q3_PREREG_SEEDS,
    VERDICT_HOLD,
    VERDICT_READY,
    is_finite_num,
    is_strict_bool,
    is_strict_int,
    is_valid_sha256_hex,
    load_json_strict,
    sha256_file_lf,
    write_json_lf_atomic,
    write_text_lf_atomic,
)
from .one_shot_blind_dryrun import (
    run_oneshot_blind_dryrun,
    verify_oneshot_dryrun_receipt,
)

DEFAULT_TICKET_REL: str = "research/stage22_ticket_v2/R2_GATE_TICKET_V2.json"
DEFAULT_SPLIT_REL: str = "research/stage22_r2_audit/SPLIT_REGISTRY_V2.json"
DEFAULT_FORMAL_REL: str = "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json"
DEFAULT_UNWRAP_CERT_REL: str = "research/stage22_formal_sync/stage22_cfo_unwrap_cert.json"
DEFAULT_GLRT_REL: str = "research/stage22_glrt_calib/glrt_calibration_table.json"
DEFAULT_VERIFIER_V31_REL: str = "publication/stage22_review_v31/baseline_audit_v31.json"
DEFAULT_PBV2_AUDIT_REL: str = "research/stage21_realrf_v2/results/stage21_o_v2_synthetic_audit.json"

ALLOWED_BLIND64_RECEIPT_TAGS: frozenset[str] = frozenset(
    {"SEALED_UNTOUCHED", "HOLD_BLIND_SEALED_UNTOUCHED"}
)
ALLOWED_BASE_SPLITS_PUB128: frozenset[str] = frozenset(
    {"s22_1bt_pub128_v1", "stage22_1bt_pub128", "stage22_1bt_v2_q5_pubconfirm128"}
)
ALLOWED_RAW_VIEWS: frozenset[str] = frozenset({"CLEAN", "T1", "T2", "T12"})


class _FindingCollector:
    """Collect structured pass/missing/fail findings per E1 package."""

    def __init__(self, package_id: str) -> None:
        self.package_id = package_id
        self.defects: list[dict[str, str]] = []
        self.evidence: dict[str, Any] = {}

    def add_defect(
        self,
        check_id: str,
        *,
        status: str,
        expected: str,
        observed: str,
        remediation: str,
    ) -> None:
        self.defects.append(
            {
                "package_id": self.package_id,
                "check_id": check_id,
                "status": status,
                "expected": expected,
                "observed": observed,
                "remediation": remediation,
            }
        )

    def finalize(self, title: str) -> dict[str, Any]:
        passed = len(self.defects) == 0
        return {
            "package_id": self.package_id,
            "title": title,
            "status": "PASS" if passed else VERDICT_HOLD,
            "passed": passed,
            "defect_count": len(self.defects),
            "defects": self.defects,
            "evidence": self.evidence,
        }


def _safe_rel_label(path: Path, base: Path) -> str:
    """Return a POSIX relative label without ever leaking host directories."""
    try:
        return path.resolve().relative_to(base.resolve()).as_posix()
    except ValueError:
        return path.name


def _resolve_stage_receipt(waveb_dir: Path, stage_id: str) -> tuple[Path | None, str]:
    candidates = (
        waveb_dir / stage_id / f"{stage_id}_receipt.json",
        waveb_dir / f"{stage_id}_receipt.json",
    )
    for cand in candidates:
        if cand.is_file():
            return cand, _safe_rel_label(cand, waveb_dir)
    return None, f"{stage_id}/{stage_id}_receipt.json"


def _load_receipt_strict(
    col: _FindingCollector,
    check_prefix: str,
    path: Path | None,
    rel_label: str,
) -> tuple[dict[str, Any] | None, str | None]:
    if path is None or not path.is_file():
        col.add_defect(
            f"{check_prefix}_present",
            status="MISSING",
            expected=f"valid JSON receipt at {rel_label}",
            observed="FILE_MISSING",
            remediation=f"Provide live sanitized {rel_label}.",
        )
        return None, None
    try:
        data = load_json_strict(path)
        digest = sha256_file_lf(path)
        return data, digest
    except Exception as exc:
        col.add_defect(
            f"{check_prefix}_json_valid",
            status="FAIL",
            expected="UTF-8 no-BOM finite JSON with unique keys",
            observed=f"{type(exc).__name__}: {exc}",
            remediation=f"Regenerate clean finite JSON receipt {rel_label}.",
        )
        return None, None


def _is_banned_codec(codec_name: Any) -> bool:
    if not isinstance(codec_name, str) or not codec_name.strip():
        return True
    return codec_name.strip().lower() in BANNED_CODEC_ALIASES


def _check_dual_t_oracle_recomputed(
    hits_0db: Any,
    hits_5db: Any,
    hits_10db: Any,
    n_roots: Any,
) -> tuple[bool, str]:
    if not (
        is_strict_int(hits_0db)
        and is_strict_int(hits_5db)
        and is_strict_int(hits_10db)
        and is_strict_int(n_roots)
    ):
        return False, "non-integer T_ORACLE counts or denominator"
    h0, h5, h10, n = int(hits_0db), int(hits_5db), int(hits_10db), int(n_roots)
    if n != 64:
        return False, f"n_roots={n} != 64"
    if not (0 <= h0 <= n and 0 <= h5 <= n and 0 <= h10 <= n):
        return False, "counts out of [0, 64]"
    ok_abs = h0 >= 58 and h5 >= 58
    ok_drop = (h10 - h0) <= 3 and (h10 - h5) <= 3
    if not (ok_abs and ok_drop):
        return False, f"h0={h0}, h5={h5}, h10={h10} failed >=58 and <=3 drop vs 10dB"
    return True, f"h0={h0}/64, h5={h5}/64, h10={h10}/64"


# ---------------------------------------------------------------------------
# E1-1: Machine Tickets & 8 Poison Pills Zero-Ticket Verification (+ Q0 audit)
# ---------------------------------------------------------------------------

def _audit_e1_1(
    *,
    repo_root: Path,
    ticket_path: Path,
    waveb_dir: Path,
) -> tuple[dict[str, Any], dict[str, Any]]:
    col = _FindingCollector("E1-1")
    ctx: dict[str, Any] = {"q0_diagnostic_only": False, "q0_verdict": None}
    ticket, ticket_sha = _load_receipt_strict(
        col, "ticket_v2", ticket_path, _safe_rel_label(ticket_path, repo_root)
    )
    if ticket is not None:
        ticket_ok, errs = validate_ticket_v2_obj(ticket)
        if not ticket_ok or errs:
            detail = errs[0] if errs else "validate_ticket_v2_obj returned False"
            col.add_defect(
                "ticket_v2_schema",
                status="FAIL",
                expected="valid non-null R2_GATE_TICKET_V2.json",
                observed=f"{len(errs)} error(s): {detail}",
                remediation="Rebuild/fix R2_GATE_TICKET_V2.json without nulls or superseded V1 fields.",
            )
        else:
            col.evidence["ticket_v2"] = {
                "rel_path": _safe_rel_label(ticket_path, repo_root),
                "sha256_lf": ticket_sha,
                "schema": ticket.get("schema"),
                "spec_id": ticket.get("spec_id"),
                "launch_ticket_schema": ticket.get("launch_ticket_schema"),
                "reject_superseded_v1": ticket.get("reject_superseded_v1"),
                "reject_null_thresholds": ticket.get("reject_null_thresholds"),
            }

    try:
        pp_report = run_all_poison_pills()
        pill_results = pp_report.get("results", {})
        all_ids_ok = set(DOT58_POISON_PILL_IDS).issubset(pill_results.keys())
        all_blocked = bool(
            pp_report.get("all_8_blocked") is True
            and pp_report.get("blocked_count") == 8
            and pp_report.get("total_pills") == 8
            and pp_report.get("total_launch_tickets_issued") == 0
            and all_ids_ok
            and all(
                pill_results[pid].get("blocked") is True
                and pill_results[pid].get("launch_ticket_issued") is False
                for pid in DOT58_POISON_PILL_IDS
            )
        )
        col.evidence["poison_pills"] = {
            "blocked_count": pp_report.get("blocked_count"),
            "total_pills": pp_report.get("total_pills"),
            "total_launch_tickets_issued": pp_report.get("total_launch_tickets_issued"),
            "all_8_blocked": all_blocked,
        }
        if not all_blocked:
            col.add_defect(
                "poison_pills_zero_ticket",
                status="FAIL",
                expected="8/8 poison pills blocked and 0 downstream launch tickets issued",
                observed=f"blocked={pp_report.get('blocked_count')}/8, tickets={pp_report.get('total_launch_tickets_issued')}",
                remediation="Fix gatekeeper_v2.py until all 8 poison pills emit zero launch tickets.",
            )
    except Exception as exc:
        col.add_defect(
            "poison_pills_exec",
            status="FAIL",
            expected="run_all_poison_pills() succeeds with 0 tickets issued",
            observed=f"{type(exc).__name__}: {exc}",
            remediation="Repair dot58_8_poison_pills.py execution.",
        )

    # Read and audit Q0 receipt honestly (diagnostic SIGN probe never counts as live clamp cert)
    q0_path, q0_rel = _resolve_stage_receipt(waveb_dir, "q0")
    q0, q0_sha = _load_receipt_strict(col, "q0_receipt", q0_path, q0_rel)
    if q0 is not None:
        checks = q0.get("checks") if isinstance(q0.get("checks"), dict) else {}
        integrity_ok = bool(
            checks.get("bypass_zero") is True
            and checks.get("cache_intact") is True
            and checks.get("frozen_weights_intact") is True
        )
        verdict = str(q0.get("verdict", ""))
        diag_only = (
            verdict in ("PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT", "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT")
            or q0.get("is_diagnostic_only") is True
        )
        ctx["q0_diagnostic_only"] = diag_only
        ctx["q0_verdict"] = verdict
        if q0.get("is_mock") is not False:
            col.add_defect(
                "q0_live_non_mock",
                status="FAIL",
                expected="q0.is_mock == False",
                observed=repr(q0.get("is_mock")),
                remediation="Run live non-mock Q0 on L4 and supply sanitized q0_receipt.json.",
            )
        if q0.get("passed") is not True or not integrity_ok:
            col.add_defect(
                "q0_integrity",
                status="FAIL",
                expected="q0.passed == True with bypass_zero, cache_intact, frozen_weights_intact",
                observed=f"passed={q0.get('passed')!r}, verdict={verdict!r}, integrity_ok={integrity_ok}",
                remediation="Resolve Q0 integrity failure before E1 sign-off.",
            )
        if diag_only and (
            q0.get("live_gate_passed") is True
            or q0.get("full_q0_qualification_proven") is True
        ):
            col.add_defect(
                "q0_diag_honesty",
                status="FAIL",
                expected="diagnostic Q0 cannot report live_gate_passed=True or full_q0_qualification_proven=True",
                observed=f"live_gate_passed={q0.get('live_gate_passed')!r}, full_qual={q0.get('full_q0_qualification_proven')!r}",
                remediation="Record Q0 diagnostic-only honestly without claiming full clamp qualification (Dot #59 Blocker #1).",
            )
        col.evidence["q0_receipt"] = {
            "rel_path": q0_rel,
            "sha256_lf": q0_sha,
            "is_mock": q0.get("is_mock"),
            "verdict": verdict,
            "diagnostic_only": diag_only,
            "note": (
                "DIAGNOSTIC_SIGN_PROBE_ONLY_NOT_FULL_CLAMP_QUALIFICATION"
                if diag_only
                else "LIVE_Q0_RECEIPT_RECORDED"
            ),
        }

    return col.finalize("Machine Tickets, 8 Poison Pills (0 tickets) & Q0 Integrity"), ctx


# ---------------------------------------------------------------------------
# E1-2: Role & Data Ledger (SPLIT_REGISTRY_V2.json)
# ---------------------------------------------------------------------------

def _audit_e1_2(
    *,
    repo_root: Path,
    split_registry_path: Path,
) -> dict[str, Any]:
    col = _FindingCollector("E1-2")
    reg, reg_sha = _load_receipt_strict(
        col, "split_registry_v2", split_registry_path, _safe_rel_label(split_registry_path, repo_root)
    )
    if reg is None:
        return col.finalize("SPLIT_REGISTRY_V2 Disjointness & Blind Seal Ledger")

    try:
        vr = verify_split_registry_v2(reg, repo_root=repo_root)
    except (SplitRegistryVerificationError, Exception) as exc:
        col.add_defect(
            "split_registry_verify",
            status="FAIL",
            expected="0 overlaps, blind64==SEALED_UNTOUCHED, confirm32==SPENT, blind128_v2 unminted",
            observed=f"{type(exc).__name__}: {exc}",
            remediation="Restore verified SPLIT_REGISTRY_V2.json passing verify_split_registry_v2.",
        )
        return col.finalize("SPLIT_REGISTRY_V2 Disjointness & Blind Seal Ledger")

    legacy_map = {str(e.get("split_id")): e for e in reg.get("legacy_splits", []) if isinstance(e, dict)}
    new_map = {str(e.get("split_id")): e for e in reg.get("new_splits", []) if isinstance(e, dict)}

    b64 = legacy_map.get("stage22_blind64", {})
    c32 = legacy_map.get("stage22_atomic_confirm32", {})
    eng8 = legacy_map.get("stage19_eng8", {})
    b128 = new_map.get("stage22_blind128_v2", {})

    ov_count = vr.get("overlap_report", {}).get("overlap_count")
    if ov_count != 0:
        col.add_defect(
            "split_zero_overlap",
            status="FAIL",
            expected="overlap_count == 0",
            observed=repr(ov_count),
            remediation="Eliminate all pairwise split root-ID overlaps.",
        )
    if b64.get("canonical_state") != BLIND64_STATUS_LOCKED:
        col.add_defect(
            "blind64_sealed",
            status="FAIL",
            expected=BLIND64_STATUS_LOCKED,
            observed=repr(b64.get("canonical_state")),
            remediation="Keep stage22_blind64 SEALED_UNTOUCHED.",
        )
    if c32.get("canonical_state") != "SPENT" or c32.get("reusable_in_stage22_confirmatory") is not False:
        col.add_defect(
            "confirm32_spent",
            status="FAIL",
            expected="SPENT and reusable_in_stage22_confirmatory == False",
            observed=f"{c32.get('canonical_state')!r}/{c32.get('reusable_in_stage22_confirmatory')!r}",
            remediation="Mark stage22_atomic_confirm32 permanently SPENT.",
        )
    if (
        b128.get("canonical_state") != "MINT_ONLY_IF_V2_SUPERSEDES_V1"
        or b128.get("minted") is not False
        or b128.get("root_ids") != []
        or b128.get("manifest_sha256") is not None
    ):
        col.add_defect(
            "blind128_v2_unminted",
            status="FAIL",
            expected="MINT_ONLY_IF_V2_SUPERSEDES_V1, minted=False, root_ids=[], manifest_sha256=None",
            observed=f"state={b128.get('canonical_state')!r}, minted={b128.get('minted')!r}",
            remediation="Do not mint or populate stage22_blind128_v2 prior to V2 superseding V1.",
        )
    if eng8.get("reusable_in_stage22_confirmatory") is not False:
        col.add_defect(
            "eng8_regression_only",
            status="FAIL",
            expected="stage19_eng8 reusable_in_stage22_confirmatory == False",
            observed=repr(eng8.get("reusable_in_stage22_confirmatory")),
            remediation="Keep ENG-8 permanently regression-only.",
        )

    col.evidence = {
        "rel_path": _safe_rel_label(split_registry_path, repo_root),
        "sha256_lf": reg_sha,
        "overlap_report": vr.get("overlap_report"),
        "legacy_split_count": len(legacy_map),
        "new_split_count": len(new_map),
        "blind64_status": b64.get("canonical_state"),
        "confirm32_status": c32.get("canonical_state"),
        "blind128_v2_minted": b128.get("minted"),
        "blind128_v2_state": b128.get("canonical_state"),
        "eng8_regression_only": eng8.get("reusable_in_stage22_confirmatory") is False,
    }
    return col.finalize("SPLIT_REGISTRY_V2 Disjointness & Blind Seal Ledger")


# ---------------------------------------------------------------------------
# E1-3: Live Q1 (loaded-host 6-crit), Q2, Q3 (3-seed raw + T12 + ctrl), Q4
# ---------------------------------------------------------------------------

def _validate_raw_root_seed_view_records(
    d0r: Mapping[str, Any],
    seed_records: Sequence[Mapping[str, Any]],
) -> tuple[bool, str, int]:
    """Validate raw root x seed x view binary records without accepting rate reconstructions."""
    if d0r.get("reconstructed_from_rates") is True:
        return False, "reconstructed_from_rates=True forbidden (Dot #59 Blocker #2)", 0

    records: list[dict[str, Any]] = []
    top_raw = d0r.get("raw_root_seed_view_records")
    if isinstance(top_raw, list) and top_raw:
        for r in top_raw:
            if isinstance(r, dict):
                records.append(r)
    else:
        for sr in seed_records:
            s_val = sr.get("seed")
            sub = sr.get("raw_records") if isinstance(sr.get("raw_records"), list) else sr.get("records")
            if isinstance(sub, list):
                for r in sub:
                    if isinstance(r, dict):
                        row = dict(r)
                        if "seed" not in row and is_strict_int(s_val):
                            row["seed"] = int(s_val)
                        records.append(row)

    if not records:
        return False, "missing raw root x seed x view records", 0

    seeds_seen: set[int] = set()
    views_by_seed: dict[int, set[str]] = {}
    for idx, rec in enumerate(records):
        rid = rec.get("root_id")
        seed = rec.get("seed")
        view = rec.get("view_op")
        if not isinstance(rid, str) or not rid.strip():
            return False, f"record[{idx}] missing valid root_id", len(records)
        if not is_strict_int(seed):
            return False, f"record[{idx}] missing integer seed", len(records)
        if not isinstance(view, str) or view not in ALLOWED_RAW_VIEWS:
            return False, f"record[{idx}] invalid view_op={view!r}", len(records)
        has_binary = False
        for fk in ("a_exact", "b_exact_given_gold_a", "b_exact", "full_exact", "strict_exact"):
            if fk in rec:
                val = rec[fk]
                if not (is_strict_int(val) and int(val) in (0, 1)) and not is_strict_bool(val):
                    return False, f"record[{idx}].{fk} must be binary 0/1 or bool", len(records)
                has_binary = True
        if not has_binary:
            return False, f"record[{idx}] lacks any binary 0/1 outcome field", len(records)
        s_int = int(seed)
        seeds_seen.add(s_int)
        views_by_seed.setdefault(s_int, set()).add(view)

    req_seeds = set(Q3_PREREG_SEEDS)
    if not req_seeds.issubset(seeds_seen):
        return False, f"missing seeds in raw records: {sorted(req_seeds - seeds_seen)}", len(records)
    req_ivs = {"T1", "T2", "T12"}
    for s_int in sorted(req_seeds):
        miss = req_ivs - views_by_seed.get(s_int, set())
        if miss:
            return False, f"seed {s_int} missing raw intervention views {sorted(miss)}", len(records)
    return True, f"validated {len(records)} raw root x seed x view records across 3 seeds", len(records)


def _audit_e1_3(
    *,
    waveb_dir: Path,
    e11_ctx: Mapping[str, Any] | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    col = _FindingCollector("E1-3")
    ctx: dict[str, Any] = {
        "q1_backend_sha": None,
        "q4_winning_codec": None,
        "q4_champion_s2_sha": None,
    }

    # --- Q1: live loaded-host 6-criterion cert ---
    q1_path, q1_rel = _resolve_stage_receipt(waveb_dir, "q1")
    q1, q1_sha = _load_receipt_strict(col, "q1_receipt", q1_path, q1_rel)
    if q1 is not None:
        if q1.get("is_mock") is not False:
            col.add_defect(
                "q1_live_non_mock",
                status="FAIL",
                expected="q1.is_mock == False",
                observed=repr(q1.get("is_mock")),
                remediation="Run Q1 live on L4 (no --mock) and provide q1_receipt.json.",
            )
        verdict_q1 = q1.get("verdict")
        if q1.get("passed") is not True or verdict_q1 not in ("PASS", "PASS_FALLBACK_SERIAL"):
            col.add_defect(
                "q1_passed",
                status="FAIL",
                expected="passed=True and verdict in ('PASS', 'PASS_FALLBACK_SERIAL')",
                observed=f"passed={q1.get('passed')!r}, verdict={verdict_q1!r}",
                remediation="Pass live Q1 parity certification or certified serial fallback.",
            )
        bt = q1.get("backend_tuple")
        bt_sha = q1.get("backend_tuple_sha256")
        if not isinstance(bt, dict) or bt.get("tf32_enabled", True) is not False or not is_valid_sha256_hex(bt_sha):
            col.add_defect(
                "q1_backend_lock",
                status="FAIL",
                expected="backend_tuple.tf32_enabled == False and valid backend_tuple_sha256",
                observed=f"tf32={bt.get('tf32_enabled') if isinstance(bt, dict) else None!r}",
                remediation="Lock TF32=False backend tuple in live Q1 receipt.",
            )
        else:
            ctx["q1_backend_sha"] = bt_sha

        exec_mode = q1.get("execution_mode_locked")
        q14 = q1.get("q14_strict_6criterion_cert")
        if exec_mode not in ("BATCHED_CACHED", "SERIAL_B1_UNCACHED"):
            col.add_defect(
                "q1_exec_mode",
                status="FAIL",
                expected="'BATCHED_CACHED' or 'SERIAL_B1_UNCACHED'",
                observed=repr(exec_mode),
                remediation="Explicitly lock execution_mode_locked in Q1 receipt.",
            )
        if not isinstance(q14, dict):
            col.add_defect(
                "q1_loaded_host_cert",
                status="MISSING",
                expected="q14_strict_6criterion_cert with host_model_verified=True",
                observed="MISSING",
                remediation="Run live loaded-host 6-criterion cert (Dot #59 Blocker #1).",
            )
        else:
            if q14.get("host_model_verified") is not True:
                col.add_defect(
                    "q1_host_model_verified",
                    status="FAIL",
                    expected="q14_strict_6criterion_cert.host_model_verified == True",
                    observed=repr(q14.get("host_model_verified")),
                    remediation="Run 6-criterion parity cert on actual loaded L4 host, not synthetic toy.",
                )
            if q14.get("is_synthetic_toy") is not False:
                col.add_defect(
                    "q1_not_synthetic_toy",
                    status="FAIL",
                    expected="q14_strict_6criterion_cert.is_synthetic_toy == False",
                    observed=repr(q14.get("is_synthetic_toy")),
                    remediation="Replace synthetic CPU FP32 check with live loaded-host BF16 cert.",
                )
            if q14.get("is_mock_host") is not False:
                col.add_defect(
                    "q1_not_mock_host",
                    status="FAIL",
                    expected="q14_strict_6criterion_cert.is_mock_host == False",
                    observed=repr(q14.get("is_mock_host")),
                    remediation="Evaluate Q14 cert on real loaded Qwen3.5-4B host.",
                )
            if exec_mode == "BATCHED_CACHED":
                crit = q14.get("criteria")
                all_6_ok = (
                    isinstance(crit, dict)
                    and len(crit) == 6
                    and all(isinstance(v, dict) and v.get("passed") is True for v in crit.values())
                )
                if q14.get("passed") is not True or not all_6_ok:
                    col.add_defect(
                        "q1_6_criteria_passed",
                        status="FAIL",
                        expected="all 6 criteria passed=True for BATCHED_CACHED",
                        observed=f"passed={q14.get('passed')!r}, criteria_count={len(crit) if isinstance(crit, dict) else 0}",
                        remediation="Pass all 6 parity criteria or fall back to certified SERIAL_B1_UNCACHED.",
                    )
                if q14.get("lora_weights_restored_exact") is not True:
                    col.add_defect(
                        "q1_weights_restored",
                        status="FAIL",
                        expected="lora_weights_restored_exact == True",
                        observed=repr(q14.get("lora_weights_restored_exact")),
                        remediation="Verify exact SHA-256 LoRA restoration after parity probe.",
                    )
            elif exec_mode == "SERIAL_B1_UNCACHED":
                params = q1.get("execution_mode_params")
                serial_ok = (
                    isinstance(params, dict)
                    and params.get("selected_micro_batch_size") == 1
                    and params.get("use_prefix_cache") is False
                    and q1.get("fallback_to_serial_triggered") is True
                )
                if not serial_ok:
                    col.add_defect(
                        "q1_serial_verified",
                        status="FAIL",
                        expected="SERIAL_B1_UNCACHED with micro_batch_size=1, use_prefix_cache=False",
                        observed=repr(params),
                        remediation="Certify serial uncached fallback without batch kernels or cache.",
                    )

        q0_adv_mode_q1 = q1.get("q0_advancement_mode")
        q0_sci_q1 = q1.get("q0_scientific_ticket_issued")
        if (
            q0_adv_mode_q1 == "DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT"
            or q1.get("q0_opt_in_diagnostic_only") is True
            or (e11_ctx is not None and e11_ctx.get("q0_diagnostic_only") is True)
        ):
            if q0_sci_q1 is True or q0_adv_mode_q1 == "FULL_Q0_ARCHIVED_CKPT_QUALIFIED":
                col.add_defect(
                    "q1_q0_advancement_honesty",
                    status="FAIL",
                    expected="diagnostic Q0 cannot propagate q0_scientific_ticket_issued=True or FULL_Q0_ARCHIVED_CKPT_QUALIFIED",
                    observed=f"mode={q0_adv_mode_q1!r}, ticket={q0_sci_q1!r}",
                    remediation="Propagate q0_advancement_mode=DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT honestly without overclaiming clamp qualification.",
                )

        col.evidence["q1"] = {
            "rel_path": q1_rel,
            "sha256_lf": q1_sha,
            "is_mock": q1.get("is_mock"),
            "verdict": verdict_q1,
            "execution_mode_locked": exec_mode,
            "q0_advancement_mode": q0_adv_mode_q1,
            "host_model_verified": q14.get("host_model_verified") if isinstance(q14, dict) else None,
        }

    # --- Q2: diagnostic anchor (not Q3 init) ---
    q2_path, q2_rel = _resolve_stage_receipt(waveb_dir, "q2")
    q2, q2_sha = _load_receipt_strict(col, "q2_receipt", q2_path, q2_rel)
    if q2 is not None:
        if q2.get("is_mock") is not False:
            col.add_defect(
                "q2_live_non_mock",
                status="FAIL",
                expected="q2.is_mock == False",
                observed=repr(q2.get("is_mock")),
                remediation="Provide live non-mock q2_receipt.json.",
            )
        if q2.get("passed") is not True or q2.get("frozen_weights_immutable") is not True:
            col.add_defect(
                "q2_passed",
                status="FAIL",
                expected="q2.passed == True and frozen_weights_immutable == True",
                observed=f"passed={q2.get('passed')!r}, frozen={q2.get('frozen_weights_immutable')!r}",
                remediation="Verify live Q2 diagnostic anchor integrity.",
            )
        if ctx["q1_backend_sha"] is not None and q2.get("backend_tuple_sha256") != ctx["q1_backend_sha"]:
            col.add_defect(
                "q2_backend_match",
                status="FAIL",
                expected="q2.backend_tuple_sha256 == q1.backend_tuple_sha256",
                observed="MISMATCH",
                remediation="Run Q2 on the exact locked Q1 backend tuple.",
            )
        col.evidence["q2"] = {
            "rel_path": q2_rel,
            "sha256_lf": q2_sha,
            "is_mock": q2.get("is_mock"),
            "verdict": q2.get("verdict"),
            "role": "DIAGNOSTIC_ANCHOR_NOT_Q3_INIT",
        }

    # --- Q3: Stack v2 (A-S1, 3-seed A-D0R raw + q12_b_cond, A-S2 + indep T12 + POWER=0/NULL=0) ---
    q3_path, q3_rel = _resolve_stage_receipt(waveb_dir, "q3")
    q3, q3_sha = _load_receipt_strict(col, "q3_receipt", q3_path, q3_rel)
    if q3 is not None:
        if q3.get("is_mock") is not False:
            col.add_defect(
                "q3_live_non_mock",
                status="FAIL",
                expected="q3.is_mock == False",
                observed=repr(q3.get("is_mock")),
                remediation="Run live non-mock Q3 Stack v2 on L4.",
            )
        if (
            q3.get("passed") is not True
            or q3.get("verdict") != "PASS"
            or q3.get("live_gate_passed") is not True
            or q3.get("integrity_passed") is not True
            or q3.get("downstream_ticket_issued") is not True
        ):
            col.add_defect(
                "q3_live_verdict",
                status="FAIL",
                expected="verdict=PASS, live_gate_passed=True, integrity_passed=True, downstream_ticket_issued=True",
                observed=f"verdict={q3.get('verdict')!r}, live={q3.get('live_gate_passed')!r}",
                remediation="Satisfy all live Q3 gates before E1 sign-off.",
            )
        if ctx["q1_backend_sha"] is not None and q3.get("backend_tuple_sha256") != ctx["q1_backend_sha"]:
            col.add_defect(
                "q3_backend_match",
                status="FAIL",
                expected="q3.backend_tuple_sha256 == q1.backend_tuple_sha256",
                observed="MISMATCH",
                remediation="Run Q3 on the locked Q1 backend tuple.",
            )

        # A-S1 strict 6-condition intersection
        s1_sum = q3.get("a_s1_v2_receipt_summary") if isinstance(q3.get("a_s1_v2_receipt_summary"), dict) else {}
        s1_gate = s1_sum.get("strict_6_intersection") if isinstance(s1_sum.get("strict_6_intersection"), dict) else {}
        s1_cond6 = s1_gate.get("intersection_6_conditions") if isinstance(s1_gate.get("intersection_6_conditions"), dict) else {}
        s1_ckpt_sha = s1_sum.get("checkpoint_lora_sha256")
        if (
            s1_gate.get("passed") is not True
            or s1_gate.get("status") != "PASS_SIGNAL_GROUNDED"
            or s1_gate.get("downstream_ticket_issued") is not True
            or len(s1_cond6) != 6
            or not all(v is True for v in s1_cond6.values())
            or not is_valid_sha256_hex(s1_ckpt_sha)
        ):
            col.add_defect(
                "q3_a_s1_6cond",
                status="FAIL",
                expected="A-S1 PASS_SIGNAL_GROUNDED with all 6 conditions True and valid SHA",
                observed=f"status={s1_gate.get('status')!r}, passed={s1_gate.get('passed')!r}",
                remediation="Pass live A-S1 v2 strict 6-condition intersection.",
            )

        # A-D0R 3-seed + raw root x seed x view + q12_b_cond
        d0r = q3.get("a_d0r_3seed") if isinstance(q3.get("a_d0r_3seed"), dict) else {}
        seeds = d0r.get("seeds")
        seed_recs = d0r.get("seed_records")
        d0r_shas = d0r.get("seed_lora_sha256s")
        if seeds != list(Q3_PREREG_SEEDS) or not isinstance(seed_recs, list) or len(seed_recs) != 3:
            col.add_defect(
                "q3_ad0r_3seeds",
                status="FAIL",
                expected=f"seeds={list(Q3_PREREG_SEEDS)} and 3 seed_records",
                observed=f"seeds={seeds!r}, len={len(seed_recs) if isinstance(seed_recs, list) else 0}",
                remediation="Execute all 3 preregistered A-D0R seeds (22100, 22101, 22102).",
            )
        else:
            sum_strict = 0
            for idx, sr in enumerate(seed_recs):
                if not isinstance(sr, dict):
                    col.add_defect(
                        f"q3_ad0r_seed_{idx}",
                        status="FAIL",
                        expected="seed record dict",
                        observed=type(sr).__name__,
                        remediation="Emit valid per-seed A-D0R record.",
                    )
                    continue
                b2_sr = sr.get("b2_comp_strict_roots")
                ce_gap = sr.get("abs_flip_minus_clean_ce")
                if not is_strict_int(b2_sr) or int(b2_sr) < 13:
                    col.add_defect(
                        f"q3_ad0r_seed_{idx}_strict",
                        status="FAIL",
                        expected="b2_comp_strict_roots >= 13",
                        observed=repr(b2_sr),
                        remediation="Meet per-seed A-D0R >=13/16 threshold.",
                    )
                else:
                    sum_strict += int(b2_sr)
                if not is_finite_num(ce_gap) or float(ce_gap) > 0.25:
                    col.add_defect(
                        f"q3_ad0r_seed_{idx}_ce",
                        status="FAIL",
                        expected="abs_flip_minus_clean_ce <= 0.25",
                        observed=repr(ce_gap),
                        remediation="Satisfy A-D0R CE invariance bound <= 0.25.",
                    )
            if sum_strict < 44:
                col.add_defect(
                    "q3_ad0r_sum44",
                    status="FAIL",
                    expected="sum(b2_comp_strict_roots) >= 44/48",
                    observed=f"{sum_strict}/48",
                    remediation="Meet pooled A-D0R >=44/48 threshold.",
                )

            raw_ok, raw_msg, raw_cnt = _validate_raw_root_seed_view_records(d0r, seed_recs)
            if not raw_ok:
                col.add_defect(
                    "q3_raw_root_seed_view",
                    status="FAIL",
                    expected="raw root x seed x view binary records for 3 seeds x (T1, T2, T12)",
                    observed=raw_msg,
                    remediation="Persist raw root x seed x view records without rate reconstruction (Dot #59 Blocker #2).",
                )
            else:
                col.evidence["q3_raw_record_count"] = raw_cnt

        d0r_gate = d0r.get("gate") if isinstance(d0r.get("gate"), dict) else {}
        if d0r_gate.get("passed") is not True:
            col.add_defect(
                "q3_ad0r_gate_passed",
                status="FAIL",
                expected="a_d0r_3seed.gate.passed == True",
                observed=repr(d0r_gate.get("passed")),
                remediation="Pass A-D0R 3-seed gate prior to A-S2.",
            )

        q12_b = d0r.get("q12_b_condition_audit")
        q12_b_passed = bool(
            isinstance(q12_b, dict)
            and q12_b.get("reconstructed_from_rates") is not True
            and (
                q12_b.get("all_seeds_x_interventions_pass") is True
                or q12_b.get("passed") is True
            )
        )
        if not q12_b_passed:
            col.add_defect(
                "q3_q12_b_cond",
                status="FAIL",
                expected="q12_b_condition_audit.all_seeds_x_interventions_pass == True (or passed == True) from raw per-root records",
                observed=(
                    f"all_seeds_x_interventions_pass={q12_b.get('all_seeds_x_interventions_pass') if isinstance(q12_b, dict) else None!r}, "
                    f"passed={q12_b.get('passed') if isinstance(q12_b, dict) else None!r}, "
                    f"reconstructed={q12_b.get('reconstructed_from_rates') if isinstance(q12_b, dict) else None!r}"
                ),
                remediation="Include passing independent q12_b_condition_audit in Q3 conjunction (Dot #59 Blocker #2).",
            )
        if d0r.get("never_claim_48_independent_confirmation_roots") is not True:
            col.add_defect(
                "q3_48_root_caveat",
                status="FAIL",
                expected="never_claim_48_independent_confirmation_roots == True",
                observed=repr(d0r.get("never_claim_48_independent_confirmation_roots")),
                remediation="Set shared-root caveat flag honestly.",
            )

        # A-S2 + zero D0R leak + independent T12 + POWER=0 + NULL=0
        s2 = q3.get("a_s2_wsd512") if isinstance(q3.get("a_s2_wsd512"), dict) else {}
        s2_src = s2.get("source_a_s1_lora_sha256")
        s2_sha = s2.get("checkpoint_lora_sha256")
        if (
            s2.get("source_stage_verified") != "a_s1"
            or not is_valid_sha256_hex(s2_src)
            or (is_valid_sha256_hex(s1_ckpt_sha) and s2_src != s1_ckpt_sha)
            or s2.get("d0r_weights_migrated") is not False
            or s2.get("zero_d0r_to_s2_leak_verified") is not True
            or not is_valid_sha256_hex(s2_sha)
            or (isinstance(d0r_shas, list) and s2_src in d0r_shas)
        ):
            col.add_defect(
                "q3_as2_lineage_isolation",
                status="FAIL",
                expected="A-S2 warm-started strictly from matching A-S1 SHA, zero D0R migration/leak",
                observed=f"src_stage={s2.get('source_stage_verified')!r}, d0r_mig={s2.get('d0r_weights_migrated')!r}",
                remediation="Enforce strict A-S1 -> A-S2 lineage with zero A-D0R weight leakage.",
            )

        s2_gate = s2.get("a_s2_gate") if isinstance(s2.get("a_s2_gate"), dict) else {}
        s2_checks = s2_gate.get("checks") if isinstance(s2_gate.get("checks"), dict) else {}
        req_s2_keys = (
            "b2_comp_ge_60_64",
            "cf64_ge_58_64",
            "nondeg64_ge_58_64",
            "t12_ge_14_16",
            "power_68_zero",
            "null_68_zero",
        )
        if s2_gate.get("passed") is not True or not all(s2_checks.get(k) is True for k in req_s2_keys):
            col.add_defect(
                "q3_as2_gate",
                status="FAIL",
                expected=f"a_s2_gate.passed=True with all checks {list(req_s2_keys)}",
                observed=f"passed={s2_gate.get('passed')!r}, checks={s2_checks!r}",
                remediation="Pass all A-S2 thresholds with measured denominators.",
            )

        t12_native = s2.get("t12_independent_eval")
        t12_legacy = s2.get("independent_t12") if isinstance(s2.get("independent_t12"), dict) else q3.get("independent_t12")
        t12_candidates: list[tuple[str, dict[str, Any]]] = []
        if isinstance(t12_native, dict):
            t12_candidates.append(("t12_independent_eval", t12_native))
        if isinstance(t12_legacy, dict):
            t12_candidates.append(("independent_t12", t12_legacy))
        t12_primary_hits: int | None = None
        if not t12_candidates:
            col.add_defect(
                "q3_independent_t12",
                status="MISSING",
                expected="t12_independent_eval (or independent_t12) dict (never CF64 alias) >= 14/16",
                observed="MISSING",
                remediation="Evaluate independent T12 free-run panel (Dot #59 Blocker #2).",
            )
        else:
            for t12_lbl, t12_obj in t12_candidates:
                has_cnt = "strict_exact_count" in t12_obj
                has_raw = "strict_exact" in t12_obj
                cnt_val = t12_obj.get("strict_exact_count")
                raw_val = t12_obj.get("strict_exact")
                if has_cnt and has_raw:
                    counts_match = is_strict_int(cnt_val) and is_strict_int(raw_val) and int(cnt_val) == int(raw_val)
                    t12_hits = cnt_val if counts_match else None
                elif has_cnt:
                    counts_match = True
                    t12_hits = cnt_val
                else:
                    counts_match = True
                    t12_hits = raw_val
                t12_n = t12_obj.get("n_items")
                t12_recs = t12_obj.get("records")
                t12_cache_ok = t12_obj.get("cache_intact_all", True) is True
                if (
                    not counts_match
                    or t12_obj.get("independent_of_cf64_evaluator") is not True
                    or not t12_cache_ok
                    or not is_strict_int(t12_hits)
                    or not is_strict_int(t12_n)
                    or int(t12_n) < 16
                    or int(t12_hits) * 16 < 14 * int(t12_n)
                    or not isinstance(t12_recs, list)
                    or len(t12_recs) != int(t12_n)
                ):
                    col.add_defect(
                        "q3_independent_t12",
                        status="FAIL",
                        expected=f"{t12_lbl}: independent_of_cf64_evaluator=True, strict_exact[_count]>=14/16, n_items>=16 with full records",
                        observed=f"indep={t12_obj.get('independent_of_cf64_evaluator')!r}, {t12_hits}/{t12_n}, match={counts_match}",
                        remediation="Supply real independent T12 evaluation records (>=14/16).",
                    )
                elif t12_primary_hits is None:
                    t12_primary_hits = int(t12_hits)

        s2_dens = s2_gate.get("denominators") if isinstance(s2_gate.get("denominators"), dict) else {}
        p68_eval = s2.get("power_68_eval")
        n68_eval = s2.get("null_68_eval")
        s2_ctrl = s2.get("controls")
        native_ctrl_present = isinstance(p68_eval, dict) or isinstance(n68_eval, dict)
        p_cnt = p_den = n_cnt = n_den = None

        def _extract_ctrl_den(ev_obj: Mapping[str, Any], flat_key: str, gate_key: str) -> Any:
            if flat_key in ev_obj and ev_obj.get(flat_key) is not None:
                return ev_obj.get(flat_key)
            pe = ev_obj.get("panel_eval")
            if isinstance(pe, dict) and isinstance(pe.get("B2"), dict) and pe["B2"].get("n_roots") is not None:
                return pe["B2"].get("n_roots")
            if gate_key in s2_dens and s2_dens.get(gate_key) is not None:
                return s2_dens.get(gate_key)
            return s2_dens.get("b2_n")

        if native_ctrl_present:
            p_obj = p68_eval if isinstance(p68_eval, dict) else {}
            n_obj = n68_eval if isinstance(n68_eval, dict) else {}
            p_cnt = p_obj.get("power_68_count")
            p_den = _extract_ctrl_den(p_obj, "power_68_n", "power_68_n")
            n_cnt = n_obj.get("null_68_count")
            n_den = _extract_ctrl_den(n_obj, "null_68_n", "null_68_n")
            native_flags_ok = (
                p_obj.get("ctrl_twin_identical_all", True) is True
                and p_obj.get("cache_intact_all", True) is True
                and n_obj.get("ctrl_twin_identical_all", True) is True
                and n_obj.get("cache_intact_all", True) is True
            )
            if (
                not native_flags_ok
                or not is_strict_int(p_cnt) or int(p_cnt) != 0
                or not is_strict_int(p_den) or int(p_den) < 64
                or not is_strict_int(n_cnt) or int(n_cnt) != 0
                or not is_strict_int(n_den) or int(n_den) < 64
            ):
                col.add_defect(
                    "q3_controls_power_null_zero",
                    status="FAIL",
                    expected="measured power_68_eval=0/64+ and null_68_eval=0/64+ (never hardcoded bare 0)",
                    observed=f"POWER={p_cnt}/{p_den}, NULL={n_cnt}/{n_den}, flags_ok={native_flags_ok}",
                    remediation="Record measured A-S2 POWER_68 and NULL_68 counts and denominators >=64 (Dot #59 Blocker #2).",
                )

        if isinstance(s2_ctrl, dict) or not native_ctrl_present:
            c_obj = s2_ctrl if isinstance(s2_ctrl, dict) else {}
            cp_cnt = c_obj.get("power_68_count")
            cp_den = c_obj.get("power_68_n")
            cn_cnt = c_obj.get("null_68_count")
            cn_den = c_obj.get("null_68_n")
            if not native_ctrl_present:
                p_cnt, p_den, n_cnt, n_den = cp_cnt, cp_den, cn_cnt, cn_den
            if (
                not is_strict_int(cp_cnt) or int(cp_cnt) != 0
                or not is_strict_int(cp_den) or int(cp_den) < 64
                or not is_strict_int(cn_cnt) or int(cn_cnt) != 0
                or not is_strict_int(cn_den) or int(cn_den) < 64
            ):
                col.add_defect(
                    "q3_controls_power_null_zero",
                    status="FAIL",
                    expected="measured POWER=0/64+ and NULL=0/64+ (never hardcoded bare 0)",
                    observed=f"POWER={cp_cnt}/{cp_den}, NULL={cn_cnt}/{cn_den}",
                    remediation="Record measured A-S2 POWER_68 and NULL_68 counts and denominators >=64 (Dot #59 Blocker #2).",
                )

        wsd_sel = s2.get("wsd_blind_branch_selection")
        if isinstance(wsd_sel, dict) and wsd_sel.get("n_candidates") == 1:
            if (
                wsd_sel.get("selection_mode") != "FIXED_SINGLE_BRANCH_NOT_MULTI_BRANCH_SELECTION"
                or wsd_sel.get("validated_multi_branch_selection") is not False
            ):
                col.add_defect(
                    "q3_wsd_single_branch_label",
                    status="FAIL",
                    expected="FIXED_SINGLE_BRANCH_NOT_MULTI_BRANCH_SELECTION when n_candidates==1",
                    observed=repr(wsd_sel.get("selection_mode")),
                    remediation="Label single WSD candidate honestly as fixed branch (Dot #59 Blocker #2).",
                )

        col.evidence["q3"] = {
            "rel_path": q3_rel,
            "sha256_lf": q3_sha,
            "is_mock": q3.get("is_mock"),
            "verdict": q3.get("verdict"),
            "a_s1_status": s1_gate.get("status"),
            "q12_b_cond_passed": q12_b_passed,
            "independent_t12_hits": t12_primary_hits,
            "power_68": f"{p_cnt}/{p_den}",
            "null_68": f"{n_cnt}/{n_den}",
        }

    # --- Q4: 3-layer dual T_ORACLE + champion lineage ticket ---
    q4_path, q4_rel = _resolve_stage_receipt(waveb_dir, "q4")
    q4, q4_sha = _load_receipt_strict(col, "q4_receipt", q4_path, q4_rel)
    if q4 is not None:
        if q4.get("is_mock") is not False:
            col.add_defect(
                "q4_live_non_mock",
                status="FAIL",
                expected="q4.is_mock == False",
                observed=repr(q4.get("is_mock")),
                remediation="Run live non-mock Q4 multi-codec matrix on L4.",
            )
        if q4.get("passed") is not True or q4.get("verdict") != "PASS":
            col.add_defect(
                "q4_passed",
                status="FAIL",
                expected="q4.passed == True and q4.verdict == 'PASS'",
                observed=f"passed={q4.get('passed')!r}, verdict={q4.get('verdict')!r}",
                remediation="Pass live Q4 dual T_ORACLE codec gate.",
            )
        if ctx["q1_backend_sha"] is not None and q4.get("backend_tuple_sha256") != ctx["q1_backend_sha"]:
            col.add_defect(
                "q4_backend_match",
                status="FAIL",
                expected="q4.backend_tuple_sha256 == q1.backend_tuple_sha256",
                observed="MISMATCH",
                remediation="Run Q4 on the locked Q1 backend tuple.",
            )
        if q4.get("is_real_qwen_tokenizer") is not True:
            col.add_defect(
                "q4_real_tokenizer",
                status="FAIL",
                expected="is_real_qwen_tokenizer == True",
                observed=repr(q4.get("is_real_qwen_tokenizer")),
                remediation="Run Q4 with the pinned real Qwen3.5 tokenizer.",
            )
        if q4.get("banned_alpha63_verified_disqualified") is not True:
            col.add_defect(
                "q4_alpha63_banned",
                status="FAIL",
                expected="banned_alpha63_verified_disqualified == True",
                observed=repr(q4.get("banned_alpha63_verified_disqualified")),
                remediation="Verify alpha63 remains hard-banned as negative control only.",
            )

        win_codec = q4.get("winning_codec")
        val_codecs = q4.get("validated_codecs") if isinstance(q4.get("validated_codecs"), list) else []
        if _is_banned_codec(win_codec) or win_codec not in val_codecs:
            col.add_defect(
                "q4_winning_codec",
                status="FAIL",
                expected="non-banned winning_codec present in validated_codecs",
                observed=repr(win_codec),
                remediation="Select a valid signed-decimal winning codec (never alpha63).",
            )
        else:
            ctx["q4_winning_codec"] = str(win_codec)

        arms = q4.get("arm_metrics") if isinstance(q4.get("arm_metrics"), dict) else {}
        win_arm = arms.get(str(win_codec)) if isinstance(win_codec, str) else None
        if not isinstance(win_arm, dict):
            col.add_defect(
                "q4_winning_arm_metrics",
                status="MISSING",
                expected=f"arm_metrics[{win_codec!r}] dict",
                observed="MISSING",
                remediation="Emit full metrics for winning Q4 codec arm.",
            )
        else:
            dg = win_arm.get("dual_t_oracle_gate") if isinstance(win_arm.get("dual_t_oracle_gate"), dict) else {}
            ok_dual, dual_msg = _check_dual_t_oracle_recomputed(
                dg.get("hits_0db"), dg.get("hits_5db"), dg.get("hits_10db"), dg.get("n_roots")
            )
            if dg.get("passed") is not True or not ok_dual:
                col.add_defect(
                    "q4_dual_t_oracle",
                    status="FAIL",
                    expected="dual T_ORACLE >=58/64 AND <=3/64 drop vs 10dB",
                    observed=f"passed={dg.get('passed')!r}, {dual_msg}",
                    remediation="Satisfy both dual T_ORACLE conditions for winning codec.",
                )

            # 3-layer accuracy (Dot #59 Blocker #3): native 3-layer sub-dicts OR legacy three_layer_accuracy
            has_native_3layer = any(
                k in win_arm
                for k in (
                    "layer1_physical_oracle_table",
                    "layer2_serializer_and_rulehost",
                    "layer3_frozen_host_free_run",
                )
            )
            if has_native_3layer:
                l1 = win_arm.get("layer1_physical_oracle_table")
                l2 = win_arm.get("layer2_serializer_and_rulehost")
                l3 = win_arm.get("layer3_frozen_host_free_run")
                l1_ok = (
                    isinstance(l1, dict)
                    and is_valid_sha256_hex(l1.get("canonical_table_sha256"))
                    and is_strict_int(l1.get("n_roots_per_snr"))
                    and int(l1["n_roots_per_snr"]) >= 64
                )
                rh_map = l2.get("rule_host_hits_by_snr") if isinstance(l2, dict) else None
                l2_ok = (
                    isinstance(l2, dict)
                    and l2.get("roundtrip_verified") is True
                    and isinstance(rh_map, dict)
                    and len(rh_map) > 0
                    and all(is_finite_num(v) and float(v) >= 0.0 for v in rh_map.values())
                )
                toh_map = l3.get("t_oracle_hits_by_snr") if isinstance(l3, dict) else None
                l3_dg = l3.get("dual_t_oracle_gate") if isinstance(l3, dict) else None
                l3_ok = (
                    isinstance(l3, dict)
                    and isinstance(toh_map, dict)
                    and len(toh_map) > 0
                    and all(is_finite_num(v) and float(v) >= 0.0 for v in toh_map.values())
                    and isinstance(l3_dg, dict)
                    and l3_dg.get("passed") is True
                    and (l3.get("q1_execution_mode_honored", True) is True)
                )
                if not (l1_ok and l2_ok and l3_ok):
                    col.add_defect(
                        "q4_3layer_accuracy",
                        status="FAIL",
                        expected="valid layer1_physical_oracle_table, layer2_serializer_and_rulehost, and layer3_frozen_host_free_run",
                        observed=f"l1_ok={l1_ok}, l2_ok={l2_ok}, l3_ok={l3_ok}",
                        remediation="Record physical table, serializer/rulehost, and frozen-host free-run layers separately.",
                    )
            if isinstance(win_arm.get("three_layer_accuracy"), dict) or not has_native_3layer:
                if not has_native_3layer:
                    layers_src = (
                        win_arm.get("three_layer_accuracy")
                        if isinstance(win_arm.get("three_layer_accuracy"), dict)
                        else win_arm
                    )
                    req_layers = (
                        "physical_oracle_table_accuracy",
                        "serializer_value_fidelity",
                        "host_free_paired_root_accuracy_under_oracle_table",
                    )
                    missing_layers = [
                        lk for lk in req_layers if not is_finite_num(layers_src.get(lk)) or not (0.0 <= float(layers_src[lk]) <= 1.0)
                    ]
                    if missing_layers:
                        col.add_defect(
                            "q4_3layer_accuracy",
                            status="FAIL",
                            expected=f"all 3 finite [0,1] layers: {list(req_layers)}",
                            observed=f"missing_or_invalid={missing_layers}",
                            remediation="Record physical table, serializer fidelity, and host free-run layers separately.",
                        )

        # Champion selection / lineage ticket (Dot #59 Blocker #3)
        sel_tkt = q4.get("champion_selection_ticket")
        lin_tkt = q4.get("champion_lineage_ticket")
        if not isinstance(sel_tkt, dict) and not isinstance(lin_tkt, dict):
            col.add_defect(
                "q4_champion_lineage_ticket",
                status="MISSING",
                expected="champion_selection_ticket (or champion_lineage_ticket) binding codec, A-S1, A-S2, tokenizer, backend",
                observed="MISSING",
                remediation="Emit Q4 champion_selection_ticket with zero cross-codec fallback.",
            )
        else:
            if isinstance(sel_tkt, dict):
                tkt_codec = sel_tkt.get("codec_name") or sel_tkt.get("winning_codec")
                tkt_tok = sel_tkt.get("tokenizer_json_sha256") or sel_tkt.get("tokenizer_sha256")
                tkt_s1 = sel_tkt.get("a_s1_lora_sha256")
                tkt_s2 = sel_tkt.get("a_s2_lora_sha256")
                arm_s1_match = (
                    not isinstance(win_arm, dict)
                    or "a_s1_lora_sha256" not in win_arm
                    or win_arm.get("a_s1_lora_sha256") == tkt_s1
                )
                arm_s2_match = (
                    not isinstance(win_arm, dict)
                    or "a_s2_lora_sha256" not in win_arm
                    or win_arm.get("a_s2_lora_sha256") == tkt_s2
                )
                arm_qual_ok = (
                    isinstance(win_arm, dict)
                    and win_arm.get("a_s1_blocked") is False
                    and win_arm.get("a_s2_blocked") is False
                    and win_arm.get("qualified") is True
                )
                sel_ok = (
                    tkt_codec == win_codec
                    and is_valid_sha256_hex(tkt_s1)
                    and is_valid_sha256_hex(tkt_s2)
                    and arm_s1_match
                    and arm_s2_match
                    and arm_qual_ok
                    and is_valid_sha256_hex(tkt_tok)
                    and sel_tkt.get("dual_t_oracle_passed") is True
                    and sel_tkt.get("downstream_ticket_issued") is True
                    and sel_tkt.get("is_mock") is False
                    and sel_tkt.get("d0r_weights_migrated") is not True
                    and sel_tkt.get("cross_codec_fallback_used") is not True
                    and sel_tkt.get("skipped_as1_due_to_existing_pt") is not True
                    and (ctx["q1_backend_sha"] is None or sel_tkt.get("backend_tuple_sha256") == ctx["q1_backend_sha"])
                )
                if not sel_ok:
                    col.add_defect(
                        "q4_champion_lineage_ticket",
                        status="FAIL",
                        expected="champion_selection_ticket exact codec/A-S1/A-S2/tokenizer/backend match, dual_t_oracle_passed=True, downstream_ticket_issued=True, is_mock=False, unblocked",
                        observed=(
                            f"codec={tkt_codec!r}, dual={sel_tkt.get('dual_t_oracle_passed')!r}, "
                            f"issued={sel_tkt.get('downstream_ticket_issued')!r}, is_mock={sel_tkt.get('is_mock')!r}, "
                            f"arm_qual={arm_qual_ok}"
                        ),
                        remediation="Re-run candidate strictly through A-S1 -> A-S2 lineage binding.",
                    )
                else:
                    ctx["q4_champion_s2_sha"] = str(tkt_s2)

            if isinstance(lin_tkt, dict):
                tkt_codec = lin_tkt.get("codec_name") or lin_tkt.get("winning_codec")
                tkt_tok = lin_tkt.get("tokenizer_sha256") or lin_tkt.get("tokenizer_json_sha256")
                lin_ok = (
                    tkt_codec == win_codec
                    and lin_tkt.get("a_s1_status") == "PASS_SIGNAL_GROUNDED"
                    and is_valid_sha256_hex(lin_tkt.get("a_s1_lora_sha256"))
                    and is_valid_sha256_hex(lin_tkt.get("a_s2_lora_sha256"))
                    and is_valid_sha256_hex(tkt_tok)
                    and lin_tkt.get("d0r_weights_migrated") is False
                    and lin_tkt.get("cross_codec_fallback_used") is False
                    and lin_tkt.get("skipped_as1_due_to_existing_pt") is False
                    and lin_tkt.get("is_mock") is not True
                    and (ctx["q1_backend_sha"] is None or lin_tkt.get("backend_tuple_sha256") == ctx["q1_backend_sha"])
                )
                if not lin_ok:
                    col.add_defect(
                        "q4_champion_lineage_ticket",
                        status="FAIL",
                        expected="exact codec/A-S1/A-S2/tokenizer/backend match, no D0R/cross-codec fallback, no skipped A-S1",
                        observed=f"codec={tkt_codec!r}, s1={lin_tkt.get('a_s1_status')!r}, cross_fb={lin_tkt.get('cross_codec_fallback_used')!r}",
                        remediation="Re-run candidate strictly through A-S1 -> A-S2 lineage binding.",
                    )
                elif ctx["q4_champion_s2_sha"] is None:
                    ctx["q4_champion_s2_sha"] = str(lin_tkt["a_s2_lora_sha256"])

        col.evidence["q4"] = {
            "rel_path": q4_rel,
            "sha256_lf": q4_sha,
            "is_mock": q4.get("is_mock"),
            "verdict": q4.get("verdict"),
            "winning_codec": win_codec,
            "champion_a_s2_sha256": ctx["q4_champion_s2_sha"],
        }

    return col.finalize("Live Track 1A Runtime (Q1 6-Crit, Q2, Q3 Raw+T12, Q4 3-Layer+Lineage)"), ctx


# ---------------------------------------------------------------------------
# E1-4: Live Q5 pub128, Frozen-Host 1B-T-HOL, Certified BnB, Row-0 RuleHost
# ---------------------------------------------------------------------------

def _audit_bnb_contrast(
    contrast_obj: Any,
    *,
    label: str,
    expected_margin: float,
    col: _FindingCollector,
) -> dict[str, Any]:
    if not isinstance(contrast_obj, dict):
        col.add_defect(
            f"q5_bnb_{label}",
            status="MISSING",
            expected=f"contrast[{label}] with exact_unconditional BnB certificate",
            observed="MISSING",
            remediation="Run Q5 with certified BnB exact_unconditional inference.",
        )
        return {}
    methods = contrast_obj.get("methods") if isinstance(contrast_obj.get("methods"), dict) else {}
    eu = methods.get("exact_unconditional")
    if not isinstance(eu, dict):
        col.add_defect(
            f"q5_bnb_{label}",
            status="MISSING",
            expected="methods.exact_unconditional dict",
            observed="MISSING",
            remediation="Include exact_unconditional BnB output for primary K=2 contrast.",
        )
        return {}

    margin = contrast_obj.get("margin")
    lb = eu.get("one_sided_lower")
    gap = eu.get("certification_gap")
    tol = eu.get("bnb_tol")
    pval = eu.get("p_value")
    n_roots = eu.get("n_roots")

    out_cert = eu.get("outward_rounding_certificate")
    out_cert_ok = True
    if "valid_outer_upper_bound" in eu and eu.get("valid_outer_upper_bound") is not True:
        out_cert_ok = False
    if "outward_rounding_certificate" in eu:
        if not isinstance(out_cert, dict):
            out_cert_ok = False
        elif "valid_outer_upper_bound" in out_cert and out_cert.get("valid_outer_upper_bound") is not True:
            out_cert_ok = False
        elif "outward_float_verified" in out_cert and out_cert.get("outward_float_verified") is not True:
            out_cert_ok = False

    ok = (
        is_finite_num(margin) and math.isclose(float(margin), expected_margin, abs_tol=1e-9)
        and eu.get("certified_global_supremum") is True
        and eu.get("bnb_converged") is True
        and eu.get("bound_method") == CERTIFIED_BNB_METHOD
        and is_strict_int(n_roots) and int(n_roots) == 128
        and is_finite_num(pval) and 0.0 <= float(pval) < 0.05
        and is_finite_num(gap) and is_finite_num(tol) and float(tol) > 0.0 and 0.0 <= float(gap) <= float(tol) + 1e-12
        and is_finite_num(lb) and float(lb) > expected_margin
        and out_cert_ok
    )
    if not ok:
        col.add_defect(
            f"q5_bnb_{label}",
            status="FAIL",
            expected=f"certified_global_supremum=True, bnb_converged=True, method={CERTIFIED_BNB_METHOD}, n=128, 0<=p<0.05, LB>{expected_margin:+.2f}",
            observed=(
                f"cert={eu.get('certified_global_supremum')!r}, conv={eu.get('bnb_converged')!r}, "
                f"method={eu.get('bound_method')!r}, n={n_roots!r}, p={pval!r}, lb={lb!r}, gap={gap!r}, tol={tol!r}, out_cert={out_cert_ok}"
            ),
            remediation="Certify exact unconditional supremum via BnB (Dot #59 Blocker #4).",
        )
    return {
        "margin": margin,
        "one_sided_lower": lb,
        "p_value": pval,
        "certified_global_supremum": eu.get("certified_global_supremum"),
        "bnb_converged": eu.get("bnb_converged"),
        "certification_gap": gap,
        "bound_method": eu.get("bound_method"),
    }


def _audit_e1_4(
    *,
    repo_root: Path,
    waveb_dir: Path,
    glrt_calib_path: Path,
    e13_ctx: Mapping[str, Any],
    e11_ctx: Mapping[str, Any] | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    col = _FindingCollector("E1-4")
    ctx: dict[str, Any] = {"q5_ckpt_sha": None}

    # --- Repo GLRT calibration table ---
    glrt, glrt_sha = _load_receipt_strict(
        col, "glrt_calib", glrt_calib_path, _safe_rel_label(glrt_calib_path, repo_root)
    )
    if glrt is not None:
        sf = glrt.get("summary_findings") if isinstance(glrt.get("summary_findings"), dict) else {}
        cfo = glrt.get("cfo_safe_halfwidth_bundle") if isinstance(glrt.get("cfo_safe_halfwidth_bundle"), dict) else {}
        crt = cfo.get("crt_certificates_strictly_separated") if isinstance(cfo.get("crt_certificates_strictly_separated"), dict) else {}
        noisy = crt.get("noisy_coverage_certificate") if isinstance(crt.get("noisy_coverage_certificate"), dict) else {}
        leg_005 = cfo.get("legacy_0p05_admission_verdict") if isinstance(cfo.get("legacy_0p05_admission_verdict"), dict) else {}
        bnd_256 = cfo.get("boundary_pi_over_256_verdict") if isinstance(cfo.get("boundary_pi_over_256_verdict"), dict) else {}
        glrt_ok = (
            glrt.get("schema_version") == "stage22_glrt_calibration_table_v1"
            and is_strict_int(sf.get("total_cells")) and int(sf["total_cells"]) == 28
            and is_strict_int(sf.get("uncertified_cell_count")) and int(sf["uncertified_cell_count"]) >= 1
            and leg_005.get("admitted") is False
            and bnd_256.get("admitted") is False
            and crt.get("provenance_disjoint") is True
            and noisy.get("certifies_below_30db") is False
            and is_finite_num(noisy.get("minimum_certified_snr_db")) and float(noisy["minimum_certified_snr_db"]) >= 30.0
        )
        if not glrt_ok:
            col.add_defect(
                "glrt_calibration_table",
                status="FAIL",
                expected="28 calibrated cells, uncertified flagged, legacy 0.05 & pi/256 rejected, CRT disjoint (>=30dB)",
                observed=f"schema={glrt.get('schema_version')!r}, cells={sf.get('total_cells')!r}, crt_disjoint={crt.get('provenance_disjoint')!r}",
                remediation="Restore verified glrt_calibration_table.json.",
            )
        col.evidence["glrt_calibration_table"] = {
            "rel_path": _safe_rel_label(glrt_calib_path, repo_root),
            "sha256_lf": glrt_sha,
            "total_cells": sf.get("total_cells"),
            "uncertified_cell_count": sf.get("uncertified_cell_count"),
            "crt_provenance_disjoint": crt.get("provenance_disjoint"),
        }

    # --- Q5: live pub128, frozen-host HOL, certified BnB, Row-0 RuleHost ---
    q5_path, q5_rel = _resolve_stage_receipt(waveb_dir, "q5")
    q5, q5_sha = _load_receipt_strict(col, "q5_receipt", q5_path, q5_rel)
    if q5 is None:
        return col.finalize("Live 1B-T pub128, Frozen-Host HOL, Certified BnB & Row-0 RuleHost"), ctx

    if q5.get("is_mock") is not False:
        col.add_defect(
            "q5_live_non_mock",
            status="FAIL",
            expected="q5.is_mock == False",
            observed=repr(q5.get("is_mock")),
            remediation="Run live non-mock Q5 pub128 on L4.",
        )
    if q5.get("passed") is not True or q5.get("verdict") != "PASS":
        col.add_defect(
            "q5_passed",
            status="FAIL",
            expected="q5.passed == True and q5.verdict == 'PASS'",
            observed=f"passed={q5.get('passed')!r}, verdict={q5.get('verdict')!r}",
            remediation="Pass live Q5 pub128 gate before E1 sign-off.",
        )
    if e13_ctx.get("q1_backend_sha") is not None and q5.get("backend_tuple_sha256") != e13_ctx["q1_backend_sha"]:
        col.add_defect(
            "q5_backend_match",
            status="FAIL",
            expected="q5.backend_tuple_sha256 == q1.backend_tuple_sha256",
            observed="MISMATCH",
            remediation="Run Q5 on the locked Q1 backend tuple.",
        )

    q0_adv_mode_q5 = q5.get("q0_advancement_mode")
    q0_sci_q5 = q5.get("q0_scientific_ticket_issued")
    if (
        q0_adv_mode_q5 == "DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT"
        or q5.get("q0_opt_in_diagnostic_only") is True
        or (e11_ctx is not None and e11_ctx.get("q0_diagnostic_only") is True)
    ):
        if q0_sci_q5 is True or q0_adv_mode_q5 == "FULL_Q0_ARCHIVED_CKPT_QUALIFIED":
            col.add_defect(
                "q5_q0_advancement_honesty",
                status="FAIL",
                expected="diagnostic Q0 cannot propagate q0_scientific_ticket_issued=True or FULL_Q0_ARCHIVED_CKPT_QUALIFIED",
                observed=f"mode={q0_adv_mode_q5!r}, ticket={q0_sci_q5!r}",
                remediation="Propagate q0_advancement_mode=DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT honestly without overclaiming clamp qualification.",
            )

    codec_q5 = q5.get("codec_name")
    q5_q4_tkt = q5.get("q4_champion_selection_ticket") if isinstance(q5.get("q4_champion_selection_ticket"), dict) else None
    tkt_codec_mismatch = (
        q5_q4_tkt is not None
        and q5_q4_tkt.get("winning_codec") != codec_q5
    )
    if (
        _is_banned_codec(codec_q5)
        or (e13_ctx.get("q4_winning_codec") is not None and codec_q5 != e13_ctx["q4_winning_codec"])
        or tkt_codec_mismatch
    ):
        col.add_defect(
            "q5_codec_binding",
            status="FAIL",
            expected=f"codec_name == q4.winning_codec ({e13_ctx.get('q4_winning_codec')!r}), non-banned",
            observed=f"codec_name={codec_q5!r}, q4_ticket_codec={q5_q4_tkt.get('winning_codec') if q5_q4_tkt else None!r}",
            remediation="Bind Q5 strictly to Q4 champion codec with zero cross-codec fallback.",
        )

    ckpt_q5 = q5.get("strong_host_lora_sha256")
    q5_tkt_sha_mismatch = (
        q5_q4_tkt is not None
        and q5_q4_tkt.get("a_s2_lora_sha256") != ckpt_q5
    )
    if (
        not is_valid_sha256_hex(ckpt_q5)
        or (e13_ctx.get("q4_champion_s2_sha") is not None and ckpt_q5 != e13_ctx["q4_champion_s2_sha"])
        or q5_tkt_sha_mismatch
    ):
        col.add_defect(
            "q5_champion_ckpt_binding",
            status="FAIL",
            expected="valid strong_host_lora_sha256 matching Q4 champion ticket a_s2_lora_sha256",
            observed=f"q5={ckpt_q5!r}, q4={e13_ctx.get('q4_champion_s2_sha')!r}",
            remediation="Use exact Q4 winning A-S2 checkpoint in Q5 (Dot #59 Blocker #3).",
        )
    else:
        ctx["q5_ckpt_sha"] = str(ckpt_q5)

    # Invariant 3: Q4/Q5 physical-root disjointness & formal pub128 support
    disjoint_aud = q5.get("q4_q5_root_disjoint_audit")
    if not isinstance(disjoint_aud, dict):
        col.add_defect(
            "q5_root_disjoint_audit",
            status="MISSING",
            expected="q4_q5_root_disjoint_audit with disjoint_verified=True, ticket_root_id_overlap_count=0, blind_split_violation=False",
            observed="MISSING",
            remediation="Run verify_disjoint_physical_root_splits and emit q4_q5_root_disjoint_audit on Q5 receipt.",
        )
    else:
        ov_cnt = disjoint_aud.get("ticket_root_id_overlap_count")
        if (
            disjoint_aud.get("disjoint_verified") is not True
            or not is_strict_int(ov_cnt) or int(ov_cnt) != 0
            or disjoint_aud.get("blind_split_violation") is not False
        ):
            col.add_defect(
                "q5_root_disjoint_audit",
                status="FAIL",
                expected="disjoint_verified=True, ticket_root_id_overlap_count==0, blind_split_violation=False",
                observed=(
                    f"disjoint={disjoint_aud.get('disjoint_verified')!r}, "
                    f"overlap={ov_cnt!r}, blind={disjoint_aud.get('blind_split_violation')!r}"
                ),
                remediation="Use strictly disjoint Q4 calibration and Q5 confirm physical roots with zero blind overlap.",
            )

    ev_sum_pre = q5.get("eval_1bt_pub128_summary") if isinstance(q5.get("eval_1bt_pub128_summary"), dict) else {}
    if q5.get("formal_pub128_support_verified") is not True or (
        "formal_pub128_support_verified" in ev_sum_pre
        and ev_sum_pre.get("formal_pub128_support_verified") is not True
    ):
        col.add_defect(
            "q5_formal_pub128_support",
            status="FAIL",
            expected="q5.formal_pub128_support_verified == True (and on eval_1bt_pub128_summary if present)",
            observed=(
                f"q5={q5.get('formal_pub128_support_verified')!r}, "
                f"summary={ev_sum_pre.get('formal_pub128_support_verified')!r}"
            ),
            remediation="Execute Q5 with full pre-registered live pub128 support (n_roots=128, ctrl_n=128).",
        )

    if q5.get("blind64_status") not in ALLOWED_BLIND64_RECEIPT_TAGS or q5.get("blind64_auto_unseal_allowed") is not False:
        col.add_defect(
            "q5_blind64_lock",
            status="FAIL",
            expected="blind64_status SEALED_UNTOUCHED and blind64_auto_unseal_allowed == False",
            observed=f"status={q5.get('blind64_status')!r}, auto_unseal={q5.get('blind64_auto_unseal_allowed')!r}",
            remediation="Lock blind64 unconditionally prior to E1 sign-off.",
        )

    # pub128 summary + true independent control event accounting
    ev_sum = q5.get("eval_1bt_pub128_summary") if isinstance(q5.get("eval_1bt_pub128_summary"), dict) else {}
    ev_full = q5.get("eval_1bt_pub128_full") if isinstance(q5.get("eval_1bt_pub128_full"), dict) else {}
    if ev_full.get("is_mock") is True or ev_full.get("is_mock_host") is True:
        col.add_defect(
            "q5_pub128_non_mock_host",
            status="FAIL",
            expected="eval_1bt_pub128_full must not come from mock host",
            observed=f"is_mock={ev_full.get('is_mock')!r}, is_mock_host={ev_full.get('is_mock_host')!r}",
            remediation="Run Q5 pub128 evaluation on the real frozen Qwen3.5-4B host.",
        )
    c3_aud = ev_sum.get("c3_triangle_cut_audit")
    hk2_sum = ev_sum.get("holm_k2_summary")
    hk2_tests = hk2_sum.get("tests") if isinstance(hk2_sum, dict) else None
    hk2_tests_ok = (
        "tests" not in hk2_sum
        if isinstance(hk2_sum, dict)
        else False
    ) or (
        isinstance(hk2_tests, dict)
        and all(
            isinstance(hk2_tests.get(p), dict)
            and hk2_tests[p].get("passed_gate") is True
            and hk2_tests[p].get("holm_rejected") is True
            for p in ("B2_NONDEG64", "B2_COMP")
        )
    )
    if (
        ev_sum.get("verdict") != "PASS"
        or ev_sum.get("base_split") not in ALLOWED_BASE_SPLITS_PUB128
        or not is_strict_int(ev_sum.get("n_roots_per_panel")) or int(ev_sum["n_roots_per_panel"]) != 128
        or not is_strict_int(ev_sum.get("ctrl_n_requested")) or int(ev_sum["ctrl_n_requested"]) < 128
        or ev_sum.get("controls_passed") is not True
        or ev_sum.get("integrity_passed") is not True
        or ev_sum.get("passed") is not True
        or not isinstance(c3_aud, dict) or c3_aud.get("passed") is not True
        or not isinstance(hk2_sum, dict) or hk2_sum.get("clean_ni_passed") is not True
        or not hk2_tests_ok
    ):
        col.add_defect(
            "q5_pub128_summary",
            status="FAIL",
            expected="pub128 verdict=PASS, n_roots=128, ctrl_n>=128, controls/integrity/passed/c3/holm_k2_summary all True",
            observed=(
                f"verdict={ev_sum.get('verdict')!r}, split={ev_sum.get('base_split')!r}, n={ev_sum.get('n_roots_per_panel')!r}, "
                f"ctrl_n={ev_sum.get('ctrl_n_requested')!r}, ctrl_ok={ev_sum.get('controls_passed')!r}, "
                f"c3={c3_aud.get('passed') if isinstance(c3_aud, dict) else None!r}, "
                f"clean_ni={hk2_sum.get('clean_ni_passed') if isinstance(hk2_sum, dict) else None!r}, hk2_tests_ok={hk2_tests_ok}"
            ),
            remediation="Run live pub128 with ctrl_n=128, verdict=PASS, C3 pass, Holm K=2 + clean NI pass, and zero control failures.",
        )

    # Invariant 2: independent_control_event_audit (required unconditionally)
    ctrl_aud = q5.get("independent_control_event_audit")
    if not isinstance(ctrl_aud, dict):
        col.add_defect(
            "q5_indep_control_audit",
            status="MISSING",
            expected="independent_control_event_audit with formal_control_gate_eligible=True, n>=128, k==0",
            observed="MISSING",
            remediation="Emit raw-ledger independent_control_event_audit on Q5 receipt.",
        )
    else:
        ca_n = ctrl_aud.get("n_independent_roots")
        ca_k = ctrl_aud.get("k_any_false_admission_or_leak_events")
        ca_cp = ctrl_aud.get("clopper_pearson_1s95")
        ca_cp_ok = True
        if ca_cp is not None:
            if not isinstance(ca_cp, dict) or not is_finite_num(ca_cp.get("one_sided_upper")) or not is_strict_int(ca_n) or int(ca_n) <= 0:
                ca_cp_ok = False
            else:
                exp_ca_ub = 1.0 - (0.05 ** (1.0 / float(ca_n)))
                ca_cp_ok = abs(float(ca_cp["one_sided_upper"]) - exp_ca_ub) <= 1e-4
                if "k" in ca_cp and (not is_strict_int(ca_cp["k"]) or int(ca_cp["k"]) != 0):
                    ca_cp_ok = False
                if "n" in ca_cp and (not is_strict_int(ca_cp["n"]) or int(ca_cp["n"]) != int(ca_n)):
                    ca_cp_ok = False
        if (
            ctrl_aud.get("formal_control_gate_eligible") is not True
            or ("controls_ok" in ctrl_aud and ctrl_aud.get("controls_ok") is not True)
            or not is_strict_int(ca_n) or int(ca_n) < 128
            or not is_strict_int(ca_k) or int(ca_k) != 0
            or not ca_cp_ok
        ):
            col.add_defect(
                "q5_indep_control_audit",
                status="FAIL",
                expected="formal_control_gate_eligible=True, controls_ok=True, n_independent_roots>=128, k==0, exact CP 1s95 UB",
                observed=f"eligible={ctrl_aud.get('formal_control_gate_eligible')!r}, n={ca_n!r}, k={ca_k!r}, cp_ok={ca_cp_ok}",
                remediation="Ensure complete raw negative-control ledger across >=128 roots with 0 events.",
            )

    indep_ctrl = (
        ev_full.get("independent_control_event_summary")
        if isinstance(ev_full.get("independent_control_event_summary"), dict)
        else q5.get("independent_control_event_summary")
    )
    if not isinstance(indep_ctrl, dict):
        col.add_defect(
            "q5_indep_control_events",
            status="MISSING",
            expected="independent_control_event_summary with overall_unique_root_union (n>=128, k==0)",
            observed="MISSING",
            remediation="Emit deduplicated independent_control_event_summary (Dot #59 Blocker #4).",
        )
    else:
        union = indep_ctrl.get("overall_unique_root_union")
        if not isinstance(union, dict):
            col.add_defect(
                "q5_indep_control_events",
                status="FAIL",
                expected="overall_unique_root_union dict",
                observed="MISSING",
                remediation="Populate overall_unique_root_union with true observed event counts.",
            )
        else:
            u_n = union.get("n_independent_roots")
            u_k = union.get("k_any_false_admission_or_leak_events")
            u_ub = union.get("clopper_pearson_1s95_upper")
            exp_ub = (1.0 - (0.05 ** (1.0 / float(u_n)))) if (is_strict_int(u_n) and int(u_n) > 0) else None
            ub_ok = exp_ub is not None and is_finite_num(u_ub) and abs(float(u_ub) - exp_ub) <= 1e-4
            if not is_strict_int(u_n) or int(u_n) < 128 or not is_strict_int(u_k) or int(u_k) != 0 or not ub_ok:
                col.add_defect(
                    "q5_indep_control_events",
                    status="FAIL",
                    expected="n_independent_roots>=128, k_any_false_admission_or_leak_events==0, exact CP 1s95 UB",
                    observed=f"n={u_n!r}, k={u_k!r}, cp_ub={u_ub!r}",
                    remediation="Ensure zero false-admission/leak events across >=128 independent control roots.",
                )
        by_fam = indep_ctrl.get("by_family")
        if not isinstance(by_fam, dict) or not by_fam:
            col.add_defect(
                "q5_ctrl_by_family",
                status="MISSING" if by_fam is None else "FAIL",
                expected="non-empty by_family dict including POWER_68 and NULL_68 with strict int n>0 and k==0",
                observed=repr(by_fam),
                remediation="Populate independent_control_event_summary.by_family across all control families.",
            )
        else:
            missing_req_fams = [
                rf for rf in ("POWER_68", "NULL_68") if not isinstance(by_fam.get(rf), dict)
            ]
            for req_fam in missing_req_fams:
                col.add_defect(
                    f"q5_ctrl_family_{req_fam}",
                    status="FAIL",
                    expected=f"{req_fam} present in by_family with strict int n_independent_roots > 0 and k == 0",
                    observed=repr(by_fam.get(req_fam)),
                    remediation=f"Include measured {req_fam} negative-control family ledger.",
                )
            for fam_name, fam_obj in sorted(by_fam.items(), key=lambda kv: str(kv[0])):
                if not isinstance(fam_obj, dict):
                    if fam_name not in missing_req_fams:
                        col.add_defect(
                            f"q5_ctrl_family_{fam_name}",
                            status="FAIL",
                            expected=f"{fam_name} dict with strict int n_independent_roots > 0 and k == 0",
                            observed=repr(fam_obj),
                            remediation=f"Emit valid dict for negative-control family {fam_name}.",
                        )
                    continue
                fn = fam_obj.get("n_independent_roots")
                fk = fam_obj.get("k_any_false_admission_or_leak_events")
                if not is_strict_int(fn) or int(fn) <= 0 or not is_strict_int(fk) or int(fk) != 0:
                    col.add_defect(
                        f"q5_ctrl_family_{fam_name}",
                        status="FAIL",
                        expected=f"{fam_name} strict int n_independent_roots > 0 and k_any_false_admission_or_leak_events == 0",
                        observed=f"k={fk!r}/{fn!r}",
                        remediation=f"Ensure strict integer n_independent_roots > 0 and zero events in family {fam_name}.",
                    )

    cp_zero = q5.get("control_zero_event_clopper_pearson_1s95")
    cp_zero_n = cp_zero.get("n") if isinstance(cp_zero, dict) else None
    cp_zero_ub = cp_zero.get("one_sided_upper") if isinstance(cp_zero, dict) else None
    cp_zero_ub_ok = (
        is_strict_int(cp_zero_n) and int(cp_zero_n) >= 128
        and is_finite_num(cp_zero_ub)
        and abs(float(cp_zero_ub) - (1.0 - (0.05 ** (1.0 / float(cp_zero_n))))) <= 1e-4
    )
    if (
        not isinstance(cp_zero, dict)
        or not is_strict_int(cp_zero.get("k")) or int(cp_zero["k"]) != 0
        or not cp_zero_ub_ok
        or cp_zero.get("hardcoded_zero_used") is True
    ):
        col.add_defect(
            "q5_control_cp_bound",
            status="FAIL",
            expected="k==0, n>=128, exact one_sided_upper == 1-0.05**(1/n) within 1e-4, hardcoded_zero_used!=True",
            observed=f"k={cp_zero.get('k') if isinstance(cp_zero, dict) else None!r}, n={cp_zero_n!r}, ub={cp_zero_ub!r}",
            remediation="Compute Clopper-Pearson bound from observed events and independent root count.",
        )

    # Invariant 5: Real Frozen-Host 1B-T-HOL A-D (NEVER fall back to hol_1bt_suite_a_to_d!)
    hol = q5.get("hol_frozen_host_eval")
    if not isinstance(hol, dict):
        col.add_defect(
            "q5_hol_present",
            status="MISSING",
            expected="hol_frozen_host_eval with host_evaluated=True (never synthetic hol_1bt_suite_a_to_d fallback)",
            observed="MISSING",
            remediation="Run frozen-host 1B-T-HOL A-D evaluation (Dot #59 Blocker #4).",
        )
    else:
        if hol.get("is_host_evidence") is False or hol.get("host_evaluated") is not True:
            col.add_defect(
                "q5_hol_host_evaluated",
                status="FAIL",
                expected="hol_frozen_host_eval.host_evaluated == True and is_host_evidence != False",
                observed=f"host_evaluated={hol.get('host_evaluated')!r}, is_host_evidence={hol.get('is_host_evidence')!r}",
                remediation="Do not substitute synthetic frontend fixture for frozen-host HOL evaluation.",
            )
        if hol.get("is_mock_host") is not False:
            col.add_defect(
                "q5_hol_non_mock_host",
                status="FAIL",
                expected="hol_frozen_host_eval.is_mock_host == False",
                observed=repr(hol.get("is_mock_host")),
                remediation="Evaluate HOL on real frozen L4 host checkpoint.",
            )
        if (
            hol.get("full_suite_passed") is not True
            or hol.get("full_coverage_verified") is not True
            or hol.get("passed") is not True
            or hol.get("integrity_passed") is not True
        ):
            col.add_defect(
                "q5_hol_passed",
                status="FAIL",
                expected="full_suite_passed=True, full_coverage_verified=True, passed=True, integrity_passed=True",
                observed=(
                    f"full_suite={hol.get('full_suite_passed')!r}, full_cov={hol.get('full_coverage_verified')!r}, "
                    f"passed={hol.get('passed')!r}, integrity={hol.get('integrity_passed')!r}"
                ),
                remediation="Pass full-coverage frozen-host 1B-T-HOL evaluation with intact seals and caches.",
            )
        for sp in ("subpanel_a", "subpanel_b", "subpanel_c", "subpanel_d"):
            if not isinstance(hol.get(sp), dict):
                col.add_defect(
                    f"q5_hol_{sp}",
                    status="MISSING",
                    expected=f"hol_frozen_host_eval.{sp} dict",
                    observed="MISSING",
                    remediation=f"Include {sp} in frozen-host HOL receipt.",
                )
        scopes = hol.get("subpanel_scopes")
        if not isinstance(scopes, dict) or not {"subpanel_a", "subpanel_b", "subpanel_c", "subpanel_d"}.issubset(scopes.keys()):
            col.add_defect(
                "q5_hol_scopes",
                status="FAIL",
                expected="subpanel_scopes separating host free-run (A/B) vs fixture (C/D)",
                observed=repr(scopes),
                remediation="Annotate HOL subpanel evaluation scopes honestly.",
            )

    hol_fam = q5.get("q12_hol_mechanism_family")
    hol_fam_adj = hol_fam.get("adjustment") if isinstance(hol_fam, dict) else None
    hol_holm_all_rej = bool(
        isinstance(hol_fam, dict)
        and (
            hol_fam.get("all_rejected") is True
            or (isinstance(hol_fam_adj, dict) and hol_fam_adj.get("all_rejected") is True)
        )
    )
    hol_tkt = q5.get("hol_preregistered_ticket")
    if isinstance(hol_tkt, dict) and hol_tkt.get("holm_all_rejected") is not True:
        hol_holm_all_rej = False
    if (
        not isinstance(hol_fam, dict)
        or hol_fam.get("bool_to_p_conversion_used") is not False
        or hol_fam.get("input_mode") != "ROOT_LEVEL_PAIRED_BINARY_VECTORS"
    ):
        col.add_defect(
            "q5_hol_no_bool_to_p",
            status="FAIL",
            expected="bool_to_p_conversion_used=False and input_mode='ROOT_LEVEL_PAIRED_BINARY_VECTORS'",
            observed=(
                f"bool_to_p={hol_fam.get('bool_to_p_conversion_used') if isinstance(hol_fam, dict) else None!r}, "
                f"mode={hol_fam.get('input_mode') if isinstance(hol_fam, dict) else None!r}"
            ),
            remediation="Compute HOL Holm p-values from paired root-level 0/1 vectors, never bool->0/1 (Dot #59 Blocker #4).",
        )
    if not hol_holm_all_rej:
        col.add_defect(
            "q5_hol_holm_rejected",
            status="FAIL",
            expected="q12_hol_mechanism_family all_rejected == True (and hol_preregistered_ticket.holm_all_rejected == True if present)",
            observed=(
                f"all_rejected={hol_fam.get('all_rejected') if isinstance(hol_fam, dict) else None!r}, "
                f"adj={hol_fam_adj.get('all_rejected') if isinstance(hol_fam_adj, dict) else None!r}, "
                f"tkt={hol_tkt.get('holm_all_rejected') if isinstance(hol_tkt, dict) else None!r}"
            ),
            remediation="Reject all Holm-adjusted HOL mechanism contrasts on frozen host.",
        )

    # Invariant 1: Certified BnB exact_unconditional (+0.20 / -0.05) + global supremum + outward rounding
    if q5.get("q12_bnb_global_supremum_certified") is not True:
        col.add_defect(
            "q5_bnb_global_supremum_certified",
            status="FAIL",
            expected="q5.q12_bnb_global_supremum_certified == True",
            observed=repr(q5.get("q12_bnb_global_supremum_certified")),
            remediation="Certify global supremum on all Q12 K=2 BnB contrasts.",
        )
    if "outward_rounding_certificate" in q5:
        q5_ocert = q5.get("outward_rounding_certificate")
        if not isinstance(q5_ocert, dict) or (
            "valid_outer_upper_bound" in q5_ocert and q5_ocert.get("valid_outer_upper_bound") is not True
        ):
            col.add_defect(
                "q5_outward_rounding_cert",
                status="FAIL",
                expected="outward_rounding_certificate.valid_outer_upper_bound == True",
                observed=repr(q5_ocert),
                remediation="Supply valid outward-rounding Decimal certificate.",
            )

    k2 = q5.get("q12_nonzero_margin_k2_inference") if isinstance(q5.get("q12_nonzero_margin_k2_inference"), dict) else {}
    if k2.get("zero_diff_mcnemar_used") is not False or k2.get("primary_inference_method") != "exact_unconditional":
        col.add_defect(
            "q5_bnb_method",
            status="FAIL",
            expected="zero_diff_mcnemar_used=False and primary_inference_method='exact_unconditional'",
            observed=f"mcnemar={k2.get('zero_diff_mcnemar_used')!r}, method={k2.get('primary_inference_method')!r}",
            remediation="Use certified BnB exact_unconditional for non-zero margins (+0.20 / -0.05).",
        )
    contrasts = k2.get("contrasts") if isinstance(k2.get("contrasts"), dict) else {}
    deg_c = None
    cln_c = None
    for cname, cobj in contrasts.items():
        if not isinstance(cobj, dict):
            continue
        m_val = cobj.get("margin")
        if is_finite_num(m_val) and math.isclose(float(m_val), 0.20, abs_tol=1e-9):
            deg_c = cobj
        elif is_finite_num(m_val) and math.isclose(float(m_val), -0.05, abs_tol=1e-9):
            cln_c = cobj
    deg_bnb = _audit_bnb_contrast(deg_c, label="degraded_p020", expected_margin=0.20, col=col)
    cln_bnb = _audit_bnb_contrast(cln_c, label="clean_ni_m005", expected_margin=-0.05, col=col)

    df_map = k2.get("decision_frameworks") if isinstance(k2.get("decision_frameworks"), dict) else {}
    iut = df_map.get("iut_simultaneous") if isinstance(df_map.get("iut_simultaneous"), dict) else {}
    if iut.get("all_components_pass") is not True:
        col.add_defect(
            "q5_iut_pass",
            status="FAIL",
            expected="iut_simultaneous.all_components_pass == True",
            observed=repr(iut.get("all_components_pass")),
            remediation="Pass both +0.20 degraded superiority and -0.05 clean NI simultaneously.",
        )

    hs2 = df_map.get("holm_stepdown_k2")
    if not isinstance(hs2, dict):
        hs2_ok = False
    elif "all_rejected" in hs2 or "results" in hs2:
        hs2_res = hs2.get("results")
        hs2_ok = (
            hs2.get("all_rejected") is True
            and isinstance(hs2_res, dict)
            and len(hs2_res) >= 2
            and all(isinstance(v, dict) and v.get("rejected") is True for v in hs2_res.values())
        )
    else:
        hs2_rej = hs2.get("rejected")
        hs2_ok = isinstance(hs2_rej, dict) and len(hs2_rej) > 0 and all(v is True for v in hs2_rej.values())
    if not hs2_ok:
        col.add_defect(
            "q5_holm_stepdown_k2",
            status="FAIL",
            expected="holm_stepdown_k2.all_rejected == True and all results[hyp].rejected == True",
            observed=repr(hs2),
            remediation="Reject both primary K=2 contrasts under Holm step-down.",
        )

    # Row-0 RuleHost table check
    rows = q5.get("results_table_with_row0_rulehost")
    if not isinstance(rows, list) or not rows:
        col.add_defect(
            "q5_row0_rulehost",
            status="MISSING",
            expected="non-empty results_table_with_row0_rulehost with row_index==0 RuleHost per (cond, panel)",
            observed="MISSING_OR_EMPTY",
            remediation="Include Row-0 solve_sealed_table_rule_host ceiling comparator for every panel.",
        )
    else:
        groups: dict[tuple[str, str], list[dict[str, Any]]] = {}
        for r in rows:
            if isinstance(r, dict):
                groups.setdefault((str(r.get("condition", "")), str(r.get("panel", ""))), []).append(r)
        if not groups:
            col.add_defect(
                "q5_row0_rulehost",
                status="FAIL",
                expected="at least one (condition, panel) group with Row-0 RuleHost",
                observed="EMPTY_GROUPS",
                remediation="Populate Row-0 RuleHost table rows.",
            )
        for (cond_k, panel_k), grp in sorted(groups.items()):
            first = grp[0]
            acc = first.get("root_strict_acc")
            if (
                not is_strict_int(first.get("row_index")) or int(first["row_index"]) != 0
                or first.get("arm") != "solve_sealed_table_rule_host"
                or first.get("role") != "ROW0_CLOSED_DSL_CEILING_COMPARATOR"
                or not is_finite_num(acc) or not (0.0 <= float(acc) <= 1.0)
                or not is_strict_int(first.get("n_roots")) or int(first["n_roots"]) != 128
            ):
                col.add_defect(
                    f"q5_row0_{cond_k}_{panel_k}",
                    status="FAIL",
                    expected="first row row_index=0, arm='solve_sealed_table_rule_host', n_roots=128, finite acc in [0,1]",
                    observed=f"idx={first.get('row_index')!r}, arm={first.get('arm')!r}, n={first.get('n_roots')!r}",
                    remediation="Place Row-0 RuleHost comparator first for every (condition, panel).",
                )

    # Verified GPU release receipt check (Dot #62: require verified 0.00/hr & 0 active separately for E1 admission!)
    rel_candidates = (
        waveb_dir / "gpu_release_receipt.json",
        waveb_dir.parent / "gpu_release_receipt.json",
    )
    rel_path = next((p for p in rel_candidates if p.is_file()), None)
    rel_label = _safe_rel_label(rel_path, waveb_dir) if rel_path is not None else "gpu_release_receipt.json"
    rel_rec, rel_sha = _load_receipt_strict(col, "gpu_release", rel_path, rel_label)
    if rel_rec is not None:
        rel_ok = bool(
            rel_rec.get("verified_released") is True
            and rel_rec.get("active_assignments_zero_verified") is True
            and rel_rec.get("zero_burn_rate_verified") is True
            and is_strict_int(rel_rec.get("parsed_active_assignments"))
            and int(rel_rec["parsed_active_assignments"]) == 0
            and is_finite_num(rel_rec.get("parsed_burn_rate_cu_per_hr"))
            and float(rel_rec["parsed_burn_rate_cu_per_hr"]) == 0.0
            and rel_rec.get("cleanup_failure_alert") is not True
        )
        if not rel_ok:
            col.add_defect(
                "gpu_release_verified",
                status="FAIL",
                expected="verified_released=True, 0 active assignments, 0.00/hr burn rate, cleanup_failure_alert!=True",
                observed=(
                    f"verified={rel_rec.get('verified_released')!r}, "
                    f"active={rel_rec.get('parsed_active_assignments')!r}, "
                    f"rate={rel_rec.get('parsed_burn_rate_cu_per_hr')!r}"
                ),
                remediation="Stop L4 and verify 0.00/hr and Active assignments: 0 in gpu_release_receipt.json before E1 admission.",
            )
        col.evidence["gpu_release"] = {
            "rel_path": rel_label,
            "sha256_lf": rel_sha,
            "verified_released": rel_rec.get("verified_released"),
            "parsed_active_assignments": rel_rec.get("parsed_active_assignments"),
            "parsed_burn_rate_cu_per_hr": rel_rec.get("parsed_burn_rate_cu_per_hr"),
        }

    col.evidence["q5"] = {
        "rel_path": q5_rel,
        "sha256_lf": q5_sha,
        "is_mock": q5.get("is_mock"),
        "verdict": q5.get("verdict"),
        "codec_name": codec_q5,
        "strong_host_lora_sha256": ctx["q5_ckpt_sha"],
        "blind64_status": q5.get("blind64_status"),
        "q0_advancement_mode": q0_adv_mode_q5,
        "degraded_bnb": deg_bnb,
        "clean_ni_bnb": cln_bnb,
        "row0_group_count": len(rows) if isinstance(rows, list) else 0,
    }
    return col.finalize("Live 1B-T pub128, Frozen-Host HOL, Certified BnB, Row-0 RuleHost & GPU Release"), ctx


# ---------------------------------------------------------------------------
# E1-5: Cloud Lean Run 50444329180 (193), Verifier v3.1 & Honest PB-v2 Tag
# ---------------------------------------------------------------------------

def _audit_e1_5(
    *,
    repo_root: Path,
    formal_map_path: Path,
    unwrap_cert_path: Path,
    verifier_v31_path: Path,
    pb_v2_audit_path: Path,
) -> dict[str, Any]:
    col = _FindingCollector("E1-5")

    # 1. FORMAL_THEOREM_MAP_V2.json + Run 50444329180 cert
    fmap, fmap_sha = _load_receipt_strict(
        col, "formal_map_v2", formal_map_path, _safe_rel_label(formal_map_path, repo_root)
    )
    if fmap is not None:
        acc = fmap.get("accounting") if isinstance(fmap.get("accounting"), dict) else {}
        by_kind = acc.get("verified_public_by_kind") if isinstance(acc.get("verified_public_by_kind"), dict) else {}
        bt_aud = fmap.get("banned_token_audit") if isinstance(fmap.get("banned_token_audit"), dict) else {}
        uci = fmap.get("unwrap_ci_receipt") if isinstance(fmap.get("unwrap_ci_receipt"), dict) else {}
        ax_wl = fmap.get("axiom_whitelist") if isinstance(fmap.get("axiom_whitelist"), list) else []

        counts_ok = (
            acc.get("baseline_verified_public_count") == LEAN_BASELINE_PUBLIC
            and acc.get("verified_public_declarations_delta") == LEAN_UNWRAP_DELTA_PUBLIC
            and acc.get("verified_public_declarations_count") == LEAN_VERIFIED_TOTAL_PUBLIC
            and LEAN_BASELINE_PUBLIC + LEAN_UNWRAP_DELTA_PUBLIC == LEAN_VERIFIED_TOTAL_PUBLIC
            and acc.get("pending_public_declarations_count") == 0
            and acc.get("hardware_assumptions_count_excluded_from_lean_total") == LEAN_HW_ASSUMPTIONS_EXCLUDED
            and by_kind.get("theorem") == LEAN_ROLE_THEOREM_COUNT
            and by_kind.get("lemma") == LEAN_ROLE_LEMMA_COUNT
            and by_kind.get("proposition") == LEAN_ROLE_PROPOSITION_COUNT
            and by_kind.get("hardware_assumption") == 0
        )
        ci_ok = (
            uci.get("run_id") == CLOUD_LEAN_RUN_ID
            and uci.get("conclusion") == "success"
            and uci.get("cert_verified") is True
            and uci.get("status") == "VERIFIED_IN_CLOUD_CI"
            and uci.get("url") == CLOUD_LEAN_RUN_URL
            and bt_aud.get("all_clean") is True
            and bool(ax_wl)
            and set(ax_wl).issubset(ALLOWED_LEAN_AXIOMS)
        )
        if not counts_ok:
            col.add_defect(
                "lean_193_accounting",
                status="FAIL",
                expected="177 + 16 = 193, role split 190/1/2, excluding 6 hw assumptions, 0 pending",
                observed=(
                    f"base={acc.get('baseline_verified_public_count')!r}, delta={acc.get('verified_public_declarations_delta')!r}, "
                    f"total={acc.get('verified_public_declarations_count')!r}, by_kind={by_kind!r}, "
                    f"hw_excl={acc.get('hardware_assumptions_count_excluded_from_lean_total')!r}"
                ),
                remediation="Sync FORMAL_THEOREM_MAP_V2.json with verified Run 50444329180 counts.",
            )
        if not ci_ok:
            col.add_defect(
                "lean_run_50444329180",
                status="FAIL",
                expected=f"Run {CLOUD_LEAN_RUN_ID} success, cert_verified=True, all_clean=True, standard axioms only",
                observed=f"run_id={uci.get('run_id')!r}, conclusion={uci.get('conclusion')!r}, cert={uci.get('cert_verified')!r}",
                remediation="Verify Cloud-CI Run 50444329180 certificate without running Lean locally.",
            )

        cert, cert_sha = _load_receipt_strict(
            col, "unwrap_cert", unwrap_cert_path, _safe_rel_label(unwrap_cert_path, repo_root)
        )
        if cert is not None:
            exp_cert_sha = uci.get("cert_sha256")
            cert_ax = cert.get("allowed_axioms") if isinstance(cert.get("allowed_axioms"), list) else []
            if (
                cert.get("status") != "PASS"
                or cert.get("total_theorems") != LEAN_UNWRAP_DELTA_PUBLIC
                or not cert_ax
                or not set(cert_ax).issubset(ALLOWED_LEAN_AXIOMS)
                or (is_valid_sha256_hex(exp_cert_sha) and cert_sha != exp_cert_sha)
            ):
                col.add_defect(
                    "lean_unwrap_cert_sha",
                    status="FAIL",
                    expected=f"status=PASS, total_theorems=16, LF SHA-256 matching {exp_cert_sha!r}",
                    observed=f"status={cert.get('status')!r}, total={cert.get('total_theorems')!r}, sha={cert_sha!r}",
                    remediation="Ensure in-repo stage22_cfo_unwrap_cert.json matches FORMAL_THEOREM_MAP_V2.json.",
                )

        col.evidence["lean_cloud_ci"] = {
            "rel_path": _safe_rel_label(formal_map_path, repo_root),
            "sha256_lf": fmap_sha,
            "run_id": uci.get("run_id"),
            "run_url": uci.get("url"),
            "baseline_public": acc.get("baseline_verified_public_count"),
            "unwrap_delta_public": acc.get("verified_public_declarations_delta"),
            "verified_total_public": acc.get("verified_public_declarations_count"),
            "role_split": by_kind,
            "hardware_assumptions_excluded": acc.get("hardware_assumptions_count_excluded_from_lean_total"),
            "cert_verified": uci.get("cert_verified"),
        }

    # 2. Verifier v3.1 status (reported honestly; never pretends CAMERA_READY_PASS prematurely)
    v31, v31_sha = _load_receipt_strict(
        col, "verifier_v31", verifier_v31_path, _safe_rel_label(verifier_v31_path, repo_root)
    )
    if v31 is not None:
        vsum = v31.get("summary") if isinstance(v31.get("summary"), dict) else {}
        if v31.get("schema_version") != "stage22_cross_paper_audit_v31" or vsum.get("archive_integrity_ok") is not True:
            col.add_defect(
                "verifier_v31_integrity",
                status="FAIL",
                expected="schema_version=stage22_cross_paper_audit_v31 and archive_integrity_ok=True",
                observed=f"schema={v31.get('schema_version')!r}, arch_ok={vsum.get('archive_integrity_ok')!r}",
                remediation="Refresh baseline_audit_v31.json preserving archive integrity.",
            )
        if vsum.get("submission_ready") is False and vsum.get("camera_ready_pass_revoked") is not True:
            col.add_defect(
                "verifier_v31_badge_honesty",
                status="FAIL",
                expected="camera_ready_pass_revoked == True whenever submission_ready == False",
                observed=repr(vsum.get("camera_ready_pass_revoked")),
                remediation="Revoke stale CAMERA_READY_PASS badge while claims remain pending.",
            )
        col.evidence["verifier_v31"] = {
            "rel_path": _safe_rel_label(verifier_v31_path, repo_root),
            "sha256_lf": v31_sha,
            "verdict_code": vsum.get("verdict_code"),
            "blocker_count": vsum.get("blocker_count"),
            "pending_claim_count": vsum.get("pending_claim_count"),
            "submission_ready": vsum.get("submission_ready"),
            "archive_integrity_ok": vsum.get("archive_integrity_ok"),
            "camera_ready_pass_revoked": vsum.get("camera_ready_pass_revoked"),
        }

    # 3. Honest PB-v2 real-RF tag (CACHE_ABSENT_ARCHIVE_FORENSICS_ONLY)
    pbv2, pbv2_sha = _load_receipt_strict(
        col, "pb_v2_real_rf", pb_v2_audit_path, _safe_rel_label(pb_v2_audit_path, repo_root)
    )
    if pbv2 is not None:
        data_src = str(pbv2.get("DATA_SOURCE", ""))
        explicit_tag = pbv2.get("pb_v2_real_rf_tag")
        cache_absent = (
            "NO_RAW_SDR_CACHE" in data_src
            or explicit_tag == PB_V2_HONEST_TAG
        )
        pb_ok = (
            pbv2.get("PROVENANCE") == "HISTORICAL_OFFLINE_ARCHIVE"
            and pbv2.get("EVAL_MODE") == "ARCHIVE_REPLAY"
            and pbv2.get("FRESH_SHIELDED_OTA_8_4_8_PENDING") is True
            and pbv2.get("ZERO_FABRICATED_JOULES") is True
            and pbv2.get("REAL_RF_VERIFIED") is False
            and pbv2.get("STAGE21_GATE_STATUS") == "BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS"
            and cache_absent
            and (explicit_tag is None or explicit_tag == PB_V2_HONEST_TAG)
        )
        if not pb_ok:
            col.add_defect(
                "pb_v2_honest_rf_tag",
                status="FAIL",
                expected=f"{PB_V2_HONEST_TAG} with REAL_RF_VERIFIED=False, ZERO_FABRICATED_JOULES=True, OTA pending",
                observed=(
                    f"REAL_RF_VERIFIED={pbv2.get('REAL_RF_VERIFIED')!r}, DATA_SOURCE={data_src!r}, "
                    f"tag={explicit_tag!r}, gate={pbv2.get('STAGE21_GATE_STATUS')!r}"
                ),
                remediation=f"Tag PB-v2 honestly as {PB_V2_HONEST_TAG} without fabricated RF/OTA claims.",
            )
        col.evidence["pb_v2_real_rf"] = {
            "rel_path": _safe_rel_label(pb_v2_audit_path, repo_root),
            "sha256_lf": pbv2_sha,
            "data_source": data_src,
            "real_rf_verified": pbv2.get("REAL_RF_VERIFIED"),
            "fresh_ota_pending": pbv2.get("FRESH_SHIELDED_OTA_8_4_8_PENDING"),
            "zero_fabricated_joules": pbv2.get("ZERO_FABRICATED_JOULES"),
            "canonical_tag": PB_V2_HONEST_TAG if pb_ok else "INVALID_OR_OVERCLAIMED",
        }

    return col.finalize("Cloud Lean Run 50444329180 (193), Verifier v3.1 & PB-v2 Honest RF Tag")


# ---------------------------------------------------------------------------
# E1-6: One-Shot Blind Scorer Dry-Run Receipt (synthetic mock split ONLY!)
# ---------------------------------------------------------------------------

def _resolve_dryrun_receipt(
    waveb_dir: Path,
    dryrun_receipt_path: Path | None,
) -> tuple[Path | None, str]:
    if dryrun_receipt_path is not None:
        return dryrun_receipt_path, dryrun_receipt_path.name
    for cand in (
        waveb_dir / "e1_dryrun" / "oneshot_dryrun_receipt.json",
        waveb_dir / "oneshot_dryrun_receipt.json",
    ):
        if cand.is_file():
            return cand, _safe_rel_label(cand, waveb_dir)
    return None, "e1_dryrun/oneshot_dryrun_receipt.json"


def _audit_e1_6(
    *,
    waveb_dir: Path,
    out_dir: Path,
    dryrun_receipt_path: Path | None,
    run_dryrun_if_missing: bool,
    e14_ctx: Mapping[str, Any],
) -> dict[str, Any]:
    col = _FindingCollector("E1-6")
    resolved_path, rel_label = _resolve_dryrun_receipt(waveb_dir, dryrun_receipt_path)
    if resolved_path is None and run_dryrun_if_missing:
        dr_dir = out_dir / "e1_dryrun_mock"
        q5_sha = e14_ctx.get("q5_ckpt_sha")
        bmode = "BOUND_TO_Q5" if is_valid_sha256_hex(q5_sha) else "SYNTHETIC_MOCK_CKPT"
        run_oneshot_blind_dryrun(
            dr_dir,
            frozen_ckpt_sha256=(str(q5_sha) if is_valid_sha256_hex(q5_sha) else None),
            binding_mode=bmode,
        )
        resolved_path = dr_dir / "oneshot_dryrun_receipt.json"
        rel_label = "e1_dryrun_mock/oneshot_dryrun_receipt.json"

    receipt, receipt_sha = _load_receipt_strict(col, "oneshot_dryrun", resolved_path, rel_label)
    if receipt is not None:
        errs = verify_oneshot_dryrun_receipt(
            receipt, expected_q5_ckpt_sha256=e14_ctx.get("q5_ckpt_sha")
        )
        if errs:
            for idx, msg in enumerate(errs):
                col.add_defect(
                    f"oneshot_dryrun_check_{idx}",
                    status="FAIL",
                    expected="valid synthetic mock dry-run locking seal, missing-item HOLD & second-shot block",
                    observed=msg,
                    remediation="Re-run one_shot_blind_dryrun.py on an isolated synthetic mock split.",
                )
        col.evidence = {
            "rel_path": rel_label,
            "sha256_lf": receipt_sha,
            "ran_on_real_blind64": receipt.get("ran_on_real_blind64"),
            "blind64_status": receipt.get("blind64_status"),
            "blind128_v2_minted": receipt.get("blind128_v2_minted"),
            "synthetic_split_id": receipt.get("synthetic_split_id"),
            "one_shot_lock_verified": receipt.get("one_shot_lock_verified"),
            "tamper_evident_seal_verified": receipt.get("tamper_evident_seal_verified"),
            "second_shot_blocked": receipt.get("second_shot_blocked"),
            "missing_item_hold_verified": receipt.get("missing_item_hold_verified"),
            "gate_mutation_blocked": receipt.get("gate_mutation_blocked"),
            "frozen_checkpoint_binding_mode": receipt.get("frozen_checkpoint_binding_mode"),
        }
    return col.finalize("One-Shot Blind Scorer Dry-Run (Mock Only; blind64 SEALED_UNTOUCHED)")


# ---------------------------------------------------------------------------
# Dossier Renderer & Main Hydrator
# ---------------------------------------------------------------------------

def _render_dossier_md(manifest: Mapping[str, Any]) -> str:
    verdict = str(manifest["verdict"])
    lines: list[str] = [
        "# Stage 22 Checkpoint E1 Six-Package Sign-Off Dossier",
        "",
        f"- **E1 Verdict:** `{verdict}`",
        f"- **blind64 Status:** `{manifest['blind64_status']}` (unconditionally sealed; never touched)",
        f"- **blind128_v2 Minted:** `{manifest['blind128_v2_minted']}`",
        f"- **Packages Passed:** `{manifest['packages_passed']}/{manifest['packages_total']}`",
        f"- **Total Defects / Missing Items:** `{manifest['defect_count']}`",
        f"- **Cloud Lean Run:** `{CLOUD_LEAN_RUN_ID}` (`177 + 16 = 193`, role split `190/1/2`, excluding `6` hw assumptions)",
        f"- **PB-v2 Real-RF Status:** `{PB_V2_HONEST_TAG}`",
        "",
        "## Six-Package Summary (`E1-1..E1-6`)",
        "",
        "| Package | Title | Status | Defects |",
        "| --- | --- | --- | ---: |",
    ]
    for pid in PACKAGE_IDS:
        pkg = manifest["packages"][pid]
        lines.append(
            f"| `{pid}` | {pkg['title']} | `{pkg['status']}` | {pkg['defect_count']} |"
        )

    lines.extend(["", "## Missing-Evidence & Defect Table", ""])
    defects: list[dict[str, str]] = list(manifest["defects"])
    if not defects:
        lines.append("No missing items or defects detected. All six packages passed fail-closed verification.")
    else:
        lines.extend(
            [
                "| Package | Check ID | Status | Expected | Observed | Remediation |",
                "| --- | --- | --- | --- | --- | --- |",
            ]
        )
        for d in defects:
            exp = str(d["expected"]).replace("|", "/")
            obs = str(d["observed"]).replace("|", "/")
            rem = str(d["remediation"]).replace("|", "/")
            lines.append(
                f"| `{d['package_id']}` | `{d['check_id']}` | `{d['status']}` | {exp} | {obs} | {rem} |"
            )

    e15_ev = manifest["packages"]["E1-5"]["evidence"]
    v31 = e15_ev.get("verifier_v31", {})
    pb = e15_ev.get("pb_v2_real_rf", {})
    lean = e15_ev.get("lean_cloud_ci", {})
    lines.extend(
        [
            "",
            "## Governance & Honest Disclosures",
            "",
            f"- **Formal Verification Scope:** Cloud-CI Run `{lean.get('run_id')}` (`{lean.get('baseline_public')}+{lean.get('unwrap_delta_public')}={lean.get('verified_total_public')}`; role split `{lean.get('role_split')}`; `{lean.get('hardware_assumptions_excluded')}` hardware assumptions excluded). CRT(256,255) noiseless uniqueness is formal; >=30 dB reliability remains empirical.",
            f"- **Verifier v3.1 Status:** `{v31.get('verdict_code')}` (`blockers={v31.get('blocker_count')}`, `pending_claims={v31.get('pending_claim_count')}`, `submission_ready={v31.get('submission_ready')}`, `camera_ready_pass_revoked={v31.get('camera_ready_pass_revoked')}`).",
            f"- **PB-v2 Real-RF Status:** `{pb.get('canonical_tag')}` (`REAL_RF_VERIFIED={pb.get('real_rf_verified')}`, `FRESH_SHIELDED_OTA_8_4_8_PENDING={pb.get('fresh_ota_pending')}`, `ZERO_FABRICATED_JOULES={pb.get('zero_fabricated_joules')}`).",
            "- **Pre-Unseal Lock:** Passing E1 public gates does NOT auto-unseal `stage22_blind64`; independent arbitration sign-off is required before any one-shot blind run.",
            "",
            "## Requested Sign-Off Action",
            "",
            (
                "All 6 packages verified clean. Requesting independent E1 sign-off review (keeping `stage22_blind64` `SEALED_UNTOUCHED` until explicit unseal authorization)."
                if verdict == VERDICT_READY
                else f"HOLD: Do NOT open `stage22_blind64` or authorize Q6/Q7. Resolve the {len(defects)} item(s) listed above and re-run `hydrate_e1_sixpack.py`."
            ),
            "",
        ]
    )
    return "\n".join(lines)


def hydrate_e1_sixpack(
    *,
    waveb_dir: Path,
    out_dir: Path,
    repo_root: Path | None = None,
    ticket_path: Path | None = None,
    split_registry_path: Path | None = None,
    formal_map_path: Path | None = None,
    unwrap_cert_path: Path | None = None,
    glrt_calib_path: Path | None = None,
    verifier_v31_path: Path | None = None,
    pb_v2_audit_path: Path | None = None,
    dryrun_receipt_path: Path | None = None,
    run_dryrun_if_missing: bool = False,
) -> dict[str, Any]:
    """Assemble and fail-closed audit Checkpoint E1 packages E1-1..E1-6."""
    eff_root = (Path(__file__).resolve().parents[2] if repo_root is None else Path(repo_root)).resolve()
    eff_waveb = Path(waveb_dir)
    eff_out = Path(out_dir)

    eff_ticket = eff_root / DEFAULT_TICKET_REL if ticket_path is None else Path(ticket_path)
    eff_split = eff_root / DEFAULT_SPLIT_REL if split_registry_path is None else Path(split_registry_path)
    eff_formal = eff_root / DEFAULT_FORMAL_REL if formal_map_path is None else Path(formal_map_path)
    eff_unwrap = (
        eff_formal.parent / "stage22_cfo_unwrap_cert.json"
        if unwrap_cert_path is None and formal_map_path is not None
        else (eff_root / DEFAULT_UNWRAP_CERT_REL if unwrap_cert_path is None else Path(unwrap_cert_path))
    )
    eff_glrt = eff_root / DEFAULT_GLRT_REL if glrt_calib_path is None else Path(glrt_calib_path)
    eff_v31 = eff_root / DEFAULT_VERIFIER_V31_REL if verifier_v31_path is None else Path(verifier_v31_path)
    eff_pbv2 = eff_root / DEFAULT_PBV2_AUDIT_REL if pb_v2_audit_path is None else Path(pb_v2_audit_path)

    p1, e11_ctx = _audit_e1_1(repo_root=eff_root, ticket_path=eff_ticket, waveb_dir=eff_waveb)
    p2 = _audit_e1_2(repo_root=eff_root, split_registry_path=eff_split)
    p3, e13_ctx = _audit_e1_3(waveb_dir=eff_waveb, e11_ctx=e11_ctx)
    p4, e14_ctx = _audit_e1_4(
        repo_root=eff_root,
        waveb_dir=eff_waveb,
        glrt_calib_path=eff_glrt,
        e13_ctx=e13_ctx,
        e11_ctx=e11_ctx,
    )
    p5 = _audit_e1_5(
        repo_root=eff_root,
        formal_map_path=eff_formal,
        unwrap_cert_path=eff_unwrap,
        verifier_v31_path=eff_v31,
        pb_v2_audit_path=eff_pbv2,
    )
    p6 = _audit_e1_6(
        waveb_dir=eff_waveb,
        out_dir=eff_out,
        dryrun_receipt_path=dryrun_receipt_path,
        run_dryrun_if_missing=run_dryrun_if_missing,
        e14_ctx=e14_ctx,
    )

    packages = {p["package_id"]: p for p in (p1, p2, p3, p4, p5, p6)}
    all_defects = [d for pid in PACKAGE_IDS for d in packages[pid]["defects"]]
    passed_count = sum(1 for pid in PACKAGE_IDS if packages[pid]["passed"])
    all_passed = passed_count == len(PACKAGE_IDS) and len(all_defects) == 0
    verdict = VERDICT_READY if all_passed else VERDICT_HOLD

    manifest: dict[str, Any] = {
        "schema": E1_MANIFEST_SCHEMA,
        "spec_id": E1_HYDRATOR_SPEC_ID,
        "verdict": verdict,
        "ready_for_e1_signoff": all_passed,
        "blind64_status": BLIND64_STATUS_LOCKED,
        "blind64_auto_unseal_allowed": False,
        "blind128_v2_minted": False,
        "pb_v2_real_rf_tag": PB_V2_HONEST_TAG,
        "cloud_lean_run_id": CLOUD_LEAN_RUN_ID,
        "packages_passed": passed_count,
        "packages_total": len(PACKAGE_IDS),
        "defect_count": len(all_defects),
        "defects": all_defects,
        "packages": packages,
    }

    eff_out.mkdir(parents=True, exist_ok=True)
    manifest_sha = write_json_lf_atomic(eff_out / "e1_sixpack_manifest.json", manifest)
    dossier_md = _render_dossier_md(manifest)
    dossier_sha = write_text_lf_atomic(eff_out / "dot_e1_signoff_dossier.md", dossier_md)

    return {
        "manifest": manifest,
        "manifest_sha256": manifest_sha,
        "dossier_sha256": dossier_sha,
    }


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="hydrate_e1_sixpack",
        description="Assemble and fail-closed audit Checkpoint E1 Six-Package dossier.",
    )
    parser.add_argument("--waveb-dir", type=Path, required=True, help="Directory holding sanitized q0..q5 receipts")
    parser.add_argument("--out-dir", type=Path, required=True, help="Output directory for E1 manifest and dossier")
    parser.add_argument(
        "--allow-hold",
        action="store_true",
        help="Exit 0 even when verdict is HOLD_E1 (manifest & dossier still strictly record HOLD_E1)",
    )
    parser.add_argument("--repo-root", type=Path, default=None)
    parser.add_argument("--ticket-path", type=Path, default=None)
    parser.add_argument("--split-registry-path", type=Path, default=None)
    parser.add_argument("--formal-map-path", type=Path, default=None)
    parser.add_argument("--unwrap-cert-path", type=Path, default=None)
    parser.add_argument("--glrt-calib-path", type=Path, default=None)
    parser.add_argument("--verifier-v31-path", type=Path, default=None)
    parser.add_argument("--pb-v2-audit-path", type=Path, default=None)
    parser.add_argument("--dryrun-receipt-path", type=Path, default=None)
    parser.add_argument(
        "--run-dryrun-if-missing",
        action="store_true",
        help="Explicitly execute isolated synthetic mock dry-run if no receipt is supplied",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    res = hydrate_e1_sixpack(
        waveb_dir=args.waveb_dir,
        out_dir=args.out_dir,
        repo_root=args.repo_root,
        ticket_path=args.ticket_path,
        split_registry_path=args.split_registry_path,
        formal_map_path=args.formal_map_path,
        unwrap_cert_path=args.unwrap_cert_path,
        glrt_calib_path=args.glrt_calib_path,
        verifier_v31_path=args.verifier_v31_path,
        pb_v2_audit_path=args.pb_v2_audit_path,
        dryrun_receipt_path=args.dryrun_receipt_path,
        run_dryrun_if_missing=bool(args.run_dryrun_if_missing),
    )
    man = res["manifest"]
    print(
        json.dumps(
            {
                "verdict": man["verdict"],
                "blind64_status": man["blind64_status"],
                "packages_passed": man["packages_passed"],
                "packages_total": man["packages_total"],
                "defect_count": man["defect_count"],
                "manifest_sha256": res["manifest_sha256"],
                "dossier_sha256": res["dossier_sha256"],
            },
            sort_keys=True,
        ),
        flush=True,
    )
    if man["verdict"] == VERDICT_READY:
        return 0
    return 0 if args.allow_hold else 2


__all__ = [
    "build_arg_parser",
    "hydrate_e1_sixpack",
    "main",
]

if __name__ == "__main__":
    raise SystemExit(main())
