#!/usr/bin/env python3
"""Dynamic Cloud-CI Lean 4.36.0 Theorem Map V3 SSOT Synchronizer (Stage 22).

Single Source of Truth (SSOT) replacing hardcoded ``{177, 185, 193, 201}`` counts
across Paper A v2, Companion Note, Verifier v3.2, and Portfolio Build v2 while
keeping ``FORMAL_THEOREM_MAP_V2.json`` completely intact for backward
compatibility.

Key upgrades over ``sync_formal_theorem_map_v2.py``:
  1. Declarative ``TRACKED_STAGE22_MODULES`` registry covering:
     - ``stage22_cfo_nondeg`` (5 public decls, frozen 11-file baseline -> 177)
     - ``stage22_cfo_unwrap`` (16 public decls, Cloud CI Run 50444329180 -> 193
       approved E1 baseline)
     - ``stage22_stats_bnb`` (P04, 8 public decls: 4 evaluation-certification
       bridge theorems in Paper A Sec. 3.4 + 4 optimizer/gate micro-lemmas in
       Paper A Appendix B, Cloud CI Run 50456494325 -> 201 total verified,
       strictly separated from the 193 E1 baseline with zero count-padding)
     - Optional future ``PENDING_CLOUD_CI`` modules tracked separately without
       perturbing ``verified_public_declarations_count``.
  2. Uses ``audit_lean_axioms_and_bv_decide.py`` static banned-token scanner
     (blocking ``sorry``, ``admit``, ``axiom``, ``bv_decide``, ``native_decide``,
     ``Lean.ofReduceBool``, ``Lean.trustCompiler``, ``sorryAx``,
     ``implemented_by``, ``unsafe``, ``extern``, ``opaque``) — ZERO local
     ``lean``/``lake``/``elan`` execution.
  3. Anchors Stage22_CFO_Unwrap hardware assumptions strictly AFTER
     ``namespace Stage22_CFO_Unwrap`` (line 73), fixing the v2 header-comment
     anchor bug (L62/L63 -> L2977/L3107).
  4. Emits D10/D12-scrubbed ``paper_summary`` strings for P04-1..8 (zero
     ``Dot #``, ``Track 1A``, ``T_ORACLE``, or ``rsLoRA`` leakage into Paper A).
  5. Pure LF, UTF-8 without BOM, finite JSON, POSIX-relative paths only.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
from pathlib import Path
from typing import Any, Sequence
from urllib.parse import urlparse

try:
    from research.stage22_formal_sync.audit_lean_axioms_and_bv_decide import (
        ALLOWED_AXIOMS as AUDIT_ALLOWED_AXIOMS,
        PROHIBITED_KERNEL_AXIOMS,
        audit_lean_file,
        ensure_finite_json,
        lf_bytes,
        sha256_hex,
    )
    from research.stage22_formal_sync.sync_formal_theorem_map_v2 import (
        BASELINE_VERIFIED_PUBLIC_COUNT,
        DECLARATION_KINDS,
        EXPECTED_LEAN_TOOLCHAIN,
        EXPECTED_LEAN_VERSION,
        EXPECTED_MATHLIB_REV,
        FROZEN_MAP_REL,
        HARDWARE_ASSUMPTIONS,
        NONDEG_LEAN_REL,
        NONDEG_WORKFLOW_REL,
        PLACEHOLDER_URL_TOKENS,
        PUBLIC_DECL_CLASSIFICATION,
        UNWRAP_LEAN_REL,
        UNWRAP_WORKFLOW_REL,
        BannedTokenError,
        CIReceiptError,
        parse_lean_module,
    )
except ImportError:  # pragma: no cover - direct script execution fallback
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from research.stage22_formal_sync.audit_lean_axioms_and_bv_decide import (
        ALLOWED_AXIOMS as AUDIT_ALLOWED_AXIOMS,
        PROHIBITED_KERNEL_AXIOMS,
        audit_lean_file,
        ensure_finite_json,
        lf_bytes,
        sha256_hex,
    )
    from research.stage22_formal_sync.sync_formal_theorem_map_v2 import (
        BASELINE_VERIFIED_PUBLIC_COUNT,
        DECLARATION_KINDS,
        EXPECTED_LEAN_TOOLCHAIN,
        EXPECTED_LEAN_VERSION,
        EXPECTED_MATHLIB_REV,
        FROZEN_MAP_REL,
        HARDWARE_ASSUMPTIONS,
        NONDEG_LEAN_REL,
        NONDEG_WORKFLOW_REL,
        PLACEHOLDER_URL_TOKENS,
        PUBLIC_DECL_CLASSIFICATION,
        UNWRAP_LEAN_REL,
        UNWRAP_WORKFLOW_REL,
        BannedTokenError,
        CIReceiptError,
        parse_lean_module,
    )

SCHEMA_VERSION = "stage22_formal_theorem_map_sync_v3"
ALLOWED_AXIOMS: tuple[str, ...] = tuple(sorted(AUDIT_ALLOWED_AXIOMS))
DEFAULT_OUT_V3_REL = "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json"
DEFAULT_UNWRAP_CERT_REL = "research/stage22_formal_sync/stage22_cfo_unwrap_cert.json"

P04_LEAN_REL = "research/stage22_stats_v2/formal/Stage22_Stats_BnB_Proofs.lean"
P04_WORKFLOW_REL = ".github/workflows/stage22-stats-bnb-lean.yml"

# Canonical Cloud-CI Run provenance anchors
CANONICAL_UNWRAP_CI_URL = "https://github.com/20171806011/EM-FloatFormer/actions/runs/50444329180"
CANONICAL_UNWRAP_RUN_ID = 50444329180
CANONICAL_UNWRAP_JOB_ID = 155647741376
CANONICAL_UNWRAP_COMMIT = "368f761e"

CANONICAL_P04_CI_URL = "https://github.com/20171806011/EM-FloatFormer/actions/runs/50456494325"
CANONICAL_P04_RUN_ID = 50456494325
CANONICAL_P04_COMMIT = "1f70d2f1"

# D10/D12 negative-leak regex enforced on all Paper A scrubbed summaries.
PAPER_SUMMARY_FORBIDDEN_RE = re.compile(
    r"\bDot\s*#|\bDot2API\b|\bTrack\s+1A\b|\bT_ORACLE\b|\brsLoRA\b|\bWave-B\b|\bFleet-[A-Za-z0-9_]+\b|\bcolab\b",
    re.I,
)

# P04 split-promote metadata (Thms 1-4 -> Sec. 3.4 bridge; Thms 5-8 -> Appendix B).
P04_DECL_CLASSIFICATION: dict[str, dict[str, Any]] = {
    "Stage22_Stats_BnB.trinomial_monotone_interval_enclosure": {
        "kind": "theorem",
        "paper_group": "paper_a_p04_eval_cert_sec34",
        "paper_section": "Section 3.4 (Verified Evaluation Certification)",
        "tag": "P04-1",
        "editorial_role": "paper_a_eval_cert_bridge_theorem",
        "hardware_assumptions_ref": [],
        "paper_summary": (
            "Monotone-factor interval enclosure for paired binary trinomial terms "
            "(u + d)^k10 * u^k01 * (1 - 2*u - d)^ktie over any feasible nuisance sub-interval "
            "[a, b], including negative non-inferiority margins d < 0."
        ),
        "scope_notes": [
            "Certifies the per-interval upper-bound primitive used by branch-and-bound "
            "unconditional exact paired-difference inference (bridging Theorem 20-K)."
        ],
    },
    "Stage22_Stats_BnB.bnb_partition_supremum_sound": {
        "kind": "theorem",
        "paper_group": "paper_a_p04_eval_cert_sec34",
        "paper_section": "Section 3.4 (Verified Evaluation Certification)",
        "tag": "P04-2",
        "editorial_role": "paper_a_eval_cert_bridge_theorem",
        "hardware_assumptions_ref": [],
        "paper_summary": (
            "Adaptive branch-and-bound split soundness: bounding f by U1 on [a, m] and "
            "by U2 on [m, b] certifies f(u) <= max(U1, U2) uniformly over [a, b]."
        ),
        "scope_notes": [
            "Guarantees zero under-approximation across binary interval subdivision steps."
        ],
    },
    "Stage22_Stats_BnB.clopper_pearson_zero_event_tail_bound": {
        "kind": "theorem",
        "paper_group": "paper_a_p04_eval_cert_sec34",
        "paper_section": "Section 3.4 (Verified Evaluation Certification)",
        "tag": "P04-3",
        "editorial_role": "paper_a_eval_cert_bridge_theorem",
        "hardware_assumptions_ref": [],
        "paper_summary": (
            "Exact zero-event one-sided Clopper-Pearson tail implication: for n >= 1, "
            "alpha in (0, 1), and p in [0, 1], (1 - p)^n <= alpha implies 1 - alpha^(1/n) <= p."
        ),
        "scope_notes": [
            "Formalizes exact one-sided negative-control upper-bound certification at zero observed events."
        ],
    },
    "Stage22_Stats_BnB.clopper_pearson_zero_event_monotone_in_n": {
        "kind": "theorem",
        "paper_group": "paper_a_p04_eval_cert_sec34",
        "paper_section": "Section 3.4 (Verified Evaluation Certification)",
        "tag": "P04-4",
        "editorial_role": "paper_a_eval_cert_bridge_theorem",
        "hardware_assumptions_ref": [],
        "paper_summary": (
            "Monotonicity of zero-event survival probability (1 - p)^n in independent sample "
            "size n: for p in [0, 1] and m <= n, (1 - p)^n <= (1 - p)^m."
        ),
        "scope_notes": [
            "Establishes monotone tightening of zero-event control certificates as independent root count increases."
        ],
    },
    "Stage22_Stats_BnB.per_flow_cap_norm_bound": {
        "kind": "theorem",
        "paper_group": "paper_a_p04_appendix_micro_lemmas",
        "paper_section": "Appendix B (CI Provenance & Supplemental Optimizer/Gate Micro-Lemmas)",
        "tag": "P04-5",
        "editorial_role": "supplemental_optimizer_micro_lemma",
        "hardware_assumptions_ref": [],
        "paper_summary": (
            "Per-stream norm clipping upper bound: for any threshold tau > 0 and K nonnegative "
            "stream norms g_i >= 0, 0 <= sum_i min(g_i, tau) <= K * tau regardless of single-stream divergence."
        ),
        "scope_notes": [
            "Supplemental engineering invariant isolating multi-stream gradient norm spikes; placed strictly in Appendix B."
        ],
    },
    "Stage22_Stats_BnB.per_flow_cap_preserves_converged_flow": {
        "kind": "theorem",
        "paper_group": "paper_a_p04_appendix_micro_lemmas",
        "paper_section": "Appendix B (CI Provenance & Supplemental Optimizer/Gate Micro-Lemmas)",
        "tag": "P04-6",
        "editorial_role": "supplemental_optimizer_micro_lemma",
        "hardware_assumptions_ref": [],
        "paper_summary": (
            "Identity preservation under downward-only norm capping: every converged stream norm "
            "satisfying 0 <= g <= tau satisfies min(g, tau) = g identically."
        ),
        "scope_notes": [
            "Supplemental engineering invariant ensuring zero distortion on already-converged streams; placed strictly in Appendix B."
        ],
    },
    "Stage22_Stats_BnB.dual_t_oracle_effective_floor": {
        "kind": "theorem",
        "paper_group": "paper_a_p04_appendix_micro_lemmas",
        "paper_section": "Appendix B (CI Provenance & Supplemental Optimizer/Gate Micro-Lemmas)",
        "tag": "P04-7",
        "editorial_role": "supplemental_gate_micro_lemma",
        "hardware_assumptions_ref": [],
        "paper_summary": (
            "Exact piecewise integer accuracy-floor equivalence: joint absolute-floor and "
            "relative-drop inequalities (h0 >= 58, h5 >= 58, h10 - h0 <= 3, h10 - h5 <= 3) "
            "hold if and only if both h0 and h5 are at least max(58, h10 - 3)."
        ),
        "scope_notes": [
            "Supplemental integer gate equivalence micro-lemma; placed strictly in Appendix B."
        ],
    },
    "Stage22_Stats_BnB.rslora_scaling_monotonicity_and_r16": {
        "kind": "theorem",
        "paper_group": "paper_a_p04_appendix_micro_lemmas",
        "paper_section": "Appendix B (CI Provenance & Supplemental Optimizer/Gate Micro-Lemmas)",
        "tag": "P04-8",
        "editorial_role": "supplemental_optimizer_micro_lemma",
        "hardware_assumptions_ref": [],
        "paper_summary": (
            "Inverse-square-root rank scaling normalization: 4 / sqrt(16) = 1 exactly, and "
            "4 / sqrt(r) is antitone for all positive ranks 0 < r1 <= r2."
        ),
        "scope_notes": [
            "Supplemental algebraic scaling normalization micro-lemma; placed strictly in Appendix B."
        ],
    },
}

ALL_PUBLIC_CLASSIFICATION: dict[str, dict[str, Any]] = {
    **PUBLIC_DECL_CLASSIFICATION,
    **P04_DECL_CLASSIFICATION,
}

# Declarative module registry replacing V2's 2-module hardcoding.
TRACKED_STAGE22_MODULES: tuple[dict[str, Any], ...] = (
    {
        "module_id": "stage22_cfo_nondeg",
        "file_path": NONDEG_LEAN_REL,
        "workflow": NONDEG_WORKFLOW_REL,
        "accounting_tier": "frozen_11file_baseline",
        "owner_role": "paper_a_formal",
    },
    {
        "module_id": "stage22_cfo_unwrap",
        "file_path": UNWRAP_LEAN_REL,
        "workflow": UNWRAP_WORKFLOW_REL,
        "accounting_tier": "approved_e1_baseline_delta",
        "owner_role": "paper_a_formal",
    },
    {
        "module_id": "stage22_stats_bnb",
        "file_path": P04_LEAN_REL,
        "workflow": P04_WORKFLOW_REL,
        "accounting_tier": "supplemental_p04_cloud_ci",
        "owner_role": "paper_a_formal",
    },
)

# Updated hardware assumption anchors searched strictly AFTER `namespace Stage22_CFO_Unwrap` (L73).
HARDWARE_ASSUMPTION_POST_NS_REGEX: dict[str, str] = {
    "hw_assumption_bounded_isi_envelope": r"theorem\s+mf_wrong_branch_isi_perturbed",
    "hw_assumption_crt_256_255_high_snr_30db": r"theorem\s+dyadic_ladder_unwrapping",
}


def _is_valid_https_ci_url(url: str) -> bool:
    u = url.strip()
    if not u or u.lower() in PLACEHOLDER_URL_TOKENS or any(ch.isspace() for ch in u):
        return False
    parsed = urlparse(u)
    if parsed.scheme != "https":
        return False
    if not parsed.netloc or "." not in parsed.netloc or parsed.netloc.startswith("."):
        return False
    if not parsed.path or parsed.path == "/":
        return False
    return True


def _verify_hw_source_markers_post_namespace(unwrap_text_lf: str) -> list[dict[str, Any]]:
    """Anchor HW assumptions strictly after `namespace Stage22_CFO_Unwrap` (fixing L62/L63 bug)."""
    ns_match = re.search(r"^namespace\s+Stage22_CFO_Unwrap\b", unwrap_text_lf, re.M)
    if not ns_match:
        raise ValueError(f"Missing `namespace Stage22_CFO_Unwrap` in {UNWRAP_LEAN_REL}")
    ns_offset = ns_match.start()
    body_text = unwrap_text_lf[ns_offset:]
    ns_prefix_lines = unwrap_text_lf[:ns_offset].count("\n")

    verified: list[dict[str, Any]] = []
    for item in HARDWARE_ASSUMPTIONS:
        rec = {k: v for k, v in item.items() if k != "source_marker_regex"}
        regex = HARDWARE_ASSUMPTION_POST_NS_REGEX.get(item["id"], item["source_marker_regex"])
        match = re.search(regex, body_text)
        if not match:
            raise ValueError(
                f"Hardware assumption anchor not found after namespace in {UNWRAP_LEAN_REL}: {item['id']}"
            )
        rec["source_line"] = ns_prefix_lines + body_text[: match.start()].count("\n") + 1
        rec["anchor_verified"] = True
        rec["anchor_post_namespace"] = True
        verified.append(rec)
    return verified


def _verify_workflow_pins(repo_root: Path, rel_path: str, target_lean_rel: str) -> dict[str, Any]:
    wf_path = repo_root / rel_path
    if not wf_path.is_file():
        return {"workflow_path": rel_path, "present": False, "pins_ok": False}
    txt = lf_bytes(wf_path.read_bytes()).decode("utf-8")
    has_mathlib = EXPECTED_MATHLIB_REV in txt
    has_target = target_lean_rel in txt
    has_audit = "scripts/ci/stage12_math_lean_audit.py" in txt
    has_lean_label = EXPECTED_LEAN_VERSION in txt
    return {
        "workflow_path": rel_path,
        "present": True,
        "pins_ok": has_mathlib and has_target and has_audit and has_lean_label,
        "mathlib_rev_pinned": has_mathlib,
        "target_file_referenced": has_target,
        "audit_script_referenced": has_audit,
        "lean_version_referenced": has_lean_label,
    }


def validate_module_ci_receipt(
    *,
    module_label: str,
    target_lean_rel: str,
    ci_url: str | None,
    ci_conclusion: str | None,
    ci_run_id: str | int | None = None,
    ci_job_id: str | int | None = None,
    ci_commit: str | None = None,
    ci_cert_json: Path | None = None,
    expected_sha256_lf: str | None = None,
    expected_sha256_crlf: str | None = None,
    expected_public_theorems: set[str] | None = None,
) -> dict[str, Any]:
    """Fail-closed Cloud-CI receipt validator usable for any additive Stage 22 Lean module."""
    any_flag = any(
        val is not None
        for val in (ci_url, ci_conclusion, ci_run_id, ci_job_id, ci_commit, ci_cert_json)
    )
    if not any_flag:
        return {
            "upgraded": False,
            "status": "PENDING_CLOUD_CI",
            "url": None,
            "conclusion": None,
            "run_id": None,
            "job_id": None,
            "commit": None,
            "cert_verified": False,
            "cert_sha256": None,
            "axiom_map": None,
            "axiom_provenance_source": "none_pending_cloud_ci",
        }

    if not ci_url or not ci_conclusion:
        raise CIReceiptError(
            f"[{module_label}] Both CI URL and conclusion='success' are required to upgrade {target_lean_rel}."
        )
    url = str(ci_url).strip()
    conclusion = str(ci_conclusion).strip()
    if not _is_valid_https_ci_url(url):
        raise CIReceiptError(f"[{module_label}] Invalid HTTPS CI URL: {url!r}.")
    if conclusion != "success":
        raise CIReceiptError(
            f"[{module_label}] Refusing upgrade for {target_lean_rel}: conclusion={conclusion!r} != 'success'."
        )

    run_id_val: int | str | None = None
    if ci_run_id is not None:
        s = str(ci_run_id).strip()
        if not s:
            raise CIReceiptError(f"[{module_label}] Empty run_id.")
        run_id_val = int(s) if s.isdigit() else s

    job_id_val: int | str | None = None
    if ci_job_id is not None:
        s = str(ci_job_id).strip()
        if not s:
            raise CIReceiptError(f"[{module_label}] Empty job_id.")
        job_id_val = int(s) if s.isdigit() else s

    commit_val: str | None = None
    if ci_commit is not None:
        c = str(ci_commit).strip()
        if not re.fullmatch(r"[0-9a-fA-F]{7,40}", c):
            raise CIReceiptError(f"[{module_label}] Invalid commit SHA {c!r}.")
        commit_val = c.lower()

    cert_verified = False
    cert_sha256: str | None = None
    axiom_map: dict[str, list[str]] | None = None
    axiom_source = "cloud_ci_run_receipt_verified"

    if ci_cert_json is not None:
        cert_bytes = ci_cert_json.read_bytes()
        if cert_bytes.startswith(b"\xef\xbb\xbf"):
            raise CIReceiptError(f"[{module_label}] UTF-8 BOM detected in cert JSON.")
        cert_lf = lf_bytes(cert_bytes)
        cert_sha256 = sha256_hex(cert_lf)
        cert_data = json.loads(cert_lf.decode("utf-8"))
        ensure_finite_json(cert_data)
        if cert_data.get("status") != "PASS":
            raise CIReceiptError(f"[{module_label}] Cert status {cert_data.get('status')!r} != 'PASS'.")
        if cert_data.get("lean_version") != EXPECTED_LEAN_VERSION:
            raise CIReceiptError(
                f"[{module_label}] Cert lean_version {cert_data.get('lean_version')!r} != {EXPECTED_LEAN_VERSION!r}."
            )
        if cert_data.get("mathlib4_rev") != EXPECTED_MATHLIB_REV:
            raise CIReceiptError(
                f"[{module_label}] Cert mathlib4_rev {cert_data.get('mathlib4_rev')!r} != {EXPECTED_MATHLIB_REV!r}."
            )
        matching_files = [
            f for f in cert_data.get("files", []) if f.get("file") == target_lean_rel
        ]
        if len(matching_files) != 1:
            raise CIReceiptError(
                f"[{module_label}] Cert JSON must contain exactly 1 entry for {target_lean_rel}."
            )
        fentry = matching_files[0]
        allowed_shas = {s for s in (expected_sha256_lf, expected_sha256_crlf) if s}
        cert_file_shas = {
            s for s in (fentry.get("sha256"), fentry.get("sha256_lf")) if isinstance(s, str) and s
        }
        if allowed_shas and not (cert_file_shas & allowed_shas):
            raise CIReceiptError(
                f"[{module_label}] Cert SHA-256 mismatch for {target_lean_rel}: "
                f"cert={sorted(cert_file_shas)!r}, expected={sorted(allowed_shas)!r}."
            )
        thms = fentry.get("theorems")
        if not isinstance(thms, dict):
            raise CIReceiptError(f"[{module_label}] Cert JSON missing `theorems` dictionary.")
        if expected_public_theorems is not None and set(thms) != expected_public_theorems:
            raise CIReceiptError(
                f"[{module_label}] Cert theorem set mismatch: "
                f"missing={sorted(expected_public_theorems - set(thms))}, "
                f"extra={sorted(set(thms) - expected_public_theorems)}."
            )
        allowed_set = set(ALLOWED_AXIOMS)
        checked_map: dict[str, list[str]] = {}
        for tname, ax_list in sorted(thms.items()):
            if not isinstance(ax_list, list) or not all(isinstance(a, str) for a in ax_list):
                raise CIReceiptError(f"[{module_label}] Invalid axioms list for {tname}.")
            if set(ax_list) & PROHIBITED_KERNEL_AXIOMS:
                raise CIReceiptError(f"[{module_label}] Prohibited kernel axiom for {tname}: {ax_list}.")
            extra_ax = sorted(set(ax_list) - allowed_set)
            if extra_ax:
                raise CIReceiptError(f"[{module_label}] Disallowed axioms for {tname}: {extra_ax}.")
            checked_map[tname] = sorted(ax_list)
        axiom_map = checked_map
        cert_verified = True
        axiom_source = "cloud_ci_cert_json_verified"

    return {
        "upgraded": True,
        "status": "VERIFIED_IN_CLOUD_CI",
        "url": url,
        "conclusion": conclusion,
        "run_id": run_id_val,
        "job_id": job_id_val,
        "commit": commit_val,
        "cert_verified": cert_verified,
        "cert_sha256": cert_sha256,
        "axiom_map": axiom_map,
        "axiom_provenance_source": axiom_source,
    }


def _count_by_kind(items: Sequence[dict[str, Any]]) -> dict[str, int]:
    counts = {k: 0 for k in DECLARATION_KINDS}
    for it in items:
        counts[it["kind"]] += 1
    return counts


def _apply_v3_classification_and_scrub(
    parsed: dict[str, Any],
    ci_status: str,
    ci_url: str | None,
    axiom_map: dict[str, list[str]] | None,
    axiom_source: str,
) -> list[dict[str, Any]]:
    enriched: list[dict[str, Any]] = []
    for d in parsed["declarations"]:
        row = dict(d)
        qname = row["qualified_name"]
        if qname in P04_DECL_CLASSIFICATION:
            meta = P04_DECL_CLASSIFICATION[qname]
            row["kind"] = meta["kind"]
            row["paper_group"] = meta["paper_group"]
            row["paper_section"] = meta["paper_section"]
            row["tag"] = meta["tag"]
            row["editorial_role"] = meta["editorial_role"]
            row["hardware_assumptions_ref"] = list(meta["hardware_assumptions_ref"])
            row["scope_notes"] = list(meta["scope_notes"])
            summary = meta["paper_summary"]
            if PAPER_SUMMARY_FORBIDDEN_RE.search(summary):
                raise ValueError(f"D10/D12 leak in scrubbed paper_summary for {qname}: {summary!r}")
            row["paper_summary"] = summary
            # Scrub raw Lean docstring tokens from the exported paper-facing summary.
            row["doc_summary_scrubbed"] = True
        else:
            row["paper_summary"] = row.get("doc_summary", "")
            row["doc_summary_scrubbed"] = False

        row["ci_status"] = ci_status
        row["ci_url"] = ci_url
        if row["visibility"] != "private":
            if axiom_map is not None and qname in axiom_map:
                row["verified_axioms"] = list(axiom_map[qname])
                row["axiom_provenance_source"] = axiom_source
            else:
                row["verified_axioms"] = None
                row["axiom_provenance_source"] = axiom_source
        else:
            row["verified_axioms"] = None
            row["axiom_provenance_source"] = "private_helper_transitive_in_module"
        enriched.append(row)
    return enriched


def _module_summary_v3(
    module_id: str,
    accounting_tier: str,
    owner_role: str,
    parsed: dict[str, Any],
    decls: Sequence[dict[str, Any]],
    ci_status: str,
    ci_meta: dict[str, Any],
    static_audit: dict[str, Any],
) -> dict[str, Any]:
    pub = [d for d in decls if d["visibility"] != "private"]
    priv = [d for d in decls if d["visibility"] == "private"]
    return {
        "module_id": module_id,
        "accounting_tier": accounting_tier,
        "owner_role": owner_role,
        "file_path": parsed["file_path"],
        "sha256_lf": parsed["sha256"],
        "sha256_crlf": parsed["sha256_crlf"],
        "working_tree_eol": parsed["working_tree_eol"],
        "total_loc": parsed["total_loc"],
        "non_empty_loc": parsed["non_empty_loc"],
        "non_empty_code_loc": parsed["non_empty_code_loc"],
        "mathlib_import_count": parsed["mathlib_import_count"],
        "mathlib_modules": parsed["mathlib_modules"],
        "banned_token_hits": int(static_audit["violation_count"]),
        "static_bv_decide_audit_clean": bool(static_audit["clean"]),
        "print_axioms_parity_ok": parsed["print_axioms_parity_ok"],
        "helper_definitions_count": parsed["helper_definitions_count"],
        "total_declarations": len(decls),
        "public_declarations_count": len(pub),
        "private_declarations_count": len(priv),
        "public_by_kind": _count_by_kind(pub),
        "private_by_kind": _count_by_kind(priv),
        "ci_status": ci_status,
        "ci_provenance": ci_meta,
    }


def build_formal_theorem_map_v3(
    repo_root: Path,
    *,
    unwrap_ci_url: str | None = None,
    unwrap_ci_conclusion: str | None = None,
    unwrap_ci_run_id: str | int | None = None,
    unwrap_ci_job_id: str | int | None = None,
    unwrap_ci_commit: str | None = None,
    unwrap_ci_cert_json: Path | None = None,
    p04_ci_url: str | None = None,
    p04_ci_conclusion: str | None = None,
    p04_ci_run_id: str | int | None = None,
    p04_ci_job_id: str | int | None = None,
    p04_ci_commit: str | None = None,
    p04_ci_cert_json: Path | None = None,
    pending_future_modules: Sequence[str] = (),
) -> dict[str, Any]:
    """Build dynamic FORMAL_THEOREM_MAP_V3 SSOT dictionary (zero local Lean execution)."""
    repo_root = repo_root.resolve()

    frozen_path = repo_root / FROZEN_MAP_REL
    if not frozen_path.is_file():
        raise FileNotFoundError(f"Missing frozen baseline map: {FROZEN_MAP_REL}")
    frozen_lf = lf_bytes(frozen_path.read_bytes())
    frozen_map = json.loads(frozen_lf.decode("utf-8"))
    ensure_finite_json(frozen_map)

    verified_tier = next(
        (t for t in frozen_map.get("by_ci_status", []) if t.get("ci_status") == "VERIFIED_IN_CLOUD_CI"),
        None,
    )
    if verified_tier is None:
        raise ValueError("Frozen map missing VERIFIED_IN_CLOUD_CI summary tier.")
    baseline_verified_public = int(verified_tier["public_declarations_count"])
    baseline_verified_files = int(verified_tier["file_count"])
    baseline_verified_private_lemmas = int(verified_tier["private_lemma_count"])
    if baseline_verified_public != BASELINE_VERIFIED_PUBLIC_COUNT:
        raise ValueError(
            f"Unexpected baseline verified count: {baseline_verified_public} != {BASELINE_VERIFIED_PUBLIC_COUNT}"
        )

    frozen_nondeg_entries = [
        f for f in frozen_map.get("files", []) if f.get("file_path") == NONDEG_LEAN_REL
    ]
    if len(frozen_nondeg_entries) != 1:
        raise ValueError(f"Frozen map must have exactly 1 entry for {NONDEG_LEAN_REL}.")
    frozen_nondeg = frozen_nondeg_entries[0]

    # Run static bv_decide / ofReduceBool / trustCompiler / axiom audit on all tracked Stage 22 files.
    static_audits: dict[str, dict[str, Any]] = {}
    for mod in TRACKED_STAGE22_MODULES:
        rel = mod["file_path"]
        sa = audit_lean_file(repo_root / rel, repo_root=repo_root, require_print_axioms=True)
        if not sa["clean"]:
            raise BannedTokenError(rel, sa["violations"])
        static_audits[rel] = sa

    nondeg_parsed = parse_lean_module(repo_root, NONDEG_LEAN_REL, strict_banned=True)
    unwrap_parsed = parse_lean_module(repo_root, UNWRAP_LEAN_REL, strict_banned=True)
    p04_parsed = parse_lean_module(repo_root, P04_LEAN_REL, strict_banned=True)

    if nondeg_parsed["sha256"] != frozen_nondeg["sha256"]:
        raise ValueError(
            f"Frozen {NONDEG_LEAN_REL} SHA-256 drift detected: "
            f"{nondeg_parsed['sha256']} != {frozen_nondeg['sha256']}"
        )

    unwrap_text_lf = lf_bytes((repo_root / UNWRAP_LEAN_REL).read_bytes()).decode("utf-8")
    hw_assumptions = _verify_hw_source_markers_post_namespace(unwrap_text_lf)

    unwrap_pub_names = {
        d["qualified_name"] for d in unwrap_parsed["declarations"] if d["visibility"] != "private"
    }
    p04_pub_names = {
        d["qualified_name"] for d in p04_parsed["declarations"] if d["visibility"] != "private"
    }

    unwrap_receipt = validate_module_ci_receipt(
        module_label="stage22_cfo_unwrap",
        target_lean_rel=UNWRAP_LEAN_REL,
        ci_url=unwrap_ci_url,
        ci_conclusion=unwrap_ci_conclusion,
        ci_run_id=unwrap_ci_run_id,
        ci_job_id=unwrap_ci_job_id,
        ci_commit=unwrap_ci_commit,
        ci_cert_json=unwrap_ci_cert_json,
        expected_sha256_lf=unwrap_parsed["sha256"],
        expected_sha256_crlf=unwrap_parsed["sha256_crlf"],
        expected_public_theorems=unwrap_pub_names,
    )
    p04_receipt = validate_module_ci_receipt(
        module_label="stage22_stats_bnb",
        target_lean_rel=P04_LEAN_REL,
        ci_url=p04_ci_url,
        ci_conclusion=p04_ci_conclusion,
        ci_run_id=p04_ci_run_id,
        ci_job_id=p04_ci_job_id,
        ci_commit=p04_ci_commit,
        ci_cert_json=p04_ci_cert_json,
        expected_sha256_lf=p04_parsed["sha256"],
        expected_sha256_crlf=p04_parsed["sha256_crlf"],
        expected_public_theorems=p04_pub_names,
    )

    nondeg_wf = _verify_workflow_pins(repo_root, NONDEG_WORKFLOW_REL, NONDEG_LEAN_REL)
    unwrap_wf = _verify_workflow_pins(repo_root, UNWRAP_WORKFLOW_REL, UNWRAP_LEAN_REL)
    p04_wf = _verify_workflow_pins(repo_root, P04_WORKFLOW_REL, P04_LEAN_REL)

    nondeg_ci_meta = {
        "ci_status": "VERIFIED_IN_CLOUD_CI",
        "workflow": NONDEG_WORKFLOW_REL,
        "workflow_pins_ok": nondeg_wf["pins_ok"],
        "run_id": frozen_nondeg.get("verified_cloud_ci_run_id"),
        "job_id": frozen_nondeg.get("verified_cloud_ci_job_id"),
        "commit": frozen_nondeg.get("verified_commit"),
        "axiom_whitelist_policy": list(ALLOWED_AXIOMS),
        "axiom_provenance_source": "frozen_formal_theorem_map_baseline",
    }
    unwrap_ci_meta = {
        "ci_status": unwrap_receipt["status"],
        "workflow": UNWRAP_WORKFLOW_REL,
        "workflow_pins_ok": unwrap_wf["pins_ok"],
        "url": unwrap_receipt["url"],
        "conclusion": unwrap_receipt["conclusion"],
        "run_id": unwrap_receipt["run_id"],
        "job_id": unwrap_receipt["job_id"],
        "commit": unwrap_receipt["commit"],
        "cert_verified": unwrap_receipt["cert_verified"],
        "cert_sha256": unwrap_receipt["cert_sha256"],
        "axiom_whitelist_policy": list(ALLOWED_AXIOMS),
        "axiom_provenance_source": unwrap_receipt["axiom_provenance_source"],
    }
    p04_ci_meta = {
        "ci_status": p04_receipt["status"],
        "workflow": P04_WORKFLOW_REL,
        "workflow_pins_ok": p04_wf["pins_ok"],
        "url": p04_receipt["url"],
        "conclusion": p04_receipt["conclusion"],
        "run_id": p04_receipt["run_id"],
        "job_id": p04_receipt["job_id"],
        "commit": p04_receipt["commit"],
        "cert_verified": p04_receipt["cert_verified"],
        "cert_sha256": p04_receipt["cert_sha256"],
        "axiom_whitelist_policy": list(ALLOWED_AXIOMS),
        "axiom_provenance_source": p04_receipt["axiom_provenance_source"],
    }

    nondeg_decls = _apply_v3_classification_and_scrub(
        nondeg_parsed,
        "VERIFIED_IN_CLOUD_CI",
        None,
        None,
        "frozen_formal_theorem_map_baseline",
    )
    unwrap_decls = _apply_v3_classification_and_scrub(
        unwrap_parsed,
        unwrap_receipt["status"],
        unwrap_receipt["url"],
        unwrap_receipt.get("axiom_map"),
        unwrap_receipt["axiom_provenance_source"],
    )
    p04_decls = _apply_v3_classification_and_scrub(
        p04_parsed,
        p04_receipt["status"],
        p04_receipt["url"],
        p04_receipt.get("axiom_map"),
        p04_receipt["axiom_provenance_source"],
    )

    nondeg_pub = [d for d in nondeg_decls if d["visibility"] != "private"]
    unwrap_pub = [d for d in unwrap_decls if d["visibility"] != "private"]
    unwrap_priv = [d for d in unwrap_decls if d["visibility"] == "private"]
    p04_pub = [d for d in p04_decls if d["visibility"] != "private"]
    p04_priv = [d for d in p04_decls if d["visibility"] == "private"]

    # Strict accounting separation: 177 frozen + 16 unwrap = 193 E1 baseline; + 8 P04 = 201 total.
    other_verified_public = baseline_verified_public - len(nondeg_pub)
    unwrap_delta = len(unwrap_pub) if unwrap_receipt["upgraded"] else 0
    approved_e1_baseline_public = baseline_verified_public + unwrap_delta
    p04_delta = len(p04_pub) if p04_receipt["upgraded"] else 0
    verified_public_total = approved_e1_baseline_public + p04_delta

    verified_file_count = (
        baseline_verified_files
        + (1 if unwrap_receipt["upgraded"] else 0)
        + (1 if p04_receipt["upgraded"] else 0)
    )
    verified_private_lemmas = (
        baseline_verified_private_lemmas
        + (len(unwrap_priv) if unwrap_receipt["upgraded"] else 0)
        + (len(p04_priv) if p04_receipt["upgraded"] else 0)
    )

    pending_pub_count = (0 if unwrap_receipt["upgraded"] else len(unwrap_pub)) + (
        0 if p04_receipt["upgraded"] else len(p04_pub)
    )
    pending_priv_count = (0 if unwrap_receipt["upgraded"] else len(unwrap_priv)) + (
        0 if p04_receipt["upgraded"] else len(p04_priv)
    )
    pending_file_count = (0 if unwrap_receipt["upgraded"] else 1) + (
        0 if p04_receipt["upgraded"] else 1
    )

    nondeg_kind = _count_by_kind(nondeg_pub)
    unwrap_kind = _count_by_kind(unwrap_pub)
    p04_kind = _count_by_kind(p04_pub)
    verified_by_kind = {
        "theorem": (
            other_verified_public
            + nondeg_kind["theorem"]
            + (unwrap_kind["theorem"] if unwrap_receipt["upgraded"] else 0)
            + (p04_kind["theorem"] if p04_receipt["upgraded"] else 0)
        ),
        "lemma": (
            nondeg_kind["lemma"]
            + (unwrap_kind["lemma"] if unwrap_receipt["upgraded"] else 0)
            + (p04_kind["lemma"] if p04_receipt["upgraded"] else 0)
        ),
        "proposition": (
            nondeg_kind["proposition"]
            + (unwrap_kind["proposition"] if unwrap_receipt["upgraded"] else 0)
            + (p04_kind["proposition"] if p04_receipt["upgraded"] else 0)
        ),
        "hardware_assumption": 0,
    }
    pending_by_kind = {
        k: (0 if unwrap_receipt["upgraded"] else unwrap_kind[k])
        + (0 if p04_receipt["upgraded"] else p04_kind[k])
        for k in DECLARATION_KINDS
    }

    p04_sec34_count = sum(
        1 for d in p04_pub if d["paper_group"] == "paper_a_p04_eval_cert_sec34"
    )
    p04_appb_count = sum(
        1 for d in p04_pub if d["paper_group"] == "paper_a_p04_appendix_micro_lemmas"
    )
    companion_count = 139
    paper_a_core_baseline = approved_e1_baseline_public - companion_count
    paper_a_total_verified = verified_public_total - companion_count

    crt_decl = next(d for d in unwrap_pub if d["name"] == "dyadic_ladder_unwrapping")
    crt_split = crt_decl["crt_256_255_separation"]

    historical_tiers = [
        {
            "ci_status": t["ci_status"],
            "file_count": int(t["file_count"]),
            "public_declarations_count": int(t["public_declarations_count"]),
            "total_declarations": int(t["total_declarations"]),
        }
        for t in frozen_map.get("by_ci_status", [])
        if t.get("ci_status") != "VERIFIED_IN_CLOUD_CI"
    ]

    # Optional future PENDING_CLOUD_CI modules tracked separately (zero perturbation to verified totals).
    pending_future_entries: list[dict[str, Any]] = []
    for mod_rel in sorted(set(pending_future_modules)):
        pending_future_entries.append(
            {
                "file_path": mod_rel,
                "ci_status": "PENDING_CLOUD_CI",
                "counted_in_verified_total": False,
                "exists_on_disk": (repo_root / mod_rel).is_file(),
            }
        )

    if unwrap_receipt["upgraded"] and p04_receipt["upgraded"]:
        gate_status = "VERIFIED_201_SPLIT_PROMOTED_WITH_CLOUD_CI"
    elif unwrap_receipt["upgraded"]:
        gate_status = "VERIFIED_193_E1_BASELINE_P04_PENDING_CLOUD_CI"
    else:
        gate_status = "HOLD_COUNT_AT_177_PENDING_CLOUD_CI"

    result: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "ssot_role": "dynamic_formal_theorem_count_single_source_of_truth",
        "backward_compatible_v2_map": "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json",
        "scan_method": "static_python_ast_regex_zero_local_lean_execution",
        "local_lean_executed": False,
        "frozen_baseline_map": FROZEN_MAP_REL,
        "frozen_baseline_map_sha256": sha256_hex(frozen_lf),
        "frozen_baseline_base_commit": frozen_map.get("base_commit_full"),
        "lean_toolchain_cloud": EXPECTED_LEAN_TOOLCHAIN,
        "mathlib4_pinned_commit": EXPECTED_MATHLIB_REV,
        "axiom_whitelist": list(ALLOWED_AXIOMS),
        "prohibited_kernel_axioms": sorted(PROHIBITED_KERNEL_AXIOMS),
        "declaration_kinds": list(DECLARATION_KINDS),
        "ci_gate_status": gate_status,
        "accounting": {
            "baseline_verified_public_count": baseline_verified_public,
            "baseline_verified_file_count": baseline_verified_files,
            "baseline_verified_private_lemma_count": baseline_verified_private_lemmas,
            "approved_e1_baseline_public_count": approved_e1_baseline_public,
            "supplemental_p04_public_count": p04_delta,
            "verified_public_declarations_count": verified_public_total,
            "verified_lean_theorem_keyword_count": verified_public_total,
            "verified_public_declarations_delta_from_177": unwrap_delta + p04_delta,
            "verified_public_declarations_delta_from_193": p04_delta,
            "verified_file_count": verified_file_count,
            "verified_private_lemma_count": verified_private_lemmas,
            "pending_public_declarations_count": pending_pub_count,
            "pending_private_lemma_count": pending_priv_count,
            "pending_file_count": pending_file_count,
            "verified_public_by_kind": verified_by_kind,
            "pending_public_by_kind": pending_by_kind,
            "hardware_assumptions_count_excluded_from_lean_total": len(hw_assumptions),
            "split_accounting": {
                "frozen_11file_baseline": baseline_verified_public,
                "cfo_unwrap_verified": unwrap_delta,
                "approved_e1_baseline": approved_e1_baseline_public,
                "supplemental_p04_cloud_ci": p04_delta,
                "p04_sec34_eval_cert_bridge": p04_sec34_count if p04_receipt["upgraded"] else 0,
                "p04_appendix_optimizer_micro_lemmas": p04_appb_count if p04_receipt["upgraded"] else 0,
                "total_verified_public": verified_public_total,
                "paper_a_core_baseline": paper_a_core_baseline,
                "paper_a_total_verified": paper_a_total_verified,
                "companion_note_frozen_baseline": companion_count,
                "hardware_assumptions_excluded": len(hw_assumptions),
                "zero_count_padding": True,
            },
            "stage22_unwrap_paper_a_flagship_theorem_count": sum(
                1 for d in unwrap_pub if d["paper_group"] == "paper_a_flagship"
            ),
            "stage22_unwrap_hardware_appendix_count": sum(
                1 for d in unwrap_pub if d["paper_group"] == "hardware_appendix"
            ),
            "stage22_unwrap_demoted_proposition_count": sum(
                1 for d in unwrap_pub if d["paper_group"] == "demoted_proposition"
            ),
            "stage22_p04_sec34_count": p04_sec34_count,
            "stage22_p04_appendix_count": p04_appb_count,
        },
        "module_ci_receipts": {
            "stage22_cfo_unwrap": {
                k: v for k, v in unwrap_receipt.items() if k != "axiom_map"
            },
            "stage22_stats_bnb": {
                k: v for k, v in p04_receipt.items() if k != "axiom_map"
            },
        },
        "crt_256_255_policy_split": crt_split,
        "by_ci_status": [
            {
                "ci_status": "VERIFIED_IN_CLOUD_CI",
                "file_count": verified_file_count,
                "public_declarations_count": verified_public_total,
                "private_lemma_count": verified_private_lemmas,
            },
            {
                "ci_status": "PENDING_CLOUD_CI",
                "file_count": pending_file_count,
                "public_declarations_count": pending_pub_count,
                "private_lemma_count": pending_priv_count,
            },
            *historical_tiers,
        ],
        "workflows": {
            "stage22_cfo_nondeg": nondeg_wf,
            "stage22_cfo_unwrap": unwrap_wf,
            "stage22_stats_bnb": p04_wf,
        },
        "stage22_modules": [
            _module_summary_v3(
                "stage22_cfo_nondeg",
                "frozen_11file_baseline",
                "paper_a_formal",
                nondeg_parsed,
                nondeg_decls,
                "VERIFIED_IN_CLOUD_CI",
                nondeg_ci_meta,
                static_audits[NONDEG_LEAN_REL],
            ),
            _module_summary_v3(
                "stage22_cfo_unwrap",
                "approved_e1_baseline_delta",
                "paper_a_formal",
                unwrap_parsed,
                unwrap_decls,
                unwrap_receipt["status"],
                unwrap_ci_meta,
                static_audits[UNWRAP_LEAN_REL],
            ),
            _module_summary_v3(
                "stage22_stats_bnb",
                "supplemental_p04_cloud_ci",
                "paper_a_formal",
                p04_parsed,
                p04_decls,
                p04_receipt["status"],
                p04_ci_meta,
                static_audits[P04_LEAN_REL],
            ),
        ],
        "pending_future_modules": pending_future_entries,
        "hardware_assumptions": hw_assumptions,
        "declarations": nondeg_decls + unwrap_decls + p04_decls + hw_assumptions,
        "banned_token_audit": {
            "all_clean": all(sa["clean"] for sa in static_audits.values()),
            "auditor": "research/stage22_formal_sync/audit_lean_axioms_and_bv_decide.py",
            "modules": {
                rel: {
                    "violation_count": int(sa["violation_count"]),
                    "print_axioms_parity_ok": bool(sa["print_axioms_parity_ok"]),
                    "sha256_lf": sa["sha256_lf"],
                }
                for rel, sa in sorted(static_audits.items())
            },
        },
    }
    ensure_finite_json(result)
    return result


def load_formal_ssot_counts(repo_root: Path) -> dict[str, Any]:
    """Dynamic SSOT loader for portfolio checkers replacing hardcoded {177, 185, 193, 201}."""
    v3_path = repo_root / DEFAULT_OUT_V3_REL
    if v3_path.is_file():
        doc = json.loads(lf_bytes(v3_path.read_bytes()).decode("utf-8"))
        ensure_finite_json(doc)
        acc = doc["accounting"]
        split = acc["split_accounting"]
        return {
            "source": DEFAULT_OUT_V3_REL,
            "schema_version": doc["schema_version"],
            "frozen_11file_baseline": int(split["frozen_11file_baseline"]),
            "approved_e1_baseline": int(split["approved_e1_baseline"]),
            "supplemental_p04_cloud_ci": int(split["supplemental_p04_cloud_ci"]),
            "verified_public_declarations_count": int(acc["verified_public_declarations_count"]),
            "verified_public_by_kind": dict(acc["verified_public_by_kind"]),
            "verified_file_count": int(acc["verified_file_count"]),
            "verified_private_lemma_count": int(acc["verified_private_lemma_count"]),
            "paper_a_core_baseline": int(split["paper_a_core_baseline"]),
            "paper_a_total_verified": int(split["paper_a_total_verified"]),
            "p04_sec34_eval_cert_bridge": int(split["p04_sec34_eval_cert_bridge"]),
            "p04_appendix_optimizer_micro_lemmas": int(split["p04_appendix_optimizer_micro_lemmas"]),
            "companion_note_frozen_baseline": int(split["companion_note_frozen_baseline"]),
            "hardware_assumptions_excluded": int(split["hardware_assumptions_excluded"]),
            "allowed_headline_counts": sorted(
                {
                    int(split["approved_e1_baseline"]),
                    int(acc["verified_public_declarations_count"]),
                }
            ),
        }

    v2_path = repo_root / "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json"
    if v2_path.is_file():
        doc = json.loads(lf_bytes(v2_path.read_bytes()).decode("utf-8"))
        ensure_finite_json(doc)
        acc = doc["accounting"]
        total = int(acc["verified_public_declarations_count"])
        return {
            "source": "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json",
            "schema_version": doc["schema_version"],
            "frozen_11file_baseline": int(acc["baseline_verified_public_count"]),
            "approved_e1_baseline": total,
            "supplemental_p04_cloud_ci": 0,
            "verified_public_declarations_count": total,
            "verified_public_by_kind": dict(acc["verified_public_by_kind"]),
            "verified_file_count": int(acc["verified_file_count"]),
            "verified_private_lemma_count": int(acc["verified_private_lemma_count"]),
            "paper_a_core_baseline": total - 139,
            "paper_a_total_verified": total - 139,
            "p04_sec34_eval_cert_bridge": 0,
            "p04_appendix_optimizer_micro_lemmas": 0,
            "companion_note_frozen_baseline": 139,
            "hardware_assumptions_excluded": int(acc["hardware_assumptions_count_excluded_from_lean_total"]),
            "allowed_headline_counts": [total],
        }

    frozen_path = repo_root / FROZEN_MAP_REL
    doc = json.loads(lf_bytes(frozen_path.read_bytes()).decode("utf-8"))
    ensure_finite_json(doc)
    vt = next(t for t in doc["by_ci_status"] if t["ci_status"] == "VERIFIED_IN_CLOUD_CI")
    total = int(vt["public_declarations_count"])
    return {
        "source": FROZEN_MAP_REL,
        "schema_version": "frozen_v1",
        "frozen_11file_baseline": total,
        "approved_e1_baseline": total,
        "supplemental_p04_cloud_ci": 0,
        "verified_public_declarations_count": total,
        "verified_public_by_kind": {"theorem": total - 1, "lemma": 0, "proposition": 1, "hardware_assumption": 0},
        "verified_file_count": int(vt["file_count"]),
        "verified_private_lemma_count": int(vt["private_lemma_count"]),
        "paper_a_core_baseline": total - 139,
        "paper_a_total_verified": total - 139,
        "p04_sec34_eval_cert_bridge": 0,
        "p04_appendix_optimizer_micro_lemmas": 0,
        "companion_note_frozen_baseline": 139,
        "hardware_assumptions_excluded": 0,
        "allowed_headline_counts": [total],
    }


def write_json_lf(path: Path, data: dict[str, Any]) -> None:
    ensure_finite_json(data)
    payload = json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(payload.encode("utf-8"))


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Dynamic Stage 22 Lean 4.36.0 FORMAL_THEOREM_MAP_V3.json SSOT synchronizer "
            "(strictly separates 193 approved E1 baseline + 8 Cloud-CI P04 = 201; zero local Lean)."
        )
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root directory.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help=f"Output JSON path (defaults to <repo-root>/{DEFAULT_OUT_V3_REL}).",
    )
    parser.add_argument("--unwrap-ci-url", type=str, default=None)
    parser.add_argument("--unwrap-ci-conclusion", type=str, default=None)
    parser.add_argument("--unwrap-ci-run-id", type=str, default=None)
    parser.add_argument("--unwrap-ci-job-id", type=str, default=None)
    parser.add_argument("--unwrap-ci-commit", type=str, default=None)
    parser.add_argument("--unwrap-ci-cert-json", type=Path, default=None)
    parser.add_argument("--p04-ci-url", type=str, default=None)
    parser.add_argument("--p04-ci-conclusion", type=str, default=None)
    parser.add_argument("--p04-ci-run-id", type=str, default=None)
    parser.add_argument("--p04-ci-job-id", type=str, default=None)
    parser.add_argument("--p04-ci-commit", type=str, default=None)
    parser.add_argument("--p04-ci-cert-json", type=Path, default=None)
    parser.add_argument(
        "--use-canonical-verified-receipts",
        action="store_true",
        help=(
            "Populate verified Cloud-CI receipts for Stage22_CFO_Unwrap (Run 50444329180, "
            "backed by stage22_cfo_unwrap_cert.json) and Stage22_Stats_BnB_Proofs (Run 50456494325)."
        ),
    )
    parser.add_argument(
        "--pending-module",
        action="append",
        default=[],
        help="Optional future PENDING_CLOUD_CI Lean module path tracked separately from verified totals.",
    )
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    out_path = args.out.resolve() if args.out is not None else (repo_root / DEFAULT_OUT_V3_REL)

    unwrap_url = args.unwrap_ci_url
    unwrap_conc = args.unwrap_ci_conclusion
    unwrap_run = args.unwrap_ci_run_id
    unwrap_job = args.unwrap_ci_job_id
    unwrap_commit = args.unwrap_ci_commit
    unwrap_cert = args.unwrap_ci_cert_json

    p04_url = args.p04_ci_url
    p04_conc = args.p04_ci_conclusion
    p04_run = args.p04_ci_run_id
    p04_job = args.p04_ci_job_id
    p04_commit = args.p04_ci_commit
    p04_cert = args.p04_ci_cert_json

    if args.use_canonical_verified_receipts:
        unwrap_url = unwrap_url or CANONICAL_UNWRAP_CI_URL
        unwrap_conc = unwrap_conc or "success"
        unwrap_run = unwrap_run or str(CANONICAL_UNWRAP_RUN_ID)
        unwrap_job = unwrap_job or str(CANONICAL_UNWRAP_JOB_ID)
        unwrap_commit = unwrap_commit or CANONICAL_UNWRAP_COMMIT
        if unwrap_cert is None:
            default_cert = repo_root / DEFAULT_UNWRAP_CERT_REL
            if default_cert.is_file():
                unwrap_cert = default_cert
        p04_url = p04_url or CANONICAL_P04_CI_URL
        p04_conc = p04_conc or "success"
        p04_run = p04_run or str(CANONICAL_P04_RUN_ID)
        p04_commit = p04_commit or CANONICAL_P04_COMMIT

    try:
        doc = build_formal_theorem_map_v3(
            repo_root,
            unwrap_ci_url=unwrap_url,
            unwrap_ci_conclusion=unwrap_conc,
            unwrap_ci_run_id=unwrap_run,
            unwrap_ci_job_id=unwrap_job,
            unwrap_ci_commit=unwrap_commit,
            unwrap_ci_cert_json=unwrap_cert,
            p04_ci_url=p04_url,
            p04_ci_conclusion=p04_conc,
            p04_ci_run_id=p04_run,
            p04_ci_job_id=p04_job,
            p04_ci_commit=p04_commit,
            p04_ci_cert_json=p04_cert,
            pending_future_modules=args.pending_module,
        )
    except (BannedTokenError, CIReceiptError, ValueError, FileNotFoundError) as exc:
        print(f"[ERROR] {exc}", file=sys.stderr)
        return 2

    if not args.check_only:
        write_json_lf(out_path, doc)

    acc = doc["accounting"]
    sp = acc["split_accounting"]
    print(
        f"[OK] gate={doc['ci_gate_status']} "
        f"approved_e1_baseline={sp['approved_e1_baseline']} "
        f"p04_supplemental={sp['supplemental_p04_cloud_ci']} "
        f"total_verified={sp['total_verified_public']} "
        f"pending_public={acc['pending_public_declarations_count']} "
        f"hw_excluded={sp['hardware_assumptions_excluded']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
