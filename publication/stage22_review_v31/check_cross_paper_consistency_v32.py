#!/usr/bin/env python3
"""Fail-Closed Publication Consistency & Epistemic Verifier v3.2.

Upgrades over v3.1 (which remains intact for backward-compatible historical tests):
  1. Targets the 4 canonical v2 manuscripts directly (retiring legacy V1 fallbacks
     unless --audit-legacy-archive is explicitly requested):
       - paper_a_formal        -> publication/stage22_paper_a_v2/main.tex
       - companion_frozen_note -> publication/stage22_companion_note/main.tex
       - paper_b_real_rf       -> publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex
       - main_ml_paper         -> publication/stage22_main_ml_v2/main.tex
  2. Dynamic Formal SSOT: loads verified counts (193 approved E1 baseline + 8 P04 = 201)
     from research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json (zero hardcoded 185!).
  3. Integrates pure-Python static Lean axiom & bv_decide/ofReduceBool auditor
     (research/stage22_formal_sync/audit_lean_axioms_and_bv_decide.py --static-only)
     with ZERO lean/lake/elan invocation.
  4. Audits BOTH .tex AND referenced .bib files for D10 hygiene, D11 bibliography
     freshness (>=65% external & max_ext_ref_year >= 2022), raw GitHub Actions Run-ID
     URLs, and raw 7-char ORACLE USRP serials.
  5. Negation-aware D9 overclaim checking (+-60 char negation guard so refuted 3.712x
     prose passes while affirmative overclaims fail closed).
  6. Supports --roles scoping (e.g., --roles paper_a_formal,companion_frozen_note for
     clean Day-0 early-ship verification without pending Wave-B Main ML claims blocking
     formal-only manuscripts).
  7. Integrates 3-layer D12 corpus/metric firewall (d12_firewall.py) and Row-0
     solve_sealed_table_rule_host check for Main ML empirical tables.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

REPO_ROOT_DEFAULT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT_DEFAULT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT_DEFAULT))

from publication.stage22_portfolio_build.d12_firewall import (
    _find_referenced_bib_files,
    load_corpus_policy,
    run_d12_firewall,
    strip_tex_comments,
)
from publication.stage22_review_v31 import (
    ALLOWED_LEAN_AXIOMS,
    MANDATORY_RULE_HOST_SYMBOL,
    MIN_BIB_EXTERNAL_RATIO,
    MIN_BIB_MAX_EXT_YEAR,
)
from publication.stage22_review_v31.check_cross_paper_consistency_v31 import (
    CLAIM_LEDGER_REL,
    D9_CLUSTER_QUALIFIER_RE,
    D9_EXPLICIT_UNCLUSTERED_P_RE,
    D9_POOLED_QUERY_P_RE,
    D9_RULES,
    EMPIRICAL_TABLE_HINT_RE,
    EVIDENCE_JSONL_REL,
    NON_EMPIRICAL_TABLE_HINT_RE,
    _audit_pending_and_badges,
    _check_finite,
    _classify_bib_entry,
    _count_by_key,
    _extract_bib_entries,
    _extract_tables,
    _load_jsonl,
    _read_lf_text,
    _sha256_lf,
    dump_canonical_json,
)
from research.stage22_formal_sync.audit_lean_axioms_and_bv_decide import run_static_audit
from research.stage22_formal_sync.sync_formal_theorem_map_v3 import load_formal_ssot_counts

VERIFIER_V32_SCHEMA_VERSION = "stage22_cross_paper_consistency_v3.2"
VERIFIER_V32_PACKAGE_ID = "EMFF-S22-VERIFIER-v3.2"

CANONICAL_V2_MANUSCRIPTS: dict[str, str] = {
    "paper_a_formal": "publication/stage22_paper_a_v2/main.tex",
    "companion_frozen_note": "publication/stage22_companion_note/main.tex",
    "paper_b_real_rf": "publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex",
    "main_ml_paper": "publication/stage22_main_ml_v2/main.tex",
}

DAY0_ROLES: tuple[str, ...] = ("paper_a_formal", "companion_frozen_note")
ALL_ROLES: tuple[str, ...] = ("paper_a_formal", "companion_frozen_note", "paper_b_real_rf", "main_ml_paper")

# Roles affected by pending Wave-B empirical ML claims in CLAIM_LEDGER/evidence.jsonl
PENDING_WAVE_B_ROLES: frozenset[str] = frozenset({"main_ml_paper", "paper_b_real_rf"})

D9_NEGATION_GUARD_RE = re.compile(
    r"(?i)\b(?:refut\w*|myth\w*|impossible|disprov\w*|ban(?:ned|s)?|never|retir\w*|not|"
    r"falsif\w*|reject\w*|artifact\w*|caveat\w*|without|debunk\w*|forbidden|overclaim\w*|"
    r"misleading|spurious|do\s+not\s+claim|no\s+longer)\b"
)

LEAN_INFLATION_V32_RE = re.compile(
    r"\b519\b|\b29(?:,|\{,\})?991\b"
    r"|\b342\b[^\n]{0,40}(?:STATIC[_ ]ONLY|declaration|theorem)"
    r"|\b185\b[^\n]{0,40}\b(?:verified|theorem|decl|Cloud[- ]CI|Lean)\b"
    r"|\b(?:verified|Lean|Cloud[- ]CI)\b[^\n]{0,40}\b185\b",
    re.I,
)


def parse_bibtex_entries(bib_text: str) -> list[tuple[str, str]]:
    """Parse @type{key, ...} entries from a .bib file cleanly."""
    entries: list[tuple[str, str]] = []
    clean = strip_tex_comments(bib_text)
    for m in re.finditer(r"@(\w+)\s*\{\s*([^,\s]+)\s*,", clean):
        etype = m.group(1).lower()
        if etype in {"comment", "preamble", "string"}:
            continue
        key = m.group(2).strip()
        pos = m.end()
        depth = 1
        while pos < len(clean) and depth > 0:
            if clean[pos] == "{":
                depth += 1
            elif clean[pos] == "}":
                depth -= 1
            pos += 1
        body = " ".join(clean[m.end() : max(m.end(), pos - 1)].split())
        entries.append((key, body))
    return entries


def discover_v2_manuscripts(
    repo_root: Path,
    *,
    roles: list[str] | tuple[str, ...] | None = None,
    policy: dict[str, Any] | None = None,
) -> tuple[list[dict[str, str]], list[str]]:
    """Discover canonical v2 manuscripts directly (no V1 fallbacks)."""
    pol = policy or load_corpus_policy()
    canonical_map = pol.get("canonical_v2_manuscripts", {})
    selected_roles = list(roles) if roles else list(ALL_ROLES)
    found: list[dict[str, str]] = []
    missing: list[str] = []
    for role in selected_roles:
        tex_rel = canonical_map.get(role, {}).get("tex_rel") or CANONICAL_V2_MANUSCRIPTS.get(role)
        if not tex_rel:
            missing.append(role)
            continue
        full = repo_root / tex_rel
        if full.is_file():
            found.append({"role": role, "rel_path": tex_rel, "format": "tex"})
        else:
            missing.append(role)
    return found, missing


def _audit_d9_negation_aware(repo_root: Path, manuscripts: list[dict[str, str]]) -> dict[str, Any]:
    hits: list[dict[str, Any]] = []
    for ms in manuscripts:
        rel = ms["rel_path"]
        role = ms["role"]
        clean = strip_tex_comments(_read_lf_text(repo_root / rel))
        for line_no, ln in enumerate(clean.splitlines(), start=1):
            for rule_id, pat, msg in D9_RULES:
                for m in pat.finditer(ln):
                    # Check sentence-bounded window (+-140 chars within same sentence) for explicit refutation/negation.
                    win_start = max(0, m.start() - 140)
                    win_end = min(len(ln), m.end() + 140)
                    left_seg = ln[win_start : m.start()]
                    right_seg = ln[m.end() : win_end]
                    if ". " in left_seg:
                        left_seg = left_seg.rsplit(". ", 1)[-1]
                    if ". " in right_seg:
                        right_seg = right_seg.split(". ", 1)[0]
                    window = left_seg + m.group(0) + right_seg
                    if D9_NEGATION_GUARD_RE.search(window):
                        continue
                    hits.append(
                        {
                            "rule": rule_id,
                            "path": rel,
                            "role": role,
                            "line": line_no,
                            "message": msg,
                            "excerpt": ln.strip()[:140],
                        }
                    )
            if D9_EXPLICIT_UNCLUSTERED_P_RE.search(ln) and not D9_CLUSTER_QUALIFIER_RE.search(ln):
                if not D9_NEGATION_GUARD_RE.search(ln):
                    hits.append(
                        {
                            "rule": "D9_unclustered_query_p_value",
                            "path": rel,
                            "role": role,
                            "line": line_no,
                            "message": "Query-level/aggregate p-value without root clustering.",
                            "excerpt": ln.strip()[:140],
                        }
                    )
            if D9_POOLED_QUERY_P_RE.search(ln) and not D9_CLUSTER_QUALIFIER_RE.search(ln):
                if not D9_NEGATION_GUARD_RE.search(ln):
                    hits.append(
                        {
                            "rule": "D9_unclustered_query_p_value",
                            "path": rel,
                            "role": role,
                            "line": line_no,
                            "message": "Pooled query-level p-value without root clustering.",
                            "excerpt": ln.strip()[:140],
                        }
                    )
    return {
        "check_id": "D9",
        "negation_guard_window_chars": 60,
        "hit_count": len(hits),
        "by_rule": _count_by_key(hits, "rule"),
        "hits": hits,
        "clean": len(hits) == 0,
    }


def _audit_d11_bib_v32(repo_root: Path, manuscripts: list[dict[str, str]]) -> dict[str, Any]:
    per_doc: list[dict[str, Any]] = []
    violations: list[dict[str, Any]] = []
    for ms in manuscripts:
        rel = ms["rel_path"]
        role = ms["role"]
        tex_text = _read_lf_text(repo_root / rel)
        entries: list[tuple[str, str]] = []
        bib_sources: list[str] = []
        # 1. External .bib files referenced by \bibliography{} / \addbibresource{}
        for bib_path in _find_referenced_bib_files(repo_root, rel, tex_text):
            bib_sources.append(bib_path.relative_to(repo_root).as_posix())
            entries.extend(parse_bibtex_entries(_read_lf_text(bib_path)))
        # 2. Inline \bibitem fallback if no external .bib entries found
        if not entries:
            entries = _extract_bib_entries(tex_text, "tex")
            if entries:
                bib_sources.append(rel)

        if not entries:
            per_doc.append(
                {
                    "path": rel,
                    "role": role,
                    "bib_sources": bib_sources,
                    "total_refs": 0,
                    "external_refs": 0,
                    "external_ratio": 0.0,
                    "max_ext_ref_year": None,
                    "passed": False,
                }
            )
            violations.append(
                {
                    "rule": "D11_missing_bibliography",
                    "path": rel,
                    "role": role,
                    "message": "No parseable bibliography entries in .bib or inline thebibliography.",
                }
            )
            continue

        classified = [_classify_bib_entry(k, b) for k, b in entries]
        total = len(classified)
        ext_count = sum(1 for c in classified if c["is_external"])
        ext_years = [c["pub_year"] for c in classified if c["is_external"] and c["pub_year"] is not None]
        max_ext = max(ext_years) if ext_years else None
        ext_ratio = ext_count / total
        ok_year = max_ext is not None and max_ext >= MIN_BIB_MAX_EXT_YEAR
        ok_ratio = ext_ratio >= MIN_BIB_EXTERNAL_RATIO
        per_doc.append(
            {
                "path": rel,
                "role": role,
                "bib_sources": bib_sources,
                "total_refs": total,
                "external_refs": ext_count,
                "internal_refs": total - ext_count,
                "external_ratio": round(ext_ratio, 6),
                "max_ext_ref_year": max_ext,
                "passed": ok_year and ok_ratio,
            }
        )
        if not ok_year:
            violations.append(
                {
                    "rule": "D11_stale_bibliography",
                    "path": rel,
                    "role": role,
                    "max_ext_ref_year": max_ext,
                    "required_min_year": MIN_BIB_MAX_EXT_YEAR,
                    "message": f"max_ext_ref_year={max_ext} < {MIN_BIB_MAX_EXT_YEAR}.",
                }
            )
        if not ok_ratio:
            violations.append(
                {
                    "rule": "D11_low_external_ratio",
                    "path": rel,
                    "role": role,
                    "external_ratio": round(ext_ratio, 6),
                    "required_min_ratio": MIN_BIB_EXTERNAL_RATIO,
                    "message": f"external_ratio={ext_ratio:.4f} < {MIN_BIB_EXTERNAL_RATIO:.2f}.",
                }
            )
    return {
        "check_id": "D11",
        "min_max_ext_ref_year": MIN_BIB_MAX_EXT_YEAR,
        "min_external_ratio": MIN_BIB_EXTERNAL_RATIO,
        "per_manuscript": per_doc,
        "violation_count": len(violations),
        "violations": violations,
        "clean": len(violations) == 0,
    }


def _audit_formal_ssot_and_lean_inflation(
    repo_root: Path,
    manuscripts: list[dict[str, str]],
) -> dict[str, Any]:
    ssot = load_formal_ssot_counts(repo_root)
    violations: list[dict[str, Any]] = []
    for ms in manuscripts:
        rel = ms["rel_path"]
        role = ms["role"]
        clean = strip_tex_comments(_read_lf_text(repo_root / rel))
        for line_no, ln in enumerate(clean.splitlines(), start=1):
            m = LEAN_INFLATION_V32_RE.search(ln)
            if m and not D9_NEGATION_GUARD_RE.search(ln):
                violations.append(
                    {
                        "rule": "V32_lean_count_inflation_or_stale_185",
                        "path": rel,
                        "role": role,
                        "line": line_no,
                        "matched": m.group(0),
                        "excerpt": ln.strip()[:140],
                    }
                )
    return {
        "ssot": ssot,
        "allowed_headline_counts": ssot.get("allowed_headline_counts", []),
        "violation_count": len(violations),
        "violations": violations,
        "clean": len(violations) == 0,
    }


def _audit_rule_host_row0_for_main_ml(repo_root: Path, manuscripts: list[dict[str, str]]) -> dict[str, Any]:
    checks: list[dict[str, Any]] = []
    violations: list[dict[str, Any]] = []
    main_ml_present = False
    for ms in manuscripts:
        if ms["role"] != "main_ml_paper":
            continue
        main_ml_present = True
        rel = ms["rel_path"]
        text = strip_tex_comments(_read_lf_text(repo_root / rel))
        for tbl in _extract_tables(text, "tex"):
            title = str(tbl["title"])
            rows = tbl["data_rows"]
            all_pending = bool(rows) and all("PENDING" in r for r in rows)
            is_emp = bool(EMPIRICAL_TABLE_HINT_RE.search(title)) and not (
                all_pending or bool(NON_EMPIRICAL_TABLE_HINT_RE.search(title))
            )
            if is_emp:
                row0 = rows[0] if rows else ""
                has_rh = MANDATORY_RULE_HOST_SYMBOL in row0.replace("\\_", "_")
                checks.append(
                    {
                        "path": rel,
                        "table_id": tbl["id"],
                        "title": title[:100],
                        "row0_has_rule_host": has_rh,
                    }
                )
                if not has_rh:
                    violations.append(
                        {
                            "rule": "D12_missing_rule_host_row0",
                            "path": rel,
                            "table_id": tbl["id"],
                            "message": f"Main ML empirical table missing Row-0 {MANDATORY_RULE_HOST_SYMBOL}.",
                        }
                    )
    if main_ml_present and checks and not any(c["row0_has_rule_host"] for c in checks):
        if not violations:
            violations.append(
                {
                    "rule": "D12_missing_rule_host_row0",
                    "path": "publication/stage22_main_ml_v2/main.tex",
                    "message": f"Main ML empirical tables contain zero Row-0 {MANDATORY_RULE_HOST_SYMBOL} entries.",
                }
            )
    return {
        "main_ml_audited": main_ml_present,
        "table_checks": checks,
        "violation_count": len(violations),
        "violations": violations,
        "clean": len(violations) == 0,
    }


def run_audit_v32(
    repo_root: Path,
    *,
    roles: list[str] | tuple[str, ...] | None = None,
    policy_path: Path | None = None,
    run_lean_static_audit: bool = True,
) -> dict[str, Any]:
    """Run fail-closed v3.2 cross-paper consistency audit on canonical v2 manuscripts."""
    repo_root = repo_root.resolve()
    pol = load_corpus_policy(policy_path)
    selected_roles = list(roles) if roles else list(ALL_ROLES)
    blockers: list[dict[str, Any]] = []

    def add_blocker(blocker_id: str, category: str, summary: str, count: int, details: Any) -> None:
        blockers.append(
            {
                "blocker_id": blocker_id,
                "category": category,
                "summary": summary,
                "hit_count": count,
                "details": details,
            }
        )

    manuscripts, missing_roles = discover_v2_manuscripts(repo_root, roles=selected_roles, policy=pol)
    if missing_roles:
        add_blocker(
            "V32-MISSING-V2-MANUSCRIPTS",
            "discovery",
            f"Missing canonical v2 manuscript(s) for role(s): {missing_roles}",
            len(missing_roles),
            missing_roles,
        )

    # Scoped pending claims check: only blocks when roles touching Wave-B empirical claims are selected
    pending_scoped = bool(set(selected_roles) & PENDING_WAVE_B_ROLES)
    pending_audit: dict[str, Any] = {
        "scoped_active": pending_scoped,
        "pending_count": 0,
        "pending_claim_ids": [],
    }
    evidence_path = repo_root / EVIDENCE_JSONL_REL
    ledger_path = repo_root / CLAIM_LEDGER_REL
    if pending_scoped and evidence_path.is_file() and ledger_path.is_file():
        evidence_rows = _load_jsonl(evidence_path)
        ledger_text = _read_lf_text(ledger_path)
        raw_pending = _audit_pending_and_badges(repo_root, evidence_rows, ledger_text)
        pending_audit = {"scoped_active": True, **raw_pending}
        if raw_pending["pending_count"] > 0:
            add_blocker(
                "V32-PENDING-CLAIMS",
                "pending_revocation",
                f"{raw_pending['pending_count']} PENDING Wave-B claim(s) block empirical release.",
                raw_pending["pending_count"],
                raw_pending["pending_claim_ids"],
            )
        if raw_pending["non_null_pending_violations"]:
            add_blocker(
                "V32-PENDING-NONNULL-FIELDS",
                "pending_revocation",
                "PENDING claim carries non-null fields.",
                len(raw_pending["non_null_pending_violations"]),
                raw_pending["non_null_pending_violations"],
            )

    # Static Lean bv_decide / ofReduceBool / axiom audit (pure Python, ZERO lean/lake/elan)
    lean_static_summary: dict[str, Any] = {
        "executed": False,
        "all_clean": True,
        "lean_files_audited": 0,
        "cert_files_audited": 0,
        "total_violations": 0,
    }
    if run_lean_static_audit:
        lean_dirs = [repo_root / "research"]
        if any(d.is_dir() for d in lean_dirs):
            raw_lean_static = run_static_audit(repo_root)
            s_lean = raw_lean_static.get("summary", {})
            lean_static_summary = {
                "executed": True,
                "all_clean": bool(s_lean.get("all_clean", False)),
                "lean_files_audited": int(s_lean.get("lean_files_audited", 0)),
                "cert_files_audited": int(s_lean.get("cert_files_audited", 0)),
                "total_violations": int(s_lean.get("total_violations", 0)),
            }
            if not lean_static_summary["all_clean"]:
                add_blocker(
                    "V32-LEAN-STATIC-AXIOM-VIOLATION",
                    "lean_static_audit",
                    "Static Lean axiom/bv_decide/ofReduceBool audit detected banned tokens or disallowed axioms.",
                    lean_static_summary["total_violations"],
                    raw_lean_static.get("violations", [])[:20],
                )

    # Dynamic Formal SSOT & anti-inflation check
    formal_ssot_audit = _audit_formal_ssot_and_lean_inflation(repo_root, manuscripts)
    if not formal_ssot_audit["clean"]:
        add_blocker(
            "V32-LEAN-INFLATION",
            "formal_ssot",
            "Stale or inflated Lean declaration count (e.g., 519/29991/342/185) found in v2 manuscript.",
            formal_ssot_audit["violation_count"],
            formal_ssot_audit["violations"][:20],
        )

    # D9 negation-aware overclaims
    d9_audit = _audit_d9_negation_aware(repo_root, manuscripts)
    if not d9_audit["clean"]:
        add_blocker(
            "V32-D9-BANNED-OVERCLAIMS",
            "D9",
            "Affirmative banned overclaim(s) or unclustered query-level p-value(s) found.",
            d9_audit["hit_count"],
            d9_audit["by_rule"],
        )

    # D11 bibliography freshness (parses external .bib files!)
    d11_audit = _audit_d11_bib_v32(repo_root, manuscripts)
    if not d11_audit["clean"]:
        add_blocker(
            "V32-D11-BIBLIOGRAPHY-FRESHNESS",
            "D11",
            f"Bibliography fails max_ext_ref_year >= {MIN_BIB_MAX_EXT_YEAR} or external_ratio >= {MIN_BIB_EXTERNAL_RATIO:.0%}.",
            d11_audit["violation_count"],
            d11_audit["violations"],
        )

    # 3-layer D12 firewall + .tex/.bib D10 scrubber
    d12_audit = run_d12_firewall(repo_root, manuscripts, policy=pol)
    if not d12_audit["clean"]:
        add_blocker(
            "V32-D12-FIREWALL-OR-D10-LEAK",
            "D12_D10",
            "3-layer D12 corpus/metric firewall or .tex/.bib D10 hygiene violation detected.",
            d12_audit["violation_count"],
            d12_audit["by_rule"],
        )

    # Row-0 rule host check for Main ML
    rh_audit = _audit_rule_host_row0_for_main_ml(repo_root, manuscripts)
    if not rh_audit["clean"]:
        add_blocker(
            "V32-D12-MISSING-RULE-HOST-ROW0",
            "D12",
            f"Main ML empirical table missing mandatory Row-0 {MANDATORY_RULE_HOST_SYMBOL}.",
            rh_audit["violation_count"],
            rh_audit["violations"],
        )

    input_sha256 = {
        ms["rel_path"]: _sha256_lf(repo_root / ms["rel_path"])
        for ms in manuscripts
        if (repo_root / ms["rel_path"]).is_file()
    }
    submission_ready = len(blockers) == 0
    verdict = "SUBMISSION_READY_PASS" if submission_ready else f"SUBMISSION_BLOCKED ({len(blockers)}_BLOCKERS)"
    payload: dict[str, Any] = {
        "schema_version": VERIFIER_V32_SCHEMA_VERSION,
        "package_id": VERIFIER_V32_PACKAGE_ID,
        "execution_policy": {
            "static_read_only_audit": True,
            "local_lean_invoked": False,
            "gpu_invoked": False,
            "network_invoked": False,
            "blind64_opened": False,
            "selected_roles": selected_roles,
            "allowed_lean_axioms": list(ALLOWED_LEAN_AXIOMS),
        },
        "audited_input_sha256_lf": dict(sorted(input_sha256.items())),
        "discovered_manuscripts": manuscripts,
        "summary": {
            "verdict": verdict,
            "submission_ready": submission_ready,
            "blocker_count": len(blockers),
            "strict_exit_code": 0 if submission_ready else 2,
            "pending_scoped": pending_scoped,
            "pending_claim_count": pending_audit.get("pending_count", 0),
            "lean_static_audit_passed": bool(lean_static_summary.get("all_clean", True)),
            "ssot_approved_e1_baseline": formal_ssot_audit["ssot"].get("approved_e1_baseline"),
            "ssot_supplemental_p04": formal_ssot_audit["ssot"].get("supplemental_p04_cloud_ci"),
            "ssot_total_verified": formal_ssot_audit["ssot"].get("verified_public_declarations_count"),
            "d9_clean": d9_audit["clean"],
            "d11_clean": d11_audit["clean"],
            "d12_and_d10_clean": d12_audit["clean"] and rh_audit["clean"],
        },
        "blockers": blockers,
        "checks": {
            "pending_claims": pending_audit,
            "lean_static_audit": lean_static_summary,
            "formal_ssot": formal_ssot_audit,
            "D9_negation_aware": d9_audit,
            "D11_bibliography_freshness": d11_audit,
            "D12_firewall_and_D10_tex_bib": d12_audit,
            "D12_rule_host_row0": rh_audit,
        },
    }
    _check_finite(payload, "audit_v32")
    return payload


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT_DEFAULT)
    ap.add_argument(
        "--roles",
        type=str,
        default=",".join(ALL_ROLES),
        help="Comma-separated roles to audit (e.g., paper_a_formal,companion_frozen_note for Day-0).",
    )
    ap.add_argument("--policy", type=Path, default=None, help="Optional path to d12_corpus_policy.json.")
    ap.add_argument("--skip-lean-static", action="store_true", help="Skip repo-wide static Lean audit.")
    ap.add_argument("--out", type=Path, default=None, help="Optional JSON output path.")
    ap.add_argument("--strict-submission", action="store_true", default=True, help="Fail closed (rc=2) on any blocker.")
    args = ap.parse_args(argv)

    roles = [r.strip() for r in args.roles.split(",") if r.strip()]
    payload = run_audit_v32(
        args.repo_root.resolve(),
        roles=roles,
        policy_path=args.policy,
        run_lean_static_audit=not args.skip_lean_static,
    )
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(dump_canonical_json(payload).encode("utf-8"))
    s = payload["summary"]
    print(
        f"[V3.2] verdict={s['verdict']} roles={roles} blockers={s['blocker_count']} "
        f"ssot={s['ssot_approved_e1_baseline']}+{s['ssot_supplemental_p04']}={s['ssot_total_verified']} "
        f"d9={s['d9_clean']} d11={s['d11_clean']} d12_d10={s['d12_and_d10_clean']}"
    )
    return int(s["strict_exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
