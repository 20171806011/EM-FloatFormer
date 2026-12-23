"""Automated Cross-Paper Numerical, Formal-Provenance, Live-L4 & Claim Consistency Engine.

Stage 22 Fleet-R post-remediation (Wave-3 / Wave-4 Closure) independent referee audit
engine. Strictly read-only with respect to all repository files outside
``publication/stage22_review/`` and NEVER invokes ``lean``, ``lake``, ``elan``, or any
external GPU/network service.

Loads and cross-checks:
  - ``research/stage22_evidence/evidence.jsonl``
  - ``research/stage22_evidence/FORMAL_THEOREM_MAP.json``
  - ``research/stage22_evidence/BASELINE_MANIFEST.json``
  - ``research/stage22_evidence/CLAIM_LEDGER.md``
  - ``research/stage22_{host_1a,phys_1b,bcont_1c}/results/colab_bf16/*``
  - ``research/stage9a/inputs.json``
  - ``research/stage21_realrf_archive/README.md``
  - ``publication/stage22_paper_a_theory/THEOREM_TO_AXIOM_MAP.json``
  - ``publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.md`` & ``.tex``
  - ``publication/stage22_paper_a_theory/ZENODO_5PAPER_OVERLAP_MATRIX.md``
  - ``publication/stage22_paper_b_hardware/verified_paper_b_tables.json``
  - ``publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md`` & ``.tex``
  - ``publication/stage22_paper_b_hardware/generate_paper_b_figures.py``
  - ``publication/stage22_omnibus/OMNIBUS_INDEX.md``
  - ``publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md``
  - ``docs/RESEARCH_PROGRESS.md``

Emits deterministic, strictly finite JSON at:
  ``publication/stage22_review/cross_paper_audit.json``
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

try:
    from publication.stage22_review import (
        ALLOWED_LEAN_AXIOMS,
        AUDIT_SCHEMA_VERSION,
        BASE_COMMIT,
        HISTORICAL_ANCHOR_COMMIT,
        LEAN_STAGE22_COMMIT,
        PACKAGE_ID,
        STAGE22_PENDING_CLAIM_IDS,
        STAGE22_PHASE1_OBSERVED_CLAIM_IDS,
        UPSTREAM_LEDGER_COMMIT,
    )
except ImportError:  # pragma: no cover - direct script execution fallback
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from publication.stage22_review import (
        ALLOWED_LEAN_AXIOMS,
        AUDIT_SCHEMA_VERSION,
        BASE_COMMIT,
        HISTORICAL_ANCHOR_COMMIT,
        LEAN_STAGE22_COMMIT,
        PACKAGE_ID,
        STAGE22_PENDING_CLAIM_IDS,
        STAGE22_PHASE1_OBSERVED_CLAIM_IDS,
        UPSTREAM_LEDGER_COMMIT,
    )


TARGET_DOCUMENTS: dict[str, str] = {
    "paper_a_md": "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.md",
    "paper_a_tex": "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex",
    "paper_a_overlap": "publication/stage22_paper_a_theory/ZENODO_5PAPER_OVERLAP_MATRIX.md",
    "paper_b_md": "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md",
    "paper_b_tex": "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex",
    "paper_b_fig_gen": "publication/stage22_paper_b_hardware/generate_paper_b_figures.py",
    "omnibus_index": "publication/stage22_omnibus/OMNIBUS_INDEX.md",
    "main_paper_skeleton": "publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md",
    "claim_ledger": "research/stage22_evidence/CLAIM_LEDGER.md",
    "research_progress": "docs/RESEARCH_PROGRESS.md",
    "stage21_readme": "research/stage21_realrf_archive/README.md",
}

UNIFIED_LEAN_DECL_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s+)*(?:(private|protected)\s+)?"
    r"(?:noncomputable\s+)?(theorem|lemma)\s+([A-Za-z0-9_.']+)"
)
BANNED_LEAN_TOKEN_RE = re.compile(
    r"\b(sorry|admit|native_decide|implemented_by|unsafe|axiom|bv_decide)\b"
)


def _check_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _check_finite(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float detected at {ctx}: {obj!r}")


def _unique_object_hook(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out = dict(pairs)
    if len(out) != len(pairs):
        raise ValueError("Duplicate JSON key detected")
    return out


def _read_lf_text(path: Path) -> str:
    return path.read_bytes().replace(b"\r\n", b"\n").replace(b"\r", b"\n").decode("utf-8")


def _sha256_lf(path: Path) -> str:
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(raw).hexdigest()


def _load_json(repo_root: Path, rel_path: str) -> Any:
    text = _read_lf_text(repo_root / rel_path)
    data = json.loads(text, object_pairs_hook=_unique_object_hook)
    _check_finite(data, rel_path)
    return data


def _load_jsonl(repo_root: Path, rel_path: str) -> list[dict[str, Any]]:
    text = _read_lf_text(repo_root / rel_path)
    rows: list[dict[str, Any]] = []
    for idx, line in enumerate(text.splitlines(), start=1):
        if not line.strip():
            continue
        obj = json.loads(line, object_pairs_hook=_unique_object_hook)
        _check_finite(obj, f"{rel_path}:{idx}")
        rows.append(obj)
    return rows


def _normalize_tex_numbers(text: str) -> str:
    """Normalize LaTeX thousands separators ``{,}`` and escaped underscores for matching."""
    return text.replace("{,}", ",").replace("\\_", "_")


def _strip_nested_lean_comments(text: str) -> str:
    """Strip Lean ``--`` line comments and nested ``/- ... -/`` block comments preserving lines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _exact_pgf_stage20b(k_obs: int = 9) -> dict[str, Any]:
    probs = (
        [Fraction(1, 4)] * 8
        + [Fraction(1, 9)] * 8
        + [Fraction(1, 16)] * 8
        + [Fraction(1, 25)] * 8
    )
    dist: list[Fraction] = [Fraction(1)]
    for pr in probs:
        nxt = [Fraction(0)] * (len(dist) + 1)
        one_minus = Fraction(1) - pr
        for k, mass in enumerate(dist):
            nxt[k] += mass * one_minus
            nxt[k + 1] += mass * pr
        dist = nxt
    tail = sum(dist[k_obs:], Fraction(0))
    mean = sum(probs, Fraction(0))
    return {
        "k_obs": k_obs,
        "n_total": 32,
        "expected_fraction": f"{mean.numerator}/{mean.denominator}",
        "expected_float": float(mean),
        "p_tail_float": float(tail),
        "p_tail_6dp": f"{float(tail):.6f}",
    }


def _exact_two_sided_sign_test(k_pos: int, k_neg: int) -> dict[str, Any]:
    n = k_pos + k_neg
    k_min = min(k_pos, k_neg)
    tail = Fraction(0)
    for j in range(k_min + 1):
        tail += Fraction(math.comb(n, j), 1 << n)
    p_frac = min(Fraction(1), Fraction(2) * tail)
    return {
        "k_pos": k_pos,
        "k_neg": k_neg,
        "n": n,
        "exact_fraction": f"{p_frac.numerator}/{p_frac.denominator}",
        "exact_float": float(p_frac),
        "exact_10dp": f"{float(p_frac):.10f}",
        "exact_6dp": f"{float(p_frac):.6f}",
    }


def _audit_lean_metrics_and_ci(
    repo_root: Path,
    formal_map_fe: dict[str, Any],
    axiom_map_ft: dict[str, Any],
    doc_texts: dict[str, str],
) -> dict[str, Any]:
    """Independently parse all .lean files and verify unified 2x2 Fleet-E <-> Fleet-T parity."""
    lean_paths = sorted(
        p for p in repo_root.rglob("*.lean") if p.is_file() and ".git" not in p.parts
    )
    seen_sha: dict[str, str] = {}
    duplicates: list[dict[str, Any]] = []
    contingency = {
        "public_theorem": 0,
        "public_lemma": 0,
        "private_theorem": 0,
        "private_lemma": 0,
        "protected_theorem": 0,
        "protected_lemma": 0,
    }
    private_theorems: list[dict[str, Any]] = []
    public_lemmas: list[dict[str, Any]] = []
    total_loc_raw = 0
    unique_loc = 0
    total_nonempty_raw = 0
    total_nonempty_code = 0
    unique_nonempty_code = 0
    banned_hits: list[dict[str, Any]] = []
    dup_pub_decls = 0

    for path in lean_paths:
        rel = path.relative_to(repo_root).as_posix()
        raw_lf = path.read_bytes().replace(b"\r\n", b"\n")
        digest = hashlib.sha256(raw_lf).hexdigest()
        text = raw_lf.decode("utf-8")
        lines = text.splitlines()
        loc = len(lines)
        total_loc_raw += loc
        total_nonempty_raw += sum(1 for ln in lines if ln.strip())

        clean_nested = _strip_nested_lean_comments(text)
        clean_nested_lines = clean_nested.splitlines()
        code_loc = sum(1 for ln in clean_nested_lines if ln.strip())
        total_nonempty_code += code_loc

        is_dup = digest in seen_sha
        if is_dup:
            duplicates.append({"file": rel, "duplicate_of": seen_sha[digest], "loc": loc, "sha256_lf": digest})
        else:
            seen_sha[digest] = rel
            unique_loc += loc
            unique_nonempty_code += code_loc

        for lineno, cl in enumerate(clean_nested_lines, start=1):
            bm = BANNED_LEAN_TOKEN_RE.search(cl)
            if bm:
                banned_hits.append({"file": rel, "line": lineno, "token": bm.group(1)})

        file_pub = 0
        for lineno, cl in enumerate(clean_nested_lines, start=1):
            m = UNIFIED_LEAN_DECL_RE.match(cl.strip())
            if not m:
                continue
            vis = m.group(1) or "public"
            kind = m.group(2)
            name = m.group(3)
            contingency[f"{vis}_{kind}"] += 1
            if vis in {"public", "protected"}:
                file_pub += 1
            if vis == "private" and kind == "theorem":
                private_theorems.append({"file": rel, "line": lineno, "name": name})
            elif vis == "public" and kind == "lemma":
                public_lemmas.append({"file": rel, "line": lineno, "name": name})
        if is_dup:
            dup_pub_decls += file_pub

    raw_total_decls = sum(contingency.values())
    kw_thm_total = contingency["public_theorem"] + contingency["private_theorem"] + contingency["protected_theorem"]
    kw_lem_total = contingency["public_lemma"] + contingency["private_lemma"] + contingency["protected_lemma"]
    pub_total = contingency["public_theorem"] + contingency["public_lemma"] + contingency["protected_theorem"] + contingency["protected_lemma"]
    priv_total = contingency["private_theorem"] + contingency["private_lemma"]

    fe_by_file = {f["file_path"]: f for f in formal_map_fe["files"]}
    ft_by_file = {f["file"]: f for f in axiom_map_ft["files"]}

    verify_lean_src = _read_lf_text(repo_root / "scripts/ci/verify_lean.py")
    stage10_audit_src = _read_lf_text(repo_root / "scripts/ci/stage10_audit.py")
    verify_lean_targets = set(re.findall(r'rel_path="([^"]+\.lean)"', verify_lean_src))
    stage10_targets = set(re.findall(r'"(research/[^"]+\.lean)"', stage10_audit_src))

    ci_discrepancies: list[dict[str, Any]] = []
    for rel in sorted(set(fe_by_file) | set(ft_by_file)):
        if rel not in fe_by_file or rel not in ft_by_file:
            ci_discrepancies.append({"file": rel, "reasons": ["file_missing_in_one_map"]})
            continue
        fe_f = fe_by_file[rel]
        ft_f = ft_by_file[rel]
        reasons: list[str] = []
        if fe_f["ci_workflow"] != ft_f["ci_workflow"]:
            reasons.append("workflow_mismatch")
        if fe_f["verified_cloud_ci_run_id"] != ft_f["ci_run_id"]:
            reasons.append("run_id_mismatch")
        if (fe_f["ci_status"] == "VERIFIED_IN_CLOUD_CI") != (ft_f["verification_status"] == "VERIFIED_IN_CLOUD_CI"):
            reasons.append("ci_verification_tier_mismatch")
        if fe_f["public_declarations_count"] != ft_f["public_theorem_or_lemma_count"]:
            reasons.append("public_declaration_count_mismatch")
        if fe_f["private_declarations_count"] != ft_f["private_theorem_or_lemma_count"]:
            reasons.append("private_declaration_count_mismatch")
        if fe_f["total_loc"] != ft_f["loc_total"]:
            reasons.append("loc_total_mismatch")
        if fe_f["non_empty_code_loc"] != ft_f["loc_nonempty_code"]:
            reasons.append("code_loc_mismatch")
        if fe_f["is_duplicate_of"] != ft_f["duplicate_of"]:
            reasons.append("duplicate_flag_mismatch")

        if reasons:
            ground_truth_wf = (
                ".github/workflows/stage10-lean-and-audit.yml"
                if rel in stage10_targets
                else (".github/workflows/lean-and-audit.yml" if rel in verify_lean_targets else ft_f["ci_workflow"])
            )
            ci_discrepancies.append(
                {
                    "file": rel,
                    "reasons": reasons,
                    "fleet_e": {
                        "workflow": fe_f["ci_workflow"],
                        "run_id": fe_f["verified_cloud_ci_run_id"],
                        "status": fe_f["ci_status"],
                        "public_total": fe_f["public_declarations_count"],
                        "private_total": fe_f["private_declarations_count"],
                    },
                    "fleet_t": {
                        "workflow": ft_f["ci_workflow"],
                        "run_id": ft_f["ci_run_id"],
                        "status": ft_f["verification_status"],
                        "public_total": ft_f["public_theorem_or_lemma_count"],
                        "private_total": ft_f["private_theorem_or_lemma_count"],
                    },
                    "verified_verifier_script_workflow": ground_truth_wf,
                }
            )

    # Verify global totals parity across independent scan, FORMAL_THEOREM_MAP, and THEOREM_TO_AXIOM_MAP
    fe_tot = formal_map_fe["totals"]
    fe_uniq = formal_map_fe["unique_totals"]
    ft_sum = axiom_map_ft["summary"]
    fe_verified_grp = next((x for x in formal_map_fe["by_ci_status"] if x["ci_status"] == "VERIFIED_IN_CLOUD_CI"), None)
    totals_parity = {
        "raw_files_match": len(lean_paths) == fe_tot["lean_file_count"] == ft_sum["total_lean_files"] == 29,
        "unique_files_match": len(seen_sha) == fe_uniq["lean_file_count"] == ft_sum["unique_lean_files"] == 28,
        "raw_loc_match": total_loc_raw == fe_tot["total_loc"] == ft_sum["total_lean_loc"] == 29991,
        "unique_loc_match": unique_loc == fe_uniq["total_loc"] == ft_sum["unique_lean_loc"] == 29647,
        "raw_code_loc_match": total_nonempty_code == fe_tot["non_empty_code_loc"] == ft_sum["total_nonempty_code_loc"] == 25872,
        "unique_code_loc_match": unique_nonempty_code == fe_uniq["non_empty_code_loc"] == ft_sum["unique_nonempty_code_loc"] == 25590,
        "raw_public_match": pub_total == fe_tot["public_declarations_count"] == ft_sum["total_public_theorems_and_lemmas"] == 519,
        "unique_public_match": (pub_total - dup_pub_decls) == fe_uniq["public_declarations_count"] == ft_sum["unique_public_theorems_and_lemmas"] == 495,
        "private_match": priv_total == fe_tot["private_declarations_count"] == ft_sum["total_private_theorems_and_lemmas"] == 383,
        "raw_grand_total_match": raw_total_decls == fe_tot["total_declarations"] == ft_sum["total_declarations_raw"] == 902,
        "unique_grand_total_match": (raw_total_decls - dup_pub_decls) == fe_uniq["total_declarations"] == ft_sum["total_declarations_unique"] == 878,
        "verified_ci_files_match": (
            fe_verified_grp is not None
            and fe_verified_grp["file_count"] == ft_sum["verified_in_cloud_ci_files"] == 11
        ),
        "verified_ci_theorems_match": (
            fe_verified_grp is not None
            and fe_verified_grp["public_theorem_count"] == ft_sum["verified_in_cloud_ci_theorems"] == 177
        ),
        "stage22_cfo_nondeg_run_50314913121_match": (
            "research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean" in fe_by_file
            and "research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean" in ft_by_file
            and fe_by_file["research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean"]["verified_cloud_ci_run_id"] == 50314913121
            and ft_by_file["research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean"]["ci_run_id"] == 50314913121
            and fe_by_file["research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean"]["public_theorem_count"] == 5
            and ft_by_file["research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean"]["public_theorem_count"] == 5
        ),
    }

    doc_lean_mentions: dict[str, dict[str, Any]] = {}
    for key in (
        "paper_a_md",
        "paper_a_tex",
        "omnibus_index",
        "main_paper_skeleton",
        "claim_ledger",
        "research_progress",
    ):
        txt = _normalize_tex_numbers(doc_texts[key])
        doc_lean_mentions[key] = {
            "path": TARGET_DOCUMENTS[key],
            "mentions_29_raw_files": bool(re.search(r"\b29\b", txt)),
            "mentions_28_unique": bool(re.search(r"\b28\b", txt)),
            "mentions_29991_loc": "29,991" in txt or "29991" in txt,
            "mentions_519_raw_pub": bool(re.search(r"\b519\b", txt)),
            "mentions_495_unique_pub": bool(re.search(r"\b495\b", txt)),
            "mentions_177_verified": bool(re.search(r"\b177\b", txt)),
            "mentions_run_50314913121": "50314913121" in txt,
        }

    paper_a_sec33_four_theorems_bug = {
        "paper_a_md_hit": bool(re.search(r"Four theorems in `Stage20_Locked\.lean`", doc_texts["paper_a_md"])),
        "paper_a_tex_hit": bool(re.search(r"Four theorems in \x5ccode\{Stage20_Locked\.lean\}", doc_texts["paper_a_tex"])),
        "actual_theorems_in_section_3_3": ["20-H", "20-I", "20-J"],
        "actual_count": 3,
    }
    progress_stage12_five_theorems_bug = {
        "hit": bool(re.search(r"五个\s*Lean\s*4\s*定理", doc_texts["research_progress"])),
        "actual_modules": 5,
        "actual_public_theorems": 139,
        "actual_private_lemmas": 158,
    }
    r2_m05_precision = {
        "zenodo_overlap_stage9a_33_bug": "Stage 9A (33 theorems)" in doc_texts["paper_a_overlap"],
        "zenodo_overlap_has_unified_stage9_phrase": "Stage 9 Q1/Q1-U1 & 9A (33 public theorems across 5 files; 9 in SharedRouting.lean)" in doc_texts["paper_a_overlap"],
        "claim_ledger_unreduced_3338_900_bug": "3338/900" in doc_texts["claim_ledger"],
        "claim_ledger_has_reduced_1669_450": "1669/450" in doc_texts["claim_ledger"],
    }

    return {
        "independent_static_scan": {
            "raw_lean_files": len(lean_paths),
            "unique_lean_files": len(seen_sha),
            "duplicate_files": duplicates,
            "total_loc_raw": total_loc_raw,
            "unique_loc": unique_loc,
            "non_empty_loc_including_comments": total_nonempty_raw,
            "non_empty_code_loc_stripped_raw": total_nonempty_code,
            "non_empty_code_loc_stripped_unique": unique_nonempty_code,
            "banned_token_hits": banned_hits,
            "exact_2x2_contingency": contingency,
            "raw_total_declarations": raw_total_decls,
            "unique_total_declarations": raw_total_decls - dup_pub_decls,
            "keyword_axis": {
                "theorem_count_raw": kw_thm_total,
                "lemma_count_raw": kw_lem_total,
                "sum": kw_thm_total + kw_lem_total,
            },
            "visibility_axis": {
                "public_total_raw": pub_total,
                "public_theorem_raw": contingency["public_theorem"],
                "public_lemma_raw": contingency["public_lemma"],
                "public_total_unique": pub_total - dup_pub_decls,
                "private_total_raw": priv_total,
                "private_theorem_raw": contingency["private_theorem"],
                "private_lemma_raw": contingency["private_lemma"],
                "sum": pub_total + priv_total,
            },
            "eight_private_theorems": private_theorems,
            "ten_public_lemmas": public_lemmas,
        },
        "unified_totals_parity": totals_parity,
        "all_totals_in_exact_parity": all(totals_parity.values()),
        "fleet_e_json_totals": fe_tot,
        "fleet_e_json_unique_totals": fe_uniq,
        "fleet_t_json_summary": {
            k: ft_sum[k]
            for k in (
                "total_lean_files",
                "unique_lean_files",
                "total_lean_loc",
                "unique_lean_loc",
                "total_nonempty_code_loc",
                "unique_nonempty_code_loc",
                "total_public_theorems",
                "total_public_lemmas",
                "total_public_theorems_and_lemmas",
                "unique_public_theorems_and_lemmas",
                "total_private_theorems_and_lemmas",
                "total_declarations_raw",
                "total_declarations_unique",
                "verified_in_cloud_ci_files",
                "verified_in_cloud_ci_theorems",
                "static_only_needs_ci_check_files",
                "static_only_needs_ci_check_theorems_raw",
                "static_only_needs_ci_check_theorems_unique",
            )
        },
        "ci_provenance_discrepancies": {
            "count": len(ci_discrepancies),
            "observation_operator_misattributed_by_fleet_e": any(
                d["file"] == "research/observation_to_operator/formal/ObservationOperator.lean"
                and "workflow_mismatch" in d.get("reasons", [])
                for d in ci_discrepancies
            ),
            "stage19_20_status_contradiction": any(
                d["file"] == "research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean"
                and "ci_verification_tier_mismatch" in d.get("reasons", [])
                for d in ci_discrepancies
            ),
            "items": ci_discrepancies,
        },
        "document_lean_mentions": doc_lean_mentions,
        "paper_a_sec33_four_theorems_bug": paper_a_sec33_four_theorems_bug,
        "progress_stage12_five_theorems_bug": progress_stage12_five_theorems_bug,
        "r2_m05_precision": r2_m05_precision,
    }


def _audit_stage9a_bytes(
    repo_root: Path,
    evidence_by_id: dict[str, dict[str, Any]],
    paper_b_tables: dict[str, Any],
    doc_texts: dict[str, str],
) -> dict[str, Any]:
    s9a = _load_json(repo_root, "research/stage9a/inputs.json")
    exact_sum = sum(int(f["bytes"]) for f in s9a["files"])
    file_count = len(s9a["files"])

    rx_exact = re.compile(r"4(?:,|\{,\})?019(?:,|\{,\})?724(?:,|\{,\})?575")
    rx_rounded = re.compile(r"4(?:,|\{,\})?019(?:,|\{,\})?724(?:,|\{,\})?800")
    reconcile_cue = re.compile(r"reconcil|round|informal|prose|\+225", re.I)

    hits: dict[str, Any] = {}
    active_unreconciled: list[dict[str, Any]] = []
    frozen_historical_hits: list[dict[str, Any]] = []

    for key, rel in TARGET_DOCUMENTS.items():
        lines = doc_texts[key].splitlines()
        exact_lines = [i for i, ln in enumerate(lines, 1) if rx_exact.search(ln)]
        rounded_hits = []
        for i, ln in enumerate(lines, 1):
            if rx_rounded.search(ln):
                is_reconcile = bool(reconcile_cue.search(ln))
                entry = {"line": i, "is_reconciliation_note": is_reconcile, "excerpt": ln.strip()[:140]}
                rounded_hits.append(entry)
                if not is_reconcile:
                    item = {"doc_key": key, "path": rel, "line": i, "excerpt": ln.strip()[:140]}
                    if key == "stage21_readme":
                        frozen_historical_hits.append(item)
                    else:
                        active_unreconciled.append(item)
        hits[key] = {
            "path": rel,
            "exact_4019724575_lines": exact_lines,
            "rounded_4019724800_hits": rounded_hits,
        }

    reconciled_in_paper_b_md = any(h["is_reconciliation_note"] for h in hits["paper_b_md"]["rounded_4019724800_hits"])
    reconciled_in_paper_b_tex = any(h["is_reconciliation_note"] for h in hits["paper_b_tex"]["rounded_4019724800_hits"])
    reconciled_in_claim_ledger = any(h["is_reconciliation_note"] for h in hits["claim_ledger"]["rounded_4019724800_hits"])
    reconciled_in_omnibus = any(h["is_reconciliation_note"] for h in hits["omnibus_index"]["rounded_4019724800_hits"])

    immutable_archive_reconciled = (
        len(active_unreconciled) == 0
        and reconciled_in_paper_b_md
        and reconciled_in_paper_b_tex
        and reconciled_in_claim_ledger
    )

    return {
        "inputs_json_file_count": file_count,
        "inputs_json_exact_bytes": exact_sum,
        "evidence_jsonl_exact_bytes": evidence_by_id["S9A_SDR_CORPUS_EXACT_BYTES"]["value"],
        "paper_b_tables_exact_bytes": paper_b_tables["domain1_real_hardware_offline_archive"]["manifest_and_statistical_units"]["manifest_total_bytes_exact"],
        "canonical_jsons_agree": (
            exact_sum == 4019724575
            and evidence_by_id["S9A_SDR_CORPUS_EXACT_BYTES"]["value"] == 4019724575
            and paper_b_tables["domain1_real_hardware_offline_archive"]["manifest_and_statistical_units"]["manifest_total_bytes_exact"] == 4019724575
        ),
        "delta_rounded_minus_exact": 4019724800 - exact_sum,
        "active_doc_unreconciled_4019724800": active_unreconciled,
        "frozen_historical_readme_4019724800": frozen_historical_hits,
        "r2_m08_reconciliation": {
            "status": "RECONCILED_IMMUTABLE_ARCHIVE" if immutable_archive_reconciled else "UNRECONCILED",
            "reconciled_in_paper_b_md": reconciled_in_paper_b_md,
            "reconciled_in_paper_b_tex": reconciled_in_paper_b_tex,
            "reconciled_in_claim_ledger": reconciled_in_claim_ledger,
            "reconciled_in_omnibus": reconciled_in_omnibus,
            "policy_note": (
                "research/stage21_realrf_archive/README.md is a SHA-256-sealed immutable historical "
                "Stage 21 artifact; its informal +225 B rounding (4,019,724,800 B) is explicitly "
                "reconciled against exact 4,019,724,575 B in Paper B (.md & .tex), CLAIM_LEDGER.md, "
                "and OMNIBUS_INDEX.md without retroactively mutating historical Stage 21 archives."
            ),
        },
        "per_document_scan": hits,
    }


def _audit_headline_numbers(
    evidence_by_id: dict[str, dict[str, Any]],
    paper_b_tables: dict[str, Any],
    doc_texts: dict[str, str],
) -> dict[str, Any]:
    d1 = paper_b_tables["domain1_real_hardware_offline_archive"]
    cttc_loco = d1["cttc_x310_loco_and_reproduction"]["o_corrected_9fold_loco"]
    pluto_mk = d1["pluto_850_natural_stress_and_matched_k"]["matched_k_significance_audit"]
    pluto_scores = d1["pluto_850_natural_stress_and_matched_k"]["calibrated_stress"]["scores"]
    cttc_scores = cttc_loco["pooled_scores"]

    cttc_auroc_ev = float(evidence_by_id["S21O_CTTC_POOLED_R_AUROC_SER05"]["value"])
    cttc_auroc_pb = float(cttc_scores["r"]["overall_auroc_ser_ge_0p05"])
    pluto_wilson_ev = float(evidence_by_id["S21O_PLUTO_STRESS_WILSON_REPLAY_SER"]["value"])
    pluto_wilson_pb = float(pluto_mk["arms_summary"]["WILSON_REPLAY"]["ser"])
    pluto_wor_ev = float(evidence_by_id["S21O_PLUTO_STRESS_RANDOM_WOR_SER"]["value"])
    pluto_wor_pb = float(pluto_mk["arms_summary"]["RANDOM_WOR_1024"]["ser_mean"])
    pluto_diff_ev = float(evidence_by_id["S21O_RECON_PLUTO_RANDOM_MINUS_WILSON_PP"]["value"])
    pluto_diff_pb = float(pluto_mk["ser_point_contrasts_pp"]["random_wor_minus_wilson_pp"]) / 100.0

    s19b_rnd = float(evidence_by_id["S19B_RND_STAGE1_LOSS"]["value"])
    s19b_svd = float(evidence_by_id["S19B_SVD_STAGE1_LOSS"]["value"])
    s19b_ratio_ev = float(evidence_by_id["S19B_RECON_SVD_OVER_RND_EXACT_VS_ROUNDED"]["value"])
    s19b_ratio_exact = s19b_svd / s19b_rnd
    s19b_ratio_4dp = 0.2400 / 0.0226

    s20_cu_ev = float(evidence_by_id["S20_RECON_COLAB_L4_CU_NET"]["value"])
    s20b_pgf_exact = _exact_pgf_stage20b(9)
    s20b_pgf_ev = float(evidence_by_id["S20B_RECON_ATOMIC_VAL32_EXACT_PGF_P"]["value"])

    s17a_sign_exact = _exact_two_sided_sign_test(13, 11)
    s17a_sign_ev = float(evidence_by_id["S17_RA_A1_DECOMP_13_11_40"]["value"])

    claim_ledger_lines = doc_texts["claim_ledger"].splitlines()
    claim_ledger_s17a_typo_lines = [
        i for i, ln in enumerate(claim_ledger_lines, 1) if "0.8388202190" in ln
    ]

    cantelli_exact = float(
        pluto_mk["aggregate_102batch_wor_significance"]["cantelli_distribution_free_one_sided_p_upper_bound"]
    )
    cantelli_downward_hits: list[dict[str, Any]] = []
    for key in ("paper_b_md", "paper_b_tex", "paper_b_fig_gen"):
        for i, ln in enumerate(doc_texts[key].splitlines(), 1):
            if re.search(r"0\.005738(?!45|5)|p<=0\.0057\b", ln):
                cantelli_downward_hits.append(
                    {"doc_key": key, "path": TARGET_DOCUMENTS[key], "line": i, "excerpt": ln.strip()[:140]}
                )

    paper_b_tex_lines = doc_texts["paper_b_tex"].splitlines()
    nonmax_bold_lines = [
        i
        for i, ln in enumerate(paper_b_tex_lines, 1)
        if r"\textbf{0.973132}" in ln
    ]

    pluto_brier_r = float(pluto_scores["r"]["brier_ser_ge_0p05"])
    pluto_brier_dd_evm = float(pluto_scores["dd_evm"]["brier_ser_ge_0p05"])
    pluto_brier_mentioned_md = "0.087135" in doc_texts["paper_b_md"] and "0.069093" in doc_texts["paper_b_md"]
    pluto_brier_mentioned_tex = "0.087135" in doc_texts["paper_b_tex"] and "0.069093" in doc_texts["paper_b_tex"]

    orep = d1["cttc_x310_loco_and_reproduction"]["o_reproduction_m2"]
    caveat_has_297 = any("k=297" in c for c in orep["caveats"])
    caveat_clarifies_294 = any("k=297" in c and "k=294" in c for c in orep["caveats"])
    k297_vs_k294_unclarified_conflict = (
        caveat_has_297
        and not caveat_clarifies_294
        and int(orep["nominal_20pct_actual_k"]) == 294
    )

    def _has(doc_key: str, pat: str) -> bool:
        return bool(re.search(pat, _normalize_tex_numbers(doc_texts[doc_key])))

    presence_matrix = {
        "cttc_auroc_0p999171": {
            "evidence_jsonl": cttc_auroc_ev,
            "paper_b_tables_json": cttc_auroc_pb,
            "json_exact_match": abs(cttc_auroc_ev - cttc_auroc_pb) < 1e-15,
            "paper_b_md": _has("paper_b_md", r"0\.999171"),
            "paper_b_tex": _has("paper_b_tex", r"0\.999171"),
            "omnibus_index": _has("omnibus_index", r"0\.999171"),
            "main_paper_skeleton": _has("main_paper_skeleton", r"0\.999171"),
            "research_progress": _has("research_progress", r"0\.999171"),
        },
        "pluto_matched_k_ser": {
            "wilson_evidence_jsonl": pluto_wilson_ev,
            "wilson_paper_b_tables": pluto_wilson_pb,
            "random_wor_evidence_jsonl": pluto_wor_ev,
            "random_wor_paper_b_tables": pluto_wor_pb,
            "diff_evidence_jsonl": pluto_diff_ev,
            "diff_paper_b_tables": pluto_diff_pb,
            "json_exact_match": (
                abs(pluto_wilson_ev - pluto_wilson_pb) < 1e-15
                and abs(pluto_wor_ev - pluto_wor_pb) < 1e-15
                and abs(pluto_diff_ev - pluto_diff_pb) < 1e-15
            ),
            "paper_b_md_has_both": _has("paper_b_md", r"0\.166814|16\.6814%") and _has("paper_b_md", r"0\.181838|18\.1838%"),
            "paper_b_tex_has_both": _has("paper_b_tex", r"0\.166814|16\.6814\\%") and _has("paper_b_tex", r"0\.181838|18\.1838\\%"),
            "omnibus_index_has_both": _has("omnibus_index", r"0\.166814") and _has("omnibus_index", r"0\.181838"),
            "main_paper_skeleton_has_both": _has("main_paper_skeleton", r"0\.166814") and _has("main_paper_skeleton", r"0\.181838"),
            "research_progress_has_both": _has("research_progress", r"0\.166814") and _has("research_progress", r"0\.181838"),
        },
        "stage19b_svd_over_rnd": {
            "exact_ratio": s19b_ratio_exact,
            "evidence_jsonl_ratio": s19b_ratio_ev,
            "displayed_4dp_ratio": s19b_ratio_4dp,
            "json_exact_match": abs(s19b_ratio_exact - s19b_ratio_ev) < 1e-12,
            "omnibus_index": _has("omnibus_index", r"10\.6377") and _has("omnibus_index", r"10\.6195"),
            "main_paper_skeleton": _has("main_paper_skeleton", r"10\.6377") and _has("main_paper_skeleton", r"10\.6195"),
            "claim_ledger": _has("claim_ledger", r"10\.6377") and _has("claim_ledger", r"10\.6195"),
            "research_progress": _has("research_progress", r"10\.6377") and _has("research_progress", r"10\.6195"),
        },
        "stage20_colab_cu": {
            "net_cu_evidence_jsonl": s20_cu_ev,
            "total_cu_with_retry": 5.72,
            "claim_ledger_has_5p68_and_5p72": _has("claim_ledger", r"5\.68") and _has("claim_ledger", r"5\.72"),
            "research_progress_has_5p68_and_5p72": _has("research_progress", r"5\.68") and _has("research_progress", r"5\.72"),
            "omnibus_index_has_5p68": _has("omnibus_index", r"5\.68"),
            "omnibus_index_mentions_5p72": _has("omnibus_index", r"5\.72"),
            "main_paper_skeleton_has_5p68": _has("main_paper_skeleton", r"5\.68"),
            "main_paper_skeleton_mentions_5p72": _has("main_paper_skeleton", r"5\.72"),
        },
        "stage20b_9_of_32_and_pgf_p": {
            "exact_pgf": s20b_pgf_exact,
            "evidence_jsonl_p": s20b_pgf_ev,
            "json_exact_match": abs(s20b_pgf_ev - s20b_pgf_exact["p_tail_float"]) < 1e-15,
            "paper_a_md_has_9_32_and_pgf_p": _has("paper_a_md", r"9/32") and _has("paper_a_md", r"0\.006637"),
            "paper_a_tex_has_9_32_and_pgf_p": _has("paper_a_tex", r"9/32") and _has("paper_a_tex", r"0\.006637"),
            "omnibus_index_has_9_32_and_pgf_p": _has("omnibus_index", r"9/32") and _has("omnibus_index", r"0\.006637"),
            "main_paper_skeleton_has_9_32_and_pgf_p": _has("main_paper_skeleton", r"9/32") and _has("main_paper_skeleton", r"0\.006637"),
            "research_progress_has_9_32_and_pgf_p": _has("research_progress", r"9/32") and _has("research_progress", r"0\.006637"),
        },
    }

    return {
        "presence_and_agreement": presence_matrix,
        "subtle_numerical_defects": {
            "claim_ledger_s17a_sign_test_10dp_typo": {
                "exact_value": s17a_sign_exact,
                "evidence_jsonl_value": s17a_sign_ev,
                "claim_ledger_printed": "0.8388202190" if claim_ledger_s17a_typo_lines else None,
                "claim_ledger_lines": claim_ledger_s17a_typo_lines,
                "abs_error": abs(0.8388202190 - s17a_sign_exact["exact_float"]) if claim_ledger_s17a_typo_lines else 0.0,
            },
            "paper_b_cantelli_downward_rounding": {
                "exact_upper_bound": cantelli_exact,
                "safe_4dp_upper_bound": "0.0058",
                "safe_5dp_upper_bound": "0.00574",
                "safe_6dp_upper_bound": "0.005739",
                "invalid_downward_rounded_hits": cantelli_downward_hits,
            },
            "paper_b_tex_bolds_non_maximum_pluto_auroc": {
                "r_auroc_ser05": float(pluto_scores["r"]["auroc_ser_ge_0p05"]),
                "r_mag_auroc_ser05": float(pluto_scores["r_mag"]["auroc_ser_ge_0p05"]),
                "r_mag_strictly_greater_than_r": float(pluto_scores["r_mag"]["auroc_ser_ge_0p05"]) > float(pluto_scores["r"]["auroc_ser_ge_0p05"]),
                "paper_b_tex_lines": nonmax_bold_lines,
            },
            "paper_b_cttc_r_vs_rmag_float64_identity": {
                "cttc_ser05_auroc_identical": cttc_scores["r"]["overall_auroc_ser_ge_0p05"] == cttc_scores["r_mag"]["overall_auroc_ser_ge_0p05"],
                "cttc_ece_identical": cttc_scores["r"]["overall_ece_10bin_ser_ge_0p05"] == cttc_scores["r_mag"]["overall_ece_10bin_ser_ge_0p05"],
                "cttc_brier_identical": cttc_scores["r"]["overall_brier_ser_ge_0p05"] == cttc_scores["r_mag"]["overall_brier_ser_ge_0p05"],
                "cttc_f708_fer_identical": cttc_loco["f708_snr10_within_capture_beat_spur"]["all_scores"]["r"]["auroc_fer"]
                == cttc_loco["f708_snr10_within_capture_beat_spur"]["all_scores"]["r_mag"]["auroc_fer"],
            },
            "paper_b_selective_pluto_brier_omission": {
                "pluto_brier_r": pluto_brier_r,
                "pluto_brier_dd_evm": pluto_brier_dd_evm,
                "dd_evm_beats_r_on_pluto_brier": pluto_brier_dd_evm < pluto_brier_r,
                "mentioned_in_paper_b_md": pluto_brier_mentioned_md,
                "mentioned_in_paper_b_tex": pluto_brier_mentioned_tex,
            },
            "paper_b_orep_caveat_k297_vs_k294_conflict": {
                "detected": k297_vs_k294_unclarified_conflict,
                "clarified_m2_297_vs_orep_294": caveat_clarifies_294,
                "caveat_string_mentions_297": caveat_has_297,
                "reported_nominal_20pct_actual_k": int(orep["nominal_20pct_actual_k"]),
                "reported_nominal_20pct_random_k": int(orep["nominal_20pct_random_k"]),
            },
        },
    }


def _audit_stage22_phase1_live_l4(
    repo_root: Path,
    evidence_by_id: dict[str, dict[str, Any]],
    doc_texts: dict[str, str],
) -> dict[str, Any]:
    """Verify every newly OBSERVED Stage 22 Phase-1 record against archived colab_bf16 JSONs."""
    violations: list[dict[str, Any]] = []
    summary_dirs = (
        "research/stage22_host_1a/results/colab_bf16",
        "research/stage22_phys_1b/results/colab_bf16",
        "research/stage22_bcont_1c/results/colab_bf16",
    )

    archived_sha_checks = 0
    blind64_statuses: dict[str, str] = {}
    for drel in summary_dirs:
        sum_rel = f"{drel}/colab_bf16_summary.json"
        sum_obj = _load_json(repo_root, sum_rel)
        b_stat = str(sum_obj.get("blind64_status"))
        blind64_statuses[drel] = b_stat
        if b_stat != "SEALED_UNTOUCHED":
            violations.append({"check": "blind64_seal", "path": sum_rel, "got": b_stat})
        for child, exp_sha in sum_obj["archived_file_sha256"].items():
            full_rel = f"{drel}/{child}"
            full_path = repo_root / full_rel
            if not full_path.is_file():
                violations.append({"check": "missing_archived_file", "path": full_rel})
                continue
            got_sha = _sha256_lf(full_path)
            archived_sha_checks += 1
            if got_sha != exp_sha:
                violations.append(
                    {"check": "archived_sha256_mismatch", "path": full_rel, "expected": exp_sha, "got": got_sha}
                )

    # Load authoritative primary receipts
    s22a_sum = _load_json(repo_root, "research/stage22_host_1a/results/colab_bf16/colab_bf16_summary.json")
    s22a_s1 = _load_json(repo_root, "research/stage22_host_1a/results/colab_bf16/a_s1_receipt.json")
    s22a_d0r = _load_json(repo_root, "research/stage22_host_1a/results/colab_bf16/a_d0r_receipt.json")
    s22a_gpu = _load_json(repo_root, "research/stage22_host_1a/results/colab_bf16/gpu_release_receipt.json")
    s22b_eval = _load_json(repo_root, "research/stage22_phys_1b/results/colab_bf16/eval_1bt_s1_g4_snr0.json")
    s22c_pr_bal = _load_json(repo_root, "research/stage22_bcont_1c/results/colab_bf16/early_probes_frozen_rnd_bal.json")
    s22c_arms = {
        f"Stage22C_C{i}": (
            f"research/stage22_bcont_1c/results/colab_bf16/arm_C{i}/c{i}_receipt.json",
            _load_json(repo_root, f"research/stage22_bcont_1c/results/colab_bf16/arm_C{i}/c{i}_receipt.json"),
        )
        for i in range(1, 6)
    }

    expected_observed: dict[str, tuple[str, int | None, int | None, float]] = {
        "Stage22A_AS1": (
            "research/stage22_host_1a/results/colab_bf16/a_s1_receipt.json",
            s22a_s1["val_anti_shortcut_audit"]["full_pair_metrics"]["strict_pair_count"],
            s22a_s1["val_anti_shortcut_audit"]["full_pair_metrics"]["n_pairs"],
            float(s22a_s1["val_anti_shortcut_audit"]["full_pair_metrics"]["strict_pair_acc"]),
        ),
        "Stage22A_AD0R": (
            "research/stage22_host_1a/results/colab_bf16/a_d0r_receipt.json",
            s22a_d0r["checks"]["256"]["B2"]["comp_strict_roots"],
            s22a_d0r["checks"]["256"]["B2"]["n_roots"],
            float(s22a_d0r["checks"]["256"]["B2"]["comp_strict_roots"]) / float(s22a_d0r["checks"]["256"]["B2"]["n_roots"]),
        ),
        "Stage22B_1BT_S1_WEAK_HOST": (
            "research/stage22_phys_1b/results/colab_bf16/eval_1bt_s1_g4_snr0.json",
            None,
            s22b_eval["clean"]["pooled"]["frontends"]["T_B0_PHYS"]["n_queries_pooled"]
            + s22b_eval["degraded"]["pooled"]["frontends"]["T_B0_PHYS"]["n_queries_pooled"],
            float(s22b_eval["degraded"]["pooled"]["paired"]["EM2_vs_B0_PHYS"]["delta_phys_query_strict"]),
        ),
        "Stage22C_FROZEN_EARLY_PROBES": (
            "research/stage22_bcont_1c/results/colab_bf16/colab_bf16_summary.json",
            None,
            s22c_pr_bal["probes"]["layers"]["h3"]["slot"]["row_identity_10way"]["n_test"],
            float(s22c_pr_bal["probes"]["layers"]["h3"]["counterfactual_flip"]["test_cf_target_cos_dist_mean"]),
        ),
        "Stage22_PHASE1_COLAB_L4_CU": (
            "research/stage22_host_1a/results/colab_bf16/colab_bf16_summary.json",
            None,
            None,
            float(s22a_sum["gpu_release"]["stage22_phase1_total_cu_from_s20_baseline_2453_11"]),
        ),
    }
    for cid, (rel, obj) in s22c_arms.items():
        full = obj["atomic_dev32_suite"]["full"]
        expected_observed[cid] = (rel, int(full["strict_pass"]), int(full["n_roots"]), float(full["strict_pair_acc"]))

    per_claim_verified: dict[str, dict[str, Any]] = {}
    for cid in STAGE22_PHASE1_OBSERVED_CLAIM_IDS:
        rec = evidence_by_id.get(cid)
        if rec is None:
            violations.append({"check": "missing_phase1_claim", "claim_id": cid})
            continue
        exp_rel, exp_num, exp_den, exp_val = expected_observed[cid]
        exp_sha = _sha256_lf(repo_root / exp_rel)
        ok_status = rec["status"] == "OBSERVED"
        ok_path = rec["source_artifact"] == exp_rel
        ok_sha = rec["source_sha256"] == exp_sha
        ok_num = rec["numerator"] == exp_num
        ok_den = rec["denominator"] == exp_den
        ok_val = rec["value"] is not None and abs(float(rec["value"]) - exp_val) <= 1e-12
        all_ok = ok_status and ok_path and ok_sha and ok_num and ok_den and ok_val
        per_claim_verified[cid] = {
            "source_artifact": exp_rel,
            "source_sha256_lf": exp_sha,
            "value": exp_val,
            "verified": all_ok,
        }
        if not all_ok:
            violations.append(
                {
                    "check": "phase1_claim_mismatch",
                    "claim_id": cid,
                    "ok_status": ok_status,
                    "ok_path": ok_path,
                    "ok_sha": ok_sha,
                    "ok_num": ok_num,
                    "ok_den": ok_den,
                    "ok_val": ok_val,
                }
            )

    # Verify hard negative controls & GPU release stop across Phase-1
    hard_controls_ok = (
        s22a_s1["val_anti_shortcut_audit"]["POWER_68"]["strict_pair_count"] == 0
        and s22a_s1["val_anti_shortcut_audit"]["NULL_68"]["strict_pair_count"] == 0
        and s22a_s1["val_anti_shortcut_audit"]["deceptive_text_bypass"]["max_abs_diff"] == 0.0
        and s22a_d0r["status"] == "STOP_ADDRESS"
        and s22a_d0r["deceptive_text_bypass"]["max_abs_diff"] == 0.0
        and s22a_d0r["checks"]["256"]["b2_comp_field_diagnostics_only"]["counts"]["B_exact_given_gold_A"] == 32
        and s22a_d0r["checks"]["256"]["b2_comp_field_diagnostics_only"]["free_run_first_error_codes"] == {"ERR_A": 7, "OK": 25}
        and s22a_sum["gpu_release"]["active_assignments_after_stop"] == 0
        and s22a_sum["gpu_release"]["stop_rc"] == 0
        and "Usage rate: 0.00/hr" in s22a_gpu["usage_out"]
        and all(
            obj["atomic_dev32_suite"]["power_68"]["strict_pass"] == 0
            and obj["atomic_dev32_suite"]["null_68"]["strict_pass"] == 0
            and obj["atomic_dev32_suite"]["bypass"]["max_abs_diff"] == 0.0
            for _, obj in s22c_arms.values()
        )
    )
    if not hard_controls_ok:
        violations.append({"check": "phase1_hard_controls_or_gpu_stop_failed"})

    # Verify prose sync in Main Paper Skeleton, Omnibus, Claim Ledger, and Research Progress
    prose_sync = {}
    for key in ("claim_ledger", "omnibus_index", "main_paper_skeleton", "research_progress"):
        txt = doc_texts[key]
        has_all = (
            "STOP_ADDRESS" in txt
            and "22.12 CU" in txt
            and "2430.99" in txt
            and "SEALED_UNTOUCHED" in txt
            and "ERR_A" in txt
        )
        prose_sync[key] = has_all
        if not has_all:
            violations.append({"check": "phase1_prose_sync_missing", "doc_key": key})

    return {
        "archived_file_sha256_checks_passed": archived_sha_checks,
        "blind64_status_all_tracks": blind64_statuses,
        "observed_claim_count": len(STAGE22_PHASE1_OBSERVED_CLAIM_IDS),
        "per_claim_verification": per_claim_verified,
        "hard_controls_and_gpu_stop_verified": hard_controls_ok,
        "prose_sync": prose_sync,
        "violations": violations,
        "all_verified": len(violations) == 0,
    }


def _audit_overclaims_and_pending(
    repo_root: Path,
    evidence_records: list[dict[str, Any]],
    doc_texts: dict[str, str],
) -> dict[str, Any]:
    by_id = {r["claim_id"]: r for r in evidence_records}
    pending_ledger_violations: list[dict[str, Any]] = []
    for cid in STAGE22_PENDING_CLAIM_IDS:
        rec = by_id.get(cid)
        if rec is None:
            pending_ledger_violations.append({"claim_id": cid, "issue": "missing_from_evidence_jsonl"})
        elif (
            rec["status"] != "PENDING"
            or rec["value"] is not None
            or rec["numerator"] is not None
            or rec["source_artifact"] is not None
            or rec["source_sha256"] is not None
        ):
            pending_ledger_violations.append(
                {"claim_id": cid, "issue": "non_pending_or_non_null_fields", "status": rec["status"]}
            )

    allowed_s22_observed = set(STAGE22_PHASE1_OBSERVED_CLAIM_IDS)
    allowed_s22_pending = set(STAGE22_PENDING_CLAIM_IDS)
    for rec in evidence_records:
        cid = rec["claim_id"]
        if cid.startswith("Stage22"):
            if cid in allowed_s22_pending and rec["status"] != "PENDING":
                pending_ledger_violations.append({"claim_id": cid, "issue": "pending_slot_falsely_observed"})
            elif cid not in allowed_s22_pending and cid not in allowed_s22_observed:
                pending_ledger_violations.append({"claim_id": cid, "issue": "unregistered_stage22_claim"})

    pending_doc_violations: list[dict[str, Any]] = []
    for key, rel in TARGET_DOCUMENTS.items():
        for i, ln in enumerate(doc_texts[key].splitlines(), 1):
            for cid in STAGE22_PENDING_CLAIM_IDS:
                if cid in ln:
                    if re.search(rf"{re.escape(cid)}[^|\n]{{0,80}}(?:OBSERVED|FORMALLY_PROVED|\bPASS\b|\bFAIL\b)", ln):
                        pending_doc_violations.append(
                            {"doc_key": key, "path": rel, "line": i, "claim_id": cid, "excerpt": ln.strip()[:140]}
                        )

    skel_text = doc_texts["main_paper_skeleton"]
    abstract_m = re.search(r"## Abstract\s+(.*?)\n---", skel_text, re.S)
    abstract_text = abstract_m.group(1) if abstract_m else ""
    abstract_missing_pending = [cid for cid in STAGE22_PENDING_CLAIM_IDS if cid not in abstract_text]

    prose_docs = [
        "paper_a_md",
        "paper_a_tex",
        "paper_b_md",
        "paper_b_tex",
        "omnibus_index",
        "main_paper_skeleton",
        "research_progress",
    ]

    hard_overclaim_rules: list[tuple[str, re.Pattern[str], re.Pattern[str] | None]] = [
        (
            "fresh_ota_claimed",
            re.compile(r"\bfresh\s+(?:shielded\s+)?OTA\s+(?:pass|passed|verified|validated|confirmed|capture\s+completed)", re.I),
            re.compile(r"\bno\s+fresh|zero\s+fresh|not\s+authorized|pending|never", re.I),
        ),
        (
            "superiority_over_singer_or_edge",
            re.compile(r"(?:outperforms|beats|superior\s+to|exceeds)\s+(?:`?SINGER`?|`?EDGE`?|\\texttt\{SINGER\}|\\texttt\{EDGE\})", re.I),
            re.compile(r"\bno\s+superiority|never|not\s+claim|zero\s+superiority|prohibited", re.I),
        ),
        (
            "power68_claimed_sufficient",
            re.compile(r"POWER_68[^.\n]{0,60}sufficient\s+(?:causal|attribution|proof)", re.I),
            re.compile(r"\bNOT\s+sufficient|\bnot\s+sufficient|never|prohibited", re.I),
        ),
        (
            "local_lean_execution_claimed",
            re.compile(r"\b(?:ran|executed|compiled|verified)\s+(?:lean|lake|elan)\s+locally\b", re.I),
            re.compile(r"\bzero\b|\bnever\b|\bno\b", re.I),
        ),
        (
            "fabricated_joules_claimed",
            re.compile(r"79\.6%\s*energy|\b\d+(?:\.\d+)?\s*(?:mJ|uJ|Joule|Joules)\s+saved\b", re.I),
            re.compile(r"\bno\b|\bnot\b|\bzero\b|do\s+not", re.I),
        ),
    ]

    hard_overclaim_hits: list[dict[str, Any]] = []
    for key in prose_docs:
        rel = TARGET_DOCUMENTS[key]
        for i, ln in enumerate(doc_texts[key].splitlines(), 1):
            norm = _normalize_tex_numbers(ln)
            for rule_id, pat, neg in hard_overclaim_rules:
                if pat.search(norm) and not (neg and neg.search(norm)):
                    hard_overclaim_hits.append(
                        {"rule": rule_id, "doc_key": key, "path": rel, "line": i, "excerpt": ln.strip()[:140]}
                    )

    downgrade_violations: list[dict[str, Any]] = []

    for i, ln in enumerate(doc_texts["research_progress"].splitlines(), 1):
        if "GO_TO_4B_DIAGNOSTIC_RECOMMENDED" in ln:
            downgrade_violations.append(
                {
                    "downgrade_id": "D8",
                    "severity": "MAJOR",
                    "doc_key": "research_progress",
                    "path": TARGET_DOCUMENTS["research_progress"],
                    "line": i,
                    "issue": "Cites unrectified Stage 15 verdict GO_TO_4B_DIAGNOSTIC_RECOMMENDED.",
                }
            )
        if re.search(r"确实产生了.*真实因果响应", ln):
            downgrade_violations.append(
                {
                    "downgrade_id": "D1",
                    "severity": "MINOR",
                    "doc_key": "research_progress",
                    "path": TARGET_DOCUMENTS["research_progress"],
                    "line": i,
                    "issue": "Overly assertive Stage 17A 13:11:40 causal phrasing (D1).",
                }
            )
        if re.search(r"是打通\s*EM-LLM\s*真正理解电磁相位的核心闭环路径", ln):
            downgrade_violations.append(
                {
                    "downgrade_id": "D8",
                    "severity": "MAJOR",
                    "doc_key": "research_progress",
                    "path": TARGET_DOCUMENTS["research_progress"],
                    "line": i,
                    "issue": "Overstates non-confirmatory exploratory Stage 18 Test X.",
                }
            )
        if "4/6" in ln and "1,536" in ln:
            downgrade_violations.append(
                {
                    "downgrade_id": "D8",
                    "severity": "MINOR",
                    "doc_key": "research_progress",
                    "path": TARGET_DOCUMENTS["research_progress"],
                    "line": i,
                    "issue": "Reports 4/6 instead of 5/7 queries hitting 1,536 tokens.",
                }
            )

    for key in ("paper_a_md", "paper_a_tex"):
        for i, ln in enumerate(doc_texts[key].splitlines(), 1):
            if re.search(r"6(?:\.25)?(?:\\times|x)[`$]*\s*chance", ln):
                downgrade_violations.append(
                    {
                        "downgrade_id": "D4",
                        "severity": "MAJOR",
                        "doc_key": key,
                        "path": TARGET_DOCUMENTS[key],
                        "line": i,
                        "issue": "Cites Stage 20B 6x/6.25x chance multiples without D4 downgrade.",
                    }
                )

    skel_has_testx = "S18_POSTHOC_TESTX_BSTRUCT_DEV16" in skel_text
    skel_has_testy = "S18_POSTHOC_TESTY_BCONT32L_DEV16" in skel_text
    if skel_has_testx and not skel_has_testy:
        downgrade_violations.append(
            {
                "downgrade_id": "D8",
                "severity": "MINOR",
                "doc_key": "main_paper_skeleton",
                "path": TARGET_DOCUMENTS["main_paper_skeleton"],
                "line": 63,
                "issue": "Table H1 omits paired exploratory negative contrast Test Y.",
            }
        )

    return {
        "pending_ledger_violations": pending_ledger_violations,
        "pending_doc_violations": pending_doc_violations,
        "main_paper_abstract_missing_pending_ids": abstract_missing_pending,
        "hard_overclaim_hits": hard_overclaim_hits,
        "hard_overclaims_clean": (
            len(hard_overclaim_hits) == 0
            and len(pending_ledger_violations) == 0
            and len(pending_doc_violations) == 0
            and len(abstract_missing_pending) == 0
        ),
        "downgrade_compliance_violations": downgrade_violations,
    }


def _audit_latex_and_formatting(repo_root: Path, doc_texts: dict[str, str]) -> dict[str, Any]:
    tex_results: dict[str, Any] = {}
    for key, md_key in (("paper_a_tex", "paper_a_md"), ("paper_b_tex", "paper_b_md")):
        rel = TARGET_DOCUMENTS[key]
        tex_path = repo_root / rel
        tex = doc_texts[key]
        md = doc_texts[md_key]

        bibitems = re.findall(r"\x5cbibitem\{([^}]+)\}", tex)
        cites_raw = re.findall(r"\x5ccite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
        cites: list[str] = []
        for grp in cites_raw:
            cites.extend(x.strip() for x in grp.split(",") if x.strip())
        cite_set = set(cites)

        labels = re.findall(r"\x5clabel\{([^}]+)\}", tex)
        refs = re.findall(r"\x5c(?:eq|page|auto|c)?ref\{([^}]+)\}", tex)
        ref_set = set(refs)

        figs = re.findall(r"\x5cincludegraphics(?:\[[^\]]*\])?\{([^}]+)\}", tex)
        fig_checks = [
            {
                "path": fg,
                "exists": (tex_path.parent / fg).resolve().is_file(),
            }
            for fg in figs
        ]

        fig_nums = []
        for fg in figs:
            m = re.search(r"fig(\d+)_", fg)
            if m:
                fig_nums.append(int(m.group(1)))
        fig_order_inverted = fig_nums != sorted(fig_nums)

        env_stack: list[str] = []
        env_errors: list[str] = []
        for m in re.finditer(r"\\(begin|end)\{([A-Za-z0-9_*]+)\}", tex):
            kind, name = m.group(1), m.group(2)
            if kind == "begin":
                env_stack.append(name)
            else:
                if not env_stack:
                    env_errors.append(f"unmatched_end:{name}")
                else:
                    top = env_stack.pop()
                    if top != name:
                        env_errors.append(f"mismatch:{top}!={name}")
        if env_stack:
            env_errors.append(f"unclosed:{','.join(env_stack)}")

        md_table_count = len(re.findall(r"^\| :---|^\|---", md, re.M))
        tex_table_count = len(re.findall(r"\x5cbegin\{table\}", tex))
        resizebox_count = len(re.findall(r"\x5cresizebox\{", tex))
        md_inline_numeric_cites = re.findall(r"\[(\d+)\]", md)

        caption_panel_anomalies: list[dict[str, Any]] = []
        for i, ln in enumerate(tex.splitlines(), 1):
            if r"\caption{" in ln and "(Top)" in ln and "(B)" in ln and "(A)" not in ln:
                caption_panel_anomalies.append(
                    {"line": i, "issue": "Caption uses '(Top)' followed by '(B)' and '(C)' instead of '(A)', '(B)', '(C)'."}
                )

        tex_results[key] = {
            "path": rel,
            "md_companion_path": TARGET_DOCUMENTS[md_key],
            "bibitems": bibitems,
            "cited_keys": sorted(cite_set),
            "uncited_bibitems": [b for b in bibitems if b not in cite_set],
            "undefined_citations": [c for c in sorted(cite_set) if c not in set(bibitems)],
            "md_inline_numeric_citations_count": len(md_inline_numeric_cites),
            "labels": labels,
            "referenced_labels": sorted(ref_set),
            "unreferenced_labels": [lb for lb in labels if lb not in ref_set],
            "undefined_refs": [rf for rf in sorted(ref_set) if rf not in set(labels)],
            "includegraphics": fig_checks,
            "all_figures_exist": all(x["exists"] for x in fig_checks),
            "figure_stem_numbers_in_appearance_order": fig_nums,
            "figure_numbering_inverted": fig_order_inverted,
            "md_table_count": md_table_count,
            "tex_table_count": tex_table_count,
            "table_count_parity": md_table_count == tex_table_count,
            "resizebox_table_count": resizebox_count,
            "caption_panel_anomalies": caption_panel_anomalies,
            "environment_errors": env_errors,
            "environments_balanced": len(env_errors) == 0,
        }

    pb_md_figs = re.findall(r"!\[[^\]]*\]\(([^)]+)\)", doc_texts["paper_b_md"])
    pb_md_fig_nums = [int(m.group(1)) for fg in pb_md_figs for m in [re.search(r"fig(\d+)_", fg)] if m]
    pb_md_b4_r_phi = "`b4_r_phi`" in doc_texts["paper_b_md"]
    pb_tex_b4_r_phi = "b4\\_r\\_phi" in doc_texts["paper_b_tex"] or "b4_r_phi" in doc_texts["paper_b_tex"]

    skel_has_references = bool(re.search(r"^##\s+References\b", doc_texts["main_paper_skeleton"], re.M))
    omnibus_links_paper_a = "stage22_paper_a_theory" in doc_texts["omnibus_index"]
    omnibus_links_paper_b = "stage22_paper_b_hardware" in doc_texts["omnibus_index"]

    link_re = re.compile(r"!?\[[^\]\n]*\]\(([^()\s]+)\)")
    broken_links: list[dict[str, Any]] = []
    for key, rel in TARGET_DOCUMENTS.items():
        if not rel.endswith(".md"):
            continue
        md_path = repo_root / rel
        for i, ln in enumerate(doc_texts[key].splitlines(), 1):
            for target in link_re.findall(ln):
                if target.startswith(("http://", "https://", "mailto:", "#")):
                    continue
                rel_part = target.split("#", 1)[0]
                if not rel_part:
                    continue
                if not (md_path.parent / rel_part).resolve().exists():
                    broken_links.append({"doc_key": key, "path": rel, "line": i, "target": target})

    return {
        "latex_manuscripts": tex_results,
        "paper_b_md_vs_tex_parity": {
            "md_figure_numbers_in_order": pb_md_fig_nums,
            "md_figure_numbering_inverted": pb_md_fig_nums != sorted(pb_md_fig_nums),
            "b4_r_phi_in_md": pb_md_b4_r_phi,
            "b4_r_phi_in_tex": pb_tex_b4_r_phi,
            "b4_r_phi_dropped_in_tex": pb_md_b4_r_phi and not pb_tex_b4_r_phi,
        },
        "omnibus_and_skeleton_structural_checks": {
            "main_paper_skeleton_has_references_section": skel_has_references,
            "omnibus_index_links_paper_a": omnibus_links_paper_a,
            "omnibus_index_links_paper_b": omnibus_links_paper_b,
        },
        "broken_markdown_links": broken_links,
    }


def _build_wave2_resolution_table(
    lean_audit: dict[str, Any],
    bytes_audit: dict[str, Any],
    num_audit: dict[str, Any],
    overclaim_audit: dict[str, Any],
    latex_audit: dict[str, Any],
) -> list[dict[str, Any]]:
    pa_tex = latex_audit["latex_manuscripts"]["paper_a_tex"]
    pb_tex = latex_audit["latex_manuscripts"]["paper_b_tex"]
    defects = num_audit["subtle_numerical_defects"]
    return [
        {
            "finding_id": "R2-C01",
            "original_severity": "CRITICAL",
            "status": "RESOLVED" if (lean_audit["ci_provenance_discrepancies"]["count"] == 0 and lean_audit["all_totals_in_exact_parity"]) else "OPEN",
            "verified": lean_audit["ci_provenance_discrepancies"]["count"] == 0 and lean_audit["all_totals_in_exact_parity"],
            "remediation_commits": ["44e9c284", "1e1d9b5e"],
            "evidence": "Unified 2x2 schema across 29 raw / 28 unique .lean files (29,991 LOC, 519 raw / 495 unique public, 177 VERIFIED_IN_CLOUD_CI incl. Run 50314913121); 0 per-file discrepancies between FORMAL_THEOREM_MAP.json and THEOREM_TO_AXIOM_MAP.json.",
        },
        {
            "finding_id": "R2-C02",
            "original_severity": "CRITICAL",
            "status": "RESOLVED" if (not pb_tex["uncited_bibitems"] and not pb_tex["unreferenced_labels"] and not pb_tex["figure_numbering_inverted"]) else "OPEN",
            "verified": not pb_tex["uncited_bibitems"] and not pb_tex["unreferenced_labels"] and not pb_tex["figure_numbering_inverted"],
            "remediation_commits": ["408f7ea9"],
            "evidence": "Paper B .tex cites 100% of bibitems, references 100% of labels, and embeds figures in natural [1, 2, 3, 4] order across both .md and .tex.",
        },
        {
            "finding_id": "R2-C03",
            "original_severity": "CRITICAL",
            "status": "RESOLVED" if not defects["paper_b_cantelli_downward_rounding"]["invalid_downward_rounded_hits"] else "OPEN",
            "verified": not defects["paper_b_cantelli_downward_rounding"]["invalid_downward_rounded_hits"],
            "remediation_commits": ["408f7ea9"],
            "evidence": "Paper B Fig. 2C, .md, and .tex all ceiling-round the Cantelli upper bound (>= exact 0.0057384545; 0 downward hits).",
        },
        {
            "finding_id": "R2-M01",
            "original_severity": "MAJOR",
            "status": "RESOLVED" if (not defects["paper_b_tex_bolds_non_maximum_pluto_auroc"]["paper_b_tex_lines"] and defects["paper_b_selective_pluto_brier_omission"]["mentioned_in_paper_b_md"] and defects["paper_b_selective_pluto_brier_omission"]["mentioned_in_paper_b_tex"]) else "OPEN",
            "verified": not defects["paper_b_tex_bolds_non_maximum_pluto_auroc"]["paper_b_tex_lines"] and defects["paper_b_selective_pluto_brier_omission"]["mentioned_in_paper_b_md"] and defects["paper_b_selective_pluto_brier_omission"]["mentioned_in_paper_b_tex"],
            "remediation_commits": ["408f7ea9"],
            "evidence": "Paper B bolds true Pluto max r_mag (0.973135), discloses Pluto Stress Brier (dd_evm 0.069093 vs r 0.087135) in .md & .tex, and explains radial-vs-angular holonomy.",
        },
        {
            "finding_id": "R2-M02",
            "original_severity": "MAJOR",
            "status": "RESOLVED" if not any(v["downgrade_id"] == "D4" for v in overclaim_audit["downgrade_compliance_violations"]) else "OPEN",
            "verified": not any(v["downgrade_id"] == "D4" for v in overclaim_audit["downgrade_compliance_violations"]),
            "remediation_commits": ["44e9c284"],
            "evidence": "Paper A Sec. 4.6 replaces 6x/6.25x multiples with exact omnibus PGF p=0.006637 (E[X]=3.7089/32) and explicit D4/D6 caveats.",
        },
        {
            "finding_id": "R2-M03",
            "original_severity": "MAJOR",
            "status": "RESOLVED" if not any(v["doc_key"] == "research_progress" and v["severity"] == "MAJOR" for v in overclaim_audit["downgrade_compliance_violations"]) else "OPEN",
            "verified": not any(v["doc_key"] == "research_progress" and v["severity"] == "MAJOR" for v in overclaim_audit["downgrade_compliance_violations"]),
            "remediation_commits": ["1e1d9b5e"],
            "evidence": "docs/RESEARCH_PROGRESS.md rectifies Stage 15 verdict to UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE, corrects 5/7 truncated probes, and downgrades exploratory Test X.",
        },
        {
            "finding_id": "R2-M04",
            "original_severity": "MAJOR",
            "status": "RESOLVED" if (not pa_tex["uncited_bibitems"] and not pa_tex["unreferenced_labels"] and pa_tex["md_inline_numeric_citations_count"] > 0) else "OPEN",
            "verified": not pa_tex["uncited_bibitems"] and not pa_tex["unreferenced_labels"] and pa_tex["md_inline_numeric_citations_count"] > 0,
            "remediation_commits": ["44e9c284"],
            "evidence": "Paper A .tex cites 100% of bibitems and references 100% of labels; .md companion mirrors inline citations.",
        },
        {
            "finding_id": "R2-M05",
            "original_severity": "MAJOR",
            "status": "RESOLVED" if (not lean_audit["paper_a_sec33_four_theorems_bug"]["paper_a_md_hit"] and not lean_audit["paper_a_sec33_four_theorems_bug"]["paper_a_tex_hit"]) else "OPEN",
            "verified": not lean_audit["paper_a_sec33_four_theorems_bug"]["paper_a_md_hit"] and not lean_audit["paper_a_sec33_four_theorems_bug"]["paper_a_tex_hit"],
            "remediation_commits": ["44e9c284"],
            "evidence": "Paper A Sec. 3.3 corrected to 'Three theorems in Stage20_Locked.lean' (20-H, 20-I, 20-J) in both .md and .tex.",
        },
        {
            "finding_id": "R2-M06",
            "original_severity": "MAJOR",
            "status": "RESOLVED" if (pb_tex["table_count_parity"] and not latex_audit["paper_b_md_vs_tex_parity"]["b4_r_phi_dropped_in_tex"]) else "OPEN",
            "verified": pb_tex["table_count_parity"] and not latex_audit["paper_b_md_vs_tex_parity"]["b4_r_phi_dropped_in_tex"],
            "remediation_commits": ["408f7ea9"],
            "evidence": "Paper B .tex matches all 5 Markdown tables, restores b4_r_phi, and cites peer-reviewed literature.",
        },
        {
            "finding_id": "R2-M07",
            "original_severity": "MAJOR",
            "status": "RESOLVED" if not defects["claim_ledger_s17a_sign_test_10dp_typo"]["claim_ledger_lines"] else "OPEN",
            "verified": not defects["claim_ledger_s17a_sign_test_10dp_typo"]["claim_ledger_lines"],
            "remediation_commits": ["1e1d9b5e"],
            "evidence": "CLAIM_LEDGER.md prints exact 0.8388197422 (3518265/4194304; 6-dp 0.838820) matching evidence.jsonl.",
        },
        {
            "finding_id": "R2-M08",
            "original_severity": "MAJOR",
            "status": bytes_audit["r2_m08_reconciliation"]["status"],
            "verified": bytes_audit["r2_m08_reconciliation"]["status"] == "RECONCILED_IMMUTABLE_ARCHIVE",
            "remediation_commits": ["408f7ea9", "1e1d9b5e"],
            "evidence": "Frozen immutable research/stage21_realrf_archive/README.md +225 B rounding (4,019,724,800 B vs exact 4,019,724,575 B) is explicitly reconciled in Paper B (.md/.tex), CLAIM_LEDGER.md, and OMNIBUS_INDEX.md (0 active violations).",
        },
        {
            "finding_id": "R2-M09",
            "original_severity": "MAJOR",
            "status": "RESOLVED" if (latex_audit["omnibus_and_skeleton_structural_checks"]["omnibus_index_links_paper_a"] and latex_audit["omnibus_and_skeleton_structural_checks"]["omnibus_index_links_paper_b"] and latex_audit["omnibus_and_skeleton_structural_checks"]["main_paper_skeleton_has_references_section"] and not overclaim_audit["main_paper_abstract_missing_pending_ids"]) else "OPEN",
            "verified": latex_audit["omnibus_and_skeleton_structural_checks"]["omnibus_index_links_paper_a"] and latex_audit["omnibus_and_skeleton_structural_checks"]["omnibus_index_links_paper_b"] and latex_audit["omnibus_and_skeleton_structural_checks"]["main_paper_skeleton_has_references_section"] and not overclaim_audit["main_paper_abstract_missing_pending_ids"],
            "remediation_commits": ["1e1d9b5e"],
            "evidence": "OMNIBUS_INDEX.md indexes Paper A/B/Fleet-R/Fleet-L/Fleet-A2; Main Paper Skeleton includes full References, Test Y contrast, Stage 20A/20B, Stage 22 Phase-1 live L4 results, and all Round-2 PENDING IDs.",
        },
        {
            "finding_id": "R2-m01",
            "original_severity": "MINOR",
            "status": "RESOLVED" if not defects["paper_b_orep_caveat_k297_vs_k294_conflict"]["detected"] else "OPEN",
            "verified": not defects["paper_b_orep_caveat_k297_vs_k294_conflict"]["detected"],
            "remediation_commits": ["408f7ea9"],
            "evidence": "verified_paper_b_tables.json explicitly clarifies M2 original k=297 vs Stage 21-O O-reproduction k=294.",
        },
        {
            "finding_id": "R2-m02",
            "original_severity": "MINOR",
            "status": "RESOLVED" if (not pb_tex["caption_panel_anomalies"] and pb_tex["resizebox_table_count"] == 0) else "OPEN",
            "verified": not pb_tex["caption_panel_anomalies"] and pb_tex["resizebox_table_count"] == 0,
            "remediation_commits": ["408f7ea9"],
            "evidence": "Paper B Fig. 4 uses (A)/(B)/(C) panel labeling and replaces \\resizebox with uniform tabularx typography (0 resizebox calls).",
        },
        {
            "finding_id": "R2-m03",
            "original_severity": "MINOR",
            "status": "RESOLVED" if (not lean_audit["progress_stage12_five_theorems_bug"]["hit"] and not any(v["downgrade_id"] == "D1" for v in overclaim_audit["downgrade_compliance_violations"])) else "OPEN",
            "verified": not lean_audit["progress_stage12_five_theorems_bug"]["hit"] and not any(v["downgrade_id"] == "D1" for v in overclaim_audit["downgrade_compliance_violations"]),
            "remediation_commits": ["1e1d9b5e"],
            "evidence": "docs/RESEARCH_PROGRESS.md distinguishes 5 Stage 12 Lean modules (139 public theorems + 158 private lemmas) and adopts D1 'compatible with' wording.",
        },
        {
            "finding_id": "R2-m04",
            "original_severity": "MINOR",
            "status": "RESOLVED" if (num_audit["presence_and_agreement"]["stage20_colab_cu"]["omnibus_index_mentions_5p72"] and num_audit["presence_and_agreement"]["stage20_colab_cu"]["main_paper_skeleton_mentions_5p72"]) else "OPEN",
            "verified": num_audit["presence_and_agreement"]["stage20_colab_cu"]["omnibus_index_mentions_5p72"] and num_audit["presence_and_agreement"]["stage20_colab_cu"]["main_paper_skeleton_mentions_5p72"],
            "remediation_commits": ["1e1d9b5e"],
            "evidence": "OMNIBUS_INDEX.md and Main Paper Skeleton both report 5.68 CU net (+0.04 CU retry = 5.72 CU total) and exact Pluto diff 0.01502383 (1.502383 pp).",
        },
        {
            "finding_id": "R2-m05",
            "original_severity": "MINOR",
            "status": "RESOLVED" if (not lean_audit["r2_m05_precision"]["zenodo_overlap_stage9a_33_bug"] and not lean_audit["r2_m05_precision"]["claim_ledger_unreduced_3338_900_bug"]) else "OPEN",
            "verified": not lean_audit["r2_m05_precision"]["zenodo_overlap_stage9a_33_bug"] and not lean_audit["r2_m05_precision"]["claim_ledger_unreduced_3338_900_bug"],
            "remediation_commits": ["44e9c284", "1e1d9b5e"],
            "evidence": "ZENODO_5PAPER_OVERLAP_MATRIX.md separates Stage 9 Q1/Q1-U1 & 9A (33 public theorems across 5 files; 9 in SharedRouting.lean) and CLAIM_LEDGER.md uses reduced 1669/450.",
        },
    ]


def _synthesize_findings(
    lean_audit: dict[str, Any],
    bytes_audit: dict[str, Any],
    num_audit: dict[str, Any],
    phase1_audit: dict[str, Any],
    overclaim_audit: dict[str, Any],
    latex_audit: dict[str, Any],
) -> list[dict[str, Any]]:
    """Produce deterministic severity-ranked open findings (0/0/0 when fully reconciled)."""
    findings: list[dict[str, Any]] = []

    def add(fid: str, severity: str, category: str, title: str, files: list[str], detail: str) -> None:
        findings.append(
            {
                "finding_id": fid,
                "severity": severity,
                "category": category,
                "title": title,
                "files": files,
                "detail": detail,
            }
        )

    # CRITICAL checks
    if (
        lean_audit["ci_provenance_discrepancies"]["count"] > 0
        or not lean_audit["all_totals_in_exact_parity"]
        or lean_audit["independent_static_scan"]["banned_token_hits"]
    ):
        add(
            "R2-C01",
            "CRITICAL",
            "cross_paper_lean_provenance",
            "Cross-suite Lean declaration count or Cloud CI provenance discrepancy detected",
            [
                "research/stage22_evidence/FORMAL_THEOREM_MAP.json",
                "publication/stage22_paper_a_theory/THEOREM_TO_AXIOM_MAP.json",
            ],
            f"ci_discrepancies={lean_audit['ci_provenance_discrepancies']['count']}, totals_parity={lean_audit['all_totals_in_exact_parity']}.",
        )

    pb_tex = latex_audit["latex_manuscripts"]["paper_b_tex"]
    if pb_tex["uncited_bibitems"] or pb_tex["unreferenced_labels"] or pb_tex["figure_numbering_inverted"]:
        add(
            "R2-C02",
            "CRITICAL",
            "latex_citations_and_figures",
            "Paper B LaTeX has uncited bibitems, unreferenced labels, or inverted figure order",
            ["publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex"],
            f"uncited={pb_tex['uncited_bibitems']}, unref={pb_tex['unreferenced_labels']}, inverted={pb_tex['figure_numbering_inverted']}.",
        )

    if num_audit["subtle_numerical_defects"]["paper_b_cantelli_downward_rounding"]["invalid_downward_rounded_hits"]:
        add(
            "R2-C03",
            "CRITICAL",
            "mathematical_bound_validity",
            "Paper B rounds the Cantelli upper bound downward",
            ["publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md"],
            "Cantelli upper bound must be ceiling-rounded (>= 0.0057384545).",
        )

    if not phase1_audit["all_verified"]:
        add(
            "R4-C01",
            "CRITICAL",
            "stage22_phase1_live_l4_integrity",
            "Stage 22 Phase-1 live Colab L4 BF16 receipt SHA-256, value, or blind64 seal check failed",
            ["research/stage22_evidence/evidence.jsonl"],
            f"violations={phase1_audit['violations']}",
        )

    if not overclaim_audit["hard_overclaims_clean"]:
        add(
            "R4-C02",
            "CRITICAL",
            "pending_and_overclaim_guardrail",
            "Hard epistemic overclaim or Stage 22 Round-2 PENDING slot violation detected",
            ["research/stage22_evidence/evidence.jsonl", "publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md"],
            f"pending_ledger={overclaim_audit['pending_ledger_violations']}, pending_doc={overclaim_audit['pending_doc_violations']}, missing_abs={overclaim_audit['main_paper_abstract_missing_pending_ids']}, hard_hits={overclaim_audit['hard_overclaim_hits']}",
        )

    # MAJOR checks
    if (
        num_audit["subtle_numerical_defects"]["paper_b_tex_bolds_non_maximum_pluto_auroc"]["paper_b_tex_lines"]
        or not num_audit["subtle_numerical_defects"]["paper_b_selective_pluto_brier_omission"]["mentioned_in_paper_b_md"]
        or not num_audit["subtle_numerical_defects"]["paper_b_selective_pluto_brier_omission"]["mentioned_in_paper_b_tex"]
    ):
        add(
            "R2-M01",
            "MAJOR",
            "table_integrity_and_selective_reporting",
            "Paper B non-maximum bolding or Pluto Stress Brier omission detected",
            ["publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex"],
            "Paper B must bold r_mag (0.973135) and disclose Pluto Brier (dd_evm vs r).",
        )

    if any(v["downgrade_id"] == "D4" for v in overclaim_audit["downgrade_compliance_violations"]):
        add(
            "R2-M02",
            "MAJOR",
            "claim_downgrade_violation",
            "Paper A Section 4.6 violates Astra 6.3 D4/D6",
            ["publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.md"],
            "Must cite exact PGF p=0.006637 and D4/D6 caveats.",
        )

    if any(v["doc_key"] == "research_progress" and v["severity"] == "MAJOR" for v in overclaim_audit["downgrade_compliance_violations"]):
        add(
            "R2-M03",
            "MAJOR",
            "claim_downgrade_violation",
            "docs/RESEARCH_PROGRESS.md violates D8",
            ["docs/RESEARCH_PROGRESS.md"],
            "Must use rectified Stage 15 verdict and exploratory framing for Stage 18 Test X.",
        )

    pa_tex = latex_audit["latex_manuscripts"]["paper_a_tex"]
    if pa_tex["uncited_bibitems"] or pa_tex["unreferenced_labels"] or pa_tex["md_inline_numeric_citations_count"] == 0:
        add(
            "R2-M04",
            "MAJOR",
            "latex_citations_and_parity",
            "Paper A LaTeX has uncited bibitems or unreferenced labels",
            ["publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex"],
            f"uncited={pa_tex['uncited_bibitems']}, unref={pa_tex['unreferenced_labels']}.",
        )

    if lean_audit["paper_a_sec33_four_theorems_bug"]["paper_a_md_hit"] or lean_audit["paper_a_sec33_four_theorems_bug"]["paper_a_tex_hit"]:
        add(
            "R2-M05",
            "MAJOR",
            "manuscript_internal_count_error",
            "Paper A Section 3.3 states 'Four theorems in Stage20_Locked.lean'",
            ["publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.md"],
            "Section 3.3 has 3 theorems (20-H, 20-I, 20-J).",
        )

    if not pb_tex["table_count_parity"] or latex_audit["paper_b_md_vs_tex_parity"]["b4_r_phi_dropped_in_tex"]:
        add(
            "R2-M06",
            "MAJOR",
            "md_vs_tex_parity",
            "Paper B .tex table count or b4_r_phi parity mismatch",
            ["publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex"],
            "Paper B .tex must match all 5 Markdown tables and retain b4_r_phi.",
        )

    if num_audit["subtle_numerical_defects"]["claim_ledger_s17a_sign_test_10dp_typo"]["claim_ledger_lines"]:
        add(
            "R2-M07",
            "MAJOR",
            "canonical_ledger_arithmetic",
            "CLAIM_LEDGER.md prints wrong 10-digit Stage 17A sign-test p-value",
            ["research/stage22_evidence/CLAIM_LEDGER.md"],
            "Exact value is 0.8388197422 (3518265/4194304).",
        )

    if bytes_audit["r2_m08_reconciliation"]["status"] != "RECONCILED_IMMUTABLE_ARCHIVE":
        add(
            "R2-M08",
            "MAJOR",
            "byte_sum_reconciliation",
            "Unreconciled rounded Stage 9A byte count (4,019,724,800 B)",
            ["research/stage21_realrf_archive/README.md"],
            "Must reconcile +225 B rounding in Paper B (.md/.tex) and CLAIM_LEDGER.md with 0 active doc violations.",
        )

    if (
        not latex_audit["omnibus_and_skeleton_structural_checks"]["omnibus_index_links_paper_a"]
        or not latex_audit["omnibus_and_skeleton_structural_checks"]["omnibus_index_links_paper_b"]
        or not latex_audit["omnibus_and_skeleton_structural_checks"]["main_paper_skeleton_has_references_section"]
    ):
        add(
            "R2-M09",
            "MAJOR",
            "omnibus_integration_gap",
            "OMNIBUS_INDEX.md or Main Paper Skeleton integration gap",
            ["publication/stage22_omnibus/OMNIBUS_INDEX.md", "publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md"],
            "Must link Paper A/B and include References section.",
        )

    if latex_audit["broken_markdown_links"]:
        add(
            "R4-M01",
            "MAJOR",
            "markdown_link_integrity",
            "Broken relative Markdown links detected",
            [x["path"] for x in latex_audit["broken_markdown_links"]],
            f"broken_links={latex_audit['broken_markdown_links']}",
        )

    # MINOR checks
    if num_audit["subtle_numerical_defects"]["paper_b_orep_caveat_k297_vs_k294_conflict"]["detected"]:
        add(
            "R2-m01",
            "MINOR",
            "internal_json_caveat_consistency",
            "Unclarified k=297 vs k=294 caveat in verified_paper_b_tables.json",
            ["publication/stage22_paper_b_hardware/verified_paper_b_tables.json"],
            "Must clarify M2 original k=297 vs O-reproduction k=294.",
        )

    if pb_tex["caption_panel_anomalies"] or pb_tex["resizebox_table_count"] > 0:
        add(
            "R2-m02",
            "MINOR",
            "figure_caption_typography",
            "Paper B caption panel anomaly or resizebox scaling",
            ["publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex"],
            "Figure 4 must use (A)/(B)/(C) and avoid \\resizebox.",
        )

    if lean_audit["progress_stage12_five_theorems_bug"]["hit"] or any(
        v["downgrade_id"] == "D1" for v in overclaim_audit["downgrade_compliance_violations"]
    ):
        add(
            "R2-m03",
            "MINOR",
            "terminology_precision",
            "docs/RESEARCH_PROGRESS.md Stage 12 terminology or D1 wording drift",
            ["docs/RESEARCH_PROGRESS.md"],
            "Must label Stage 12 C1-C5 as 5 modules (139 public theorems) and follow D1.",
        )

    if (
        not num_audit["presence_and_agreement"]["stage20_colab_cu"]["omnibus_index_mentions_5p72"]
        or not num_audit["presence_and_agreement"]["stage20_colab_cu"]["main_paper_skeleton_mentions_5p72"]
    ):
        add(
            "R2-m04",
            "MINOR",
            "accounting_completeness",
            "OMNIBUS_INDEX.md or Main Paper Skeleton omits 5.72 CU Stage 20 total",
            ["publication/stage22_omnibus/OMNIBUS_INDEX.md", "publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md"],
            "Must report both 5.68 CU net and 5.72 CU total with bootstrap retry.",
        )

    if (
        lean_audit["r2_m05_precision"]["zenodo_overlap_stage9a_33_bug"]
        or lean_audit["r2_m05_precision"]["claim_ledger_unreduced_3338_900_bug"]
    ):
        add(
            "R2-m05",
            "MINOR",
            "prior_work_accounting_precision",
            "ZENODO_5PAPER_OVERLAP_MATRIX.md grouping or CLAIM_LEDGER.md unreduced fraction",
            ["publication/stage22_paper_a_theory/ZENODO_5PAPER_OVERLAP_MATRIX.md", "research/stage22_evidence/CLAIM_LEDGER.md"],
            "Must distinguish Stage 9 Q1/Q1-U1 & 9A and use reduced 1669/450.",
        )

    return findings


def run_cross_paper_audit(repo_root: Path) -> dict[str, Any]:
    """Execute the full deterministic cross-paper audit and return a finite JSON dict."""
    repo_root = repo_root.resolve()
    evidence_records = _load_jsonl(repo_root, "research/stage22_evidence/evidence.jsonl")
    evidence_by_id = {r["claim_id"]: r for r in evidence_records}
    formal_map_fe = _load_json(repo_root, "research/stage22_evidence/FORMAL_THEOREM_MAP.json")
    baseline_manifest = _load_json(repo_root, "research/stage22_evidence/BASELINE_MANIFEST.json")
    axiom_map_ft = _load_json(repo_root, "publication/stage22_paper_a_theory/THEOREM_TO_AXIOM_MAP.json")
    paper_b_tables = _load_json(repo_root, "publication/stage22_paper_b_hardware/verified_paper_b_tables.json")

    doc_texts = {key: _read_lf_text(repo_root / rel) for key, rel in TARGET_DOCUMENTS.items()}
    input_digests = {
        "research/stage22_evidence/evidence.jsonl": _sha256_lf(repo_root / "research/stage22_evidence/evidence.jsonl"),
        "research/stage22_evidence/FORMAL_THEOREM_MAP.json": _sha256_lf(repo_root / "research/stage22_evidence/FORMAL_THEOREM_MAP.json"),
        "research/stage22_evidence/BASELINE_MANIFEST.json": _sha256_lf(repo_root / "research/stage22_evidence/BASELINE_MANIFEST.json"),
        "research/stage9a/inputs.json": _sha256_lf(repo_root / "research/stage9a/inputs.json"),
        "publication/stage22_paper_a_theory/THEOREM_TO_AXIOM_MAP.json": _sha256_lf(repo_root / "publication/stage22_paper_a_theory/THEOREM_TO_AXIOM_MAP.json"),
        "publication/stage22_paper_b_hardware/verified_paper_b_tables.json": _sha256_lf(repo_root / "publication/stage22_paper_b_hardware/verified_paper_b_tables.json"),
        "research/stage22_host_1a/results/colab_bf16/colab_bf16_summary.json": _sha256_lf(repo_root / "research/stage22_host_1a/results/colab_bf16/colab_bf16_summary.json"),
        "research/stage22_phys_1b/results/colab_bf16/colab_bf16_summary.json": _sha256_lf(repo_root / "research/stage22_phys_1b/results/colab_bf16/colab_bf16_summary.json"),
        "research/stage22_bcont_1c/results/colab_bf16/colab_bf16_summary.json": _sha256_lf(repo_root / "research/stage22_bcont_1c/results/colab_bf16/colab_bf16_summary.json"),
    }
    for rel in TARGET_DOCUMENTS.values():
        input_digests[rel] = _sha256_lf(repo_root / rel)

    lean_audit = _audit_lean_metrics_and_ci(repo_root, formal_map_fe, axiom_map_ft, doc_texts)
    bytes_audit = _audit_stage9a_bytes(repo_root, evidence_by_id, paper_b_tables, doc_texts)
    num_audit = _audit_headline_numbers(evidence_by_id, paper_b_tables, doc_texts)
    phase1_audit = _audit_stage22_phase1_live_l4(repo_root, evidence_by_id, doc_texts)
    overclaim_audit = _audit_overclaims_and_pending(repo_root, evidence_records, doc_texts)
    latex_audit = _audit_latex_and_formatting(repo_root, doc_texts)
    wave2_resolutions = _build_wave2_resolution_table(lean_audit, bytes_audit, num_audit, overclaim_audit, latex_audit)
    findings = _synthesize_findings(lean_audit, bytes_audit, num_audit, phase1_audit, overclaim_audit, latex_audit)

    sev_counts = {"CRITICAL": 0, "MAJOR": 0, "MINOR": 0}
    for f in findings:
        sev_counts[f["severity"]] += 1

    if sev_counts["CRITICAL"] == 0 and sev_counts["MAJOR"] == 0 and sev_counts["MINOR"] == 0:
        verdict = "CAMERA_READY_PASS"
    elif sev_counts["CRITICAL"] == 0 and sev_counts["MAJOR"] == 0:
        verdict = "ACCEPT_MINOR_REVISION"
    else:
        verdict = "MAJOR_REVISION_BEFORE_CAMERA_READY"

    payload = {
        "schema_version": AUDIT_SCHEMA_VERSION,
        "package_id": PACKAGE_ID,
        "base_commit": BASE_COMMIT,
        "lean_stage22_commit": LEAN_STAGE22_COMMIT,
        "upstream_ledger_commit": UPSTREAM_LEDGER_COMMIT,
        "historical_anchor_commit": HISTORICAL_ANCHOR_COMMIT,
        "execution_policy": {
            "static_read_only_audit": True,
            "local_lean_invoked": False,
            "gpu_invoked": False,
            "external_escrow_read": False,
            "allowed_lean_axioms": list(ALLOWED_LEAN_AXIOMS),
        },
        "audited_input_sha256_lf": dict(sorted(input_digests.items())),
        "baseline_host_lock": {
            "repo_id": baseline_manifest["frozen_host"]["repo_id"],
            "revision": baseline_manifest["frozen_host"]["revision"],
            "evidence_record_count": len(evidence_records),
            "observed_record_count": sum(1 for r in evidence_records if r["status"] == "OBSERVED"),
            "stage22_phase1_observed_count": len(STAGE22_PHASE1_OBSERVED_CLAIM_IDS),
            "pending_record_count": sum(1 for r in evidence_records if r["status"] == "PENDING"),
        },
        "summary": {
            "verdict": verdict,
            "severity_counts": sev_counts,
            "total_findings": len(findings),
            "wave2_findings_closed": sum(1 for x in wave2_resolutions if x["verified"]),
            "wave2_findings_total": len(wave2_resolutions),
            "stage22_phase1_live_l4_verified": phase1_audit["all_verified"],
            "hard_overclaims_clean": overclaim_audit["hard_overclaims_clean"],
            "canonical_json_core_numbers_match": (
                bytes_audit["canonical_jsons_agree"]
                and num_audit["presence_and_agreement"]["cttc_auroc_0p999171"]["json_exact_match"]
                and num_audit["presence_and_agreement"]["pluto_matched_k_ser"]["json_exact_match"]
                and num_audit["presence_and_agreement"]["stage19b_svd_over_rnd"]["json_exact_match"]
                and num_audit["presence_and_agreement"]["stage20b_9_of_32_and_pgf_p"]["json_exact_match"]
            ),
            "all_markdown_links_resolve": len(latex_audit["broken_markdown_links"]) == 0,
            "all_latex_figures_exist": (
                latex_audit["latex_manuscripts"]["paper_a_tex"]["all_figures_exist"]
                and latex_audit["latex_manuscripts"]["paper_b_tex"]["all_figures_exist"]
            ),
            "all_latex_environments_balanced": (
                latex_audit["latex_manuscripts"]["paper_a_tex"]["environments_balanced"]
                and latex_audit["latex_manuscripts"]["paper_b_tex"]["environments_balanced"]
            ),
        },
        "wave2_referee_resolution_table": wave2_resolutions,
        "checks": {
            "lean_metrics_and_ci": lean_audit,
            "stage9a_bytes": bytes_audit,
            "headline_numbers": num_audit,
            "stage22_phase1_live_l4": phase1_audit,
            "overclaims_and_pending": overclaim_audit,
            "latex_and_formatting": latex_audit,
        },
        "findings": findings,
    }
    _check_finite(payload, "cross_paper_audit")
    return payload


def dump_canonical_json(payload: dict[str, Any]) -> str:
    _check_finite(payload, "dump_canonical_json")
    return json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"


def write_sha256sums(review_dir: Path) -> Path:
    manifest_path = review_dir / "SHA256SUMS"
    entries: list[str] = []
    files = [
        p
        for p in review_dir.rglob("*")
        if p.is_file()
        and p != manifest_path
        and "__pycache__" not in p.parts
        and p.suffix not in {".pyc", ".pyo"}
    ]
    files.sort(key=lambda p: p.relative_to(review_dir).as_posix())
    for path in files:
        rel = path.relative_to(review_dir).as_posix()
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        entries.append(f"{digest}  {rel}\n")
    manifest_path.write_bytes("".join(entries).encode("utf-8"))
    return manifest_path


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root directory.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "cross_paper_audit.json",
        help="Output path for machine-readable cross_paper_audit.json.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify existing output JSON matches deterministic recomputation byte-for-byte.",
    )
    parser.add_argument(
        "--write-sha256sums",
        action="store_true",
        help="Generate publication/stage22_review/SHA256SUMS after writing output.",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    payload = run_cross_paper_audit(repo_root)
    rendered = dump_canonical_json(payload).encode("utf-8")

    out_path = args.out.resolve()
    if args.check:
        if not out_path.is_file():
            raise FileNotFoundError(f"Missing audit output for --check: {out_path}")
        if out_path.read_bytes() != rendered:
            raise RuntimeError(f"Audit JSON drift detected: {out_path} differs from fresh recomputation")
        print(f"[PASS] {out_path.name} matches deterministic recomputation byte-for-byte.")
        return 0

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(rendered)
    sev = payload["summary"]["severity_counts"]
    print(
        f"[OK] Wrote {out_path.relative_to(repo_root).as_posix()}: "
        f"verdict={payload['summary']['verdict']}, "
        f"findings={payload['summary']['total_findings']} "
        f"(CRITICAL={sev['CRITICAL']}, MAJOR={sev['MAJOR']}, MINOR={sev['MINOR']}), "
        f"wave2_closed={payload['summary']['wave2_findings_closed']}/{payload['summary']['wave2_findings_total']}, "
        f"phase1_verified={payload['summary']['stage22_phase1_live_l4_verified']}, "
        f"hard_overclaims_clean={payload['summary']['hard_overclaims_clean']}"
    )
    if args.write_sha256sums:
        mf = write_sha256sums(Path(__file__).resolve().parent)
        print(f"[OK] Wrote {mf.relative_to(repo_root).as_posix()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
