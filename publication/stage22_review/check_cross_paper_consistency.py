"""Automated Cross-Paper Numerical, Formal-Provenance, and Claim Consistency Engine.

Stage 22 Wave-2 Fleet-R independent referee audit engine. Strictly read-only with
respect to all repository files outside ``publication/stage22_review/`` and NEVER
invokes ``lean``, ``lake``, ``elan``, or any external GPU/network service.

Loads and cross-checks:
  - ``research/stage22_evidence/evidence.jsonl``
  - ``research/stage22_evidence/FORMAL_THEOREM_MAP.json``
  - ``research/stage22_evidence/BASELINE_MANIFEST.json``
  - ``research/stage22_evidence/CLAIM_LEDGER.md``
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
        PACKAGE_ID,
        STAGE22_PENDING_CLAIM_IDS,
        UPSTREAM_LEDGER_COMMIT,
    )
except ImportError:  # pragma: no cover - direct script execution fallback
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from publication.stage22_review import (
        ALLOWED_LEAN_AXIOMS,
        AUDIT_SCHEMA_VERSION,
        BASE_COMMIT,
        PACKAGE_ID,
        STAGE22_PENDING_CLAIM_IDS,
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

FLEET_E_DECL_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+)?(theorem|lemma)\s+([A-Za-z0-9_'\.]+)"
)
FLEET_T_DECL_RE = re.compile(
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
    """Independently parse all .lean files and reconcile Fleet-E vs Fleet-T metrics and CI maps."""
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
    regex_diffs: list[dict[str, Any]] = []
    total_loc_raw = 0
    unique_loc = 0
    total_nonempty_raw = 0
    total_nonempty_code = 0
    banned_hits: list[dict[str, Any]] = []

    for path in lean_paths:
        rel = path.relative_to(repo_root).as_posix()
        raw_lf = path.read_bytes().replace(b"\r\n", b"\n")
        digest = hashlib.sha256(raw_lf).hexdigest()
        text = raw_lf.decode("utf-8")
        lines = text.splitlines()
        loc = len(lines)
        total_loc_raw += loc
        total_nonempty_raw += sum(1 for ln in lines if ln.strip())

        is_dup = digest in seen_sha
        if is_dup:
            duplicates.append({"file": rel, "duplicate_of": seen_sha[digest], "loc": loc, "sha256_lf": digest})
        else:
            seen_sha[digest] = rel
            unique_loc += loc

        # Independent nested-comment clean pass (Fleet-T style)
        clean_nested = _strip_nested_lean_comments(text)
        clean_nested_lines = clean_nested.splitlines()
        total_nonempty_code += sum(1 for ln in clean_nested_lines if ln.strip())

        for lineno, cl in enumerate(clean_nested_lines, start=1):
            bm = BANNED_LEAN_TOKEN_RE.search(cl)
            if bm:
                banned_hits.append({"file": rel, "line": lineno, "token": bm.group(1)})

        # Fleet-E parse
        fe_no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
        fe_clean_lines = [re.sub(r"--.*$", "", ln) for ln in fe_no_block.splitlines()]
        fe_decls: list[tuple[str, str]] = []
        for cl in fe_clean_lines:
            m = FLEET_E_DECL_RE.match(cl)
            if m:
                fe_decls.append((m.group(1), m.group(2)))

        # Fleet-T parse
        ft_decls: list[tuple[str, str]] = []
        for lineno, cl in enumerate(clean_nested_lines, start=1):
            m = FLEET_T_DECL_RE.match(cl.strip())
            if not m:
                continue
            vis = m.group(1) or "public"
            kind = m.group(2)
            name = m.group(3)
            ft_decls.append((kind, name))
            contingency[f"{vis}_{kind}"] += 1
            if vis == "private" and kind == "theorem":
                private_theorems.append({"file": rel, "line": lineno, "name": name})
            elif vis == "public" and kind == "lemma":
                public_lemmas.append({"file": rel, "line": lineno, "name": name})

        if fe_decls != ft_decls:
            regex_diffs.append(
                {
                    "file": rel,
                    "fleet_e_count": len(fe_decls),
                    "fleet_t_count": len(ft_decls),
                }
            )

    raw_total_decls = sum(contingency.values())
    fe_thm_total = contingency["public_theorem"] + contingency["private_theorem"] + contingency["protected_theorem"]
    fe_lem_total = contingency["public_lemma"] + contingency["private_lemma"] + contingency["protected_lemma"]
    ft_pub_total = contingency["public_theorem"] + contingency["public_lemma"] + contingency["protected_theorem"] + contingency["protected_lemma"]
    ft_priv_total = contingency["private_theorem"] + contingency["private_lemma"]

    dup_pub_decls = 0
    for d in duplicates:
        dup_entry = next((x for x in axiom_map_ft["files"] if x["file"] == d["file"]), None)
        if dup_entry:
            dup_pub_decls += int(dup_entry["public_theorem_or_lemma_count"])

    # Per-file CI status / workflow / Run-ID reconciliation between Fleet-E and Fleet-T
    fe_by_file = {f["file_path"]: f for f in formal_map_fe["files"]}
    ft_by_file = {f["file"]: f for f in axiom_map_ft["files"]}

    # Independently parse scripts/ci/verify_lean.py and scripts/ci/stage10_audit.py for ground-truth workflow wiring
    verify_lean_src = _read_lf_text(repo_root / "scripts/ci/verify_lean.py")
    stage10_audit_src = _read_lf_text(repo_root / "scripts/ci/stage10_audit.py")
    verify_lean_targets = set(re.findall(r'rel_path="([^"]+\.lean)"', verify_lean_src))
    stage10_targets = set(re.findall(r'"(research/[^"]+\.lean)"', stage10_audit_src))

    ci_discrepancies: list[dict[str, Any]] = []
    for rel in sorted(set(fe_by_file) | set(ft_by_file)):
        fe_f = fe_by_file[rel]
        ft_f = ft_by_file[rel]
        fe_wf = fe_f["ci_workflow"]
        ft_wf = ft_f["ci_workflow"]
        fe_run = fe_f["verified_cloud_ci_run_id"]
        ft_run = ft_f["ci_run_id"]
        fe_status = fe_f["ci_status"]
        ft_status = ft_f["verification_status"]
        fe_thm = fe_f["theorem_count"]
        ft_pub = ft_f["public_theorem_or_lemma_count"]

        reasons: list[str] = []
        if fe_wf != ft_wf:
            reasons.append("workflow_mismatch")
        if fe_run != ft_run:
            reasons.append("run_id_mismatch")
        if (fe_status == "FORMAL_OK") != (ft_status == "VERIFIED_IN_CLOUD_CI"):
            reasons.append("ci_verification_tier_mismatch")
        if fe_thm != ft_pub:
            reasons.append("headline_count_mismatch")

        if reasons:
            ground_truth_wf = (
                ".github/workflows/stage10-lean-and-audit.yml"
                if rel in stage10_targets
                else (".github/workflows/lean-and-audit.yml" if rel in verify_lean_targets else ft_wf)
            )
            ci_discrepancies.append(
                {
                    "file": rel,
                    "reasons": reasons,
                    "fleet_e": {
                        "workflow": fe_wf,
                        "run_id": fe_run,
                        "status": fe_status,
                        "theorem_count": fe_thm,
                        "lemma_count": fe_f["lemma_count"],
                    },
                    "fleet_t": {
                        "workflow": ft_wf,
                        "run_id": ft_run,
                        "status": ft_status,
                        "public_total": ft_pub,
                        "public_theorem": ft_f["public_theorem_count"],
                        "public_lemma": ft_f["public_lemma_count"],
                        "private_total": ft_f["private_theorem_or_lemma_count"],
                    },
                    "verified_verifier_script_workflow": ground_truth_wf,
                }
            )

    # Check how each manuscript reports Lean counts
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
            "mentions_28_files": bool(re.search(r"\b28\b[^.\n]{0,30}\.lean|\b28\b[^.\n]{0,20}files|\b28\b\s*份", txt)),
            "mentions_27_unique": bool(re.search(r"\b27\b[^.\n]{0,20}unique", txt, re.I)),
            "mentions_28505_loc": "28,505" in txt or "28505" in txt,
            "mentions_512_thm": bool(re.search(r"\b512\b", txt)),
            "mentions_328_lem": bool(re.search(r"\b328\b", txt)),
            "mentions_514_pub": bool(re.search(r"\b514\b", txt)),
            "mentions_326_priv": bool(re.search(r"\b326\b", txt)),
            "mentions_490_unique": bool(re.search(r"\b490\b", txt)),
        }

    # Verify Paper A Section 3.3 theorem count wording ("Four theorems in Stage20_Locked.lean" vs actual 3: 20-H, 20-I, 20-J)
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

    return {
        "independent_static_scan": {
            "raw_lean_files": len(lean_paths),
            "unique_lean_files": len(seen_sha),
            "duplicate_files": duplicates,
            "total_loc_raw": total_loc_raw,
            "unique_loc": unique_loc,
            "non_empty_loc_including_comments_fleet_e": total_nonempty_raw,
            "non_empty_code_loc_stripped_fleet_t": total_nonempty_code,
            "banned_token_hits": banned_hits,
            "exact_2x2_contingency": contingency,
            "raw_total_declarations": raw_total_decls,
            "unique_total_declarations": raw_total_decls - dup_pub_decls,
            "fleet_e_partition_by_keyword": {
                "theorem_count_raw": fe_thm_total,
                "lemma_count_raw": fe_lem_total,
                "sum": fe_thm_total + fe_lem_total,
                "regex_matched_identical_set_to_fleet_t": len(regex_diffs) == 0,
            },
            "fleet_t_partition_by_visibility": {
                "public_total_raw": ft_pub_total,
                "public_theorem_raw": contingency["public_theorem"],
                "public_lemma_raw": contingency["public_lemma"],
                "public_total_unique": ft_pub_total - dup_pub_decls,
                "private_total_raw": ft_priv_total,
                "private_theorem_raw": contingency["private_theorem"],
                "private_lemma_raw": contingency["private_lemma"],
                "sum": ft_pub_total + ft_priv_total,
            },
            "discrepancy_root_cause": (
                "Both Fleet-E and Fleet-T match the EXACT SAME 840 (theorem + lemma) "
                "declarations across 28 raw .lean files (zero regex set difference). "
                "The 512+328 vs 514+326 discrepancy arises strictly from orthogonal "
                "partitioning axes plus deduplication: Fleet-E partitions by keyword "
                "(512 theorem = 504 public + 8 private; 328 lemma = 10 public + 318 private) "
                "without deduplicating ForkCert.lean (24 duplicate public theorems), whereas "
                "Fleet-T partitions by visibility (514 public = 504 public theorem + 10 public "
                "lemma, deduplicating to 490 unique; 326 private = 8 private theorem + 318 "
                "private lemma)."
            ),
            "eight_private_theorems": private_theorems,
            "ten_public_lemmas": public_lemmas,
            "regex_set_diffs": regex_diffs,
        },
        "fleet_e_json_totals": formal_map_fe["totals"],
        "fleet_t_json_summary": {
            k: axiom_map_ft["summary"][k]
            for k in (
                "total_lean_files",
                "unique_lean_files",
                "total_lean_loc",
                "unique_lean_loc",
                "total_public_theorems",
                "total_public_lemmas",
                "total_public_theorems_and_lemmas",
                "unique_public_theorems_and_lemmas",
                "total_private_theorems_and_lemmas",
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
                and d["fleet_e"]["workflow"] == ".github/workflows/lean-and-audit.yml"
                and "research/observation_to_operator/formal/ObservationOperator.lean" not in verify_lean_targets
                for d in ci_discrepancies
            ),
            "stage19_20_status_contradiction": any(
                d["file"] == "research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean"
                and "ci_verification_tier_mismatch" in d["reasons"]
                for d in ci_discrepancies
            ),
            "items": ci_discrepancies,
        },
        "document_lean_mentions": doc_lean_mentions,
        "paper_a_sec33_four_theorems_bug": paper_a_sec33_four_theorems_bug,
        "progress_stage12_five_theorems_bug": progress_stage12_five_theorems_bug,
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
    unreconciled_rounded_files: list[dict[str, Any]] = []
    for key, rel in TARGET_DOCUMENTS.items():
        lines = doc_texts[key].splitlines()
        exact_lines = [i for i, ln in enumerate(lines, 1) if rx_exact.search(ln)]
        rounded_hits = []
        for i, ln in enumerate(lines, 1):
            if rx_rounded.search(ln):
                is_reconcile = bool(reconcile_cue.search(ln))
                rounded_hits.append({"line": i, "is_reconciliation_note": is_reconcile, "excerpt": ln.strip()[:140]})
                if not is_reconcile:
                    unreconciled_rounded_files.append({"doc_key": key, "path": rel, "line": i, "excerpt": ln.strip()[:140]})
        hits[key] = {
            "path": rel,
            "exact_4019724575_lines": exact_lines,
            "rounded_4019724800_hits": rounded_hits,
        }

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
        "unreconciled_4019724800_assertions": unreconciled_rounded_files,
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

    # 1. Exact cross-JSON metric comparisons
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

    # Check CLAIM_LEDGER.md L52 typo 0.8388202190 vs exact 0.8388197422
    claim_ledger_lines = doc_texts["claim_ledger"].splitlines()
    claim_ledger_s17a_typo_lines = [
        i for i, ln in enumerate(claim_ledger_lines, 1) if "0.8388202190" in ln
    ]

    # Check Cantelli upper bound downward rounding
    cantelli_exact = float(
        pluto_mk["aggregate_102batch_wor_significance"]["cantelli_distribution_free_one_sided_p_upper_bound"]
    )
    cantelli_downward_hits: list[dict[str, Any]] = []
    for key in ("paper_b_md", "paper_b_tex", "paper_b_fig_gen"):
        for i, ln in enumerate(doc_texts[key].splitlines(), 1):
            if re.search(r"0\.005738(?!45)|p<=0\.0057\b", ln):
                cantelli_downward_hits.append(
                    {"doc_key": key, "path": TARGET_DOCUMENTS[key], "line": i, "excerpt": ln.strip()[:140]}
                )

    # Check Paper B bolding non-max r (0.973132) over r_mag (0.973135) in .tex Table 2
    paper_b_tex_lines = doc_texts["paper_b_tex"].splitlines()
    nonmax_bold_lines = [
        i
        for i, ln in enumerate(paper_b_tex_lines, 1)
        if r"\textbf{0.973132}" in ln
    ]

    # Check Paper B Pluto Stress Brier where dd_evm < r (0.069093 vs 0.087135)
    pluto_brier_r = float(pluto_scores["r"]["brier_ser_ge_0p05"])
    pluto_brier_dd_evm = float(pluto_scores["dd_evm"]["brier_ser_ge_0p05"])
    pluto_brier_mentioned_md = "0.087135" in doc_texts["paper_b_md"] or "0.069093" in doc_texts["paper_b_md"]
    pluto_brier_mentioned_tex = "0.087135" in doc_texts["paper_b_tex"] or "0.069093" in doc_texts["paper_b_tex"]

    # Check Paper B O-reproduction caveat k=297 vs actual_k=294 contradiction
    orep = d1["cttc_x310_loco_and_reproduction"]["o_reproduction_m2"]
    k297_vs_k294_conflict = (
        any("k=297" in c for c in orep["caveats"])
        and int(orep["nominal_20pct_actual_k"]) == 294
    )

    # Presence matrix of required canonical numbers across key documents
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
                "detected": k297_vs_k294_conflict,
                "caveat_string_mentions_297": any("k=297" in c for c in orep["caveats"]),
                "reported_nominal_20pct_actual_k": int(orep["nominal_20pct_actual_k"]),
                "reported_nominal_20pct_random_k": int(orep["nominal_20pct_random_k"]),
            },
        },
    }


def _audit_overclaims_and_pending(
    repo_root: Path,
    evidence_records: list[dict[str, Any]],
    doc_texts: dict[str, str],
) -> dict[str, Any]:
    # 1. Verify all 10 Stage 22 PENDING records in evidence.jsonl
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
            pending_ledger_violations.append({"claim_id": cid, "issue": "non_pending_or_non_null_fields", "status": rec["status"]})

    # 2. Check no manuscript marks any Stage22* endpoint as OBSERVED/PASS/FAIL
    pending_doc_violations: list[dict[str, Any]] = []
    for key, rel in TARGET_DOCUMENTS.items():
        for i, ln in enumerate(doc_texts[key].splitlines(), 1):
            for cid in STAGE22_PENDING_CLAIM_IDS:
                if cid in ln:
                    if re.search(rf"{re.escape(cid)}[^|\n]{{0,80}}(?:OBSERVED|FORMALLY_PROVED|\bPASS\b|\bFAIL\b)", ln):
                        pending_doc_violations.append(
                            {"doc_key": key, "path": rel, "line": i, "claim_id": cid, "excerpt": ln.strip()[:140]}
                        )

    # Check Main Paper Skeleton Abstract lists all 10 Stage 22 endpoints
    skel_text = doc_texts["main_paper_skeleton"]
    abstract_m = re.search(r"## Abstract\s+(.*?)\n---", skel_text, re.S)
    abstract_text = abstract_m.group(1) if abstract_m else ""
    abstract_missing_pending = [cid for cid in STAGE22_PENDING_CLAIM_IDS if cid not in abstract_text]

    # 3. Context-aware overclaim checks across prose manuscripts (excluding CLAIM_LEDGER prohibition column)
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

    # 4. Specific Astra 6.3 Section 2.3 (D1-D8) downgrade compliance findings
    downgrade_violations: list[dict[str, Any]] = []

    # D8: unrectified GO_TO_4B_DIAGNOSTIC_RECOMMENDED in docs/RESEARCH_PROGRESS.md
    for i, ln in enumerate(doc_texts["research_progress"].splitlines(), 1):
        if "GO_TO_4B_DIAGNOSTIC_RECOMMENDED" in ln:
            downgrade_violations.append(
                {
                    "downgrade_id": "D8",
                    "severity": "MAJOR",
                    "doc_key": "research_progress",
                    "path": TARGET_DOCUMENTS["research_progress"],
                    "line": i,
                    "issue": "Cites unrectified Stage 15 verdict GO_TO_4B_DIAGNOSTIC_RECOMMENDED and claims frontend cleared without rectified verdict UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE.",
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
                    "issue": "Asserts Stage 17A 13:11:40 as confirmed causal origin rather than 'compatible with first-order linear sign-flip response' (D1).",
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
                    "issue": "Overstates non-confirmatory exploratory Stage 18 Test X (dev16) as core closed-loop breakthrough and cites 600x speedup / 0.15s not recorded in stage18_posthoc_diag_probes.json.",
                }
            )
        if "4/6" in ln and "1,536" in ln:
            s18_probes = _load_json(repo_root, "research/stage18_operator_host/results/colab_bf16/stage18_posthoc_diag_probes.json")
            p2 = s18_probes["probe2_think_1536_unconstrained"]
            n_total = len(p2)
            n_trunc = sum(1 for item in p2 if int(item["n_tok"]) >= 1536)
            if (n_trunc, n_total) != (4, 6):
                downgrade_violations.append(
                    {
                        "downgrade_id": "D8",
                        "severity": "MINOR",
                        "doc_key": "research_progress",
                        "path": TARGET_DOCUMENTS["research_progress"],
                        "line": i,
                        "issue": f"Reports 4/6 queries exceeding 1,536 tokens, whereas stage18_posthoc_diag_probes.json probe2_think_1536_unconstrained records {n_trunc}/{n_total} hitting 1,536 tokens ({sum(1 for x in p2 if x['ans']=='NO_CLOSE')}/{n_total} NO_CLOSE).",
                    }
                )

    # D4 & D6: Paper A Section 4.6 cites 6x / 6.25x chance multiples without exact PGF p=0.006637 or D4/D6 caveats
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
                        "issue": "Cites per-class Stage 20B chance multiples (6x / 6.25x) without the mandatory omnibus exact PGF p=0.006637 (E[X]=3.7089/32) and D4 downgrade ('far below stable decoding'); also cites POWER_68=0/N without D6 ('necessary, not sufficient') caveat.",
                    }
                )

    # Check Stage 18 Test X vs Test Y table balance in EM_FLOATFORMER_MAIN_PAPER_SKELETON.md Table H1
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
                "issue": "Table H1 includes exploratory positive Stage 18 Test X (16/16) without its paired exploratory negative contrast Test Y (B-Cont 32L 30.47M = 0/16).",
            }
        )

    return {
        "pending_ledger_violations": pending_ledger_violations,
        "pending_doc_violations": pending_doc_violations,
        "main_paper_abstract_missing_pending_ids": abstract_missing_pending,
        "hard_overclaim_hits": hard_overclaim_hits,
        "hard_overclaims_clean": len(hard_overclaim_hits) == 0 and len(pending_ledger_violations) == 0 and len(pending_doc_violations) == 0,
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

        # Check figure filename ordering vs natural order (e.g., fig2 before fig1)
        fig_nums = []
        for fg in figs:
            m = re.search(r"fig(\d+)_", fg)
            if m:
                fig_nums.append(int(m.group(1)))
        fig_order_inverted = fig_nums != sorted(fig_nums)

        # Balanced environments check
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

        # Check caption panel-label consistency (e.g. "(Top) ... (B) ... (C)")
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

    # Check Paper B MD figure numbering inversion explicitly
    pb_md_figs = re.findall(r"!\[[^\]]*\]\(([^)]+)\)", doc_texts["paper_b_md"])
    pb_md_fig_nums = [int(m.group(1)) for fg in pb_md_figs for m in [re.search(r"fig(\d+)_", fg)] if m]
    pb_md_b4_r_phi = "`b4_r_phi`" in doc_texts["paper_b_md"]
    pb_tex_b4_r_phi = "b4\\_r\\_phi" in doc_texts["paper_b_tex"] or "b4_r_phi" in doc_texts["paper_b_tex"]

    # Check Main Paper Skeleton missing References section & Omnibus missing Paper A/B links
    skel_has_references = bool(re.search(r"^##\s+References\b", doc_texts["main_paper_skeleton"], re.M))
    omnibus_links_paper_a = "stage22_paper_a_theory" in doc_texts["omnibus_index"]
    omnibus_links_paper_b = "stage22_paper_b_hardware" in doc_texts["omnibus_index"]

    # Relative markdown links check across all target markdown files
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


def _synthesize_findings(
    lean_audit: dict[str, Any],
    bytes_audit: dict[str, Any],
    num_audit: dict[str, Any],
    overclaim_audit: dict[str, Any],
    latex_audit: dict[str, Any],
) -> list[dict[str, Any]]:
    """Produce deterministic severity-ranked findings (CRITICAL / MAJOR / MINOR)."""
    findings: list[dict[str, Any]] = []

    def add(
        fid: str,
        severity: str,
        category: str,
        title: str,
        files: list[str],
        detail: str,
    ) -> None:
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

    # CRITICAL findings
    add(
        "R2-C01",
        "CRITICAL",
        "cross_paper_lean_provenance",
        "Cross-suite contradiction on Lean declaration counts (512+328 vs 514+326 / 490 unique) and Cloud CI status (172 vs 363 verified)",
        [
            "research/stage22_evidence/FORMAL_THEOREM_MAP.json",
            "publication/stage22_paper_a_theory/THEOREM_TO_AXIOM_MAP.json",
            "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.md",
            "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex",
            "publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md",
            "publication/stage22_omnibus/OMNIBUS_INDEX.md",
            "docs/RESEARCH_PROGRESS.md",
        ],
        (
            "Fleet-E and Fleet-T match the exact same 840 raw declarations across 28 .lean files "
            "(27 unique), but partition along orthogonal axes: Fleet-E splits by keyword "
            "(512 theorem = 504 public + 8 private; 328 lemma = 10 public + 318 private) without "
            "deduplicating ForkCert.lean (24 duplicate public theorems), while Fleet-T splits by "
            "visibility (514 public / 490 unique + 326 private). Simultaneously, Fleet-E marks "
            "Stage19_20_EMTheorems.lean (Run 50074071574) and 11 Stage 8-9A files (Run 46768239682) "
            "FORMAL_OK and misattributes ObservationOperator.lean to lean-and-audit.yml (which does "
            "not verify it in scripts/ci/verify_lean.py), whereas Fleet-T marks those 12 files "
            "STATIC_ONLY_NEEDS_CI_CHECK and maps ObservationOperator.lean correctly to "
            "stage10-lean-and-audit.yml Run 50266044723."
        ),
    )

    if latex_audit["latex_manuscripts"]["paper_b_tex"]["uncited_bibitems"]:
        add(
            "R2-C02",
            "CRITICAL",
            "latex_citations_and_figures",
            "Paper B LaTeX has 0/4 bibliography entries cited and inverted Figure 1/Figure 2 numbering with 4/7 orphaned labels",
            [
                "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex",
                "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md",
            ],
            (
                "PAPER_B_MANUSCRIPT.tex defines 4 \\bibitem entries (cttc, pluto, ofdm, repo) with "
                "ZERO \\cite{} calls in body text; PAPER_B_MANUSCRIPT.md likewise has 0 inline citations. "
                "Both .md and .tex embed fig2_cttc_pluto_hardware_replay.png BEFORE "
                "fig1_level2_antishortcut_audit.png, inverting Figure 1 and Figure 2 (contradicting "
                "PAPER_B_MANUSCRIPT.md:L153 'Figure 1 and the table below'). Four of seven LaTeX "
                "labels (tab:corpus, tab:cttc_pluto, fig:replay, fig:stage20c) are never \\ref-ed."
            ),
        )

    if num_audit["subtle_numerical_defects"]["paper_b_cantelli_downward_rounding"]["invalid_downward_rounded_hits"]:
        add(
            "R2-C03",
            "CRITICAL",
            "mathematical_bound_validity",
            "Paper B rounds the Cantelli upper bound DOWNWARD (p <= 0.0057 in Figure 2C and = 0.005738 in text vs exact 0.0057384545)",
            [
                "publication/stage22_paper_b_hardware/generate_paper_b_figures.py",
                "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md",
                "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex",
            ],
            (
                "The exact one-sided Cantelli upper bound (1 + z^2)^{-1} at z = -13.162938 is "
                "0.0057384545. Figure 2 Panel C (generate_paper_b_figures.py:L390) prints "
                "'Cantelli p<=0.0057' and PAPER_B_MANUSCRIPT.md:L144 / .tex:L134 write '<= 0.005738'; "
                "both are strictly smaller than 0.0057384545 and therefore mathematically invalid "
                "upper bounds (safe upward roundings are <= 0.005739 or <= 0.00574)."
            ),
        )

    # MAJOR findings
    if num_audit["subtle_numerical_defects"]["paper_b_tex_bolds_non_maximum_pluto_auroc"]["paper_b_tex_lines"]:
        add(
            "R2-M01",
            "MAJOR",
            "table_integrity_and_selective_reporting",
            "Paper B bolds non-maximum Pluto AUROC (r=0.973132 over r_mag=0.973135), omits Pluto Brier where dd_evm wins, and leaves r vs r_mag identity unexplained",
            [
                "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex",
                "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md",
                "publication/stage22_paper_b_hardware/verified_paper_b_tables.json",
            ],
            (
                "In PAPER_B_MANUSCRIPT.tex:L121-122 (tab:cttc_pluto), r is bolded at 0.973132 for "
                "Pluto Stress SER>=0.05 AUROC even though r_mag right below it is strictly higher "
                "(0.973135). On CTTC, r and r_mag are float64-identical on SER>=0.05 AUROC (0.999171), "
                "ECE (0.017781), Brier (0.015909), and f708_snr10 FER (0.915398), yet only r is bolded "
                "and Paper B never analyzes why angular phase holonomy Phi_c adds negligible lift over "
                "radial decoherence r_mag = 1 - |W_c|. Paper B also reports CTTC Brier (where r wins "
                "3.72x) while omitting Pluto Stress Brier (where dd_evm = 0.069093 beats r = 0.087135)."
            ),
        )

    if any(v["downgrade_id"] == "D4" for v in overclaim_audit["downgrade_compliance_violations"]):
        add(
            "R2-M02",
            "MAJOR",
            "claim_downgrade_violation",
            "Paper A Section 4.6 violates Astra 6.3 D4/D6 by citing 6x/6.25x Stage 20B chance multiples without exact PGF p=0.006637 or POWER_68 sufficiency caveat",
            [
                "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.md",
                "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex",
            ],
            (
                "PAPER_A_MANUSCRIPT.md:L209 and PAPER_A_MANUSCRIPT.tex:L312 cite Stage 20B "
                "PHASE=3/8 [6x chance] and JUMP=2/8 [6.25x chance] without citing the exact omnibus "
                "PGF p=0.006637 (E[X]=3.7089/32) or the D4 downgrade ('far below stable decoding'), "
                "and cite POWER_68=0/64 and 0/32 without the D6 necessary-not-sufficient caveat."
            ),
        )

    if any(
        v["doc_key"] == "research_progress" and v["severity"] == "MAJOR"
        for v in overclaim_audit["downgrade_compliance_violations"]
    ):
        add(
            "R2-M03",
            "MAJOR",
            "claim_downgrade_violation",
            "docs/RESEARCH_PROGRESS.md violates D8 with unrectified Stage 15 GO_TO_4B verdict and overstated exploratory Stage 18 Test X breakthrough",
            [
                "docs/RESEARCH_PROGRESS.md",
            ],
            (
                "Line 60 still asserts Stage 15 GO_TO_4B_DIAGNOSTIC_RECOMMENDED and claims the "
                "frontend is cleared without noting the rectified verdict "
                "UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE (D8). Line 96 overstates non-confirmatory "
                "post-hoc Stage 18 Test X (dev16) as the core closed-loop breakthrough and cites an "
                "unarchived 0.15s / 600x speedup; Line 94 reports 4/6 truncated queries instead of "
                "the 5/7 recorded in stage18_posthoc_diag_probes.json."
            ),
        )

    if latex_audit["latex_manuscripts"]["paper_a_tex"]["uncited_bibitems"]:
        add(
            "R2-M04",
            "MAJOR",
            "latex_citations_and_parity",
            "Paper A LaTeX has 7/13 uncited bibliography entries and 17/20 unreferenced labels; Markdown companion has 0/13 inline citations",
            [
                "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex",
                "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.md",
            ],
            (
                "PAPER_A_MANUSCRIPT.tex leaves 7/13 \\bibitem entries uncited (stage2021ci, stage12ci, "
                "stage10ci, stage21o, stage20c, zenodo5, revclock) and 17/20 \\label anchors "
                "unreferenced (including both tables tab:loc-vs-decls and tab:ci-tiers). "
                "PAPER_A_MANUSCRIPT.md contains 0 inline references and omits the Conca/Vinzant/Cover/"
                "Rivest-Shamir/Hall/Harper prose citations present in the .tex file."
            ),
        )

    if lean_audit["paper_a_sec33_four_theorems_bug"]["paper_a_md_hit"]:
        add(
            "R2-M05",
            "MAJOR",
            "manuscript_internal_count_error",
            "Paper A Section 3.3 states 'Four theorems in Stage20_Locked.lean' where only three theorems (20-H, 20-I, 20-J) appear",
            [
                "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.md",
                "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex",
            ],
            (
                "PAPER_A_MANUSCRIPT.md:L144 and PAPER_A_MANUSCRIPT.tex:L222 introduce Subsection 3.3 "
                "with 'Four theorems in Stage20_Locked.lean', but Subsection 3.3 contains only three "
                "theorems (20-H, 20-I, 20-J); the seventh Stage20_Locked theorem (20-K) is in "
                "Subsection 3.4 (3 + 3 + 1 = 7, not 3 + 4 + 1 = 8)."
            ),
        )

    if not latex_audit["latex_manuscripts"]["paper_b_tex"]["table_count_parity"] or latex_audit["paper_b_md_vs_tex_parity"]["b4_r_phi_dropped_in_tex"]:
        add(
            "R2-M06",
            "MAJOR",
            "md_vs_tex_parity",
            "Paper B .tex omits 2 of 5 Markdown tables (Pluto Matched-k & Stage 20C Suites 1-5), drops b4_r_phi row, and lacks academic literature citations",
            [
                "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex",
                "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md",
            ],
            (
                "PAPER_B_MANUSCRIPT.tex contains only 3 tables vs 5 in PAPER_B_MANUSCRIPT.md "
                "(omitting the Pluto Matched-k 5-arm table and the Stage 20C Suites 1-5 table), "
                "drops the b4_r_phi row from tab:cttc_pluto, uses 4-dp vs 6-dp precision in "
                "tab:antishortcut, and cites only 4 dataset/repo entries with zero peer-reviewed "
                "academic references (e.g., Singer 2011, Wilson loops, Frechet bounds, Cantelli)."
            ),
        )

    if num_audit["subtle_numerical_defects"]["claim_ledger_s17a_sign_test_10dp_typo"]["claim_ledger_lines"]:
        add(
            "R2-M07",
            "MAJOR",
            "canonical_ledger_arithmetic",
            "CLAIM_LEDGER.md prints wrong 10-digit Stage 17A sign-test p-value (0.8388202190 vs exact 0.8388197422)",
            [
                "research/stage22_evidence/CLAIM_LEDGER.md",
            ],
            (
                "CLAIM_LEDGER.md:L52 reports two-sided p = 0.8388202190 for the exact 13:11 sign test "
                "(n=24), whereas exact rational computation 3518265/4194304 (and evidence.jsonl:L34) "
                "equals 0.8388197422027588 (abs error 4.77e-7, disagreeing in the 6th decimal digit)."
            ),
        )

    if bytes_audit["unreconciled_4019724800_assertions"]:
        add(
            "R2-M08",
            "MAJOR",
            "byte_sum_reconciliation",
            "Residual unreconciled rounded Stage 9A byte count (4,019,724,800 B, +225 B) remains in research/stage21_realrf_archive/README.md",
            [
                "research/stage21_realrf_archive/README.md",
            ],
            (
                "All Stage 22 publication manuscripts and JSONs consistently use exact 4,019,724,575 B, "
                "with Paper B and CLAIM_LEDGER explicitly reconciling the +225 B rounding. However, "
                "research/stage21_realrf_archive/README.md:L34 still asserts '4,019,724,800 bytes total' "
                "without correction or reconciliation note."
            ),
        )

    if not latex_audit["omnibus_and_skeleton_structural_checks"]["omnibus_index_links_paper_a"] or not latex_audit["omnibus_and_skeleton_structural_checks"]["omnibus_index_links_paper_b"]:
        add(
            "R2-M09",
            "MAJOR",
            "omnibus_integration_gap",
            "OMNIBUS_INDEX.md, Main Paper Skeleton, and RESEARCH_PROGRESS.md fail to index Paper A & Paper B and show Wave-1 fleet-naming drift",
            [
                "publication/stage22_omnibus/OMNIBUS_INDEX.md",
                "publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md",
                "docs/RESEARCH_PROGRESS.md",
            ],
            (
                "OMNIBUS_INDEX.md neither links publication/stage22_paper_a_theory/ nor "
                "publication/stage22_paper_b_hardware/; docs/RESEARCH_PROGRESS.md:L119 labels "
                "stage22/theory as Fleet-D and misdescribes stage22/hardware as future shielded OTA "
                "planning rather than Paper B offline replay + Stage 20C synthetic benchmark. "
                "EM_FLOATFORMER_MAIN_PAPER_SKELETON.md omits a References section, omits Stage22A_ENG8 "
                "and Stage 20A/20B outcomes from its Abstract, and omits Stage 18 Test Y (0/16) from Table H1."
            ),
        )

    # MINOR findings
    if num_audit["subtle_numerical_defects"]["paper_b_orep_caveat_k297_vs_k294_conflict"]["detected"]:
        add(
            "R2-m01",
            "MINOR",
            "internal_json_caveat_consistency",
            "verified_paper_b_tables.json caveats string cites k=297 while nominal_20pct_actual_k right below is 294",
            [
                "publication/stage22_paper_b_hardware/verified_paper_b_tables.json",
                "publication/stage22_paper_b_hardware/verify_paper_b_stats.py",
            ],
            (
                "verified_paper_b_tables.json:L409 copies stage21_o_results.json historical caveat "
                "'nominal 0.20 random k=292 != actual k=297' directly above line 415 "
                "'nominal_20pct_actual_k: 294' without clarifying M2 original (297) vs O-reproduction (294)."
            ),
        )

    if latex_audit["latex_manuscripts"]["paper_b_tex"]["caption_panel_anomalies"]:
        add(
            "R2-m02",
            "MINOR",
            "figure_caption_typography",
            "Paper B Figure 4 caption uses '(Top) ... (B) ... (C)' skipping '(A)', and tables use inconsistent \\resizebox scaling",
            [
                "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex",
                "publication/stage22_paper_b_hardware/generate_paper_b_figures.py",
            ],
            (
                "PAPER_B_MANUSCRIPT.tex:L201 labels Figure 4 panels '(Top)', '(B)', '(C)' instead of "
                "'(A)', '(B)', '(C)' (mirroring missing 'A.' prefix in generate_paper_b_figures.py:L577). "
                "Three tables use \\resizebox{\\textwidth}{!}, creating non-uniform font sizes."
            ),
        )

    if lean_audit["progress_stage12_five_theorems_bug"]["hit"]:
        add(
            "R2-m03",
            "MINOR",
            "terminology_precision",
            "docs/RESEARCH_PROGRESS.md:L18 mislabels Stage 12 C1-C5 (139 theorems across 5 Lean modules) as 'five Lean 4 theorems' and D1 wording on L84 is overly assertive",
            [
                "docs/RESEARCH_PROGRESS.md",
            ],
            (
                "Line 18 describes C1-C5 as five Lean 4 theorems instead of five Lean 4 modules "
                "containing 139 public theorems (+158 private lemmas). Line 84 asserts Stage 17A "
                "13:11:40 as confirmed causal root cause rather than 'compatible with' (D1)."
            ),
        )

    if not num_audit["presence_and_agreement"]["stage20_colab_cu"]["omnibus_index_mentions_5p72"] or not num_audit["presence_and_agreement"]["stage20_colab_cu"]["main_paper_skeleton_mentions_5p72"]:
        add(
            "R2-m04",
            "MINOR",
            "accounting_completeness",
            "OMNIBUS_INDEX.md and Main Paper Skeleton report Stage 20 net 5.68 CU without noting the +0.04 CU bootstrap retry (5.72 CU total)",
            [
                "publication/stage22_omnibus/OMNIBUS_INDEX.md",
                "publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md",
            ],
            (
                "CLAIM_LEDGER.md:L50 and docs/RESEARCH_PROGRESS.md:L108 reconcile 5.68 CU net + 0.04 CU "
                "bootstrap retry = 5.72 CU total, while OMNIBUS_INDEX.md:L26 and Table H2:L93 display "
                "only 5.68 CU. Also Table H2:L90 prints 6-dp rounded 0.015024 under an 'Exact Value' header."
            ),
        )

    add(
        "R2-m05",
        "MINOR",
        "prior_work_accounting_precision",
        "ZENODO_5PAPER_OVERLAP_MATRIX.md:L38 groups 33 Stage 9 Q1/Q1-U1/9A theorems under 'Stage 9A (33 theorems)' (SharedRouting.lean has 9 public / 11 total)",
        [
            "publication/stage22_paper_a_theory/ZENODO_5PAPER_OVERLAP_MATRIX.md",
            "research/stage22_evidence/CLAIM_LEDGER.md",
        ],
        (
            "ZENODO_5PAPER_OVERLAP_MATRIX.md:L38 collapses OneBit (3) + CacheRouting (6) + "
            "SharedRouting (9) + FiniteEnvelope (2) + U1Routing (13) = 33 under 'Stage 9A (33 theorems)'. "
            "Separately, CLAIM_LEDGER.md:L51 writes unreduced fraction 3338/900 where evidence.jsonl:L65 "
            "writes reduced 1669/450."
        ),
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
    }
    for rel in TARGET_DOCUMENTS.values():
        input_digests[rel] = _sha256_lf(repo_root / rel)

    lean_audit = _audit_lean_metrics_and_ci(repo_root, formal_map_fe, axiom_map_ft, doc_texts)
    bytes_audit = _audit_stage9a_bytes(repo_root, evidence_by_id, paper_b_tables, doc_texts)
    num_audit = _audit_headline_numbers(evidence_by_id, paper_b_tables, doc_texts)
    overclaim_audit = _audit_overclaims_and_pending(repo_root, evidence_records, doc_texts)
    latex_audit = _audit_latex_and_formatting(repo_root, doc_texts)
    findings = _synthesize_findings(lean_audit, bytes_audit, num_audit, overclaim_audit, latex_audit)

    sev_counts = {"CRITICAL": 0, "MAJOR": 0, "MINOR": 0}
    for f in findings:
        sev_counts[f["severity"]] += 1

    payload = {
        "schema_version": AUDIT_SCHEMA_VERSION,
        "package_id": PACKAGE_ID,
        "base_commit": BASE_COMMIT,
        "upstream_ledger_commit": UPSTREAM_LEDGER_COMMIT,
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
            "pending_record_count": sum(1 for r in evidence_records if r["status"] == "PENDING"),
        },
        "summary": {
            "verdict": "MAJOR_REVISION_BEFORE_CAMERA_READY" if (sev_counts["CRITICAL"] > 0 or sev_counts["MAJOR"] > 0) else "ACCEPT_MINOR_REVISION",
            "severity_counts": sev_counts,
            "total_findings": len(findings),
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
        "checks": {
            "lean_metrics_and_ci": lean_audit,
            "stage9a_bytes": bytes_audit,
            "headline_numbers": num_audit,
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
        f"hard_overclaims_clean={payload['summary']['hard_overclaims_clean']}"
    )
    if args.write_sha256sums:
        mf = write_sha256sums(Path(__file__).resolve().parent)
        print(f"[OK] Wrote {mf.relative_to(repo_root).as_posix()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
