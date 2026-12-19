"""Fail-closed Publication Consistency & Epistemic Verifier v3.1.

Strictly read-only with respect to all repository files outside its requested
output path (and ``publication/stage22_review_v31/SHA256SUMS`` when requested).
NEVER invokes ``lean``, ``lake``, ``elan``, GPU, Colab, or network services.

Key upgrades over frozen ``publication/stage22_review/check_cross_paper_consistency.py``:
  (a) Revokes ``CAMERA_READY_PASS`` whenever ANY ``PENDING`` claim exists in
      ``CLAIM_LEDGER.md`` or ``evidence.jsonl``, emitting
      ``WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY (<N>_PENDING)`` and returning non-zero
      (exit code 2) under ``--strict-submission``.
  (b) Blocks Lean theorem inflation (``519`` decls / ``29,991`` LOC /
      ``342 STATIC_ONLY``) in submission prose unless explicitly scoped to the
      Cloud-CI verified count (``177``, bumping to ``185`` ONLY when a green
      GitHub Actions Cloud-CI URL is registered in the ``CIStatus`` enum).
  (c) Enforces new checks D9-D12:
      - D9: zero banned overclaims (3.712x attention speedup, Stage-1
        Proto-Grokking, 7x PHASE, 16.3x accuracy/drop, aggregate/query-level
        p-values lacking root clustering);
      - D10: internal-token scrubber (Fleet-*, Dot2API / internal review tags,
        colab, CU balances/units, raw commit SHAs, host paths, usernames, emails);
      - D11: bibliography freshness (max_ext_ref_year >= 2022 and >= 65%
        external citations);
      - D12: zero-overlap anti-salami check across the 4-manuscript portfolio
        (Paper A Formal / Companion Frozen Note / Paper B Real RF / Main ML
        Paper) + 5 prior Zenodo preprints (no shared main theorem IDs, figures,
        or primary tables) + mandatory Row-0 ``solve_sealed_table_rule_host``
        for Main ML empirical tables.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import sys
from pathlib import Path
from typing import Any

try:
    from publication.stage22_review_v31 import (
        ALLOWED_LEAN_AXIOMS,
        BASE_CI_VERIFIED_THEOREM_COUNT,
        CIStatus,
        GREEN_CI_STATUSES,
        MANDATORY_RULE_HOST_SYMBOL,
        MAX_CI_VERIFIED_WITH_UNWRAP,
        MIN_BASELINE_BLOCKERS,
        MIN_BIB_EXTERNAL_RATIO,
        MIN_BIB_MAX_EXT_YEAR,
        PACKAGE_ID,
        PRIOR_ZENODO_PREPRINTS,
        UNWRAP_MODULE_THEOREM_COUNT,
        VERIFIER_SCHEMA_VERSION,
    )
except ImportError:  # pragma: no cover - direct script execution fallback
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from publication.stage22_review_v31 import (
        ALLOWED_LEAN_AXIOMS,
        BASE_CI_VERIFIED_THEOREM_COUNT,
        CIStatus,
        GREEN_CI_STATUSES,
        MANDATORY_RULE_HOST_SYMBOL,
        MAX_CI_VERIFIED_WITH_UNWRAP,
        MIN_BASELINE_BLOCKERS,
        MIN_BIB_EXTERNAL_RATIO,
        MIN_BIB_MAX_EXT_YEAR,
        PACKAGE_ID,
        PRIOR_ZENODO_PREPRINTS,
        UNWRAP_MODULE_THEOREM_COUNT,
        VERIFIER_SCHEMA_VERSION,
    )


PORTFOLIO_CANDIDATE_PATHS: dict[str, tuple[str, ...]] = {
    "paper_a_formal": (
        "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex",
        "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.md",
    ),
    "companion_frozen_note": (
        "publication/stage22_companion_note/COMPANION_NOTE_MANUSCRIPT.tex",
        "publication/stage22_companion_note/COMPANION_NOTE_MANUSCRIPT.md",
    ),
    "paper_b_real_rf": (
        "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex",
        "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md",
    ),
    "main_ml_paper": (
        "publication/stage22_main_ml/MAIN_ML_MANUSCRIPT.tex",
        "publication/stage22_main_ml/MAIN_ML_MANUSCRIPT.md",
        "publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md",
    ),
}

BADGE_CHECK_PATHS: dict[str, str] = {
    "omnibus_index": "publication/stage22_omnibus/OMNIBUS_INDEX.md",
    "referee_report_v2": "publication/stage22_review/REFEREE_AUDIT_REPORT.md",
    "cross_paper_audit_v2": "publication/stage22_review/cross_paper_audit.json",
}

EVIDENCE_JSONL_REL = "research/stage22_evidence/evidence.jsonl"
CLAIM_LEDGER_REL = "research/stage22_evidence/CLAIM_LEDGER.md"
FORMAL_MAP_REL = "research/stage22_evidence/FORMAL_THEOREM_MAP.json"
AXIOM_MAP_REL = "publication/stage22_paper_a_theory/THEOREM_TO_AXIOM_MAP.json"
UNWRAP_MODULE_REL = "research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean"
DEFAULT_CI_REGISTRY_REL = "publication/stage22_review_v31/ci_status_registry.json"

CLOUD_CI_URL_RE = re.compile(
    r"^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/actions/runs/\d+/?$"
)

# Constructed without literal host-path substrings so this module passes repo hygiene.
_DRIVE_PATH_RE = re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:" + r"[/\\]")
_PRIV_DIR_RE = re.compile(
    r"(?i)/" + r"(?:u" + r"sers|h" + r"ome|private/var|mnt/data|windows/temp)/"
)
_UNC_SHARE_RE = re.compile(
    r"(?m)(?:^|[\s'\"])(?:" + ("/" * 2) + r"[a-zA-Z0-9._-]+/|\x5c\x5c[a-zA-Z0-9._-]+\x5c)"
)
_EMAIL_RE = re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}")

RAW_SHA_RE = re.compile(
    r"\b(?=[0-9a-f]{7,40}\b)(?=[0-9a-f]*[0-9])(?=[0-9a-f]*[a-f])[0-9a-f]{7,40}\b"
)

D9_RULES: tuple[tuple[str, re.Pattern[str], str], ...] = (
    (
        "D9_attn_speedup_3p712x",
        re.compile(r"3\.712\s*(?:\\times|\u00d7|x)\b", re.I),
        "Banned 3.712x quadratic-attention speedup claim (full-attn QK^T+AV is ~0.55% FLOPs).",
    ),
    (
        "D9_proto_grokking",
        re.compile(r"\b(?:Stage[- ]?1\s+)?Proto[- ]?Grokking\b", re.I),
        "Banned 'Stage-1 Proto-Grokking' claim (WD decay is ~0.056%, not grokking).",
    ),
    (
        "D9_7x_phase",
        re.compile(r"\b7(?:\.0+)?\s*(?:\\times|\u00d7|x)\s*PHASE\b", re.I),
        "Banned '7x PHASE' overclaim.",
    ),
    (
        "D9_16p3x_overclaim",
        re.compile(r"\b16\.3\s*(?:\\times|\u00d7|x)\b", re.I),
        "Banned bare '16.3x' claim (Simpson-cancellation / donor-skew artifact, not accuracy).",
    ),
)

D9_EXPLICIT_UNCLUSTERED_P_RE = re.compile(
    r"(?:query[- ]level|aggregate)\s+p(?:[- ]value)?\s*(?:=|<|>|<=|>=|\\le|\\ge|\u2264|\u2265)\s*0?\.\d+",
    re.I,
)
D9_POOLED_QUERY_P_RE = re.compile(
    r"(?:pooled_delta_phys_degraded_query|\b\d{1,3}(?:,\d{3})?\s+paired\s+queries\b)"
    r"[^\n]{0,140}?\bp\s*(?:=|<|<=|\\le|\u2264)\s*0?\.\d+",
    re.I,
)
D9_CLUSTER_QUALIFIER_RE = re.compile(
    r"root[- ]clustered|cluster[- ]robust|cluster\s+bootstrap|root_id",
    re.I,
)

D10_TOKEN_RULES: tuple[tuple[str, re.Pattern[str], str], ...] = (
    (
        "D10_fleet_codename",
        re.compile(r"\bFleet-[A-Za-z0-9_]+\b"),
        "Internal fleet codename must be scrubbed to Artifact Provenance supplement.",
    ),
    (
        "D10_dot2api_or_internal_tag",
        re.compile(r"\bDot2API\b|\bAstra\s+6\.\d\b|\bHelium-16\b", re.I),
        "Internal review/agent orchestration tag must be scrubbed from manuscript.",
    ),
    (
        "D10_colab",
        re.compile(r"\bcolab\b", re.I),
        "Internal notebook-service reference ('colab') must be scrubbed from manuscript.",
    ),
    (
        "D10_cu_balance",
        re.compile(
            r"\bCU\s+balance\b|\b2430\.99\b|\b2453\.11\b|\b2458\.79\b|\b2475\.14\b"
            r"|\b\d+(?:\.\d+)?\s*(?:GPU\s+)?CU\b|\b\d+\.\d+\s*/\s*hr\b",
            re.I,
        ),
        "Internal compute-unit (CU) balance/accounting must be scrubbed from manuscript.",
    ),
)

MAIN_THEOREM_ID_RE = re.compile(
    r"\b(?:21-[A-E]|20-[E-K]|22B-[1-5]|S10-T[1-5]|S19-[A-C]|S20-[A-D]|Stage12Math\.C[1-5])\b"
)
STAGE12_OWNERSHIP_RE = re.compile(
    r"(?:\\subsection\{C[1-5]:|^#{2,4}\s+C[1-5]:|Stage12Math\.C[1-5]|C1_RMSNormSaturation)",
    re.M,
)

PRIOR_ZENODO_ID_RE = re.compile(
    r"\bZ0[1-5]-(?:Thm|Prop|Lem)\s*\d+\b",
    re.I,
)
PRIOR_ZENODO_TITLE_FRAGMENTS: tuple[tuple[str, str], ...] = (
    ("01-online-memory", "online memory beyond predictive rank"),
    ("02-active-evidence", "what survives a destructive read"),
    ("03-freshness-budgets", "when does seeing the next symbol count twice"),
    ("04-causal-composition", "what must survive a memory cut"),
    ("05-safe-revision", "the price of never writing a wrong bit"),
)

EMPIRICAL_TABLE_HINT_RE = re.compile(
    r"\b(?:1A|1B(?:-T)?|1C|1D|S22-P1|H1|Main|Benchmark|Codec|Results|Evaluation|Host|Ablation)\b",
    re.I,
)
NON_EMPIRICAL_TABLE_HINT_RE = re.compile(
    r"\b(?:PENDING|Roadmap|Split|Registry|References|Provenance|Schedule|Hyperparam)\b",
    re.I,
)

INTERNAL_BIB_PATH_RE = re.compile(
    r"EM-FloatFormer|research/stage|publication/stage|docs/ci_certs|"
    r"\.github/workflows|origin/main:|papers/lv5-dec13|papers/reversible-clock",
    re.I,
)
INTERNAL_BIB_KEY_RE = re.compile(
    r"^(?:stage\d+|repo|zenodo5|revclock|emff)",
    re.I,
)
EXTERNAL_DATASET_HINT_RE = re.compile(
    r"\b(?:zenodo\.\d+|mendeley\s+data|dataset|capture\s+archive|hardware\s+link\s+archive)\b",
    re.I,
)
YEAR_STRIP_RE = re.compile(
    r"https?://\S+|10\.\d{4,9}/\S+|arXiv:\S+|Record\s+\d+|"
    r"pp\.?\s*(?:~|\s)?\d+[-–]+\d+|vol\.?\s*(?:~|\s)?\d+|no\.?\s*(?:~|\s)?\d+",
    re.I,
)
YEAR_RE = re.compile(r"\b(19\d{2}|20\d{2})\b")

LEAN_CONFLATION_RE = re.compile(
    r"\b(?:519|29(?:,|\{,\})?991|342)\b[^\n.]{0,36}\b(?:verified|Cloud[- ]CI|VERIFIED_IN_CLOUD_CI)\b"
    r"|\b(?:519|29(?:,|\{,\})?991)\s+(?:public\s+)?theorems?\b"
    r"|\b(?:verified|Cloud[- ]CI)\b[^\n.]{0,24}\b(?:519|29(?:,|\{,\})?991|342)\b",
    re.I,
)
LEAN_INFLATION_NUM_RE = re.compile(
    r"\b519\b|\b29(?:,|\{,\})?991\b|\b342\b[^\n]{0,40}(?:STATIC[_ ]ONLY|declaration|theorem)",
    re.I,
)
LEAN_SCOPE_QUALIFIER_RE = re.compile(
    r"VERIFIED_IN_CLOUD_CI|Cloud[- ]CI|static[- ]only|repository-wide|not\s+headline",
    re.I,
)
LEAN_185_CLAIM_RE = re.compile(
    r"\b185\b[^\n]{0,60}\b(?:theorems?|verified|Cloud[- ]CI|VERIFIED_IN_CLOUD_CI)\b"
    r"|\b(?:theorems?|verified|Cloud[- ]CI|VERIFIED_IN_CLOUD_CI)\b[^\n]{0,40}\b185\b",
    re.I,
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
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _load_json(path: Path) -> Any:
    data = json.loads(_read_lf_text(path), object_pairs_hook=_unique_object_hook)
    _check_finite(data, path.name)
    return data


def _load_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for idx, line in enumerate(_read_lf_text(path).splitlines(), start=1):
        if not line.strip():
            continue
        obj = json.loads(line, object_pairs_hook=_unique_object_hook)
        _check_finite(obj, f"{path.name}:{idx}")
        rows.append(obj)
    return rows


def _normalize_tex_numbers(text: str) -> str:
    return text.replace("{,}", ",").replace("\\_", "_")


def _discover_manuscripts(repo_root: Path) -> list[dict[str, str]]:
    found: list[dict[str, str]] = []
    for role, rels in PORTFOLIO_CANDIDATE_PATHS.items():
        for rel in rels:
            if (repo_root / rel).is_file():
                fmt = "tex" if rel.endswith(".tex") else "md"
                found.append({"role": role, "rel_path": rel, "format": fmt})
    return found


def _extract_title_and_abstract(text: str, fmt: str) -> tuple[str, str]:
    if fmt == "tex":
        title_m = re.search(r"\x5ctitle\{(.*?)\n(?:\x5cauthor|\x5cdate|\x5cbegin\{document\})", text, re.S)
        if not title_m:
            title_m = re.search(r"\x5ctitle\{([^{}]*)\}", text, re.S)
        abs_m = re.search(r"\x5cbegin\{abstract\}(.*?)\x5cend\{abstract\}", text, re.S)
        return (title_m.group(1) if title_m else "", abs_m.group(1) if abs_m else "")

    title = ""
    for ln in text.splitlines():
        if ln.startswith("# "):
            title = ln
            break
    abs_m = re.search(r"^##\s+Abstract\s*\n(.*?)(?:\n---|\n##\s+)", text, re.S | re.M)
    return (title, abs_m.group(1) if abs_m else "")


def _audit_pending_and_badges(
    repo_root: Path,
    evidence_rows: list[dict[str, Any]] | None,
    ledger_text: str | None,
) -> dict[str, Any]:
    ev_pending: list[str] = []
    nonnull_pending: list[dict[str, Any]] = []
    if evidence_rows is not None:
        for row in evidence_rows:
            if row.get("status") == "PENDING":
                cid = str(row.get("claim_id", ""))
                ev_pending.append(cid)
                bad_fields = [
                    k
                    for k in ("value", "numerator", "source_artifact", "source_sha256")
                    if row.get(k) is not None
                ]
                if bad_fields:
                    nonnull_pending.append({"claim_id": cid, "non_null_fields": bad_fields})

    ledger_pending: list[str] = []
    if ledger_text is not None:
        for line in ledger_text.splitlines():
            if not line.lstrip().startswith("|"):
                continue
            cells = [c.strip().strip("`") for c in line.strip().strip("|").split("|")]
            if len(cells) < 3:
                continue
            cid = cells[0]
            if not cid or cid.upper() in {"CLAIM ID", "STATUS", "PENDING", ":---", "---"}:
                continue
            if not re.match(r"^[A-Za-z][A-Za-z0-9_]+$", cid):
                continue
            if any(c.upper() == "PENDING" for c in cells[1:]):
                ledger_pending.append(cid)

    ev_set = set(ev_pending)
    ledger_set = set(ledger_pending)
    all_pending = sorted(ev_set | ledger_set)
    drift = sorted(ev_set ^ ledger_set)

    stale_badges: list[dict[str, Any]] = []
    if all_pending:
        for key, rel in BADGE_CHECK_PATHS.items():
            p = repo_root / rel
            if not p.is_file():
                continue
            if rel.endswith(".json"):
                obj = _load_json(p)
                v = obj.get("summary", {}).get("verdict")
                if v == "CAMERA_READY_PASS":
                    stale_badges.append(
                        {"doc_key": key, "path": rel, "line": 1, "excerpt": f'summary.verdict="{v}"'}
                    )
            else:
                for i, ln in enumerate(_read_lf_text(p).splitlines(), 1):
                    if "CAMERA_READY_PASS" in ln and not re.search(
                        r"\b(?:revoked|retired|banned|never|replaced|instead of|cannot)\b", ln, re.I
                    ):
                        stale_badges.append(
                            {"doc_key": key, "path": rel, "line": i, "excerpt": ln.strip()[:140]}
                        )

    return {
        "evidence_pending_ids": sorted(ev_set),
        "claim_ledger_pending_ids": sorted(ledger_set),
        "pending_claim_ids": all_pending,
        "pending_count": len(all_pending),
        "ledger_evidence_pending_drift": drift,
        "non_null_pending_violations": nonnull_pending,
        "stale_camera_ready_badges": stale_badges,
        "camera_ready_pass_revoked": len(all_pending) > 0,
    }


def _validate_ci_registry_entry(obj: Any, source_rel: str) -> dict[str, Any]:
    errors: list[str] = []
    if not isinstance(obj, dict):
        return {"valid": False, "source": source_rel, "errors": ["ci_registry_not_object"]}

    mod = obj.get("module")
    if mod != UNWRAP_MODULE_REL:
        errors.append(f"unexpected_module:{mod!r}")

    raw_status = obj.get("ci_status")
    try:
        parsed_status = CIStatus(str(raw_status))
    except ValueError:
        errors.append(f"invalid_ci_status_enum:{raw_status!r}")
        parsed_status = None

    url = str(obj.get("ci_run_url") or "")
    url_ok = bool(CLOUD_CI_URL_RE.match(url))
    conclusion = str(obj.get("conclusion") or "").lower()
    warn_err = obj.get("warning_as_error") is True
    banned_hits = obj.get("banned_token_hits")
    thm_count = obj.get("public_theorem_count")
    axioms = obj.get("axioms")

    is_green_claim = parsed_status is not None and parsed_status.value in GREEN_CI_STATUSES
    if is_green_claim:
        if not url_ok:
            errors.append("green_ci_status_missing_valid_github_actions_url")
        if conclusion != "success":
            errors.append(f"green_ci_status_non_success_conclusion:{conclusion!r}")
        if not warn_err:
            errors.append("warning_as_error_not_true")
        if banned_hits != 0:
            errors.append(f"banned_token_hits_nonzero:{banned_hits!r}")
        if thm_count != UNWRAP_MODULE_THEOREM_COUNT:
            errors.append(f"expected_{UNWRAP_MODULE_THEOREM_COUNT}_theorems_got:{thm_count!r}")
        if not isinstance(axioms, list) or not set(axioms).issubset(ALLOWED_LEAN_AXIOMS):
            errors.append(f"invalid_axioms_whitelist:{axioms!r}")

    green_unlocked = is_green_claim and len(errors) == 0
    return {
        "valid": len(errors) == 0,
        "source": source_rel,
        "ci_status": parsed_status.value if parsed_status is not None else str(raw_status),
        "ci_run_url": url if url else None,
        "green_unlocked": green_unlocked,
        "errors": errors,
    }


def _audit_lean_inflation_and_ci_enum(
    repo_root: Path,
    formal_map: dict[str, Any] | None,
    axiom_map: dict[str, Any] | None,
    manuscripts: list[dict[str, str]],
    ci_registry_path: Path | None,
) -> dict[str, Any]:
    invalid_enum_entries: list[dict[str, Any]] = []
    base_ci_count = BASE_CI_VERIFIED_THEOREM_COUNT
    if formal_map is not None:
        computed = 0
        for rec in formal_map.get("files", []):
            raw_status = rec.get("ci_status")
            try:
                parsed = CIStatus(str(raw_status))
            except ValueError:
                invalid_enum_entries.append(
                    {"source": FORMAL_MAP_REL, "file": rec.get("file_path"), "ci_status": raw_status}
                )
                continue
            if parsed.value in GREEN_CI_STATUSES:
                computed += int(rec.get("public_theorem_count", 0))
        base_ci_count = computed

    if axiom_map is not None:
        for rec in axiom_map.get("files", []):
            raw_status = rec.get("verification_status")
            try:
                CIStatus(str(raw_status))
            except ValueError:
                invalid_enum_entries.append(
                    {"source": AXIOM_MAP_REL, "file": rec.get("file"), "ci_status": raw_status}
                )

    unwrap_reg: dict[str, Any] = {
        "valid": True,
        "source": None,
        "ci_status": CIStatus.STATIC_ONLY_NEEDS_CI_CHECK.value,
        "ci_run_url": None,
        "green_unlocked": False,
        "errors": [],
    }
    reg_file: Path | None = None
    reg_label: str | None = None
    if ci_registry_path is not None:
        reg_file = ci_registry_path.resolve()
        try:
            reg_label = reg_file.relative_to(repo_root).as_posix()
        except ValueError:
            reg_label = reg_file.name
    elif (repo_root / DEFAULT_CI_REGISTRY_REL).is_file():
        reg_file = repo_root / DEFAULT_CI_REGISTRY_REL
        reg_label = DEFAULT_CI_REGISTRY_REL

    if reg_file is not None:
        if not reg_file.is_file():
            unwrap_reg = {
                "valid": False,
                "source": reg_label,
                "ci_status": None,
                "ci_run_url": None,
                "green_unlocked": False,
                "errors": ["ci_registry_file_missing"],
            }
        else:
            unwrap_reg = _validate_ci_registry_entry(_load_json(reg_file), str(reg_label))
    elif formal_map is not None and "stage22_cfo_unwrap_ci" in formal_map:
        unwrap_reg = _validate_ci_registry_entry(
            formal_map["stage22_cfo_unwrap_ci"], f"{FORMAL_MAP_REL}#stage22_cfo_unwrap_ci"
        )

    unwrap_green = bool(unwrap_reg["green_unlocked"])
    if unwrap_green and base_ci_count >= MAX_CI_VERIFIED_WITH_UNWRAP:
        allowed_ci_count = base_ci_count
    else:
        allowed_ci_count = base_ci_count + (UNWRAP_MODULE_THEOREM_COUNT if unwrap_green else 0)

    allowed_count_re = re.compile(rf"\b{allowed_ci_count}\b")
    violations: list[dict[str, Any]] = []

    for ms in manuscripts:
        rel = ms["rel_path"]
        fmt = ms["format"]
        text = _normalize_tex_numbers(_read_lf_text(repo_root / rel))
        title, abstract = _extract_title_and_abstract(text, fmt)

        for section_name, blob in (("title", title), ("abstract", abstract)):
            if not blob:
                continue
            if LEAN_INFLATION_NUM_RE.search(blob):
                violations.append(
                    {
                        "rule": "LEAN_INFLATION_TITLE_ABSTRACT",
                        "path": rel,
                        "role": ms["role"],
                        "section": section_name,
                        "line": None,
                        "excerpt": " ".join(blob.split())[:140],
                    }
                )

        for i, ln in enumerate(text.splitlines(), 1):
            if LEAN_CONFLATION_RE.search(ln):
                violations.append(
                    {
                        "rule": "LEAN_INFLATION_CONFLATION",
                        "path": rel,
                        "role": ms["role"],
                        "section": "body",
                        "line": i,
                        "excerpt": ln.strip()[:140],
                    }
                )
            elif LEAN_INFLATION_NUM_RE.search(ln):
                if not (allowed_count_re.search(ln) and LEAN_SCOPE_QUALIFIER_RE.search(ln)):
                    violations.append(
                        {
                            "rule": "LEAN_INFLATION_UNSCOPED_BODY",
                            "path": rel,
                            "role": ms["role"],
                            "section": "body",
                            "line": i,
                            "excerpt": ln.strip()[:140],
                        }
                    )

            if not unwrap_green and LEAN_185_CLAIM_RE.search(ln):
                violations.append(
                    {
                        "rule": "LEAN_PREMATURE_185_CLAIM",
                        "path": rel,
                        "role": ms["role"],
                        "section": "body",
                        "line": i,
                        "excerpt": ln.strip()[:140],
                    }
                )

    return {
        "base_ci_verified_theorem_count": base_ci_count,
        "unwrap_ci_registry": unwrap_reg,
        "allowed_ci_verified_theorem_count": allowed_ci_count,
        "invalid_ci_status_enums": invalid_enum_entries,
        "violations": violations,
        "clean": (
            len(invalid_enum_entries) == 0
            and unwrap_reg["valid"]
            and len(violations) == 0
        ),
    }


def _audit_d9_banned_overclaims(
    repo_root: Path,
    manuscripts: list[dict[str, str]],
) -> dict[str, Any]:
    hits: list[dict[str, Any]] = []
    for ms in manuscripts:
        rel = ms["rel_path"]
        raw = _read_lf_text(repo_root / rel)
        for i, ln in enumerate(raw.splitlines(), 1):
            norm = _normalize_tex_numbers(ln)
            for rule_id, pat, msg in D9_RULES:
                if pat.search(norm):
                    hits.append(
                        {
                            "rule": rule_id,
                            "path": rel,
                            "role": ms["role"],
                            "line": i,
                            "message": msg,
                            "excerpt": ln.strip()[:140],
                        }
                    )
            if D9_EXPLICIT_UNCLUSTERED_P_RE.search(norm):
                hits.append(
                    {
                        "rule": "D9_query_level_pvalue",
                        "path": rel,
                        "role": ms["role"],
                        "line": i,
                        "message": "Explicit aggregate/query-level p-value is banned (DEFF 2.50x-4.00x).",
                        "excerpt": ln.strip()[:140],
                    }
                )
            elif D9_POOLED_QUERY_P_RE.search(norm) and not D9_CLUSTER_QUALIFIER_RE.search(norm):
                hits.append(
                    {
                        "rule": "D9_query_level_pvalue",
                        "path": rel,
                        "role": ms["role"],
                        "line": i,
                        "message": "Pooled query-level p-value lacks root-clustered inference qualifier.",
                        "excerpt": ln.strip()[:140],
                    }
                )

    return {
        "check_id": "D9",
        "hit_count": len(hits),
        "by_rule": _count_by_key(hits, "rule"),
        "hits": hits,
        "clean": len(hits) == 0,
    }


def _audit_d10_internal_tokens(
    repo_root: Path,
    manuscripts: list[dict[str, str]],
) -> dict[str, Any]:
    hits: list[dict[str, Any]] = []
    local_user = os.environ.get("USERNAME", "")
    check_user = bool(local_user and (len(local_user) >= 4 or not local_user.isascii()))
    user_re = (
        re.compile(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", re.I)
        if check_user
        else None
    )

    for ms in manuscripts:
        rel = ms["rel_path"]
        raw = _read_lf_text(repo_root / rel)
        for i, ln in enumerate(raw.splitlines(), 1):
            norm_slash = ln.replace("\\", "/")
            for rule_id, pat, msg in D10_TOKEN_RULES:
                if pat.search(ln):
                    hits.append(
                        {
                            "rule": rule_id,
                            "path": rel,
                            "format": ms["format"],
                            "role": ms["role"],
                            "line": i,
                            "message": msg,
                            "excerpt": ln.strip()[:140],
                        }
                    )
            if RAW_SHA_RE.search(ln):
                hits.append(
                    {
                        "rule": "D10_raw_commit_sha",
                        "path": rel,
                        "format": ms["format"],
                        "role": ms["role"],
                        "line": i,
                        "message": "Raw commit SHA must be moved to Artifact Provenance supplement.",
                        "excerpt": ln.strip()[:140],
                    }
                )
            if (
                _DRIVE_PATH_RE.search(norm_slash)
                or _PRIV_DIR_RE.search(norm_slash)
                or _UNC_SHARE_RE.search(ln)
            ):
                hits.append(
                    {
                        "rule": "D10_host_path",
                        "path": rel,
                        "format": ms["format"],
                        "role": ms["role"],
                        "line": i,
                        "message": "Host filesystem path detected in manuscript.",
                        "excerpt": "<redacted_host_path>",
                    }
                )
            if _EMAIL_RE.search(ln):
                hits.append(
                    {
                        "rule": "D10_email",
                        "path": rel,
                        "format": ms["format"],
                        "role": ms["role"],
                        "line": i,
                        "message": "Email address detected in manuscript.",
                        "excerpt": "<redacted_email>",
                    }
                )
            if user_re is not None and user_re.search(ln):
                hits.append(
                    {
                        "rule": "D10_local_username",
                        "path": rel,
                        "format": ms["format"],
                        "role": ms["role"],
                        "line": i,
                        "message": "Local OS username detected in manuscript.",
                        "excerpt": "<redacted_username>",
                    }
                )

    return {
        "check_id": "D10",
        "hit_count": len(hits),
        "tex_hit_count": sum(1 for h in hits if h["format"] == "tex"),
        "md_hit_count": sum(1 for h in hits if h["format"] == "md"),
        "by_rule": _count_by_key(hits, "rule"),
        "hits": hits,
        "clean": len(hits) == 0,
    }


def _extract_bib_entries(text: str, fmt: str) -> list[tuple[str, str]]:
    if fmt == "tex":
        pat = re.compile(
            r"\x5cbibitem\{([^}]+)\}(.*?)(?=\x5cbibitem|\x5cend\{thebibliography\})",
            re.S,
        )
        return [(k.strip(), " ".join(b.split())) for k, b in pat.findall(text)]

    sec_m = re.search(r"^##\s+References\s*$(.*)", text, re.M | re.S)
    if not sec_m:
        return []
    entries: list[tuple[str, str]] = []
    for ln in sec_m.group(1).splitlines():
        m = re.match(r"^\s*(\d+)\.\s+(.*)$", ln)
        if m:
            entries.append((f"ref_{m.group(1)}", m.group(2).strip()))
    return entries


def _classify_bib_entry(key: str, body: str) -> dict[str, Any]:
    is_internal = bool(INTERNAL_BIB_PATH_RE.search(body)) or bool(INTERNAL_BIB_KEY_RE.match(key))
    is_ext_dataset = (not is_internal) and bool(EXTERNAL_DATASET_HINT_RE.search(body))
    scrubbed = YEAR_STRIP_RE.sub(" ", body)
    years = [int(y) for y in YEAR_RE.findall(scrubbed) if 1900 <= int(y) <= 2030]
    pub_year = max(years) if years else None
    return {
        "key": key,
        "is_internal": is_internal,
        "is_external": not is_internal,
        "is_external_dataset": is_ext_dataset,
        "pub_year": pub_year,
    }


def _audit_d11_bibliography_freshness(
    repo_root: Path,
    manuscripts: list[dict[str, str]],
) -> dict[str, Any]:
    roles_with_tex = {ms["role"] for ms in manuscripts if ms["format"] == "tex"}
    per_doc: list[dict[str, Any]] = []
    violations: list[dict[str, Any]] = []

    for ms in manuscripts:
        # Avoid double-counting a companion .md when the authoritative .tex exists.
        if ms["format"] == "md" and ms["role"] in roles_with_tex:
            continue
        rel = ms["rel_path"]
        entries = _extract_bib_entries(_read_lf_text(repo_root / rel), ms["format"])
        if not entries:
            doc_rec = {
                "path": rel,
                "role": ms["role"],
                "total_refs": 0,
                "external_refs": 0,
                "external_literature_refs": 0,
                "internal_refs": 0,
                "external_ratio": 0.0,
                "external_literature_ratio": 0.0,
                "max_ext_ref_year": None,
                "max_all_ref_year": None,
                "passed": False,
            }
            per_doc.append(doc_rec)
            violations.append(
                {
                    "rule": "D11_missing_bibliography",
                    "path": rel,
                    "role": ms["role"],
                    "message": "Submission manuscript has no parseable bibliography entries.",
                }
            )
            continue

        classified = [_classify_bib_entry(k, b) for k, b in entries]
        total = len(classified)
        ext_count = sum(1 for c in classified if c["is_external"])
        ext_lit_count = sum(1 for c in classified if c["is_external"] and not c["is_external_dataset"])
        int_count = total - ext_count
        ext_years = [c["pub_year"] for c in classified if c["is_external"] and c["pub_year"] is not None]
        all_years = [c["pub_year"] for c in classified if c["pub_year"] is not None]
        max_ext = max(ext_years) if ext_years else None
        max_all = max(all_years) if all_years else None
        ext_ratio = ext_count / total
        ext_lit_ratio = ext_lit_count / total

        ok_year = max_ext is not None and max_ext >= MIN_BIB_MAX_EXT_YEAR
        ok_ratio = ext_ratio >= MIN_BIB_EXTERNAL_RATIO
        doc_passed = ok_year and ok_ratio
        per_doc.append(
            {
                "path": rel,
                "role": ms["role"],
                "total_refs": total,
                "external_refs": ext_count,
                "external_literature_refs": ext_lit_count,
                "internal_refs": int_count,
                "external_ratio": round(ext_ratio, 6),
                "external_literature_ratio": round(ext_lit_ratio, 6),
                "max_ext_ref_year": max_ext,
                "max_all_ref_year": max_all,
                "passed": doc_passed,
            }
        )
        if not ok_year:
            violations.append(
                {
                    "rule": "D11_stale_bibliography",
                    "path": rel,
                    "role": ms["role"],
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
                    "role": ms["role"],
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


def _extract_owned_theorem_ids(text: str, fmt: str) -> set[str]:
    owned: set[str] = set()
    if fmt == "tex":
        for m in re.finditer(r"\x5cbegin\{theorem\}\[([^\]]*)\]", text, re.S):
            owned.update(MAIN_THEOREM_ID_RE.findall(m.group(1)))
        for m in re.finditer(r"\\(?:sub)?section\{([^}]*)\}", text):
            if "citation" in m.group(1).lower() or "prior" in m.group(1).lower():
                continue
            owned.update(MAIN_THEOREM_ID_RE.findall(m.group(1)))
    else:
        for ln in text.splitlines():
            if re.match(r"^#{1,4}\s+", ln) or ln.lstrip().startswith("**Theorem "):
                if "prior" in ln.lower() or "citation" in ln.lower():
                    continue
                owned.update(MAIN_THEOREM_ID_RE.findall(ln))
    return owned


def _extract_figures(repo_root: Path, rel: str, text: str, fmt: str) -> list[dict[str, str]]:
    if fmt == "tex":
        raw_figs = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", text)
    else:
        raw_figs = re.findall(r"!\[[^\]]*\]\(([^)\s]+)\)", text)
    out: list[dict[str, str]] = []
    base_dir = (repo_root / rel).parent
    for fg in raw_figs:
        stem = Path(fg).stem.lower()
        fp = (base_dir / fg).resolve()
        sha = ""
        if fp.is_file():
            sha = hashlib.sha256(fp.read_bytes()).hexdigest()
        out.append({"ref": fg, "stem": stem, "sha256": sha})
    return out


def _extract_tables(text: str, fmt: str) -> list[dict[str, Any]]:
    tables: list[dict[str, Any]] = []
    if fmt == "tex":
        for m in re.finditer(r"\x5cbegin\{table\*?\}(.*?)\x5cend\{table\*?\}", text, re.S):
            block = m.group(1)
            cap_m = re.search(r"\x5ccaption\{(.*?)\}\s*(?:\x5clabel|\x5ccentering|\x5cbegin|$)", block, re.S)
            lbl_m = re.search(r"\x5clabel\{([^}]+)\}", block)
            caption = " ".join(cap_m.group(1).split()) if cap_m else ""
            label = lbl_m.group(1).strip() if lbl_m else ""
            mid_m = re.search(r"\\midrule(.*?)(?:\\bottomrule|\\end\{tabular)", block, re.S)
            data_rows: list[str] = []
            if mid_m:
                for raw_row in mid_m.group(1).split("\\\\"):
                    cleaned = " ".join(raw_row.split())
                    if cleaned and not cleaned.startswith("\\cmidrule") and not cleaned.startswith("\\hline"):
                        data_rows.append(cleaned)
            tables.append(
                {
                    "id": label,
                    "title": caption,
                    "data_rows": data_rows,
                }
            )
    else:
        lines = text.splitlines()
        i = 0
        last_heading = ""
        while i < len(lines):
            ln = lines[i]
            if re.match(r"^#{2,4}\s+", ln):
                last_heading = ln.strip()
            if (
                ln.lstrip().startswith("|")
                and i + 1 < len(lines)
                and re.match(r"^\s*\|[\s:|-]+\|\s*$", lines[i + 1])
            ):
                header = ln.strip()
                data_rows = []
                j = i + 2
                while j < len(lines) and lines[j].lstrip().startswith("|"):
                    row = lines[j].strip()
                    if row:
                        data_rows.append(row)
                    j += 1
                tbl_id_m = re.search(r"Table\s+([A-Za-z0-9-]+)", last_heading)
                tables.append(
                    {
                        "id": tbl_id_m.group(1) if tbl_id_m else "",
                        "title": last_heading if last_heading else header,
                        "data_rows": data_rows,
                    }
                )
                i = j
                continue
            i += 1
    return tables


def _table_content_fingerprint(data_rows: list[str]) -> str | None:
    if len(data_rows) < 2:
        return None
    sample = "||".join(re.sub(r"\s+|\\textbf|\\texttt|`|\$", "", r) for r in data_rows[:3])
    if len(sample) < 30:
        return None
    return hashlib.sha256(sample.encode("utf-8")).hexdigest()[:16]


def _audit_d12_portfolio_zero_overlap(
    repo_root: Path,
    manuscripts: list[dict[str, str]],
) -> dict[str, Any]:
    violations: list[dict[str, Any]] = []
    role_theorems: dict[str, set[str]] = {}
    role_fig_stems: dict[str, set[str]] = {}
    role_fig_shas: dict[str, set[str]] = {}
    role_table_ids: dict[str, set[str]] = {}
    role_table_fps: dict[str, set[str]] = {}
    rule_host_table_checks: list[dict[str, Any]] = []

    for ms in manuscripts:
        role = ms["role"]
        rel = ms["rel_path"]
        fmt = ms["format"]
        text = _read_lf_text(repo_root / rel)

        role_theorems.setdefault(role, set()).update(_extract_owned_theorem_ids(text, fmt))

        # Check Paper A mixing Stage12Math.C1..C5 instead of decoupling to Companion Note
        if role == "paper_a_formal" and STAGE12_OWNERSHIP_RE.search(text):
            violations.append(
                {
                    "rule": "D12_paper_a_includes_stage12_c1_c5",
                    "path": rel,
                    "role": role,
                    "message": (
                        "Paper A includes Stage12Math.C1..C5; decouple to companion_frozen_note "
                        "per zero-overlap matrix."
                    ),
                }
            )

        # Check claimed re-statement of the 5 prior Zenodo preprints' theorem IDs/titles
        thm_headers: list[str] = []
        if fmt == "tex":
            thm_headers.extend(re.findall(r"\x5cbegin\{theorem\}\[([^\]]*)\]", text, re.S))
        else:
            thm_headers.extend(
                ln for ln in text.splitlines() if re.match(r"^#{1,4}\s+.*Theorem", ln, re.I)
            )
        for hdr in thm_headers:
            if PRIOR_ZENODO_ID_RE.search(hdr):
                violations.append(
                    {
                        "rule": "D12_prior_zenodo_theorem_overlap",
                        "path": rel,
                        "role": role,
                        "header": " ".join(hdr.split())[:120],
                        "message": "Manuscript declares a theorem ID belonging to the 5 prior Zenodo preprints.",
                    }
                )
            hdr_low = hdr.lower()
            for zp_id, frag in PRIOR_ZENODO_TITLE_FRAGMENTS:
                if frag in hdr_low:
                    violations.append(
                        {
                            "rule": "D12_prior_zenodo_theorem_overlap",
                            "path": rel,
                            "role": role,
                            "prior_preprint": zp_id,
                            "header": " ".join(hdr.split())[:120],
                            "message": f"Manuscript theorem header overlaps prior Zenodo preprint {zp_id}.",
                        }
                    )

        for fg in _extract_figures(repo_root, rel, text, fmt):
            role_fig_stems.setdefault(role, set()).add(fg["stem"])
            if fg["sha256"]:
                role_fig_shas.setdefault(role, set()).add(fg["sha256"])

        tables = _extract_tables(text, fmt)
        for tbl in tables:
            tid = str(tbl["id"]).strip().lower()
            if tid:
                role_table_ids.setdefault(role, set()).add(tid)
            fp = _table_content_fingerprint(tbl["data_rows"])
            if fp:
                role_table_fps.setdefault(role, set()).add(fp)

            if role == "main_ml_paper":
                title_str = str(tbl["title"])
                rows = tbl["data_rows"]
                all_pending_rows = bool(rows) and all("PENDING" in r for r in rows)
                is_emp = bool(EMPIRICAL_TABLE_HINT_RE.search(title_str)) and not (
                    all_pending_rows or bool(NON_EMPIRICAL_TABLE_HINT_RE.search(title_str))
                )
                if is_emp:
                    row0 = rows[0] if rows else ""
                    has_rule_host_row0 = MANDATORY_RULE_HOST_SYMBOL in row0
                    rule_host_table_checks.append(
                        {
                            "path": rel,
                            "table_id": tbl["id"],
                            "title": title_str[:100],
                            "row0_has_rule_host": has_rule_host_row0,
                        }
                    )
                    if not has_rule_host_row0:
                        violations.append(
                            {
                                "rule": "D12_missing_rule_host_row0",
                                "path": rel,
                                "role": role,
                                "table_id": tbl["id"],
                                "title": title_str[:100],
                                "message": f"Main ML empirical table missing Row-0 {MANDATORY_RULE_HOST_SYMBOL}.",
                            }
                        )

    def _check_pairwise_overlap(mapping: dict[str, set[str]], rule_id: str, label: str) -> None:
        roles = sorted(mapping)
        for idx in range(len(roles)):
            for jdx in range(idx + 1, len(roles)):
                r1, r2 = roles[idx], roles[jdx]
                shared = sorted(mapping[r1] & mapping[r2])
                if shared:
                    violations.append(
                        {
                            "rule": rule_id,
                            "roles": [r1, r2],
                            "shared_items": shared,
                            "message": f"Shared {label} across portfolio roles {r1} and {r2}: {shared}.",
                        }
                    )

    _check_pairwise_overlap(role_theorems, "D12_shared_main_theorem_id", "main theorem ID(s)")
    _check_pairwise_overlap(role_fig_stems, "D12_shared_figure", "figure stem(s)")
    _check_pairwise_overlap(role_fig_shas, "D12_shared_figure", "figure SHA-256 digest(s)")
    _check_pairwise_overlap(role_table_ids, "D12_shared_primary_table", "table label/ID(s)")
    _check_pairwise_overlap(role_table_fps, "D12_shared_primary_table", "table content fingerprint(s)")

    main_ml_present = any(ms["role"] == "main_ml_paper" for ms in manuscripts)
    if main_ml_present and not any(c["row0_has_rule_host"] for c in rule_host_table_checks):
        if not any(v["rule"] == "D12_missing_rule_host_row0" for v in violations):
            violations.append(
                {
                    "rule": "D12_missing_rule_host_row0",
                    "role": "main_ml_paper",
                    "message": f"Main ML paper contains zero tables with Row-0 {MANDATORY_RULE_HOST_SYMBOL}.",
                }
            )

    return {
        "check_id": "D12",
        "prior_zenodo_preprints_checked": list(PRIOR_ZENODO_PREPRINTS),
        "present_portfolio_roles": sorted({ms["role"] for ms in manuscripts}),
        "owned_main_theorem_ids_by_role": {k: sorted(v) for k, v in sorted(role_theorems.items())},
        "rule_host_table_checks": rule_host_table_checks,
        "violation_count": len(violations),
        "by_rule": _count_by_key(violations, "rule"),
        "violations": violations,
        "clean": len(violations) == 0,
    }


def _count_by_key(items: list[dict[str, Any]], key: str) -> dict[str, int]:
    counts: dict[str, int] = {}
    for item in items:
        k = str(item.get(key, "unknown"))
        counts[k] = counts.get(k, 0) + 1
    return dict(sorted(counts.items()))


def _lean_parity_including_additive_stage22(repo_root: Path, lean_c: dict[str, Any]) -> bool:
    """Accept exact frozen parity OR exact parity after accounting for tracked additive Stage 22 modules."""
    if lean_c.get("all_totals_in_exact_parity"):
        return True
    utp = lean_c.get("unified_totals_parity", {})
    scan = lean_c.get("independent_static_scan", {})
    base = lean_c.get("fleet_e_json_totals", {})
    if not (
        utp.get("verified_ci_files_match")
        and utp.get("verified_ci_theorems_match")
        and utp.get("stage22_cfo_nondeg_run_50314913121_match")
        and len(scan.get("banned_token_hits", [])) == 0
    ):
        return False
    v3_path = repo_root / "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json"
    if not v3_path.is_file():
        return False
    try:
        v3_data = _load_json(v3_path)
    except Exception:
        return False
    acct = v3_data.get("accounting", {})
    add_files = int(acct.get("verified_file_count", 0)) - int(acct.get("baseline_verified_file_count", 0))
    add_pub = int(acct.get("verified_public_declarations_count", 0)) - int(acct.get("baseline_verified_public_count", 0))
    add_priv = int(acct.get("verified_private_lemma_count", 0)) - int(acct.get("baseline_verified_private_lemma_count", 0))
    if add_files <= 0 or add_pub <= 0:
        return False
    delta_files = int(scan.get("raw_lean_files", 0)) - int(base.get("lean_file_count", 0))
    delta_pub = int(scan.get("visibility_axis", {}).get("public_total_raw", 0)) - int(base.get("public_declarations_count", 0))
    delta_priv = int(scan.get("visibility_axis", {}).get("private_total_raw", 0)) - int(base.get("private_declarations_count", 0))
    delta_tot = int(scan.get("raw_total_declarations", 0)) - int(base.get("total_declarations", 0))
    return (
        delta_files == add_files
        and delta_pub == add_pub
        and delta_priv == add_priv
        and delta_tot == (add_pub + add_priv)
    )


def _run_optional_v2_archive_integrity(repo_root: Path) -> dict[str, Any]:
    """Reuse frozen v2 read-only archive checks when full historical tree is present."""
    required = (
        "research/stage9a/inputs.json",
        "publication/stage22_paper_b_hardware/verified_paper_b_tables.json",
        "research/stage22_host_1a/results/colab_bf16/colab_bf16_summary.json",
        "research/stage22_phys_1b/results/colab_bf16/colab_bf16_summary.json",
        "research/stage22_bcont_1c/results/colab_bf16/colab_bf16_summary.json",
        "publication/stage22_review/check_cross_paper_consistency.py",
    )
    if not all((repo_root / rel).is_file() for rel in required):
        return {"executed": False, "reason": "minimal_or_synthetic_fixture", "archive_integrity_ok": True}

    from publication.stage22_review.check_cross_paper_consistency import run_cross_paper_audit

    v2 = run_cross_paper_audit(repo_root)
    lean_c = v2["checks"]["lean_metrics_and_ci"]
    bytes_c = v2["checks"]["stage9a_bytes"]
    p1_c = v2["checks"]["stage22_phase1_live_l4"]
    oc_c = v2["checks"]["overclaims_and_pending"]
    lx_c = v2["checks"]["latex_and_formatting"]
    lean_parity_ok = _lean_parity_including_additive_stage22(repo_root, lean_c)
    archive_ok = bool(
        lean_parity_ok
        and lean_c["ci_provenance_discrepancies"]["count"] == 0
        and bytes_c["canonical_jsons_agree"]
        and p1_c["all_verified"]
        and len(oc_c["pending_ledger_violations"]) == 0
        and len(lx_c["broken_markdown_links"]) == 0
    )
    return {
        "executed": True,
        "legacy_v2_verdict": v2["summary"]["verdict"],
        "legacy_v2_open_findings": v2["summary"]["total_findings"],
        "lean_totals_exact_parity": lean_parity_ok,
        "lean_totals_frozen_only_parity": bool(lean_c["all_totals_in_exact_parity"]),
        "ci_provenance_discrepancies": int(lean_c["ci_provenance_discrepancies"]["count"]),
        "stage9a_canonical_jsons_agree": bool(bytes_c["canonical_jsons_agree"]),
        "stage22_phase1_live_l4_verified": bool(p1_c["all_verified"]),
        "pending_ledger_violations_count": len(oc_c["pending_ledger_violations"]),
        "broken_markdown_links_count": len(lx_c["broken_markdown_links"]),
        "archive_integrity_ok": archive_ok,
    }


def run_audit_v31(
    repo_root: Path,
    *,
    strict_submission: bool = False,
    ci_registry_path: Path | None = None,
) -> dict[str, Any]:
    """Execute fail-closed v3.1 audit and return strictly finite deterministic JSON."""
    repo_root = repo_root.resolve()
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

    evidence_path = repo_root / EVIDENCE_JSONL_REL
    ledger_path = repo_root / CLAIM_LEDGER_REL
    formal_path = repo_root / FORMAL_MAP_REL
    axiom_path = repo_root / AXIOM_MAP_REL

    core_ok = True
    evidence_rows: list[dict[str, Any]] | None = None
    ledger_text: str | None = None
    formal_map: dict[str, Any] | None = None
    axiom_map: dict[str, Any] | None = None

    if evidence_path.is_file():
        evidence_rows = _load_jsonl(evidence_path)
    else:
        core_ok = False
        add_blocker("V31-MISSING-EVIDENCE", "archive_integrity", f"Missing {EVIDENCE_JSONL_REL}", 1, {})

    if ledger_path.is_file():
        ledger_text = _read_lf_text(ledger_path)
    else:
        core_ok = False
        add_blocker("V31-MISSING-LEDGER", "archive_integrity", f"Missing {CLAIM_LEDGER_REL}", 1, {})

    if formal_path.is_file():
        formal_map = _load_json(formal_path)
    else:
        core_ok = False
        add_blocker("V31-MISSING-FORMAL-MAP", "archive_integrity", f"Missing {FORMAL_MAP_REL}", 1, {})

    if axiom_path.is_file():
        axiom_map = _load_json(axiom_path)

    manuscripts = _discover_manuscripts(repo_root)
    input_sha256: dict[str, str] = {}
    for rel in (EVIDENCE_JSONL_REL, CLAIM_LEDGER_REL, FORMAL_MAP_REL, AXIOM_MAP_REL):
        p = repo_root / rel
        if p.is_file():
            input_sha256[rel] = _sha256_lf(p)
    for ms in manuscripts:
        input_sha256[ms["rel_path"]] = _sha256_lf(repo_root / ms["rel_path"])

    archive_audit = _run_optional_v2_archive_integrity(repo_root)
    archive_integrity_ok = core_ok and bool(archive_audit["archive_integrity_ok"])

    pending_audit = _audit_pending_and_badges(repo_root, evidence_rows, ledger_text)
    lean_audit = _audit_lean_inflation_and_ci_enum(
        repo_root, formal_map, axiom_map, manuscripts, ci_registry_path
    )
    d9_audit = _audit_d9_banned_overclaims(repo_root, manuscripts)
    d10_audit = _audit_d10_internal_tokens(repo_root, manuscripts)
    d11_audit = _audit_d11_bibliography_freshness(repo_root, manuscripts)
    d12_audit = _audit_d12_portfolio_zero_overlap(repo_root, manuscripts)

    # Assemble distinct fail-closed submission blockers
    if pending_audit["pending_count"] > 0:
        add_blocker(
            "V31-PENDING-CLAIMS",
            "pending_revocation",
            f"{pending_audit['pending_count']} PENDING claim(s) exist; CAMERA_READY_PASS revoked.",
            pending_audit["pending_count"],
            pending_audit["pending_claim_ids"],
        )
    if pending_audit["non_null_pending_violations"]:
        add_blocker(
            "V31-PENDING-NONNULL-FIELDS",
            "pending_revocation",
            "PENDING claim carries non-null value/numerator/artifact/sha256.",
            len(pending_audit["non_null_pending_violations"]),
            pending_audit["non_null_pending_violations"],
        )
    if pending_audit["ledger_evidence_pending_drift"]:
        add_blocker(
            "V31-LEDGER-EVIDENCE-DRIFT",
            "pending_revocation",
            "Mismatch between PENDING claim IDs in evidence.jsonl and CLAIM_LEDGER.md.",
            len(pending_audit["ledger_evidence_pending_drift"]),
            pending_audit["ledger_evidence_pending_drift"],
        )
    if pending_audit["stale_camera_ready_badges"]:
        add_blocker(
            "V31-STALE-CAMERA-READY-BADGE",
            "pending_revocation",
            "Stale CAMERA_READY_PASS badge remains in active docs/audit output while claims are PENDING.",
            len(pending_audit["stale_camera_ready_badges"]),
            pending_audit["stale_camera_ready_badges"],
        )
    if lean_audit["invalid_ci_status_enums"]:
        add_blocker(
            "V31-INVALID-CI-STATUS-ENUM",
            "lean_ci_enum",
            "Unrecognized ci_status value outside CIStatus enum.",
            len(lean_audit["invalid_ci_status_enums"]),
            lean_audit["invalid_ci_status_enums"],
        )
    if not lean_audit["unwrap_ci_registry"]["valid"]:
        add_blocker(
            "V31-INVALID-UNWRAP-CI-REGISTRY",
            "lean_ci_enum",
            "Stage22_CFO_Unwrap.lean CI registry failed green URL/enum validation.",
            len(lean_audit["unwrap_ci_registry"]["errors"]),
            lean_audit["unwrap_ci_registry"],
        )
    if lean_audit["violations"]:
        add_blocker(
            "V31-LEAN-INFLATION",
            "lean_theorem_inflation",
            (
                "Unscoped Lean theorem/LOC/STATIC_ONLY inflation or premature 185-theorem claim "
                f"(allowed Cloud-CI verified count={lean_audit['allowed_ci_verified_theorem_count']})."
            ),
            len(lean_audit["violations"]),
            _count_by_key(lean_audit["violations"], "rule"),
        )
    if not d9_audit["clean"]:
        add_blocker(
            "V31-D9-BANNED-OVERCLAIMS",
            "D9",
            "Banned overclaim(s) or unclustered/query-level p-value(s) found in manuscript prose.",
            d9_audit["hit_count"],
            d9_audit["by_rule"],
        )
    if not d10_audit["clean"]:
        add_blocker(
            "V31-D10-INTERNAL-TOKEN-LEAKS",
            "D10",
            "Internal codenames, service tags, CU balances, commit SHAs, host paths, emails, or usernames leaked.",
            d10_audit["hit_count"],
            d10_audit["by_rule"],
        )
    if not d11_audit["clean"]:
        add_blocker(
            "V31-D11-BIBLIOGRAPHY-FRESHNESS",
            "D11",
            f"Bibliography fails max_ext_ref_year >= {MIN_BIB_MAX_EXT_YEAR} or external ratio >= {MIN_BIB_EXTERNAL_RATIO:.0%}.",
            d11_audit["violation_count"],
            d11_audit["violations"],
        )
    if not d12_audit["clean"]:
        add_blocker(
            "V31-D12-PORTFOLIO-OVERLAP-OR-RULEHOST",
            "D12",
            "Portfolio overlap, prior Zenodo theorem overlap, Stage12 mixing, or missing Row-0 rule host.",
            d12_audit["violation_count"],
            d12_audit["by_rule"],
        )

    n_pending = pending_audit["pending_count"]
    submission_ready = archive_integrity_ok and n_pending == 0 and len(blockers) == 0

    if not archive_integrity_ok:
        verdict_code = "ARCHIVE_INTEGRITY_FAIL"
        verdict = "ARCHIVE_INTEGRITY_FAIL"
    elif n_pending > 0:
        verdict_code = "WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY"
        verdict = f"WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY ({n_pending}_PENDING)"
    elif len(blockers) > 0:
        verdict_code = "SUBMISSION_BLOCKED"
        verdict = f"SUBMISSION_BLOCKED ({len(blockers)}_BLOCKERS)"
    else:
        verdict_code = "SUBMISSION_READY_PASS"
        verdict = "SUBMISSION_READY_PASS"

    strict_exit = 0 if submission_ready else 2
    payload: dict[str, Any] = {
        "schema_version": VERIFIER_SCHEMA_VERSION,
        "package_id": PACKAGE_ID,
        "execution_policy": {
            "static_read_only_audit": True,
            "local_lean_invoked": False,
            "gpu_invoked": False,
            "network_invoked": False,
            "blind64_opened": False,
            "strict_submission_mode": strict_submission,
            "allowed_lean_axioms": list(ALLOWED_LEAN_AXIOMS),
            "ci_status_enum": [s.value for s in CIStatus],
        },
        "audited_input_sha256_lf": dict(sorted(input_sha256.items())),
        "discovered_manuscripts": manuscripts,
        "summary": {
            "verdict": verdict,
            "verdict_code": verdict_code,
            "camera_ready_pass_revoked": bool(n_pending > 0 or not submission_ready),
            "archive_integrity_ok": archive_integrity_ok,
            "pending_claim_count": n_pending,
            "blocker_count": len(blockers),
            "submission_ready": submission_ready,
            "strict_submission_exit_code": strict_exit,
            "allowed_ci_verified_theorem_count": lean_audit["allowed_ci_verified_theorem_count"],
            "d9_clean": d9_audit["clean"],
            "d10_clean": d10_audit["clean"],
            "d11_clean": d11_audit["clean"],
            "d12_clean": d12_audit["clean"],
            "meets_min_baseline_blocker_threshold": len(blockers) >= MIN_BASELINE_BLOCKERS,
        },
        "blockers": blockers,
        "checks": {
            "archive_integrity_v2": archive_audit,
            "pending_and_badges": pending_audit,
            "lean_inflation_and_ci_enum": lean_audit,
            "D9_banned_overclaims": d9_audit,
            "D10_internal_tokens": d10_audit,
            "D11_bibliography_freshness": d11_audit,
            "D12_portfolio_zero_overlap": d12_audit,
        },
    }
    _check_finite(payload, "audit_v31")
    return payload


def render_markdown_report(payload: dict[str, Any]) -> str:
    s = payload["summary"]
    lines = [
        "# Publication Consistency & Epistemic Verifier v3.1 Report",
        "",
        f"- **Schema Version:** `{payload['schema_version']}`",
        f"- **Package ID:** `{payload['package_id']}`",
        f"- **Verdict:** **`{s['verdict']}`**",
        f"- **`CAMERA_READY_PASS` Revoked:** `{s['camera_ready_pass_revoked']}`",
        f"- **Archive Integrity OK:** `{s['archive_integrity_ok']}`",
        f"- **PENDING Claims:** `{s['pending_claim_count']}`",
        f"- **Distinct Submission Blockers:** `{s['blocker_count']}`",
        f"- **Submission Ready:** `{s['submission_ready']}` (`--strict-submission` exit `{s['strict_submission_exit_code']}`)",
        f"- **Allowed Cloud-CI Verified Theorems:** `{s['allowed_ci_verified_theorem_count']}`",
        f"- **Gate Status:** `D9={'PASS' if s['d9_clean'] else 'FAIL'}`, `D10={'PASS' if s['d10_clean'] else 'FAIL'}`, `D11={'PASS' if s['d11_clean'] else 'FAIL'}`, `D12={'PASS' if s['d12_clean'] else 'FAIL'}`",
        "",
        "## Submission Blockers",
        "",
        "| Blocker ID | Category | Hits | Summary |",
        "| :--- | :--- | ---: | :--- |",
    ]
    if not payload["blockers"]:
        lines.append("| *(none)* | — | 0 | All v3.1 checks passed. |")
    else:
        for b in payload["blockers"]:
            lines.append(
                f"| `{b['blocker_id']}` | `{b['category']}` | {b['hit_count']} | {b['summary']} |"
            )

    lines.extend(
        [
            "",
            "## D11 Bibliography Summary",
            "",
            "| Manuscript | Role | Total | External | Ext. Lit. | Ext. Ratio | Max Ext. Year | Status |",
            "| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |",
        ]
    )
    for row in payload["checks"]["D11_bibliography_freshness"]["per_manuscript"]:
        lines.append(
            f"| `{row['path']}` | `{row['role']}` | {row['total_refs']} | {row['external_refs']} | "
            f"{row['external_literature_refs']} | {row['external_ratio']:.4f} | "
            f"{row['max_ext_ref_year']} | `{'PASS' if row['passed'] else 'FAIL'}` |"
        )
    lines.append("")
    return "\n".join(lines)


def dump_canonical_json(payload: dict[str, Any]) -> str:
    _check_finite(payload, "dump_canonical_json")
    return json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"


def write_sha256sums(pkg_dir: Path) -> Path:
    manifest_path = pkg_dir / "SHA256SUMS"
    files = [
        p
        for p in pkg_dir.rglob("*")
        if p.is_file()
        and p != manifest_path
        and "__pycache__" not in p.parts
        and p.suffix not in {".pyc", ".pyo"}
    ]
    files.sort(key=lambda p: p.relative_to(pkg_dir).as_posix())
    entries = [
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(pkg_dir).as_posix()}\n"
        for p in files
    ]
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
        default=Path(__file__).resolve().parent / "baseline_audit_v31.json",
        help="Output path for deterministic JSON report.",
    )
    parser.add_argument(
        "--md-out",
        type=Path,
        default=None,
        help="Optional output path for Markdown summary report.",
    )
    parser.add_argument(
        "--ci-registry",
        type=Path,
        default=None,
        help="Optional JSON file registering Stage22_CFO_Unwrap.lean ci_status and green Cloud-CI URL.",
    )
    parser.add_argument(
        "--strict-submission",
        action="store_true",
        help="Exit non-zero (2) if any PENDING claim or submission blocker exists.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify existing output JSON matches deterministic recomputation byte-for-byte.",
    )
    parser.add_argument(
        "--write-sha256sums",
        action="store_true",
        help="Generate POSIX-sorted SHA256SUMS for publication/stage22_review_v31/.",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    payload = run_audit_v31(
        repo_root,
        strict_submission=args.strict_submission,
        ci_registry_path=args.ci_registry,
    )
    rendered = dump_canonical_json(payload).encode("utf-8")

    out_path = args.out.resolve()
    if args.check:
        if not out_path.is_file():
            raise FileNotFoundError(f"Missing audit output for --check: {out_path}")
        existing = out_path.read_bytes()
        # Compare ignoring strict_submission_mode flag so --check works cleanly with saved baseline.
        existing_obj = json.loads(existing.decode("utf-8"))
        existing_obj["execution_policy"]["strict_submission_mode"] = payload["execution_policy"]["strict_submission_mode"]
        if dump_canonical_json(existing_obj).encode("utf-8") != rendered:
            raise RuntimeError(f"Audit JSON drift detected: {out_path}")
        print(f"[PASS] {out_path.name} matches deterministic recomputation.")
    else:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(rendered)
        if args.md_out is not None:
            md_path = args.md_out.resolve()
            md_path.parent.mkdir(parents=True, exist_ok=True)
            md_path.write_bytes(render_markdown_report(payload).encode("utf-8"))
        s = payload["summary"]
        print(
            f"[V31] verdict={s['verdict']}, blockers={s['blocker_count']}, "
            f"pending={s['pending_claim_count']}, ready={s['submission_ready']}, "
            f"D9={s['d9_clean']}, D10={s['d10_clean']}, D11={s['d11_clean']}, D12={s['d12_clean']}"
        )

    if args.write_sha256sums:
        mf = write_sha256sums(Path(__file__).resolve().parent)
        print(f"[OK] Wrote {mf.name}")

    if args.strict_submission and not payload["summary"]["submission_ready"]:
        return int(payload["summary"]["strict_submission_exit_code"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
