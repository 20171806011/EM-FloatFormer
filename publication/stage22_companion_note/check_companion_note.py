"""Standalone verifier for the Stage 22 Companion Short Theory Note (Stage12Math.C1..C5).

Strictly read-only with respect to repository files outside
``publication/stage22_companion_note/``. Never invokes ``lean``, ``lake``,
``elan``, PyTorch/GPU, or any network API, and never reads sealed splits.

Checks performed:
  1. 1:1 parity of ``theorem_manifest.json`` and ``main.tex`` (all 139 public
     theorems) against ``FORMAL_THEOREM_MAP.json``, committed Cloud-CI JSON
     certificates, and raw/LF SHA-256 digests of ``C1..C5``.
  2. Zero overlap with Paper A core (all 38 non-stage12 Cloud-CI theorem IDs,
     all labels, 10-word prose shingles), Paper B (labels, hardware metrics,
     shingles), and Main ML Paper skeleton (Stage 22 split/metric tokens,
     shingles).
  3. Zero internal/double-blind leaks in ``main.tex`` (codenames, raw commit
     SHAs, compute-unit tags, portfolio inflation counts) and zero host
     paths/usernames/emails across the entire package.
  4. Explicit LoRA scope-boundary assertion (positive disclaimers present,
     zero LoRA-impossibility overclaims).
  5. LaTeX brace/environment balance, 100% citation & label closure, and
     bibliography recency (>= 20 external refs with year >= 2022).
  6. Pure-stdlib mathematical spot-checks across C1..C5 and Theorem 2.1 escape
     witnesses.
  7. Pure LF, UTF-8 without BOM, finite JSON (no duplicate keys / NaN / Inf),
     zero ``__pycache__``/``.pyc``, and POSIX-sorted ``SHA256SUMS``.
"""

from __future__ import annotations

import argparse
import cmath
import hashlib
import json
import math
import os
import re
import sys
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parents[2]
PKG_DIR = Path(__file__).resolve().parent

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

try:
    from research.stage22_formal_sync.sync_formal_theorem_map_v3 import load_formal_ssot_counts
except Exception:  # pragma: no cover - defensive fallback
    load_formal_ssot_counts = None  # type: ignore[assignment]

C1_C5_FILES = (
    ("C1", "Stage12Math.C1", "research/stage12_math/formal/C1_RMSNormSaturation.lean", "docs/ci_certs/stage12_math/stage12_math_C1.json"),
    ("C2", "Stage12Math.C2", "research/stage12_math/formal/C2_NumeralManifold.lean", "docs/ci_certs/stage12_math/stage12_math_C2.json"),
    ("C3", "Stage12Math.C3", "research/stage12_math/formal/C3_SimplexSaddleSoftmax.lean", "docs/ci_certs/stage12_math/stage12_math_C3.json"),
    ("C4", "Stage12Math.C4", "research/stage12_math/formal/C4_WriteCollisionWindow.lean", "docs/ci_certs/stage12_math/stage12_math_C4.json"),
    ("C5", "Stage12Math.C5", "research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean", "docs/ci_certs/stage12_math/stage12_math_C5.json"),
)

EXPECTED_AXIOMS = ["Classical.choice", "Quot.sound", "propext"]

# Tokens banned from main.tex for double-blind & internal-jargon cleanliness.
MAIN_TEX_INTERNAL_LEAK_PATTERNS = (
    (r"\bFleet-[A-Za-z0-9_]+", "internal fleet codename"),
    (r"\bDot2API\b", "internal API codename"),
    (r"\bHelium-?16\b", "internal council codename"),
    (r"\bFreeHand\b", "internal tool codename"),
    (r"\bGPT-6\.[0-9]-Astra\b", "internal reviewer codename"),
    (r"\bQ18_[A-Za-z0-9_]+\b", "internal slot codename"),
    (r"\bCAMERA_READY_PASS\b", "revoked internal badge"),
    (r"\bCU\b", "compute-unit accounting tag"),
    (r"\b2430\.99\b", "compute balance leak"),
    (r"\b2453\.11\b", "compute balance leak"),
    (r"\b(?:f4a5ed8c|ea054e42|d0978363|dad4d52c|4e043906|b4ef0414|fc4f59e5|a603b948|ccd53774|109ed661|9512732e|6c3d28ac|00ef62a4)\b", "internal commit SHA"),
    (r"\bSTATIC_ONLY\b", "unverified-module badge"),
    (r"\bSTATIC_ONLY_NEEDS_CI_CHECK\b", "unverified-module badge"),
    (r"\b29[,\{]*\}*991\b", "whole-repo LOC inflation"),
    (r"\b519\s+(?:raw|public)\b", "whole-repo declaration inflation"),
    (r"\b342\s+raw\b", "unverified declaration inflation"),
    (r"https?://github\.com/[^\s}]+/actions/runs/\d+", "raw GitHub Actions Run-ID URL"),
    (r"(?i)\b312[34][0-9a-f]{3}\b", "raw 7-char ORACLE USRP serial"),
    (r"\bWave-?B\b", "internal wave codename"),
    (r"\b78\.53\s*\\?%", "stale hardcoded 139/177 denominator percentage"),
    (r"\b(?:139|38)\s*/\s*177\b", "stale hardcoded 177 denominator fraction"),
    (r"\bof\s+the\s+177\b", "stale hardcoded 177 total reference"),
    (r"\bStage22_CFO_Unwrap\b|\bStage22_Stats_BnB_Proofs\b|\bP04-[1-8]\b", "Paper A Stage 22 theorem/module leak"),
)

# Paper B and Main ML Paper tokens that must never appear in main.tex.
CROSS_PAPER_BANNED_TOKENS = (
    (r"4[,\{]*\}*019[,\{]*\}*724[,\{]*\}*575", "Paper B exact corpus byte count"),
    (r"449[,\{]*\}*680[,\{]*\}*104", "Paper B complex entry count"),
    (r"\b0\.999171\b", "Paper B CTTC AUROC"),
    (r"\b0\.973132\b", "Paper B Pluto AUROC"),
    (r"\b0\.166814\b", "Paper B Pluto WILSON SER"),
    (r"\b0\.181838\b", "Paper B Pluto RANDOM SER"),
    (r"\b0\.915398\b", "Paper B f708_snr10 AUROC"),
    (r"\b0\.017781\b", "Paper B CTTC ECE"),
    (r"\b0\.015909\b", "Paper B CTTC Brier"),
    (r"\b0\.069093\b", "Paper B dd_evm Brier"),
    (r"\b0\.087135\b", "Paper B r Brier"),
    (r"\bADALM-?PLUTO\b", "Paper B hardware platform"),
    (r"\bUSRP\s+X310\b", "Paper B hardware platform"),
    (r"\bCTTC\b", "Paper B hardware dataset"),
    (r"\bSTOP_ADDRESS\b", "Main ML Paper Track 1A status"),
    (r"\bblind64\b", "Main ML Paper sealed split ID"),
    (r"\bpub128\b", "Main ML Paper split ID"),
    (r"\bconfirm128\b", "Main ML Paper split ID"),
    (r"\bconfirm32\b", "Main ML Paper split ID"),
    (r"\bdev_gate64\b", "Main ML Paper split ID"),
    (r"\bB2_NONDEG64\b", "Main ML Paper / Paper A split ID"),
    (r"\balpha_bijective_63\b", "Main ML Paper codec ID"),
    (r"\bcompact63\b", "Main ML Paper codec ID"),
    (r"\b307\s*/\s*1600\b", "Paper A Theorem 21-A constant"),
    (r"\b16\.3\s*(?:x|\\times)\b", "Main ML Paper Track 1C C2 claim"),
    (r"\b0\.9562\b", "Main ML Paper Track 1C correlation"),
)

# Forbidden overclaims claiming LoRA impossibility.
OVERCLAIM_PATTERNS = (
    r"proves?\s+that\s+LoRA\s+cannot",
    r"LoRA\s+is\s+(?:universally\s+)?impossible",
    r"impossibility\s+(?:theorem\s+)?for\s+(?:trainable\s+)?LoRA\b",
    r"precludes?\s+(?:trainable\s+)?LoRA",
    r"proves?\s+universal\s+(?:neural|LLM|LoRA)\s+impossibility",
)

# Host path and email patterns scanned across ALL text files in the package.
HOST_PATH_PATTERNS = (
    (r"[A-Za-z]:\\(?:Users|Windows|Program|qazwsx|tmp)", "Windows host path"),
    (r"/(?:Users|home)/[A-Za-z0-9_.-]+/", "POSIX user home path"),
    (r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b", "email address"),
)

ENV_USER = os.environ.get("USERNAME") or os.environ.get("USER") or ""


def _unique_object_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _assert_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj!r}")


def load_strict_json(path: Path) -> Any:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM in {path}")
    text = raw.decode("utf-8")
    data = json.loads(
        text,
        object_pairs_hook=_unique_object_hook,
        parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"Non-finite JSON constant {c!r} in {path}")),
    )
    _assert_finite(data, str(path))
    return data


def _strip_tex_comments(tex: str) -> str:
    out_lines: list[str] = []
    for line in tex.splitlines():
        i = 0
        while i < len(line):
            if line[i] == "%" and (i == 0 or line[i - 1] != "\\"):
                line = line[:i]
                break
            i += 1
        out_lines.append(line)
    return "\n".join(out_lines)


def _normalize_prose_words(tex: str) -> list[str]:
    text = _strip_tex_comments(tex)
    # Remove preamble and bibliography for fair prose overlap checking.
    if "\\begin{document}" in text:
        text = text.split("\\begin{document}", 1)[1]
    if "\\appendix" in text:
        text = text.split("\\appendix", 1)[0]
    if "\\begin{thebibliography}" in text:
        text = text.split("\\begin{thebibliography}", 1)[0]
    text = re.sub(r"\\(?:cite|citep|citet|ref|eqref|label|code|nolinkurl)\{[^}]*\}", " ", text)
    text = re.sub(r"\\[A-Za-z]+\*?", " ", text)
    text = re.sub(r"[^A-Za-z0-9]+", " ", text).lower()
    return [w for w in text.split() if len(w) >= 2]


def _word_ngrams(words: list[str], n: int = 10) -> set[tuple[str, ...]]:
    if len(words) < n:
        return set()
    return {tuple(words[i : i + n]) for i in range(len(words) - n + 1)}


def _unescape_tex_code(text: str) -> str:
    return text.replace(r"\_", "_")


def scan_internal_leaks(text: str, check_cross_paper: bool = True) -> list[str]:
    errors: list[str] = []
    for pat, desc in MAIN_TEX_INTERNAL_LEAK_PATTERNS:
        hits = re.findall(pat, text)
        if hits:
            errors.append(f"Internal leak ({desc}): {hits[:3]}")
    if check_cross_paper:
        plain = _unescape_tex_code(text)
        for pat, desc in CROSS_PAPER_BANNED_TOKENS:
            hits = re.findall(pat, plain)
            if hits:
                errors.append(f"Cross-paper token ({desc}): {hits[:3]}")
    return errors


def scan_host_and_user_leaks(text: str, label: str, extra_username: str | None = None) -> list[str]:
    errors: list[str] = []
    for pat, desc in HOST_PATH_PATTERNS:
        hits = re.findall(pat, text)
        if hits:
            errors.append(f"{label}: {desc} detected: {hits[:3]}")
    uname = ENV_USER if extra_username is None else extra_username
    if len(uname) >= 2 and uname in text:
        errors.append(f"{label}: environment username leaked")
    return errors


def check_scope_boundary_claims(tex: str) -> list[str]:
    errors: list[str] = []
    body = _strip_tex_comments(tex)
    flat = re.sub(r"\s+", " ", body)
    if "no LoRA impossibility" not in flat and "No LoRA impossibility" not in flat:
        errors.append("Missing explicit 'No LoRA impossibility' statement in main.tex")
    if "cn:thm:scope-boundary" not in body:
        errors.append("Missing Scope-Boundary theorem label cn:thm:scope-boundary")
    if "cannot" not in flat.lower() or "frozen" not in flat.lower():
        errors.append("Missing frozen-interface boundary language")
    negation_re = re.compile(r"\b(?:no|not|never|cannot|none|nor|neither|without)\b", flags=re.IGNORECASE)
    for pat in OVERCLAIM_PATTERNS:
        for m in re.finditer(pat, flat, flags=re.IGNORECASE):
            prefix = flat[max(0, m.start() - 45) : m.start()]
            # Allow explicit negated scope disclaimers (e.g. "cannot be invoked as an impossibility theorem for trainable LoRA").
            if negation_re.search(prefix) and "proves that lora cannot" not in m.group(0).lower():
                continue
            errors.append(f"Forbidden LoRA-impossibility overclaim matched {pat!r}: {m.group(0)!r}")
    return errors


def parse_bib_entries(bib_text: str) -> dict[str, dict[str, str]]:
    entries: dict[str, dict[str, str]] = {}
    pos = 0
    header_re = re.compile(r"@([A-Za-z]+)\s*\{\s*([^,\s]+)\s*,")
    while True:
        m = header_re.search(bib_text, pos)
        if not m:
            break
        entry_type = m.group(1).lower()
        key = m.group(2)
        if key in entries:
            raise ValueError(f"Duplicate BibTeX key: {key}")
        depth = 1
        i = m.end()
        while i < len(bib_text) and depth > 0:
            if bib_text[i] == "{":
                depth += 1
            elif bib_text[i] == "}":
                depth -= 1
            i += 1
        if depth != 0:
            raise ValueError(f"Unbalanced braces in BibTeX entry {key}")
        body = bib_text[m.end() : i - 1]
        year_m = re.search(r"\byear\s*=\s*\{?(\d{4})\}?", body)
        title_m = re.search(r"\btitle\s*=\s*\{((?:[^{}]|\{[^{}]*\})*)\}", body)
        entries[key] = {
            "type": entry_type,
            "year": year_m.group(1) if year_m else "",
            "title": title_m.group(1) if title_m else "",
            "raw": body,
        }
        pos = i
    return entries


def check_latex_and_bib(tex: str, bib_text: str) -> tuple[list[str], dict[str, Any]]:
    errors: list[str] = []
    clean = _strip_tex_comments(tex)

    # Brace balance (skip escaped braces \{ \})
    depth = 0
    i = 0
    while i < len(clean):
        if clean[i] == "\\" and i + 1 < len(clean) and clean[i + 1] in "{}%":
            i += 2
            continue
        if clean[i] == "{":
            depth += 1
        elif clean[i] == "}":
            depth -= 1
            if depth < 0:
                errors.append("Unbalanced closing '}' in main.tex")
                break
        i += 1
    if depth != 0:
        errors.append(f"Unbalanced braces in main.tex (final depth={depth})")

    # Environment balance
    stack: list[str] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", clean):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            stack.append(env)
        else:
            if not stack or stack[-1] != env:
                errors.append(f"Mismatched \\end{{{env}}} (stack tail={stack[-1] if stack else None})")
                break
            stack.pop()
    if stack:
        errors.append(f"Unclosed environments in main.tex: {stack}")

    # Labels & references
    labels = re.findall(chr(92)*2 + "label" + r"\{([^}]+)\}", clean)
    if len(labels) != len(set(labels)):
        dups = [l for l in set(labels) if labels.count(l) > 1]
        errors.append(f"Duplicate labels in main.tex: {dups}")
    label_set = set(labels)
    refs = set(re.findall(r"\\(?:ref|eqref)\{([^}]+)\}", clean))
    undef_refs = sorted(refs - label_set)
    if undef_refs:
        errors.append(f"Undefined {chr(92)}ref / {chr(92)}eqref targets: {undef_refs}")
    unref_core = sorted(
        l for l in label_set
        if l.startswith(("cn:tab:", "cn:thm:")) and l not in refs
    )
    if unref_core:
        errors.append(f"Unreferenced table/theorem labels: {unref_core}")

    # Citations & BibTeX checks
    entries = parse_bib_entries(bib_text)
    cite_keys: set[str] = set()
    for m in re.finditer(r"\\(?:cite|citep|citet|citealt|citealp)\*?(?:\[[^\]]*\])*\{([^}]+)\}", clean):
        for k in m.group(1).split(","):
            kk = k.strip()
            if kk:
                cite_keys.add(kk)
    bib_keys = set(entries.keys())
    undef_cites = sorted(cite_keys - bib_keys)
    uncited = sorted(bib_keys - cite_keys)
    if undef_cites:
        errors.append(f"Undefined citations: {undef_cites}")
    if uncited:
        errors.append(f"Uncited BibTeX entries: {uncited}")

    modern_count = 0
    for key, info in entries.items():
        if not info["year"].isdigit():
            errors.append(f"BibTeX entry {key} missing 4-digit year")
        elif int(info["year"]) >= 2022:
            modern_count += 1
        raw_low = info["raw"].lower()
        if "em-floatformer" in raw_low or "research/stage" in raw_low or "zenodo.org/records/" in raw_low:
            errors.append(f"Non-external internal reference detected in refs.bib: {key}")

    total_refs = len(entries)
    modern_frac = modern_count / total_refs if total_refs else 0.0
    if modern_count < 20:
        errors.append(f"Need >= 20 external refs >= 2022, got {modern_count}")
    if modern_frac < 0.65:
        errors.append(f"Need >= 65% modern refs >= 2022, got {modern_frac:.1%}")

    stats = {
        "labels": len(labels),
        "refs": len(refs),
        "bib_total": total_refs,
        "bib_ge_2022": modern_count,
        "bib_ge_2022_pct": round(100.0 * modern_frac, 2),
        "cited_count": len(cite_keys & bib_keys),
    }
    return errors, stats


def check_theorem_manifest_and_parity(repo_root: Path, pkg_dir: Path) -> tuple[list[str], dict[str, Any]]:
    errors: list[str] = []
    manifest = load_strict_json(pkg_dir / "theorem_manifest.json")
    tmap = load_strict_json(repo_root / "research/stage22_evidence/FORMAL_THEOREM_MAP.json")
    main_tex = (pkg_dir / "main.tex").read_bytes().decode("utf-8")
    main_tex_plain = _unescape_tex_code(main_tex)

    if manifest.get("implies_lora_impossibility") is not False:
        errors.append("theorem_manifest.json must set implies_lora_impossibility=false")
    if manifest.get("local_lean_invoked") is not False:
        errors.append("theorem_manifest.json must set local_lean_invoked=false")
    if manifest.get("scope_classification") != "FROZEN_INTERFACE_ONLY":
        errors.append("theorem_manifest.json scope_classification must be FROZEN_INTERFACE_ONLY")

    by_path = {x["file_path"]: x for x in tmap["files"]}
    mod_by_id = {m["id"]: m for m in manifest["modules"]}
    if set(mod_by_id.keys()) != {c[0] for c in C1_C5_FILES}:
        errors.append(f"Manifest module IDs mismatch: {sorted(mod_by_id.keys())}")
        return errors, {}

    seen_theorems: set[str] = set()
    tot_pub = tot_priv = tot_loc = tot_code = 0

    for cid, ns, fpath, cpath in C1_C5_FILES:
        mod = mod_by_id[cid]
        m_entry = by_path[fpath]
        cert = load_strict_json(repo_root / cpath)
        fe = cert["files"][0]

        raw_bytes = (repo_root / fpath).read_bytes()
        lf_bytes = raw_bytes.replace(b"\r\n", b"\n")
        crlf_bytes = lf_bytes.replace(b"\n", b"\r\n")
        sha_lf = hashlib.sha256(lf_bytes).hexdigest()
        sha_crlf = hashlib.sha256(crlf_bytes).hexdigest()

        if mod["sha256_lf"] != sha_lf or sha_lf != m_entry["sha256"]:
            errors.append(f"{cid}: LF SHA-256 mismatch")
        if mod["sha256_raw_crlf"] != sha_crlf or sha_crlf != fe["sha256"]:
            errors.append(f"{cid}: canonical CRLF SHA-256 mismatch")
        if mod["public_theorem_count"] != m_entry["public_theorem_count"] or mod["public_theorem_count"] != fe["audited_count"]:
            errors.append(f"{cid}: public theorem count mismatch")
        if mod["private_lemma_count"] != m_entry["private_lemma_count"]:
            errors.append(f"{cid}: private lemma count mismatch")
        if mod["total_loc"] != m_entry["total_loc"] or mod["non_empty_code_loc"] != m_entry["non_empty_code_loc"]:
            errors.append(f"{cid}: LOC mismatch")
        if mod["banned_token_hits"] != 0 or m_entry["banned_token_hits"] != 0:
            errors.append(f"{cid}: nonzero banned token hits")

        expected_names = set(m_entry["public_theorem_names"])
        manifest_names = {t["name"] for t in mod["theorems"]}
        cert_names = {k.split(".")[-1] for k in fe["theorems"]}
        if not (expected_names == manifest_names == cert_names):
            errors.append(f"{cid}: theorem name set mismatch")

        lean_lines = lf_bytes.decode("utf-8").splitlines()
        for t in mod["theorems"]:
            tname = t["name"]
            seen_theorems.add(tname)
            if sorted(t["axioms"]) != EXPECTED_AXIOMS:
                errors.append(f"{cid}.{tname}: unexpected axioms {t['axioms']}")
            line_idx = t["line"] - 1
            if not (0 <= line_idx < len(lean_lines)) or not re.match(
                rf"^(?:noncomputable\s+)?theorem\s+{re.escape(tname)}\b", lean_lines[line_idx]
            ):
                errors.append(f"{cid}.{tname}: line anchor {t['line']} mismatch")
            if not re.search(rf"\b{re.escape(tname)}\b", main_tex_plain):
                errors.append(f"Theorem missing from main.tex: {cid}.{tname}")

        tot_pub += mod["public_theorem_count"]
        tot_priv += mod["private_lemma_count"]
        tot_loc += mod["total_loc"]
        tot_code += mod["non_empty_code_loc"]

    cloud_ci_total = next(x["theorem_count"] for x in tmap["by_ci_status"] if x["ci_status"] == "VERIFIED_IN_CLOUD_CI")
    other_ci_total = cloud_ci_total - tot_pub
    if (tot_pub, tot_priv, tot_loc, tot_code) != (139, 158, 13259, 11827):
        errors.append(f"Unexpected C1..C5 totals: {(tot_pub, tot_priv, tot_loc, tot_code)}")
    if manifest["totals"]["public_theorem_count"] != tot_pub or manifest["totals"]["private_lemma_count"] != tot_priv:
        errors.append("Manifest totals block disagrees with module sums")
    pp = manifest["portfolio_partition"]
    if (
        pp.get("companion_note_public_theorems") != 139
        or pp.get("frozen_11file_other_public_theorems") != other_ci_total
        or pp.get("frozen_11file_total_public_theorems") != cloud_ci_total
    ):
        errors.append(f"Portfolio frozen 11-file partition mismatch: {pp}")

    v3_total = None
    v3_paper_a = None
    if load_formal_ssot_counts is not None:
        ssot = load_formal_ssot_counts(repo_root)
        v3_total = int(ssot.get("verified_public_declarations_count", 0))
        v3_paper_a = int(ssot.get("paper_a_total_verified", 0))
        if int(ssot.get("companion_note_frozen_baseline", 0)) != 139:
            errors.append(f"V3 SSOT companion_note_frozen_baseline mismatch: {ssot}")
        if pp.get("v3_ssot_paper_a_public_declarations") != v3_paper_a:
            errors.append(
                f"Manifest v3_ssot_paper_a_public_declarations ({pp.get('v3_ssot_paper_a_public_declarations')}) != V3 SSOT ({v3_paper_a})"
            )
        if pp.get("v3_ssot_total_verified_public_declarations") != v3_total:
            errors.append(
                f"Manifest v3_ssot_total_verified_public_declarations ({pp.get('v3_ssot_total_verified_public_declarations')}) != V3 SSOT ({v3_total})"
            )

    return errors, {
        "public_theorems": tot_pub,
        "private_lemmas": tot_priv,
        "total_loc": tot_loc,
        "code_loc": tot_code,
        "unique_theorem_ids_in_tex": len(seen_theorems),
        "frozen_11file_other_theorems": other_ci_total,
        "v3_ssot_paper_a_declarations": v3_paper_a,
        "v3_ssot_total_verified": v3_total,
    }


def check_zero_overlap(repo_root: Path, pkg_dir: Path) -> tuple[list[str], dict[str, Any]]:
    errors: list[str] = []
    main_tex = (pkg_dir / "main.tex").read_bytes().decode("utf-8")
    main_plain = _unescape_tex_code(main_tex)
    cn_labels = set(re.findall(chr(92)*2 + "label" + r"\{([^}]+)\}", _strip_tex_comments(main_tex)))

    # 1. Zero overlap with ALL Paper A Cloud-CI theorem/declaration identifiers (frozen 38 + Unwrap 16 + P04 8 = 62).
    tmap = load_strict_json(repo_root / "research/stage22_evidence/FORMAL_THEOREM_MAP.json")
    paper_a_core_thms: set[str] = set()
    for x in tmap["files"]:
        if x["ci_status"] == "VERIFIED_IN_CLOUD_CI" and "stage12_math" not in x["file_path"]:
            paper_a_core_thms.update(x["public_theorem_names"])
    v3_map_path = repo_root / "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json"
    if v3_map_path.exists():
        v3_map = load_strict_json(v3_map_path)
        for decl in v3_map.get("declarations", []):
            if (
                decl.get("visibility") == "public"
                and decl.get("ci_status") == "VERIFIED_IN_CLOUD_CI"
                and "stage12_math" not in str(decl.get("file_path", ""))
            ):
                name = decl.get("name")
                if isinstance(name, str) and name:
                    paper_a_core_thms.add(name)
    leaked_thms = sorted(t for t in paper_a_core_thms if re.search(rf"\b{re.escape(t)}\b", main_plain))
    if leaked_thms:
        errors.append(f"Paper A core/Stage22 theorem identifiers leaked into main.tex: {leaked_thms}")

    # 2. Zero shared LaTeX labels & 10-word prose shingles across the 3 canonical v2 sibling manuscripts.
    pa_v2_path = repo_root / "publication/stage22_paper_a_v2/main.tex"
    pb_v2_path = repo_root / "publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex"
    ml_v2_path = repo_root / "publication/stage22_main_ml_v2/main.tex"

    pa_tex = pa_v2_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
    pb_tex = pb_v2_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
    ml_tex = ml_v2_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")

    pa_labels = set(re.findall(chr(92)*2 + "label" + r"\{([^}]+)\}", _strip_tex_comments(pa_tex)))
    pb_labels = set(re.findall(chr(92)*2 + "label" + r"\{([^}]+)\}", _strip_tex_comments(pb_tex)))
    ml_labels = set(re.findall(chr(92)*2 + "label" + r"\{([^}]+)\}", _strip_tex_comments(ml_tex)))
    shared_pa_labels = sorted(cn_labels & pa_labels)
    shared_pb_labels = sorted(cn_labels & pb_labels)
    shared_ml_labels = sorted(cn_labels & ml_labels)
    if shared_pa_labels:
        errors.append(f"Shared labels with Paper A v2: {shared_pa_labels}")
    if shared_pb_labels:
        errors.append(f"Shared labels with Paper B v2: {shared_pb_labels}")
    if shared_ml_labels:
        errors.append(f"Shared labels with Main ML v2: {shared_ml_labels}")

    # 3. 10-word verbatim prose overlap against Paper A v2, Paper B v2, Main ML v2.
    cn_grams = _word_ngrams(_normalize_prose_words(main_tex), 10)
    pa_grams = _word_ngrams(_normalize_prose_words(pa_tex), 10)
    pb_grams = _word_ngrams(_normalize_prose_words(pb_tex), 10)
    ml_grams = _word_ngrams(_normalize_prose_words(ml_tex), 10)

    ov_pa = len(cn_grams & pa_grams)
    ov_pb = len(cn_grams & pb_grams)
    ov_ml = len(cn_grams & ml_grams)
    if ov_pa > 0:
        errors.append(f"Verbatim 10-gram overlap with Paper A v2: {ov_pa}")
    if ov_pb > 0:
        errors.append(f"Verbatim 10-gram overlap with Paper B v2: {ov_pb}")
    if ov_ml > 0:
        errors.append(f"Verbatim 10-gram overlap with Main ML v2: {ov_ml}")

    return errors, {
        "paper_a_core_theorems_checked": len(paper_a_core_thms),
        "paper_a_core_theorem_leaks": len(leaked_thms),
        "shared_labels_pa": len(shared_pa_labels),
        "shared_labels_pb": len(shared_pb_labels),
        "shared_labels_ml": len(shared_ml_labels),
        "shingle10_pa_v2": ov_pa,
        "shingle10_pb_v2": ov_pb,
        "shingle10_ml_v2": ov_ml,
        "cn_shingle10_total": len(cn_grams),
    }


def check_math_spotchecks() -> list[str]:
    errors: list[str] = []

    # C1: missing-square counterexample (D=2, h=(1, z), f(x)=4*x_2, delta=1)
    D, L, delta = 2.0, 4.0, 1.0
    s0 = L * math.sqrt(D)
    s1 = L * math.sqrt(D) / ((1.0 + delta ** 2) ** 1.5)
    draft_rhs = D * L / (s0 * delta ** 2)
    corrected_rhs = D * (L ** 2) / (s0 * delta ** 2)
    if not (s1 > draft_rhs and s1 <= corrected_rhs + 1e-12):
        errors.append("C1 missing-square counterexample check failed")

    # C1: paired quadrature norm, 2K -> K+1 Gram isometry, and Delta_eta bound
    c, K = 1.7, 4
    knots = [0.2, 0.4, 0.6, 0.8]
    def paired(E: float) -> list[float]:
        out: list[float] = []
        for ck in knots:
            uk = 1.0 if E >= ck else 0.0
            out.extend([c / math.sqrt(K) * math.sqrt(1.0 - uk), c / math.sqrt(K) * math.sqrt(uk)])
        return out
    def aug(E: float) -> list[float]:
        return [c / math.sqrt(2.0)] + [c / math.sqrt(2.0 * K) * (1.0 if E >= ck else -1.0) for ck in knots]
    for e1 in (0.1, 0.3, 0.5, 0.9):
        p1, a1 = paired(e1), aug(e1)
        if abs(sum(x * x for x in p1) - c * c) > 1e-12 or abs(sum(x * x for x in a1) - c * c) > 1e-12:
            errors.append("C1 paired/augmented norm check failed")
        for e2 in (0.1, 0.3, 0.5, 0.9):
            g_p = sum(x * y for x, y in zip(p1, paired(e2)))
            g_a = sum(x * y for x, y in zip(a1, aug(e2)))
            if abs(g_p - g_a) > 1e-12:
                errors.append("C1 2K -> K+1 Gram isometry failed")
    rho0, eta = 3.0, 0.5
    delta_eta = 2.0 * math.sqrt(D) * eta / (rho0 * (rho0 + math.sqrt(rho0 * rho0 - 2.0 * eta)))
    if not (delta_eta > 0 and math.isfinite(delta_eta)):
        errors.append("C1 Delta_eta finite check failed")

    # C2: Scope-boundary rank-2 band escape witness r^2 - (x-m)^2
    m_c, r_c = 2.0, 0.5
    def band_score(x: float) -> float:
        return (r_c * r_c - m_c * m_c) * 1.0 + 2.0 * m_c * x - 1.0 * (x * x)
    if not (band_score(1.0) < 0 and band_score(2.0) > 0 and band_score(3.0) < 0):
        errors.append("C2 rank-2 band escape witness failed")

    # C2: arbitrary-line quarter-turn quartet lower bound R/sqrt(2)
    R = 2.0
    pts = [(R, 0.0), (-R, 0.0), (0.0, R), (0.0, -R)]
    # Optimal diagonal line (u+v)/sqrt(2) hits exact max dist R/sqrt(2).
    diag_errs = [abs((x - y) / math.sqrt(2.0)) for x, y in pts]
    if abs(max(diag_errs) - R / math.sqrt(2.0)) > 1e-12:
        errors.append("C2 quarter-turn R/sqrt(2) tightness failed")

    # C3: midpoint barrier & spike factor at d=8, eps=1e-5
    d, eps = 8.0, 1e-5
    alpha = eps / (d * (1.0 - eps))
    A = 1.0 - eps + eps / d
    B = eps / d
    barrier = 0.5 * math.log(((A + B) * 0.5) ** 2 / (A * B))
    spike = alpha ** (-0.5)
    if abs(barrier - 6.103051) > 1e-4 or abs(spike - 894.4227) > 1e-2:
        errors.append(f"C3 constants mismatch: barrier={barrier}, spike={spike}")

    # C3: non-maximal flip counterexample (d=2, eps=0.5, t=(0.25, 0.75))
    def sm_ce(q: tuple[float, float], t: tuple[float, float], e: float) -> float:
        return -sum(ti * math.log((1.0 - e) * qi + e / 2.0) for qi, ti in zip(q, t))
    if not (sm_ce((0.0, 1.0), (0.25, 0.75), 0.5) < sm_ce((0.25, 0.75), (0.25, 0.75), 0.5)):
        errors.append("C3 non-maximal flip counterexample failed")

    # C3: Softmax Frobenius Jacobian exceeds sqrt(2)*eta for eta=0.1
    eta_s = 0.1
    s = (1.0 - eta_s, eta_s)
    s2 = sum(x * x for x in s)
    s3 = sum(x ** 3 for x in s)
    jfrob = math.sqrt(s2 - 2.0 * s3 + s2 * s2)
    if not (abs(jfrob - 2.0 * eta_s * (1.0 - eta_s)) < 1e-12 and jfrob > math.sqrt(2.0) * eta_s):
        errors.append("C3 Softmax Jacobian counterexample failed")

    # C4: simultaneous grammar slope-only counterexample & 71x/81x & Gram optimality
    # Legal: (2+z, -2-z), Foreign: (z, 1-z)
    if not (max(2.0, -2.0) > max(0.0, 1.0) and max(0.0, 0.0) < max(-2.0, 3.0)):
        errors.append("C4 knife-edge counterexample failed")
    if (1.0 + 7.0 / 0.1) != 71.0 or (1.0 + 8.0 / 0.1) != 81.0:
        errors.append("C4 decision weight ratios failed")
    a_n, b_n, rho = 1.5, 1.5, 0.0
    tr_g = a_n * a_n + b_n * b_n
    det_g = a_n * a_n * b_n * b_n * (1.0 - rho * rho)
    if abs(tr_g * tr_g - 4.0 * det_g) > 1e-12:
        errors.append("C4 Gram optimality failed")

    # C5: O(2) chiral witness, non-Hermitian separation, row-support-2 escape, dual-simplex collision
    w1, w2 = (1.0 + 0j, 1j), (1.0 + 0j, -1j)
    u_p = (1.0 + 0j, 1.0 + 1j)
    q1 = sum(wj * (uj ** 2) for wj, uj in zip(w1, u_p))
    q2 = sum(wj * (uj ** 2) for wj, uj in zip(w2, u_p))
    if not (abs(abs(q1) ** 2 - 1.0) < 1e-12 and abs(abs(q2) ** 2 - 9.0) < 1e-12):
        errors.append("C5 non-Hermitian conjugation separation failed")
    # Entrywise phase-flip in row with support 2 shifts (A^H A)_{01}
    a00, a01 = 1.0 + 0j, 1.0 + 0j
    before = a00.conjugate() * a01
    after = (-a00).conjugate() * a01
    if abs(after - before) < 1.0:
        errors.append("C5 row-support-2 escape witness failed")
    # Dual simplex collision (1,1,i) vs (1,1,-i) for P=[e0,e1]
    v1, v2 = (1+0j, 1+0j, 1j), (1+0j, 1+0j, -1j)
    if not (v1[:2] == v2[:2] and all(abs(x) == abs(y) for x, y in zip(v1, v2))):
        errors.append("C5 dual-simplex collision witness failed")
    # Check global non-U1 equivalence of v1 and v2
    c_ratio = v2[0] / v1[0]
    if abs(v2[2] - c_ratio * v1[2]) < 1.0:
        errors.append("C5 dual-simplex witness unexpectedly U1-equivalent")
    # Suppress unused cmath warning by checking polar phase magnitude
    if abs(cmath.phase(w1[1]) + cmath.phase(w2[1])) > 1e-12:
        errors.append("C5 conjugate phase check failed")

    return errors


def check_hygiene_and_sums(pkg_dir: Path, verify_sums: bool = True) -> list[str]:
    errors: list[str] = []
    files = sorted(
        p for p in pkg_dir.rglob("*")
        if p.is_file()
    )
    for p in files:
        rel = p.relative_to(pkg_dir).as_posix()
        if "__pycache__" in rel or rel.endswith((".pyc", ".pyo")):
            errors.append(f"Forbidden bytecode/cache artifact: {rel}")
            continue
        raw = p.read_bytes()
        if raw.startswith(b"\xef\xbb\xbf"):
            errors.append(f"UTF-8 BOM detected: {rel}")
        if b"\r" in raw:
            errors.append(f"Non-LF line ending (CR byte) detected: {rel}")
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            errors.append(f"Invalid UTF-8 in {rel}: {exc}")
            continue
        if p.suffix == ".json":
            try:
                load_strict_json(p)
            except ValueError as exc:
                errors.append(f"Strict JSON failure in {rel}: {exc}")
        if rel not in {"check_companion_note.py", "tests/test_companion_note.py"}:
            errors.extend(scan_host_and_user_leaks(text, rel))

    sums_path = pkg_dir / "SHA256SUMS"
    if verify_sums:
        if not sums_path.exists():
            errors.append("Missing SHA256SUMS")
        else:
            expected_entries = []
            for p in files:
                rel = p.relative_to(pkg_dir).as_posix()
                if rel == "SHA256SUMS":
                    continue
                digest = hashlib.sha256(p.read_bytes()).hexdigest()
                expected_entries.append((rel, digest))
            expected_entries.sort(key=lambda pair: pair[0].encode("utf-8"))
            actual_lines = sums_path.read_bytes().decode("utf-8").splitlines()
            expected_lines = [f"{d}  {r}" for r, d in expected_entries]
            if actual_lines != expected_lines:
                errors.append("SHA256SUMS mismatch or non-POSIX sort order")
    return errors


def run_all_checks(repo_root: Path = REPO_ROOT, pkg_dir: Path = PKG_DIR, verify_sums: bool = True) -> dict[str, Any]:
    all_errors: list[str] = []
    main_tex = (pkg_dir / "main.tex").read_bytes().decode("utf-8")
    refs_bib = (pkg_dir / "refs.bib").read_bytes().decode("utf-8")
    readme_md = (pkg_dir / "README.md").read_bytes().decode("utf-8")

    # 1. Manifest + 139-theorem parity
    e1, s_manifest = check_theorem_manifest_and_parity(repo_root, pkg_dir)
    all_errors.extend(e1)

    # 2. Zero overlap
    e2, s_overlap = check_zero_overlap(repo_root, pkg_dir)
    all_errors.extend(e2)

    # 3. Internal leaks & scope boundary (audit BOTH main.tex AND refs.bib)
    all_errors.extend(scan_internal_leaks(main_tex, check_cross_paper=True))
    all_errors.extend(scan_internal_leaks(refs_bib, check_cross_paper=False))
    all_errors.extend(scan_host_and_user_leaks(readme_md, "README.md"))
    all_errors.extend(check_scope_boundary_claims(main_tex))

    # 4. LaTeX & BibTeX
    e4, s_latex = check_latex_and_bib(main_tex, refs_bib)
    all_errors.extend(e4)

    # 5. Math spot-checks
    all_errors.extend(check_math_spotchecks())

    # 6. Hygiene & SHA256SUMS
    all_errors.extend(check_hygiene_and_sums(pkg_dir, verify_sums=verify_sums))

    return {
        "status": "PASS" if not all_errors else "FAIL",
        "error_count": len(all_errors),
        "errors": all_errors,
        "manifest": s_manifest,
        "overlap": s_overlap,
        "latex": s_latex,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Stage 22 Companion Short Theory Note.")
    parser.add_argument("--no-sums", action="store_true", help="Skip SHA256SUMS verification (useful before regenerating sums).")
    args = parser.parse_args(argv)
    report = run_all_checks(verify_sums=not args.no_sums)
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
    return 0 if report["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
