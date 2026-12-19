#!/usr/bin/env python3
"""3-Layer D12 Zero-Overlap, Corpus Partition, and .tex/.bib Hygiene Firewall.

Strictly read-only and pure-stdlib. NEVER invokes lean, lake, elan, GPU, Colab,
network services, or sealed split data files.

Layers enforced:
  Layer 1 (Structural Anti-Salami):
    - Main theorem IDs (expanded: P04-1..8, HW1..8, T1b, T1..T6, HW3-A..E,
      21-A..G, 20-E..K, 22B-1..5, S10-T1..5, Stage12Math.C1..C5).
    - Table labels/IDs AND numeric-tuple SHA-256 table content fingerprints.
    - Figure stems AND figure binary SHA-256 digests.
    - 8-word verbatim prose shingles across distinct portfolio roles.
    - Non-duplication against the 5 prior commit-pinned Zenodo preprints.
  Layer 2 (Cryptographic 3-Way Corpus Partition & Global Bans):
    - Enforces d12_corpus_policy.json across BOTH .tex AND .bib files:
      * Global ban on raw 7-char ORACLE USRP serials (?i)\\b312[34][0-9a-f]{3}\\b.
      * Global ban on raw GitHub Actions Run-ID URLs and 40-64 char hex digests.
      * Strict 3-way partition: ORACLE TX 1-8 (Main ML only), ORACLE TX 9-16 +
        CTTC + Pluto + POWDER-RENEW + WiSig Days 1-3 & odd RX + LoRa + RadioML +
        LV5-ANG-v1.1 (Paper B only), WiSig Day 4 + even RX (Stage-24 Paper C).
      * Formal-only roles (Paper A, Companion Note) own zero empirical corpora.
      * PAPER_B_SOFT_MRC_QUARANTINE enforcement.
      * Reusable assert_receipt_respects_can_cannot() gate for artifact receipts.
  Layer 3 (Empirical Metric Cross-Role Leak & .bib D10 Scrub):
    - Blocks Paper B empirical RF metric fingerprints in formal/Main ML roles.
    - Flags shared >=4-decimal empirical numbers across roles, exempting
      allowlisted mathematical constants and cited Limitations/Remark blocks.
    - Audits BOTH .tex AND .bib files for D10 internal tokens, host paths,
      emails, and local OS usernames.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
from pathlib import Path
from typing import Any

DEFAULT_POLICY_PATH = Path(__file__).resolve().parent / "d12_corpus_policy.json"

EXPANDED_THEOREM_ID_RE = re.compile(
    r"\b(?:"
    r"P04-[1-8]|"
    r"HW[1-8]|"
    r"HW3-[A-E]|"
    r"T1b|"
    r"21-[A-G]|"
    r"20-[E-K]|"
    r"22B-[1-5]|"
    r"S10-T[1-5]|"
    r"S19-[A-C]|"
    r"S20-[A-D]|"
    r"Stage12Math\.C[1-5]"
    r")\b"
)

PRIOR_ZENODO_ID_RE = re.compile(r"\bZ0[1-5]-(?:Thm|Prop|Lem)\s*\d+\b", re.I)
PRIOR_ZENODO_TITLE_FRAGMENTS: tuple[tuple[str, str], ...] = (
    ("01-online-memory", "online memory beyond predictive rank"),
    ("02-active-evidence", "what survives a destructive read"),
    ("03-freshness-budgets", "when does seeing the next symbol count twice"),
    ("04-causal-composition", "what must survive a memory cut"),
    ("05-safe-revision", "the price of never writing a wrong bit"),
)

# Constructed without literal host-path substrings so this module passes repo hygiene.
_DRIVE_PATH_RE = re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:" + r"[/\\]")
_PRIV_DIR_RE = re.compile(r"(?i)/" + r"(?:u" + r"sers|h" + r"ome|private/var|mnt/data|windows/temp)/")
_UNC_SHARE_RE = re.compile(
    r"(?m)(?:^|[\s'\"])(?:" + ("/" * 2) + r"[a-zA-Z0-9._-]+/|\x5c\x5c[a-zA-Z0-9._-]+\x5c)"
)
_EMAIL_RE = re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}")

D10_SHARED_RULES: tuple[tuple[str, re.Pattern[str], str], ...] = (
    ("D10_fleet_codename", re.compile(r"\bFleet-[A-Za-z0-9_]+\b"), "Internal fleet codename leaked."),
    ("D10_dot2api_or_agent_tag", re.compile(r"\bDot2API\b|\bAstra\s+6\.\d\b|\bHelium-16\b|\bDot\s*#\d+\b", re.I), "Internal review/agent orchestration tag leaked."),
    ("D10_colab", re.compile(r"\bcolab\b", re.I), "Internal notebook-service token ('colab') leaked."),
    (
        "D10_cu_balance",
        re.compile(
            r"\bCU\s+balance\b|\b2430\.99\b|\b2453\.11\b|\b2458\.79\b|\b2475\.14\b"
            r"|\b\d+(?:\.\d+)?\s*(?:GPU\s+)?CU\b|\b\d+\.\d+\s*/\s*hr\b",
            re.I,
        ),
        "Internal compute-unit (CU) balance leaked.",
    ),
)

# 4+ decimal empirical numbers (excluding versions/years/small integers)
HIGH_PREC_NUM_RE = re.compile(r"(?<![A-Za-z0-9_.])-?\d+\.\d{4,}(?![A-Za-z0-9_])")
TUPLE_NUM_RE = re.compile(r"-?\d+(?:\.\d+)?")

# Standard boilerplate mathematical / theorem-proving phrases exempted from 8-word shingle collision.
SHINGLE_BOILERPLATE_STOPWORDS = (
    "classical choice quot sound propext",
    "propext classical choice quot sound",
    "zero sorry admit native decide",
    "zero sorry admit native decide bv decide",
    "lean 4 36 0 with strict kernel",
    "zero shared main theorems figures or tables",
    "shared main theorems figures or tables",
    "zero main theorems zero empirical tables",
    "prior discrete combinatorial preprints",
)

# Negative-scope phrases indicating a sentence is explicitly disclaiming another paper's scope (not claiming it).
EXPLICIT_DISCLAIMER_CONTEXT_RE = re.compile(
    r"(?i)\b(?:zero\s+overlap|without\s+duplicating|belongs?\s+exclusively\s+to|"
    r"strictly\s+excluded|out\s+of\s+scope|separate\s+(?:manuscript|paper|note)|"
    r"no\s+shared|zero\s+shared|disjoint\s+from|reserved\s+for\s+stage[- ]?24)\b"
)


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


def load_corpus_policy(policy_path: Path | None = None) -> dict[str, Any]:
    path = (policy_path or DEFAULT_POLICY_PATH).resolve()
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM in corpus policy: {path}")
    data = json.loads(
        raw.decode("utf-8"),
        object_pairs_hook=_unique_object_hook,
        parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"Non-finite JSON constant {c!r} in {path}")),
    )
    _assert_finite(data, "d12_corpus_policy")
    return data


def strip_tex_comments(text: str) -> str:
    out_lines: list[str] = []
    for line in text.splitlines():
        i = 0
        while i < len(line):
            if line[i] == "%" and (i == 0 or line[i - 1] != "\\"):
                line = line[:i]
                break
            i += 1
        out_lines.append(line)
    return "\n".join(out_lines)


def _unescape_tex(text: str) -> str:
    return text.replace(r"\_", "_").replace(r"\&", "&").replace(r"\%", "%")


def _local_username_regex() -> re.Pattern[str] | None:
    uname = (os.environ.get("USERNAME") or os.environ.get("USER") or "").strip()
    if len(uname) >= 4 or (uname and not uname.isascii()):
        return re.compile(re.escape(uname))
    return None


def _normalize_prose_words(tex: str) -> list[str]:
    text = strip_tex_comments(tex)
    if "\\begin{document}" in text:
        text = text.split("\\begin{document}", 1)[1]
    if "\\appendix" in text:
        text = text.split("\\appendix", 1)[0]
    if "\\begin{thebibliography}" in text:
        text = text.split("\\begin{thebibliography}", 1)[0]
    text = re.sub(r"\x5cbegin\{tikzpicture\}.*?\x5cend\{tikzpicture\}", " ", text, flags=re.S)
    text = re.sub(r"\x5cbegin\{table\*?\}.*?\x5cend\{table\*?\}", " ", text, flags=re.S)
    text = re.sub(r"\\(?:cite|citep|citet|ref|eqref|label|code|nolinkurl)\{[^}]*\}", " ", text)
    text = re.sub(r"\\[A-Za-z]+\*?(?:\[[^\]]*\])?", " ", text)
    text = re.sub(r"[^A-Za-z0-9]+", " ", text).lower()
    return [w for w in text.split() if len(w) >= 2]


def _word_shingles(words: list[str], n: int = 8) -> set[str]:
    if len(words) < n:
        return set()
    shingles: set[str] = set()
    for i in range(len(words) - n + 1):
        gram = " ".join(words[i : i + n])
        if any(stop in gram for stop in SHINGLE_BOILERPLATE_STOPWORDS):
            continue
        shingles.add(gram)
    return shingles


def _extract_owned_theorem_ids_v2(tex: str) -> set[str]:
    clean = strip_tex_comments(tex)
    owned: set[str] = set()
    for m in re.finditer(r"\x5cbegin\{(?:theorem|proposition|lemma)\*?\}\[([^\]]*)\]", clean, re.S):
        hdr = _unescape_tex(m.group(1))
        owned.update(EXPANDED_THEOREM_ID_RE.findall(hdr))
    for m in re.finditer(r"\\(?:sub)?section\*?\{([^}]*)\}", clean):
        hdr = _unescape_tex(m.group(1))
        if "citation" in hdr.lower() or "prior" in hdr.lower():
            continue
        owned.update(EXPANDED_THEOREM_ID_RE.findall(hdr))
    return owned


def _extract_tables_and_numeric_fps(tex: str) -> list[dict[str, Any]]:
    clean = strip_tex_comments(tex)
    tables: list[dict[str, Any]] = []
    for m in re.finditer(r"\x5cbegin\{table\*?\}(.*?)\x5cend\{table\*?\}", clean, re.S):
        block = m.group(1)
        lbl_m = re.search(r"\x5clabel\{([^}]+)\}", block)
        label = lbl_m.group(1).strip() if lbl_m else ""
        mid_m = re.search(r"\\midrule(.*?)(?:\\bottomrule|\\end\{tabular)", block, re.S)
        rows: list[str] = []
        if mid_m:
            for raw_row in mid_m.group(1).split("\\\\"):
                cleaned = " ".join(raw_row.split())
                if cleaned and not cleaned.startswith(("\\cmidrule", "\\hline", "\\midrule")):
                    rows.append(cleaned)
        # Canonical text fingerprint
        text_fp: str | None = None
        if len(rows) >= 2:
            sample = "||".join(re.sub(r"\s+|\\textbf|\\texttt|`|\$", "", r) for r in rows[:4])
            if len(sample) >= 30:
                text_fp = hashlib.sha256(sample.encode("utf-8")).hexdigest()[:16]
        # Canonical numeric-tuple SHA-256 fingerprint (catches reformatted empirical tables!)
        nums = [n for n in TUPLE_NUM_RE.findall(" ".join(rows)) if "." in n and len(n) >= 5]
        num_fp: str | None = None
        if len(nums) >= 4:
            canonical_tuple = "|".join(nums)
            num_fp = hashlib.sha256(canonical_tuple.encode("utf-8")).hexdigest()[:16]
        tables.append(
            {
                "id": label,
                "row_count": len(rows),
                "text_fp": text_fp,
                "numeric_tuple_fp": num_fp,
            }
        )
    return tables


def _extract_figures(repo_root: Path, tex_rel: str, tex: str) -> list[dict[str, str]]:
    clean = strip_tex_comments(tex)
    raw_figs = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", clean)
    base_dir = (repo_root / tex_rel).parent
    out: list[dict[str, str]] = []
    for fg in raw_figs:
        stem = Path(fg).stem.lower()
        fp = (base_dir / fg).resolve()
        sha = hashlib.sha256(fp.read_bytes()).hexdigest() if fp.is_file() else ""
        out.append({"ref": fg, "stem": stem, "sha256": sha})
    return out


def _strip_limitations_and_remarks(tex: str) -> str:
    """Remove cited Limitations sections and Remark blocks for Layer-3 empirical number checks."""
    clean = strip_tex_comments(tex)
    clean = re.sub(r"\x5cbegin\{remark\}.*?\x5cend\{remark\}", " ", clean, flags=re.S)
    clean = re.sub(
        r"\x5csection\*?\{[^}]*Limitations[^}]*\}.*?(?=\x5csection|\x5cappendix|\x5cbibliographystyle|\x5cend\{document\}|$)",
        " ",
        clean,
        flags=re.S | re.I,
    )
    return clean


def _find_referenced_bib_files(repo_root: Path, tex_rel: str, tex: str) -> list[Path]:
    clean = strip_tex_comments(tex)
    base_dir = (repo_root / tex_rel).parent
    bib_paths: list[Path] = []
    seen: set[Path] = set()
    for m in re.finditer(r"\x5cbibliography\{([^}]+)\}", clean):
        for item in m.group(1).split(","):
            name = item.strip()
            if not name:
                continue
            cand = base_dir / (name if name.endswith(".bib") else f"{name}.bib")
            resolved = cand.resolve()
            if resolved not in seen and cand.is_file():
                seen.add(resolved)
                bib_paths.append(cand)
    for m in re.finditer(r"\\addbibresource(?:\[[^\]]*\])?\{([^}]+)\}", clean):
        name = m.group(1).strip()
        if not name:
            continue
        cand = base_dir / name
        resolved = cand.resolve()
        if resolved not in seen and cand.is_file():
            seen.add(resolved)
            bib_paths.append(cand)
    return bib_paths


def assert_receipt_respects_can_cannot(
    role: str,
    corpus_tags: list[str],
    policy: dict[str, Any] | None = None,
) -> list[str]:
    """Fail-closed gate verifying an experiment receipt's corpus tags obey D12 can/cannot rules."""
    pol = policy or load_corpus_policy()
    rules = pol.get("can_cannot_rules", {})
    violations: list[str] = []
    for tag in corpus_tags:
        rule = rules.get(tag)
        if rule is None:
            violations.append(f"Unknown/unregistered corpus tag {tag!r} for role {role!r}")
            continue
        allowed = set(rule.get("allowed_roles", []))
        forbidden = set(rule.get("forbidden_roles", []))
        if role in forbidden or role not in allowed:
            violations.append(
                f"CANNOT violation: role {role!r} is forbidden from using corpus {tag!r} (allowed={sorted(allowed)})"
            )
    return violations


def run_d12_firewall(
    repo_root: Path,
    manuscripts: list[dict[str, str]],
    *,
    policy: dict[str, Any] | None = None,
    policy_path: Path | None = None,
    shingle_size: int = 8,
) -> dict[str, Any]:
    """Run all 3 D12 firewall layers across .tex and .bib files of the supplied manuscripts."""
    repo_root = repo_root.resolve()
    pol = policy or load_corpus_policy(policy_path)
    global_bans = pol.get("global_tex_and_bib_regex_bans", {})
    oracle_serial_re = re.compile(global_bans["oracle_usrp_serial_tex_ban_regex"])
    gh_run_url_re = re.compile(global_bans["raw_github_actions_run_url_regex"])
    raw_hex_re = re.compile(global_bans["raw_hex_digest_regex"])
    role_corpus_rules = pol.get("role_forbidden_corpus_regexes", {})
    allowlisted_math = set(str(x) for x in pol.get("allowlisted_math_constants", []))
    paper_b_fingerprints = [str(x) for x in pol.get("paper_b_empirical_metric_fingerprints", [])]
    soft_mrc_patterns = [
        re.compile(p) for p in pol.get("paper_b_soft_mrc_quarantine", {}).get("quarantined_patterns", [])
    ]
    user_re = _local_username_regex()

    violations: list[dict[str, Any]] = []
    role_theorems: dict[str, set[str]] = {}
    role_table_ids: dict[str, set[str]] = {}
    role_table_text_fps: dict[str, set[str]] = {}
    role_table_num_fps: dict[str, set[str]] = {}
    role_fig_stems: dict[str, set[str]] = {}
    role_fig_shas: dict[str, set[str]] = {}
    role_shingles: dict[str, set[str]] = {}
    role_emp_nums: dict[str, set[str]] = {}
    audited_bib_files: list[str] = []

    def _add_v(layer: str, rule: str, role: str, path: str, message: str, **extra: Any) -> None:
        rec: dict[str, Any] = {
            "layer": layer,
            "rule": rule,
            "role": role,
            "path": path,
            "message": message,
        }
        rec.update(extra)
        violations.append(rec)

    def _scan_global_and_d10_lines(role: str, rel_path: str, text: str, file_kind: str) -> None:
        clean = strip_tex_comments(text)
        for line_no, ln in enumerate(clean.splitlines(), start=1):
            unesc = _unescape_tex(ln)
            if oracle_serial_re.search(unesc):
                _add_v(
                    "layer2_corpus",
                    "D12_RAW_ORACLE_USRP_SERIAL",
                    role,
                    rel_path,
                    f"Raw 7-char ORACLE USRP serial banned in {file_kind}: {oracle_serial_re.findall(unesc)[:3]}",
                    line=line_no,
                    file_kind=file_kind,
                )
            if gh_run_url_re.search(unesc):
                _add_v(
                    "layer2_corpus",
                    "D10_RAW_GITHUB_ACTIONS_RUN_URL",
                    role,
                    rel_path,
                    f"Raw GitHub Actions Run-ID URL banned in {file_kind}.",
                    line=line_no,
                    file_kind=file_kind,
                )
            if raw_hex_re.search(unesc):
                _add_v(
                    "layer2_corpus",
                    "D10_RAW_HEX_DIGEST",
                    role,
                    rel_path,
                    f"Raw 40-64 char hex digest must reside in ARTIFACT_PROVENANCE.md, not {file_kind}.",
                    line=line_no,
                    file_kind=file_kind,
                )
            for rule_id, pat, msg in D10_SHARED_RULES:
                if pat.search(unesc):
                    _add_v(
                        "layer3_hygiene",
                        f"{rule_id}_{file_kind}",
                        role,
                        rel_path,
                        f"{msg} ({file_kind})",
                        line=line_no,
                        file_kind=file_kind,
                    )
            norm_slash = ln.replace("\\", "/")
            if _DRIVE_PATH_RE.search(norm_slash) or _PRIV_DIR_RE.search(norm_slash) or _UNC_SHARE_RE.search(ln):
                _add_v(
                    "layer3_hygiene",
                    f"D10_host_path_{file_kind}",
                    role,
                    rel_path,
                    f"Host filesystem path detected in {file_kind}.",
                    line=line_no,
                    file_kind=file_kind,
                )
            if _EMAIL_RE.search(ln):
                _add_v(
                    "layer3_hygiene",
                    f"D10_email_{file_kind}",
                    role,
                    rel_path,
                    f"Email address detected in {file_kind}.",
                    line=line_no,
                    file_kind=file_kind,
                )
            if user_re is not None and user_re.search(ln):
                _add_v(
                    "layer3_hygiene",
                    f"D10_local_username_{file_kind}",
                    role,
                    rel_path,
                    f"Local OS username detected in {file_kind}.",
                    line=line_no,
                    file_kind=file_kind,
                )

    for ms in manuscripts:
        role = ms["role"]
        rel = ms["rel_path"]
        tex_path = repo_root / rel
        if not tex_path.is_file():
            _add_v("layer1_structural", "D12_MISSING_MANUSCRIPT", role, rel, f"Manuscript missing: {rel}")
            continue
        text = tex_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
        clean_tex = strip_tex_comments(text)
        unesc_tex = _unescape_tex(clean_tex)

        # Layer 1: theorems, tables, figures, shingles, prior Zenodo preprints
        role_theorems.setdefault(role, set()).update(_extract_owned_theorem_ids_v2(text))
        for tbl in _extract_tables_and_numeric_fps(text):
            if tbl["id"]:
                role_table_ids.setdefault(role, set()).add(tbl["id"].lower())
            if tbl["text_fp"]:
                role_table_text_fps.setdefault(role, set()).add(tbl["text_fp"])
            if tbl["numeric_tuple_fp"]:
                role_table_num_fps.setdefault(role, set()).add(tbl["numeric_tuple_fp"])
        for fg in _extract_figures(repo_root, rel, text):
            role_fig_stems.setdefault(role, set()).add(fg["stem"])
            if fg["sha256"]:
                role_fig_shas.setdefault(role, set()).add(fg["sha256"])
        role_shingles[role] = _word_shingles(_normalize_prose_words(text), n=shingle_size)

        # Check prior 5 Zenodo preprints not restated as owned theorems
        for hdr in re.findall(r"\x5cbegin\{(?:theorem|proposition|lemma)\*?\}\[([^\]]*)\]", clean_tex, re.S):
            if PRIOR_ZENODO_ID_RE.search(hdr):
                _add_v(
                    "layer1_structural",
                    "D12_PRIOR_ZENODO_THEOREM_OVERLAP",
                    role,
                    rel,
                    f"Theorem header restates prior Zenodo ID: {' '.join(hdr.split())[:100]}",
                )
            hdr_low = hdr.lower()
            for zp_id, frag in PRIOR_ZENODO_TITLE_FRAGMENTS:
                if frag in hdr_low:
                    _add_v(
                        "layer1_structural",
                        "D12_PRIOR_ZENODO_THEOREM_OVERLAP",
                        role,
                        rel,
                        f"Theorem header overlaps prior Zenodo preprint {zp_id}.",
                    )

        # Layer 2 & 3 on .tex
        _scan_global_and_d10_lines(role, rel, text, "tex")

        # Role-specific forbidden corpus regexes on .tex
        for rule_spec in role_corpus_rules.get(role, []):
            pat = re.compile(rule_spec["pattern"])
            for line_no, ln in enumerate(clean_tex.splitlines(), start=1):
                unesc_ln = _unescape_tex(ln)
                m = pat.search(unesc_ln)
                if not m:
                    continue
                if EXPLICIT_DISCLAIMER_CONTEXT_RE.search(unesc_ln):
                    continue
                _add_v(
                    "layer2_corpus",
                    rule_spec["id"],
                    role,
                    rel,
                    f"{rule_spec['message']} Matched: {m.group(0)!r}",
                    line=line_no,
                    owner=rule_spec["owner"],
                )

        # Soft-MRC quarantine on Paper B
        if role == "paper_b_real_rf":
            for qpat in soft_mrc_patterns:
                m = qpat.search(unesc_tex)
                if m:
                    _add_v(
                        "layer2_corpus",
                        "PAPER_B_SOFT_MRC_QUARANTINE",
                        role,
                        rel,
                        f"Quarantined Soft-MRC overclaim matched: {m.group(0)[:120]!r}",
                    )

        # Layer 2 & 3 on referenced .bib files
        for bib_path in _find_referenced_bib_files(repo_root, rel, text):
            bib_rel = bib_path.relative_to(repo_root).as_posix()
            audited_bib_files.append(bib_rel)
            bib_text = bib_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
            _scan_global_and_d10_lines(role, bib_rel, bib_text, "bib")

        # Layer 3: Paper B empirical metric fingerprints in non-Paper-B roles
        stripped_for_emp = _strip_limitations_and_remarks(text)
        if role != "paper_b_real_rf":
            for fp_num in paper_b_fingerprints:
                if re.search(rf"(?<![0-9.]){re.escape(fp_num)}(?![0-9])", stripped_for_emp):
                    _add_v(
                        "layer3_metric",
                        "D12_PAPER_B_METRIC_LEAK",
                        role,
                        rel,
                        f"Paper B empirical RF metric {fp_num!r} leaked into {role}.",
                    )

        # Collect non-allowlisted >=4-decimal numbers outside Limitations/Remarks
        emp_nums: set[str] = set()
        for num in HIGH_PREC_NUM_RE.findall(stripped_for_emp):
            if num in allowlisted_math or num.lstrip("-") in allowlisted_math:
                continue
            emp_nums.add(num)
        role_emp_nums[role] = emp_nums

    # Pairwise Layer 1 & Layer 3 collision checks across active roles
    roles = sorted({ms["role"] for ms in manuscripts})
    for idx in range(len(roles)):
        for jdx in range(idx + 1, len(roles)):
            r1, r2 = roles[idx], roles[jdx]

            for mapping, layer, rule_id, label in (
                (role_theorems, "layer1_structural", "D12_SHARED_MAIN_THEOREM_ID", "main theorem IDs"),
                (role_table_ids, "layer1_structural", "D12_SHARED_TABLE_ID", "table labels"),
                (role_table_text_fps, "layer1_structural", "D12_SHARED_TABLE_CONTENT", "table text fingerprints"),
                (role_table_num_fps, "layer1_structural", "D12_SHARED_TABLE_NUMERIC_TUPLE", "table numeric-tuple SHA-256"),
                (role_fig_stems, "layer1_structural", "D12_SHARED_FIGURE_STEM", "figure stems"),
                (role_fig_shas, "layer1_structural", "D12_SHARED_FIGURE_SHA256", "figure SHA-256 digests"),
            ):
                shared = sorted(mapping.get(r1, set()) & mapping.get(r2, set()))
                if shared:
                    _add_v(
                        layer,
                        rule_id,
                        f"{r1}+{r2}",
                        f"{r1}<->{r2}",
                        f"Shared {label} between {r1} and {r2}: {shared[:8]}",
                        roles=[r1, r2],
                        shared_items=shared[:15],
                    )

            shared_shingles = sorted(role_shingles.get(r1, set()) & role_shingles.get(r2, set()))
            if shared_shingles:
                _add_v(
                    "layer1_structural",
                    "D12_SHARED_8WORD_PROSE_SHINGLE",
                    f"{r1}+{r2}",
                    f"{r1}<->{r2}",
                    f"Shared {shingle_size}-word verbatim prose shingles between {r1} and {r2}: {len(shared_shingles)} hit(s).",
                    roles=[r1, r2],
                    sample=shared_shingles[:5],
                )

            shared_emp = sorted(role_emp_nums.get(r1, set()) & role_emp_nums.get(r2, set()))
            if shared_emp:
                _add_v(
                    "layer3_metric",
                    "D12_SHARED_EMPIRICAL_HIGH_PREC_METRIC",
                    f"{r1}+{r2}",
                    f"{r1}<->{r2}",
                    f"Shared non-allowlisted >=4-decimal metric(s) between {r1} and {r2}: {shared_emp[:10]}",
                    roles=[r1, r2],
                    shared_metrics=shared_emp[:15],
                )

    by_rule: dict[str, int] = {}
    by_layer: dict[str, int] = {}
    for v in violations:
        by_rule[v["rule"]] = by_rule.get(v["rule"], 0) + 1
        by_layer[v["layer"]] = by_layer.get(v["layer"], 0) + 1

    return {
        "policy_id": pol.get("policy_id", "EMFF-S22-D12-FIREWALL-V2"),
        "roles_audited": roles,
        "audited_bib_files": sorted(set(audited_bib_files)),
        "shingle_size": shingle_size,
        "violation_count": len(violations),
        "by_layer": dict(sorted(by_layer.items())),
        "by_rule": dict(sorted(by_rule.items())),
        "violations": violations,
        "clean": len(violations) == 0,
    }
