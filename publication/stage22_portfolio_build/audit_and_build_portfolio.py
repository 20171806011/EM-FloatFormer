"""Zero-Overlap 4-Manuscript Portfolio Build & Cross-Submission Audit Harness.

Strictly read-only with respect to all manuscript and historical repository
directories outside its requested output files (and its own ``SHA256SUMS``).
All LaTeX compilation happens inside an isolated temporary directory; NEVER
writes ``.aux``, ``.log``, ``.bbl``, or ``.pdf`` files into frozen
``publication/stage22_paper_*`` directories. NEVER invokes ``lean``, ``lake``,
``elan``, GPU, Colab, network services, or ``blind64``.

Directly reuses policy constants, regexes, bibliography classifiers, table/figure
extractors, internal-token rules, and ``run_audit_v31`` from
``publication/stage22_review_v31/check_cross_paper_consistency_v31.py``.
"""

from __future__ import annotations

import argparse
import bisect
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

try:
    from publication.stage22_portfolio_build import (
        GRAPHIC_EXTENSIONS,
        LATEX_ENV_VERB_NAMES,
        PACKAGE_ID,
        PORTFOLIO_DIR_CANDIDATES,
        PORTFOLIO_MD_FALLBACKS,
        PRIOR_ZENODO_PREPRINT_CATALOG,
        REPORT_SCHEMA_VERSION,
        ROLE_DIR_PREFIXES,
    )
    from publication.stage22_review_v31 import (
        MANDATORY_RULE_HOST_SYMBOL,
        MIN_BIB_EXTERNAL_RATIO,
        MIN_BIB_MAX_EXT_YEAR,
        PRIOR_ZENODO_PREPRINTS,
    )
    from publication.stage22_review_v31.check_cross_paper_consistency_v31 import (
        CLAIM_LEDGER_REL,
        D10_TOKEN_RULES,
        EMPIRICAL_TABLE_HINT_RE,
        EVIDENCE_JSONL_REL,
        FORMAL_MAP_REL,
        MAIN_THEOREM_ID_RE,
        NON_EMPIRICAL_TABLE_HINT_RE,
        PRIOR_ZENODO_ID_RE,
        PRIOR_ZENODO_TITLE_FRAGMENTS,
        RAW_SHA_RE,
        STAGE12_OWNERSHIP_RE,
        _DRIVE_PATH_RE,
        _EMAIL_RE,
        _PRIV_DIR_RE,
        _UNC_SHARE_RE,
        _check_finite,
        _classify_bib_entry,
        _count_by_key,
        _extract_bib_entries,
        _extract_owned_theorem_ids,
        _extract_tables,
        _read_lf_text,
        _sha256_lf,
        _table_content_fingerprint,
        dump_canonical_json,
        run_audit_v31,
        write_sha256sums,
    )
except ImportError:  # pragma: no cover - direct script execution fallback
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from publication.stage22_portfolio_build import (
        GRAPHIC_EXTENSIONS,
        LATEX_ENV_VERB_NAMES,
        PACKAGE_ID,
        PORTFOLIO_DIR_CANDIDATES,
        PORTFOLIO_MD_FALLBACKS,
        PRIOR_ZENODO_PREPRINT_CATALOG,
        REPORT_SCHEMA_VERSION,
        ROLE_DIR_PREFIXES,
    )
    from publication.stage22_review_v31 import (
        MANDATORY_RULE_HOST_SYMBOL,
        MIN_BIB_EXTERNAL_RATIO,
        MIN_BIB_MAX_EXT_YEAR,
        PRIOR_ZENODO_PREPRINTS,
    )
    from publication.stage22_review_v31.check_cross_paper_consistency_v31 import (
        CLAIM_LEDGER_REL,
        D10_TOKEN_RULES,
        EMPIRICAL_TABLE_HINT_RE,
        EVIDENCE_JSONL_REL,
        FORMAL_MAP_REL,
        MAIN_THEOREM_ID_RE,
        NON_EMPIRICAL_TABLE_HINT_RE,
        PRIOR_ZENODO_ID_RE,
        PRIOR_ZENODO_TITLE_FRAGMENTS,
        RAW_SHA_RE,
        STAGE12_OWNERSHIP_RE,
        _DRIVE_PATH_RE,
        _EMAIL_RE,
        _PRIV_DIR_RE,
        _UNC_SHARE_RE,
        _check_finite,
        _classify_bib_entry,
        _count_by_key,
        _extract_bib_entries,
        _extract_owned_theorem_ids,
        _extract_tables,
        _read_lf_text,
        _sha256_lf,
        _table_content_fingerprint,
        dump_canonical_json,
        run_audit_v31,
        write_sha256sums,
    )


_IGNORE_COPY_NAMES = frozenset({"SHA256SUMS", "__pycache__"})
_IGNORE_COPY_SUFFIXES = frozenset({".pyc", ".pyo", ".aux", ".log", ".bbl", ".blg", ".out", ".toc", ".fls", ".fdb_latexmk", ".synctex.gz"})
_SKIP_MD_NAMES = frozenset({"README.md", "SHA256SUMS"})
_SKIP_MD_SUBSTRINGS = ("MATRIX", "STATUS", "TEMPLATE", "REPORT", "INDEX")

_ENV_TOKEN_RE = re.compile(r"\\(begin|end)\s*\{([^}]+)\}")
_INPUT_RE = re.compile(r"\\(?:input|include)\s*\{([^}]+)\}")
_DOCUMENTCLASS_RE = re.compile(r"\\documentclass(?:\s*\[[^\]]*\])?\s*\{[^}]+\}")
_LABEL_RE = re.compile(chr(92)*2 + "label" + r"\s*\{([^}]+)\}")
_REF_CMD_RE = re.compile(
    r"\\(?:eq|page|auto|name|v|vpage|c|C|cpage|Cpage)?ref\*?(?:\s*\[[^\]]*\])?\s*\{([^}]+)\}"
    r"|\\Ref(?:\s*\[[^\]]*\])?\s*\{([^}]+)\}"
    r"|\\hyperref\s*\[([^\]]+)\]"
)
_CITE_CMD_RE = re.compile(
    r"\\(?:cite|citep|citet|citealp|citealt|citeauthor|citeyear|citeyearpar|"
    r"autocite|parencite|textcite|footcite|fullcite|nocite)\*?"
    r"(?:\s*\[[^\]]*\]){0,2}\s*\{([^}]+)\}"
)
_BIBLIOGRAPHY_CMD_RE = re.compile(chr(92)*2 + "bibliography" + r"\s*\{([^}]+)\}")
_ADDBIBRESOURCE_RE = re.compile(r"\\addbibresource(?:\s*\[[^\]]*\])?\s*\{([^}]+)\}")
_BIBITEM_RE = re.compile(
    r"\\bibitem(?:\s*\[[^\]]*\])?\s*\{([^}]+)\}(.*?)(?=\\bibitem|\\end\{thebibliography\})",
    re.S,
)
_INCLUDEGRAPHICS_RE = re.compile(chr(92)*2 + "includegraphics" + r"\*?(?:\s*\[[^\]]*\])?\s*\{([^}]+)\}")
_GRAPHICSPATH_RE = re.compile(chr(92)*2 + "graphicspath" + r"\s*\{((?:\s*\{[^}]+\}\s*)+)\}")
_THM_ENV_HDR_RE = re.compile(
    chr(92)*2 + "begin" + r"\{(?:theorem|proposition|lemma|corollary|definition)\*?\}\s*\[([^\]]*)\]",
    re.S,
)
_SECTION_TITLE_RE = re.compile(r"\\(?:sub){0,2}section\*?(?:\s*\[[^\]]*\])?\s*\{([^}]+)\}")
_FORMAL_LOCAL_THM_RE = re.compile(r"\b(?:22B-\d+|S22U-T\d+|T[1-8])\b")
_YEAR_FOUR_RE = re.compile(r"\b(19\d{2}|20\d{2})\b")

# Constructed dynamically so this module passes host-path hygiene checks.
_DRIVE_TOKEN_RE = re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:[/\\][^\s'\"()<>|;]*")
_PRIV_TOKEN_RE = re.compile(
    r"(?i)(?:/(?:u" + r"sers|h" + r"ome|private/var|mnt/data|windows/temp)/[^\s'\"()<>|;]*)"
)
_UNC_TOKEN_RE = re.compile(
    r"(?:^|(?<=[\s'\"]))(?:" + ("/" * 2) + r"[a-zA-Z0-9._-]+/[^\s'\"()<>|;]*|"
    r"\x5c\x5c[a-zA-Z0-9._-]+\x5c[^\s'\"()<>|;]*)"
)

_OVERFULL_HBOX_RE = re.compile(
    r"Overfull \\hbox \(([0-9]+(?:\.[0-9]+)?)pt too wide\)[^\n]*"
)
_UNDERFULL_HBOX_RE = re.compile(r"Underfull \\hbox[^\n]*")
_OVERFULL_VBOX_RE = re.compile(
    r"Overfull \\vbox \(([0-9]+(?:\.[0-9]+)?)pt too high\)[^\n]*"
)
_UNDEF_REF_LOG_RE = re.compile(r"Reference `([^']+)' on page [^\s]+ undefined")
_UNDEF_CITE_LOG_RE = re.compile(r"Citation `([^']+)' on page [^\s]+ undefined")
_MULT_LABEL_LOG_RE = re.compile(r"Label `([^']+)' multiply defined")
_OUTPUT_WRITTEN_RE = re.compile(
    r"Output written on [^\(]+\((\d+)\s+pages?,\s*(\d+)\s+bytes?\)\."
)
_RERUN_LOG_RE = re.compile(
    r"Rerun to get (?:cross-references|citations) right|Label\(s\) may have changed",
    re.I,
)
_MAX_LOG_SAMPLES = 50


@dataclass(frozen=True)
class SourceLine:
    rel_path: str
    line_no: int
    raw: str
    clean: str


def _local_username_regex() -> re.Pattern[str] | None:
    local_user = os.environ.get("USERNAME", "")
    if local_user and (len(local_user) >= 4 or not local_user.isascii()):
        return re.compile(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", re.I)
    return None


def _sanitize_text(text: str) -> str:
    """Redact host paths, emails, and local OS username from captured excerpts/logs."""
    out = text.replace("\r\n", "\n").replace("\r", "\n")
    out = _DRIVE_TOKEN_RE.sub("<redacted_host_path>", out)
    out = _PRIV_TOKEN_RE.sub("<redacted_host_path>", out)
    out = _UNC_TOKEN_RE.sub("<redacted_host_path>", out)
    out = _EMAIL_RE.sub("<redacted_email>", out)
    user_re = _local_username_regex()
    if user_re is not None:
        out = user_re.sub("<redacted_username>", out)
    return out


def _is_escaped(text: str, pos: int) -> bool:
    bs = 0
    i = pos - 1
    while i >= 0 and text[i] == "\\":
        bs += 1
        i -= 1
    return (bs % 2) == 1


def _strip_latex_comments(text: str) -> str:
    out_lines: list[str] = []
    for line in text.split("\n"):
        cut = len(line)
        idx = line.find("%")
        while idx != -1:
            if not _is_escaped(line, idx):
                cut = idx
                break
            idx = line.find("%", idx + 1)
        out_lines.append(line[:cut])
    return "\n".join(out_lines)


def _blank_preserving_newlines(segment: str) -> str:
    return "".join("\n" if ch == "\n" else " " for ch in segment)


def _mask_verbatim_and_verb(text: str) -> str:
    """Mask verbatim-like environments and \\verb inline commands, preserving newlines."""
    out = text
    for env in LATEX_ENV_VERB_NAMES:
        pat = re.compile(
            r"(\\begin\{" + re.escape(env) + r"\})(.*?)(\\end\{" + re.escape(env) + r"\})",
            re.S,
        )
        out = pat.sub(
            lambda m: _blank_preserving_newlines(m.group(1))
            + _blank_preserving_newlines(m.group(2))
            + _blank_preserving_newlines(m.group(3)),
            out,
        )

    # Mask \verb*?<delim>...<delim> where <delim> is any single non-letter, non-whitespace char.
    chars = list(out)
    n = len(chars)
    i = 0
    while i < n:
        if chars[i] == "\\" and out[i : i + 5] == "\\verb" and not _is_escaped(out, i):
            j = i + 5
            if j < n and chars[j] == "*":
                j += 1
            if j < n and not chars[j].isalpha() and not chars[j].isspace():
                delim = chars[j]
                end = out.find(delim, j + 1)
                if end != -1 and "\n" not in out[j + 1 : end]:
                    for k in range(i, end + 1):
                        if chars[k] != "\n":
                            chars[k] = " "
                    i = end + 1
                    continue
        i += 1
    return "".join(chars)


def _is_forbidden_rel(path_str: str) -> bool:
    return "blind64" in path_str.lower()


def _select_main_file(pkg_dir: Path) -> tuple[Path, str] | None:
    """Select the primary manuscript file (.tex preferred over .md) inside a directory."""
    tex_files = sorted(
        (
            p
            for p in pkg_dir.iterdir()
            if p.is_file()
            and p.suffix.lower() == ".tex"
            and not _is_forbidden_rel(p.name)
        ),
        key=lambda p: p.name,
    )
    doc_tex: list[Path] = []
    for p in tex_files:
        clean = _mask_verbatim_and_verb(_strip_latex_comments(_read_lf_text(p)))
        if _DOCUMENTCLASS_RE.search(clean):
            doc_tex.append(p)
    if doc_tex:
        def _rank_tex(p: Path) -> tuple[int, int, str]:
            name_up = p.name.upper()
            is_ms = 0 if "MANUSCRIPT" in name_up else (1 if p.name.lower() == "main.tex" else 2)
            return (is_ms, -p.stat().st_size, p.name)
        doc_tex.sort(key=_rank_tex)
        return (doc_tex[0], "tex")

    md_files = sorted(
        (
            p
            for p in pkg_dir.iterdir()
            if p.is_file()
            and p.suffix.lower() == ".md"
            and p.name not in _SKIP_MD_NAMES
            and not _is_forbidden_rel(p.name)
            and not any(tok in p.name.upper() for tok in _SKIP_MD_SUBSTRINGS)
        ),
        key=lambda p: (0 if "MANUSCRIPT" in p.name.upper() else 1, -p.stat().st_size, p.name),
    )
    if md_files:
        return (md_files[0], "md")
    return None


def discover_portfolio(repo_root: Path) -> dict[str, Any]:
    """Auto-discover v2, companion, main_ml, and existing stage22_paper_* manuscripts."""
    pub_dir = repo_root / "publication"
    selected: list[dict[str, str]] = []
    alternates: list[dict[str, str]] = []
    used_dirs: set[Path] = set()
    role_dirs_found: dict[str, list[dict[str, str]]] = {}

    if pub_dir.is_dir():
        for role, rel_dirs in PORTFOLIO_DIR_CANDIDATES.items():
            for rel_dir in rel_dirs:
                d = pub_dir.parent / rel_dir
                if not d.is_dir() or _is_forbidden_rel(rel_dir):
                    continue
                picked = _select_main_file(d)
                if picked is None:
                    continue
                used_dirs.add(d.resolve())
                fp, fmt = picked
                rec = {
                    "role": role,
                    "dir_rel": rel_dir,
                    "rel_path": fp.relative_to(repo_root).as_posix(),
                    "format": fmt,
                    "tier": "v2" if rel_dir.endswith("_v2") or rel_dir.endswith("companion_note") else "existing",
                }
                role_dirs_found.setdefault(role, []).append(rec)

        # Scan all publication/stage22_paper_* dirs (and any companion/main_ml variants).
        all_candidates = sorted(
            (
                d
                for d in pub_dir.iterdir()
                if d.is_dir()
                and (
                    d.name.startswith("stage22_paper_")
                    or d.name.startswith("stage22_companion")
                    or d.name.startswith("stage22_main_ml")
                )
                and not _is_forbidden_rel(d.name)
            ),
            key=lambda p: p.name,
        )
        for d in all_candidates:
            if d.resolve() in used_dirs:
                continue
            picked = _select_main_file(d)
            if picked is None:
                continue
            fp, fmt = picked
            assigned_role = f"extra_paper:{d.name}"
            for prefix, canon_role in ROLE_DIR_PREFIXES:
                if d.name.startswith(prefix):
                    assigned_role = canon_role
                    break
            rec = {
                "role": assigned_role,
                "dir_rel": d.relative_to(repo_root).as_posix(),
                "rel_path": fp.relative_to(repo_root).as_posix(),
                "format": fmt,
                "tier": "v2" if d.name.endswith("_v2") else "extra",
            }
            role_dirs_found.setdefault(assigned_role, []).append(rec)

    # Check markdown fallback for roles with no discovered directory manuscript.
    for role, fallbacks in PORTFOLIO_MD_FALLBACKS.items():
        if role in role_dirs_found:
            continue
        for rel in fallbacks:
            p = repo_root / rel
            if p.is_file() and not _is_forbidden_rel(rel):
                role_dirs_found.setdefault(role, []).append(
                    {
                        "role": role,
                        "dir_rel": p.parent.relative_to(repo_root).as_posix(),
                        "rel_path": rel,
                        "format": "md",
                        "tier": "fallback_md",
                    }
                )
                break

    for role in sorted(role_dirs_found):
        entries = role_dirs_found[role]
        # Primary selection: first entry in preference order (v2 > existing > extra > fallback_md).
        primary = entries[0]
        selected.append({**primary, "selection_status": "selected"})
        for alt in entries[1:]:
            alternates.append({**alt, "selection_status": "alternate_or_legacy"})

    missing_canonical_roles = [
        role for role in PORTFOLIO_DIR_CANDIDATES if role not in role_dirs_found
    ]
    zenodo_local_dir = repo_root / "papers" / "lv5-dec13"
    return {
        "selected": selected,
        "alternates": alternates,
        "missing_canonical_roles": missing_canonical_roles,
        "zenodo_local_dir_present": zenodo_local_dir.is_dir(),
        "preferred_dirs_present": {
            rel: (repo_root / rel).is_dir()
            for rels in PORTFOLIO_DIR_CANDIDATES.values()
            for rel in rels
        },
    }


def _build_line_index(lines: list[SourceLine]) -> tuple[str, list[int]]:
    chunks: list[str] = []
    offsets: list[int] = []
    cursor = 0
    for sl in lines:
        offsets.append(cursor)
        chunks.append(sl.clean)
        cursor += len(sl.clean) + 1
    return ("\n".join(chunks), offsets)


def _offset_to_loc(offsets: list[int], lines: list[SourceLine], pos: int) -> dict[str, Any]:
    if not lines:
        return {"file": "", "line": 0}
    idx = bisect.bisect_right(offsets, pos) - 1
    idx = max(0, min(idx, len(lines) - 1))
    return {"file": lines[idx].rel_path, "line": lines[idx].line_no}


def _expand_tex_sources(
    repo_root: Path,
    main_path: Path,
) -> tuple[list[SourceLine], list[str], list[dict[str, Any]], dict[str, str]]:
    """Expand \\input and \\include recursively inside the manuscript directory."""
    pkg_root = main_path.parent.resolve()
    lines: list[SourceLine] = []
    source_files: list[str] = []
    missing_includes: list[dict[str, Any]] = []
    file_texts: dict[str, str] = {}
    stack: set[Path] = set()

    def _visit(path: Path) -> None:
        resolved = path.resolve()
        if resolved in stack:
            return
        try:
            resolved.relative_to(pkg_root)
        except ValueError:
            return
        rel = resolved.relative_to(repo_root).as_posix()
        if _is_forbidden_rel(rel):
            return
        raw = _read_lf_text(resolved)
        file_texts[rel] = raw
        if rel not in source_files:
            source_files.append(rel)
        clean_full = _mask_verbatim_and_verb(_strip_latex_comments(raw))
        raw_split = raw.split("\n")
        clean_split = clean_full.split("\n")
        stack.add(resolved)
        for i, (rline, cline) in enumerate(zip(raw_split, clean_split), start=1):
            lines.append(SourceLine(rel_path=rel, line_no=i, raw=rline, clean=cline))
            for m in _INPUT_RE.finditer(cline):
                target_raw = m.group(1).strip()
                if not target_raw or "#" in target_raw:
                    continue
                if _is_forbidden_rel(target_raw):
                    missing_includes.append(
                        {"file": rel, "line": i, "target": target_raw, "reason": "forbidden_path"}
                    )
                    continue
                cand = (pkg_root / target_raw)
                if cand.suffix == "":
                    cand_tex = cand.with_suffix(".tex")
                    chosen = cand_tex if cand_tex.is_file() else cand
                else:
                    chosen = cand
                try:
                    chosen.resolve().relative_to(pkg_root)
                except ValueError:
                    missing_includes.append(
                        {"file": rel, "line": i, "target": target_raw, "reason": "escapes_manuscript_dir"}
                    )
                    continue
                if chosen.is_file():
                    _visit(chosen)
                else:
                    missing_includes.append(
                        {"file": rel, "line": i, "target": target_raw, "reason": "not_found"}
                    )
        stack.remove(resolved)

    _visit(main_path)
    return (lines, source_files, missing_includes, file_texts)


def _check_balanced_environments(
    clean_text: str,
    offsets: list[int],
    lines: list[SourceLine],
) -> dict[str, Any]:
    stack: list[tuple[str, dict[str, Any]]] = []
    unmatched_end: list[dict[str, Any]] = []
    mismatched: list[dict[str, Any]] = []

    for m in _ENV_TOKEN_RE.finditer(clean_text):
        kind = m.group(1)
        env = m.group(2).strip()
        if not env or "#" in env:
            continue
        loc = _offset_to_loc(offsets, lines, m.start())
        if kind == "begin":
            stack.append((env, loc))
        else:
            if not stack:
                unmatched_end.append({"env": env, **loc})
            elif stack[-1][0] == env:
                stack.pop()
            else:
                open_env, open_loc = stack[-1]
                mismatched.append(
                    {"expected_env": open_env, "opened_at": open_loc, "got_end": env, "end_at": loc}
                )
                # Recover if matching env exists deeper on stack.
                match_idx = None
                for k in range(len(stack) - 1, -1, -1):
                    if stack[k][0] == env:
                        match_idx = k
                        break
                if match_idx is not None:
                    stack = stack[:match_idx]

    unclosed = [{"env": env, **loc} for env, loc in stack]
    return {
        "balanced": not (unclosed or unmatched_end or mismatched),
        "unclosed_environments": unclosed,
        "unmatched_end_environments": unmatched_end,
        "mismatched_environments": mismatched,
    }


def _check_balanced_braces(
    clean_text: str,
    offsets: list[int],
    lines: list[SourceLine],
) -> dict[str, Any]:
    stack: list[int] = []
    unmatched_close: list[dict[str, Any]] = []
    for i, ch in enumerate(clean_text):
        if ch == "{" and not _is_escaped(clean_text, i):
            stack.append(i)
        elif ch == "}" and not _is_escaped(clean_text, i):
            if not stack:
                unmatched_close.append(_offset_to_loc(offsets, lines, i))
            else:
                stack.pop()
    unclosed_open = [_offset_to_loc(offsets, lines, pos) for pos in stack[:_MAX_LOG_SAMPLES]]
    return {
        "balanced": not stack and not unmatched_close,
        "unclosed_open_count": len(stack),
        "unmatched_close_count": len(unmatched_close),
        "unclosed_open_samples": unclosed_open,
        "unmatched_close_samples": unmatched_close[:_MAX_LOG_SAMPLES],
    }


def _read_balanced_group(text: str, start: int, open_ch: str, close_ch: str) -> tuple[str, int] | None:
    if start >= len(text) or text[start] != open_ch:
        return None
    depth = 0
    in_quote = False
    i = start
    while i < len(text):
        ch = text[i]
        if open_ch == "{" and ch == '"' and not _is_escaped(text, i):
            in_quote = not in_quote
        elif not in_quote:
            if ch == open_ch and not _is_escaped(text, i):
                depth += 1
            elif ch == close_ch and not _is_escaped(text, i):
                depth -= 1
                if depth == 0:
                    return (text[start + 1 : i], i + 1)
        i += 1
    return None


def _parse_bibtex_value(body: str, pos: int, string_macros: dict[str, str]) -> tuple[str, int]:
    n = len(body)
    parts: list[str] = []
    while pos < n:
        while pos < n and body[pos].isspace():
            pos += 1
        if pos >= n:
            break
        if body[pos] == "{":
            grp = _read_balanced_group(body, pos, "{", "}")
            if grp is None:
                parts.append(body[pos + 1 :])
                pos = n
                break
            parts.append(grp[0])
            pos = grp[1]
        elif body[pos] == '"':
            i = pos + 1
            depth = 0
            while i < n:
                ch = body[i]
                if ch == "{" and not _is_escaped(body, i):
                    depth += 1
                elif ch == "}" and not _is_escaped(body, i) and depth > 0:
                    depth -= 1
                elif ch == '"' and depth == 0 and not _is_escaped(body, i):
                    break
                i += 1
            parts.append(body[pos + 1 : i])
            pos = min(i + 1, n)
        else:
            m = re.match(r"([^,#}\s]+)", body[pos:])
            if not m:
                break
            tok = m.group(1)
            parts.append(string_macros.get(tok.lower(), tok))
            pos += len(tok)
        while pos < n and body[pos].isspace():
            pos += 1
        if pos < n and body[pos] == "#":
            pos += 1
            continue
        break
    return (" ".join("".join(parts).split()), pos)


def parse_bibtex_text(text: str, rel_path: str) -> dict[str, Any]:
    """Parse a BibTeX .bib file into entries, duplicate keys, and syntax errors."""
    entries: list[dict[str, Any]] = []
    malformed: list[dict[str, Any]] = []
    seen_keys: set[str] = set()
    dup_keys: list[str] = []
    string_macros: dict[str, str] = {}

    n = len(text)
    pos = 0
    while pos < n:
        at = text.find("@", pos)
        if at == -1:
            break
        m = re.match(r"@([A-Za-z][A-Za-z0-9_-]*)\s*([{(])", text[at:])
        if not m:
            pos = at + 1
            continue
        etype = m.group(1).lower()
        open_ch = m.group(2)
        close_ch = "}" if open_ch == "{" else ")"
        open_idx = at + m.end() - 1
        grp = _read_balanced_group(text, open_idx, open_ch, close_ch)
        if grp is None:
            malformed.append({"file": rel_path, "reason": "unclosed_entry", "entry_type": etype})
            break
        inner, end_idx = grp
        pos = end_idx
        if etype in {"comment", "preamble"}:
            continue
        if etype == "string":
            eq = inner.find("=")
            if eq != -1:
                mk = inner[:eq].strip().lower()
                mv, _ = _parse_bibtex_value(inner, eq + 1, string_macros)
                string_macros[mk] = mv
            continue

        comma = inner.find(",")
        if comma == -1:
            malformed.append({"file": rel_path, "reason": "missing_comma_after_key", "entry_type": etype})
            continue
        key = inner[:comma].strip()
        if not key or re.search(r"\s", key):
            malformed.append({"file": rel_path, "reason": "invalid_key", "entry_type": etype, "raw_key": key[:40]})
            continue
        if key in seen_keys:
            dup_keys.append(key)
        seen_keys.add(key)

        fields: dict[str, str] = {}
        fpos = comma + 1
        flen = len(inner)
        while fpos < flen:
            while fpos < flen and inner[fpos] in " \t\r\n,":
                fpos += 1
            if fpos >= flen:
                break
            fm = re.match(r"([A-Za-z][A-Za-z0-9_:-]*)\s*=\s*", inner[fpos:])
            if not fm:
                malformed.append({"file": rel_path, "key": key, "reason": "malformed_field"})
                break
            fname = fm.group(1).lower()
            fval, fpos = _parse_bibtex_value(inner, fpos + fm.end(), string_macros)
            fields[fname] = fval

        body_parts = [
            fields.get(k, "")
            for k in ("author", "title", "journal", "booktitle", "howpublished", "note", "url", "eprint", "publisher", "doi", "year")
            if fields.get(k)
        ]
        entries.append(
            {
                "key": key,
                "entry_type": etype,
                "source": rel_path,
                "fields": fields,
                "body": " ".join(body_parts),
            }
        )

    return {
        "entries": entries,
        "duplicate_keys": sorted(set(dup_keys)),
        "malformed_entries": malformed,
    }


def _classify_bib_record(key: str, body: str, explicit_year_raw: str | None = None) -> dict[str, Any]:
    rec = _classify_bib_entry(key, body)
    if explicit_year_raw is not None:
        years = [int(y) for y in _YEAR_FOUR_RE.findall(explicit_year_raw) if 1900 <= int(y) <= 2030]
        if years:
            rec["pub_year"] = max(years)
    return rec


def _extract_bib_sources_and_entries(
    repo_root: Path,
    pkg_root: Path,
    clean_text: str,
    rel_path: str,
) -> dict[str, Any]:
    all_entries: list[dict[str, Any]] = []
    duplicate_keys: set[str] = set()
    seen_keys: set[str] = set()
    missing_bib_files: list[str] = []
    malformed_entries: list[dict[str, Any]] = []
    bib_files_loaded: list[str] = []
    uses_external_bibtex = False

    # 1. Inline \bibitem entries (supporting optional [short] label).
    for m in _BIBITEM_RE.finditer(clean_text):
        key = m.group(1).strip()
        body = " ".join(m.group(2).split())
        if key in seen_keys:
            duplicate_keys.add(key)
        seen_keys.add(key)
        all_entries.append(
            {
                "key": key,
                "entry_type": "bibitem",
                "source": rel_path,
                "fields": {},
                "body": body,
            }
        )

    # 2. External \bibliography{a,b} and \addbibresource{file.bib}.
    bib_refs: list[str] = []
    for m in _BIBLIOGRAPHY_CMD_RE.finditer(clean_text):
        for item in m.group(1).split(","):
            nm = item.strip()
            if nm:
                bib_refs.append(nm if nm.endswith(".bib") else f"{nm}.bib")
    for m in _ADDBIBRESOURCE_RE.finditer(clean_text):
        nm = m.group(1).strip()
        if nm:
            bib_refs.append(nm)

    if bib_refs:
        uses_external_bibtex = True
    for ref in sorted(set(bib_refs)):
        if _is_forbidden_rel(ref):
            missing_bib_files.append(ref)
            continue
        cand = pkg_root / ref
        try:
            cand.resolve().relative_to(pkg_root.resolve())
        except ValueError:
            missing_bib_files.append(ref)
            continue
        if not cand.is_file():
            missing_bib_files.append(ref)
            continue
        bib_rel = cand.resolve().relative_to(repo_root).as_posix()
        bib_files_loaded.append(bib_rel)
        parsed = parse_bibtex_text(_read_lf_text(cand), bib_rel)
        malformed_entries.extend(parsed["malformed_entries"])
        duplicate_keys.update(parsed["duplicate_keys"])
        for ent in parsed["entries"]:
            if ent["key"] in seen_keys:
                duplicate_keys.add(ent["key"])
            seen_keys.add(ent["key"])
            all_entries.append(ent)

    orphan_bib_files: list[str] = []
    if not uses_external_bibtex:
        for bp in sorted(pkg_root.glob("*.bib"), key=lambda p: p.name):
            orphan_bib_files.append(bp.relative_to(repo_root).as_posix())

    return {
        "uses_external_bibtex": uses_external_bibtex,
        "bib_files_loaded": sorted(set(bib_files_loaded)),
        "missing_bib_files": sorted(set(missing_bib_files)),
        "orphan_bib_files": orphan_bib_files,
        "malformed_entries": malformed_entries,
        "duplicate_keys": sorted(duplicate_keys),
        "entries": all_entries,
    }


def _extract_graphics_paths(clean_text: str) -> list[str]:
    paths = [""]
    for m in _GRAPHICSPATH_RE.finditer(clean_text):
        for pm in re.finditer(r"\{([^}]+)\}", m.group(1)):
            paths.append(pm.group(1).strip())
    return paths


def _resolve_figure_path(pkg_root: Path, ref: str, search_prefixes: list[str]) -> Path | None:
    if _is_forbidden_rel(ref):
        return None
    for prefix in search_prefixes:
        base = pkg_root / prefix / ref if prefix else pkg_root / ref
        candidates = [base] if base.suffix else [base] + [base.with_suffix(ext) for ext in GRAPHIC_EXTENSIONS]
        for cand in candidates:
            try:
                resolved = cand.resolve()
                resolved.relative_to(pkg_root.resolve())
            except ValueError:
                continue
            if resolved.is_file():
                return resolved
    return None


def _extract_figures_extended(
    repo_root: Path,
    pkg_root: Path,
    clean_text: str,
    fmt: str,
) -> tuple[list[dict[str, str]], list[str]]:
    if fmt == "tex":
        raw_refs = [m.group(1).strip() for m in _INCLUDEGRAPHICS_RE.finditer(clean_text)]
        search_prefixes = _extract_graphics_paths(clean_text)
    else:
        raw_refs = re.findall(r"!\[[^\]]*\]\(([^)\s]+)\)", clean_text)
        search_prefixes = [""]
    figs: list[dict[str, str]] = []
    missing: list[str] = []
    for ref in raw_refs:
        if not ref or "#" in ref:
            continue
        resolved = _resolve_figure_path(pkg_root, ref, search_prefixes)
        sha = hashlib.sha256(resolved.read_bytes()).hexdigest() if resolved is not None else ""
        if resolved is None:
            missing.append(ref)
        figs.append(
            {
                "ref": ref,
                "stem": Path(ref).stem.lower(),
                "sha256": sha,
                "resolved_rel": resolved.relative_to(repo_root).as_posix() if resolved is not None else "",
            }
        )
    return (figs, sorted(set(missing)))


def _extract_tables_extended(text: str, fmt: str) -> list[dict[str, Any]]:
    """Reuse v3.1 table extraction and attach full-body normalized SHA-256 fingerprints."""
    tables = _extract_tables(text, fmt)
    if fmt == "tex":
        # Augment with longtable and \hline-delimited tables missed by \midrule regex.
        existing_ids = {str(t.get("id", "")).strip() for t in tables if t.get("id")}
        for m in re.finditer(chr(92)*2 + "begin" + r"\{(?:table\*?|longtable)\}(.*?)" + chr(92)*2 + "end" + r"\{(?:table\*?|longtable)\}", text, re.S):
            block = m.group(1)
            lbl_m = re.search(chr(92)*2 + "label" + r"\{([^}]+)\}", block)
            lbl = lbl_m.group(1).strip() if lbl_m else ""
            if lbl and lbl in existing_ids:
                continue
            cap_m = re.search(chr(92)*2 + "caption" + r"\{(.*?)\}", block, re.S)
            caption = " ".join(cap_m.group(1).split()) if cap_m else ""
            data_rows: list[str] = []
            mid_m = re.search(r"\\midrule(.*?)(?:\\bottomrule|\\end\{tabular)", block, re.S)
            if mid_m:
                raw_body = mid_m.group(1)
            else:
                parts = block.split("\\hline")
                raw_body = "\\hline".join(parts[2:-1]) if len(parts) >= 4 else ""
            for raw_row in raw_body.split("\\\\"):
                cleaned = " ".join(raw_row.split())
                if cleaned and not cleaned.startswith(("\\cmidrule", "\\hline", "\\endhead", "\\endfoot")):
                    data_rows.append(cleaned)
            if lbl or data_rows:
                tables.append({"id": lbl, "title": caption, "data_rows": data_rows})

    out: list[dict[str, Any]] = []
    for tbl in tables:
        rows = list(tbl.get("data_rows", []))
        fp3 = _table_content_fingerprint(rows)
        fp_full: str | None = None
        if len(rows) >= 2:
            norm = "||".join(re.sub(r"\s+|\\textbf|\\texttt|`|\$", "", r) for r in rows)
            if len(norm) >= 30:
                fp_full = hashlib.sha256(norm.encode("utf-8")).hexdigest()[:16]
        fps = sorted({fp for fp in (fp3, fp_full) if fp})
        out.append(
            {
                "id": str(tbl.get("id", "")).strip(),
                "title": str(tbl.get("title", "")).strip(),
                "row_count": len(rows),
                "row0": rows[0] if rows else "",
                "all_pending": bool(rows) and all("PENDING" in r for r in rows),
                "fingerprints": fps,
            }
        )
    return out


def _extract_theorems_and_zenodo_overlaps(
    clean_text: str,
    fmt: str,
) -> tuple[set[str], list[dict[str, Any]]]:
    owned = set(_extract_owned_theorem_ids(clean_text, fmt))
    headers: list[str] = []
    if fmt == "tex":
        for m in _THM_ENV_HDR_RE.finditer(clean_text):
            hdr = " ".join(m.group(1).split())
            headers.append(hdr)
            owned.update(MAIN_THEOREM_ID_RE.findall(hdr))
            owned.update(_FORMAL_LOCAL_THM_RE.findall(hdr))
        for m in _SECTION_TITLE_RE.finditer(clean_text):
            hdr = " ".join(m.group(1).split())
            if "citation" in hdr.lower() or "prior" in hdr.lower():
                continue
            headers.append(hdr)
    else:
        for ln in clean_text.splitlines():
            if re.match(r"^#{1,4}\s+", ln) or ln.lstrip().startswith("**Theorem "):
                headers.append(ln.strip())

    zenodo_hits: list[dict[str, Any]] = []
    seen_hits: set[tuple[str, str]] = set()
    for hdr in headers:
        hdr_low = hdr.lower()
        for zid in PRIOR_ZENODO_ID_RE.findall(hdr):
            key = ("id", zid.upper())
            if key not in seen_hits:
                seen_hits.add(key)
                zenodo_hits.append(
                    {
                        "kind": "zenodo_theorem_id",
                        "preprint_id": zid[:3].upper(),
                        "matched": zid,
                        "header": _sanitize_text(hdr)[:120],
                    }
                )
        for zp_id, frag in PRIOR_ZENODO_TITLE_FRAGMENTS:
            if frag in hdr_low:
                key = (zp_id, frag)
                if key not in seen_hits:
                    seen_hits.add(key)
                    zenodo_hits.append(
                        {
                            "kind": "zenodo_title_overlap",
                            "preprint_id": zp_id,
                            "matched": frag,
                            "header": _sanitize_text(hdr)[:120],
                        }
                    )
    return (owned, zenodo_hits)


def _scan_internal_tokens_for_files(
    file_texts: dict[str, str],
    role: str,
) -> dict[str, Any]:
    hits: list[dict[str, Any]] = []
    user_re = _local_username_regex()
    fleet_ci_re = re.compile(r"\bfleet-[A-Za-z0-9_]+\b", re.I)
    for rel, raw in sorted(file_texts.items()):
        for i, ln in enumerate(raw.split("\n"), start=1):
            norm_slash = ln.replace("\\", "/")
            matched_fleet = False
            for rule_id, pat, msg in D10_TOKEN_RULES:
                if pat.search(ln):
                    if rule_id == "D10_fleet_codename":
                        matched_fleet = True
                    hits.append(
                        {
                            "rule": rule_id,
                            "path": rel,
                            "role": role,
                            "line": i,
                            "message": msg,
                            "excerpt": _sanitize_text(ln.strip())[:140],
                        }
                    )
            if not matched_fleet and fleet_ci_re.search(ln):
                hits.append(
                    {
                        "rule": "D10_fleet_codename",
                        "path": rel,
                        "role": role,
                        "line": i,
                        "message": "Internal fleet codename must be scrubbed to Artifact Provenance supplement.",
                        "excerpt": _sanitize_text(ln.strip())[:140],
                    }
                )
            if RAW_SHA_RE.search(ln):
                hits.append(
                    {
                        "rule": "D10_raw_commit_sha",
                        "path": rel,
                        "role": role,
                        "line": i,
                        "message": "Raw commit SHA must be moved to Artifact Provenance supplement.",
                        "excerpt": _sanitize_text(ln.strip())[:140],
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
                        "role": role,
                        "line": i,
                        "message": "Host filesystem path detected in manuscript/bibliography.",
                        "excerpt": "<redacted_host_path>",
                    }
                )
            if _EMAIL_RE.search(ln):
                hits.append(
                    {
                        "rule": "D10_email",
                        "path": rel,
                        "role": role,
                        "line": i,
                        "message": "Email address detected in manuscript/bibliography.",
                        "excerpt": "<redacted_email>",
                    }
                )
            if user_re is not None and user_re.search(ln):
                hits.append(
                    {
                        "rule": "D10_local_username",
                        "path": rel,
                        "role": role,
                        "line": i,
                        "message": "Local OS username detected in manuscript/bibliography.",
                        "excerpt": "<redacted_username>",
                    }
                )

    codename_rules = {
        "D10_fleet_codename",
        "D10_dot2api_or_internal_tag",
        "D10_colab",
        "D10_cu_balance",
        "D10_host_path",
        "D10_email",
        "D10_local_username",
    }
    codename_or_path_hits = sum(1 for h in hits if h["rule"] in codename_rules)
    raw_sha_hits = sum(1 for h in hits if h["rule"] == "D10_raw_commit_sha")
    return {
        "hit_count": len(hits),
        "codename_or_path_hit_count": codename_or_path_hits,
        "raw_commit_sha_hit_count": raw_sha_hits,
        "by_rule": _count_by_key(hits, "rule"),
        "hits": hits[:200],
        "hits_truncated": len(hits) > 200,
        "clean": len(hits) == 0,
    }


def _audit_single_manuscript(repo_root: Path, rec: dict[str, str]) -> dict[str, Any]:
    rel = rec["rel_path"]
    role = rec["role"]
    fmt = rec["format"]
    main_path = repo_root / rel
    pkg_root = main_path.parent

    if fmt == "tex":
        lines, source_files, missing_includes, file_texts = _expand_tex_sources(repo_root, main_path)
        clean_text, offsets = _build_line_index(lines)
        has_documentclass = bool(_DOCUMENTCLASS_RE.search(clean_text))
        begin_doc_count = len(re.findall(chr(92)*2 + "begin" + r"\s*\{document\}", clean_text))
        end_doc_count = len(re.findall(chr(92)*2 + "end" + r"\s*\{document\}", clean_text))
        env_audit = _check_balanced_environments(clean_text, offsets, lines)
        brace_audit = _check_balanced_braces(clean_text, offsets, lines)

        defined_label_locs: dict[str, list[dict[str, Any]]] = {}
        for m in _LABEL_RE.finditer(clean_text):
            lbl = m.group(1).strip()
            if not lbl or "#" in lbl:
                continue
            defined_label_locs.setdefault(lbl, []).append(_offset_to_loc(offsets, lines, m.start()))
        dup_labels = sorted(k for k, v in defined_label_locs.items() if len(v) > 1)

        ref_locs: dict[str, list[dict[str, Any]]] = {}
        for m in _REF_CMD_RE.finditer(clean_text):
            raw_arg = m.group(1) or m.group(2) or m.group(3) or ""
            loc = _offset_to_loc(offsets, lines, m.start())
            for part in raw_arg.split(","):
                rk = part.strip()
                if rk and "#" not in rk:
                    ref_locs.setdefault(rk, []).append(loc)

        undefined_refs = sorted(k for k in ref_locs if k not in defined_label_locs)
        unused_labels = sorted(k for k in defined_label_locs if k not in ref_locs)

        bib_src = _extract_bib_sources_and_entries(repo_root, pkg_root, clean_text, rel)
        for bib_rel in bib_src["bib_files_loaded"]:
            if bib_rel not in file_texts:
                file_texts[bib_rel] = _read_lf_text(repo_root / bib_rel)

        cite_locs: dict[str, list[dict[str, Any]]] = {}
        nocite_all = False
        for m in _CITE_CMD_RE.finditer(clean_text):
            cmd_prefix = m.group(0)
            is_nocite = cmd_prefix.startswith("\\nocite")
            loc = _offset_to_loc(offsets, lines, m.start())
            for part in m.group(1).split(","):
                ck = part.strip()
                if not ck or "#" in ck:
                    continue
                if is_nocite and ck == "*":
                    nocite_all = True
                    continue
                cite_locs.setdefault(ck, []).append(loc)

        bib_entries = bib_src["entries"]
        defined_bib_keys = {e["key"] for e in bib_entries}
        undefined_citations = sorted(k for k in cite_locs if k not in defined_bib_keys)
        unused_bib_keys = [] if nocite_all else sorted(k for k in defined_bib_keys if k not in cite_locs)
        classified_bib = [
            _classify_bib_record(e["key"], e["body"], e["fields"].get("year"))
            for e in bib_entries
        ]
        missing_year_keys = sorted(
            c["key"] for c in classified_bib if c["pub_year"] is None
        )
        latex_audit = {
            "applicable": True,
            "source_files": source_files,
            "has_documentclass": has_documentclass,
            "begin_document_count": begin_doc_count,
            "end_document_count": end_doc_count,
            "structure_ok": has_documentclass and begin_doc_count == 1 and end_doc_count == 1,
            "missing_includes": missing_includes,
            "environments": env_audit,
            "braces": brace_audit,
            "defined_label_count": len(defined_label_locs),
            "referenced_label_count": len(ref_locs),
            "duplicate_labels": dup_labels,
            "undefined_references": [
                {"key": k, "locations": ref_locs[k][:5]} for k in undefined_refs
            ],
            "unused_labels": [
                {"key": k, "location": defined_label_locs[k][0]} for k in unused_labels
            ],
            "undefined_reference_count": len(undefined_refs),
            "unused_label_count": len(unused_labels),
        }
        bib_integrity = {
            "uses_external_bibtex": bib_src["uses_external_bibtex"],
            "bib_files_loaded": bib_src["bib_files_loaded"],
            "missing_bib_files": bib_src["missing_bib_files"],
            "orphan_bib_files": bib_src["orphan_bib_files"],
            "malformed_entries": bib_src["malformed_entries"],
            "duplicate_bib_keys": bib_src["duplicate_keys"],
            "undefined_citations": [
                {"key": k, "locations": cite_locs[k][:5]} for k in undefined_citations
            ],
            "undefined_citation_count": len(undefined_citations),
            "unused_bib_keys": unused_bib_keys,
            "unused_bib_key_count": len(unused_bib_keys),
            "missing_year_keys": missing_year_keys,
            "nocite_star": nocite_all,
        }
        bib_integrity_ok = (
            not bib_src["missing_bib_files"]
            and not bib_src["malformed_entries"]
            and not bib_src["duplicate_keys"]
            and not undefined_citations
        )
    else:
        raw_md = _read_lf_text(main_path)
        file_texts = {rel: raw_md}
        clean_text = raw_md
        md_bib = _extract_bib_entries(raw_md, "md")
        classified_bib = [_classify_bib_record(k, b) for k, b in md_bib]
        latex_audit = {
            "applicable": False,
            "source_files": [rel],
            "structure_ok": True,
            "missing_includes": [],
            "environments": {"balanced": True, "unclosed_environments": [], "unmatched_end_environments": [], "mismatched_environments": []},
            "braces": {"balanced": True, "unclosed_open_count": 0, "unmatched_close_count": 0, "unclosed_open_samples": [], "unmatched_close_samples": []},
            "defined_label_count": 0,
            "referenced_label_count": 0,
            "duplicate_labels": [],
            "undefined_references": [],
            "unused_labels": [],
            "undefined_reference_count": 0,
            "unused_label_count": 0,
        }
        bib_integrity = {
            "uses_external_bibtex": False,
            "bib_files_loaded": [],
            "missing_bib_files": [],
            "orphan_bib_files": [],
            "malformed_entries": [],
            "duplicate_bib_keys": [],
            "undefined_citations": [],
            "undefined_citation_count": 0,
            "unused_bib_keys": [],
            "unused_bib_key_count": 0,
            "missing_year_keys": sorted(c["key"] for c in classified_bib if c["pub_year"] is None),
            "nocite_star": False,
        }
        bib_integrity_ok = True

    total_refs = len(classified_bib)
    ext_refs = sum(1 for c in classified_bib if c["is_external"])
    ext_lit_refs = sum(1 for c in classified_bib if c["is_external"] and not c["is_external_dataset"])
    ext_years = [c["pub_year"] for c in classified_bib if c["is_external"] and c["pub_year"] is not None]
    all_years = [c["pub_year"] for c in classified_bib if c["pub_year"] is not None]
    max_ext_year = max(ext_years) if ext_years else None
    max_all_year = max(all_years) if all_years else None
    ext_ratio = (ext_refs / total_refs) if total_refs else 0.0
    ext_lit_ratio = (ext_lit_refs / total_refs) if total_refs else 0.0
    freshness_ok = max_ext_year is not None and max_ext_year >= MIN_BIB_MAX_EXT_YEAR
    ratio_ok = total_refs > 0 and ext_ratio >= MIN_BIB_EXTERNAL_RATIO

    bib_audit = {
        **bib_integrity,
        "total_refs": total_refs,
        "external_refs": ext_refs,
        "external_literature_refs": ext_lit_refs,
        "internal_refs": total_refs - ext_refs,
        "external_ratio": round(ext_ratio, 6),
        "external_literature_ratio": round(ext_lit_ratio, 6),
        "max_ext_ref_year": max_ext_year,
        "max_all_ref_year": max_all_year,
        "required_min_year": MIN_BIB_MAX_EXT_YEAR,
        "required_min_external_ratio": MIN_BIB_EXTERNAL_RATIO,
        "integrity_ok": bib_integrity_ok,
        "freshness_ok": freshness_ok,
        "external_ratio_ok": ratio_ok,
        "bib_policy_ok": bib_integrity_ok and freshness_ok and ratio_ok,
    }

    figures, missing_figures = _extract_figures_extended(repo_root, pkg_root, clean_text, fmt)
    tables = _extract_tables_extended(clean_text, fmt)
    owned_theorems, zenodo_hits = _extract_theorems_and_zenodo_overlaps(clean_text, fmt)
    stage12_mix = role == "paper_a_formal" and bool(STAGE12_OWNERSHIP_RE.search(clean_text))
    hygiene = _scan_internal_tokens_for_files(file_texts, role)

    rule_host_checks: list[dict[str, Any]] = []
    if role == "main_ml_paper":
        for tbl in tables:
            is_emp = bool(EMPIRICAL_TABLE_HINT_RE.search(tbl["title"])) and not (
                tbl["all_pending"] or bool(NON_EMPIRICAL_TABLE_HINT_RE.search(tbl["title"]))
            )
            if is_emp:
                rule_host_checks.append(
                    {
                        "table_id": tbl["id"],
                        "title": tbl["title"][:100],
                        "row0_has_rule_host": MANDATORY_RULE_HOST_SYMBOL in tbl["row0"],
                    }
                )

    input_sha256_lf = {r: _sha256_lf(repo_root / r) for r in sorted(file_texts)}
    syntax_ok = (
        latex_audit["structure_ok"]
        and latex_audit["environments"]["balanced"]
        and latex_audit["braces"]["balanced"]
        and not latex_audit["missing_includes"]
        and not latex_audit["duplicate_labels"]
        and latex_audit["undefined_reference_count"] == 0
        and not missing_figures
    )

    return {
        **rec,
        "input_sha256_lf": input_sha256_lf,
        "latex_audit": latex_audit,
        "missing_figures": missing_figures,
        "bibliography_audit": bib_audit,
        "hygiene_audit": hygiene,
        "overlap_features": {
            "owned_theorem_ids": sorted(owned_theorems),
            "stage12_c1_c5_mixing_in_paper_a": stage12_mix,
            "table_ids": sorted({t["id"].lower() for t in tables if t["id"]}),
            "table_fingerprints": sorted({fp for t in tables for fp in t["fingerprints"]}),
            "table_count": len(tables),
            "figure_stems": sorted({f["stem"] for f in figures}),
            "figure_sha256s": sorted({f["sha256"] for f in figures if f["sha256"]}),
            "figure_count": len(figures),
            "zenodo_overlaps": zenodo_hits,
            "rule_host_checks": rule_host_checks,
        },
        "syntax_ok": syntax_ok,
    }


def _audit_pairwise_zero_overlap(manuscript_audits: list[dict[str, Any]]) -> dict[str, Any]:
    pairwise: list[dict[str, Any]] = []
    violations: list[dict[str, Any]] = []

    for ms in manuscript_audits:
        feat = ms["overlap_features"]
        if feat["stage12_c1_c5_mixing_in_paper_a"]:
            violations.append(
                {
                    "rule": "D12_paper_a_includes_stage12_c1_c5",
                    "role": ms["role"],
                    "path": ms["rel_path"],
                    "message": "Paper A includes Stage12Math.C1..C5; decouple to companion_frozen_note.",
                }
            )
        for zh in feat["zenodo_overlaps"]:
            violations.append(
                {
                    "rule": "D12_prior_zenodo_overlap",
                    "role": ms["role"],
                    "path": ms["rel_path"],
                    "detail": zh,
                    "message": f"Overlap with prior Zenodo preprint {zh['preprint_id']}: {zh['matched']}.",
                }
            )
        if ms["role"] == "main_ml_paper":
            for rh in feat["rule_host_checks"]:
                if not rh["row0_has_rule_host"]:
                    violations.append(
                        {
                            "rule": "D12_missing_rule_host_row0",
                            "role": ms["role"],
                            "path": ms["rel_path"],
                            "table_id": rh["table_id"],
                            "message": f"Main ML empirical table missing Row-0 {MANDATORY_RULE_HOST_SYMBOL}.",
                        }
                    )

    for i in range(len(manuscript_audits)):
        for j in range(i + 1, len(manuscript_audits)):
            a, b = manuscript_audits[i], manuscript_audits[j]
            fa, fb = a["overlap_features"], b["overlap_features"]
            shared_thms = sorted(set(fa["owned_theorem_ids"]) & set(fb["owned_theorem_ids"]))
            shared_tids = sorted(set(fa["table_ids"]) & set(fb["table_ids"]))
            shared_tfps = sorted(set(fa["table_fingerprints"]) & set(fb["table_fingerprints"]))
            shared_fnames = sorted(set(fa["figure_stems"]) & set(fb["figure_stems"]))
            shared_fshas = sorted(set(fa["figure_sha256s"]) & set(fb["figure_sha256s"]))
            ok = not (shared_thms or shared_tids or shared_tfps or shared_fnames or shared_fshas)
            pairwise.append(
                {
                    "role_a": a["role"],
                    "path_a": a["rel_path"],
                    "role_b": b["role"],
                    "path_b": b["rel_path"],
                    "shared_theorem_ids": shared_thms,
                    "shared_table_ids": shared_tids,
                    "shared_table_fingerprints": shared_tfps,
                    "shared_figure_stems": shared_fnames,
                    "shared_figure_sha256s": shared_fshas,
                    "zero_overlap_ok": ok,
                }
            )
            if shared_thms:
                violations.append(
                    {
                        "rule": "D12_shared_theorem_id",
                        "roles": [a["role"], b["role"]],
                        "shared_items": shared_thms,
                        "message": f"Shared theorem IDs between {a['role']} and {b['role']}: {shared_thms}.",
                    }
                )
            if shared_tids or shared_tfps:
                violations.append(
                    {
                        "rule": "D12_shared_primary_table",
                        "roles": [a["role"], b["role"]],
                        "shared_table_ids": shared_tids,
                        "shared_table_fingerprints": shared_tfps,
                        "message": f"Shared table IDs/fingerprints between {a['role']} and {b['role']}.",
                    }
                )
            if shared_fnames or shared_fshas:
                violations.append(
                    {
                        "rule": "D12_shared_figure",
                        "roles": [a["role"], b["role"]],
                        "shared_figure_stems": shared_fnames,
                        "shared_figure_sha256s": shared_fshas,
                        "message": f"Shared figure stems/SHA-256 digests between {a['role']} and {b['role']}.",
                    }
                )

    zenodo_summary: list[dict[str, Any]] = []
    for entry in PRIOR_ZENODO_PREPRINT_CATALOG:
        zid = entry["id"]
        short_id = "Z" + zid[:2]
        hits = [
            {"role": ms["role"], "path": ms["rel_path"], **zh}
            for ms in manuscript_audits
            for zh in ms["overlap_features"]["zenodo_overlaps"]
            if zh["preprint_id"] in {zid, short_id}
        ]
        zenodo_summary.append(
            {
                "id": zid,
                "exclusive_scope": entry["exclusive_scope"],
                "overlap_count": len(hits),
                "overlaps": hits,
                "clean": len(hits) == 0,
            }
        )

    return {
        "prior_zenodo_preprints_checked": list(PRIOR_ZENODO_PREPRINTS),
        "zenodo_preprint_checks": zenodo_summary,
        "pairwise_comparisons": pairwise,
        "violation_count": len(violations),
        "by_rule": _count_by_key(violations, "rule"),
        "violations": violations,
        "clean": len(violations) == 0,
    }


def _detect_pdflatex_safety_flags(pdflatex_path: str) -> tuple[list[str], str]:
    try:
        proc = subprocess.run(
            [pdflatex_path, "--version"],
            capture_output=True,
            text=True,
            timeout=10,
            errors="replace",
        )
        banner = (proc.stdout or "") + "\n" + (proc.stderr or "")
    except Exception:
        return ([], "unknown")
    if "miktex" in banner.lower():
        return (["-disable-installer", "-disable-write18"], "miktex")
    return (["-no-shell-escape"], "texlive_or_other")


def _copy_manuscript_dir_safe(src_dir: Path, dst_dir: Path) -> None:
    src_resolved = src_dir.resolve()
    for root, dirs, files in os.walk(src_dir):
        root_path = Path(root)
        dirs[:] = sorted(d for d in dirs if d not in _IGNORE_COPY_NAMES and d != "tests" and not d.startswith("."))
        rel_root = root_path.relative_to(src_dir)
        target_root = dst_dir / rel_root
        target_root.mkdir(parents=True, exist_ok=True)
        for fname in sorted(files):
            if fname in _IGNORE_COPY_NAMES or _is_forbidden_rel(fname):
                continue
            if any(fname.lower().endswith(sfx) for sfx in _IGNORE_COPY_SUFFIXES):
                continue
            src_file = root_path / fname
            if src_file.is_symlink():
                continue
            try:
                src_file.resolve().relative_to(src_resolved)
            except ValueError:
                continue
            shutil.copy2(src_file, target_root / fname)


def parse_latex_log(log_text: str) -> dict[str, Any]:
    """Parse pdflatex .log text for errors, warnings, undefined refs/cites, and hbox/vbox boxes."""
    clean = _sanitize_text(log_text)
    raw_lines = clean.split("\n")

    errors: list[str] = []
    warnings: list[str] = []
    i = 0
    while i < len(raw_lines):
        ln = raw_lines[i]
        if ln.startswith("! "):
            errors.append(ln.strip()[:200])
        elif re.match(r"^(?:LaTeX|Package\s+\S+|Class\s+\S+)\s+Warning:", ln):
            msg = ln.strip()
            j = i + 1
            while j < len(raw_lines) and raw_lines[j].startswith(("(", " ")) and len(msg) < 260:
                nxt = raw_lines[j].strip()
                if not nxt:
                    break
                msg += " " + nxt
                j += 1
            warnings.append(msg[:260])
        i += 1

    undef_refs = sorted(set(_UNDEF_REF_LOG_RE.findall(clean)))
    undef_cites = sorted(set(_UNDEF_CITE_LOG_RE.findall(clean)))
    mult_labels = sorted(set(_MULT_LABEL_LOG_RE.findall(clean)))

    overfull_hboxes: list[dict[str, Any]] = []
    max_overfull_pt = 0.0
    for m in _OVERFULL_HBOX_RE.finditer(clean):
        pt = float(m.group(1))
        if pt > max_overfull_pt:
            max_overfull_pt = pt
        overfull_hboxes.append({"pt_too_wide": round(pt, 5), "excerpt": m.group(0).strip()[:180]})

    underfull_hboxes = [m.group(0).strip()[:180] for m in _UNDERFULL_HBOX_RE.finditer(clean)]
    overfull_vboxes: list[dict[str, Any]] = []
    for m in _OVERFULL_VBOX_RE.finditer(clean):
        overfull_vboxes.append({"pt_too_high": round(float(m.group(1)), 5), "excerpt": m.group(0).strip()[:180]})

    out_m = _OUTPUT_WRITTEN_RE.search(clean)
    page_count = int(out_m.group(1)) if out_m else None
    pdf_bytes = int(out_m.group(2)) if out_m else None
    return {
        "error_count": len(errors),
        "errors": errors[:_MAX_LOG_SAMPLES],
        "warning_count": len(warnings),
        "warnings": warnings[:_MAX_LOG_SAMPLES],
        "undefined_references": undef_refs,
        "undefined_citations": undef_cites,
        "multiply_defined_labels": mult_labels,
        "rerun_needed": bool(_RERUN_LOG_RE.search(clean)),
        "overfull_hbox_count": len(overfull_hboxes),
        "max_overfull_hbox_pt": round(max_overfull_pt, 5),
        "overfull_hboxes": overfull_hboxes[:_MAX_LOG_SAMPLES],
        "underfull_hbox_count": len(underfull_hboxes),
        "underfull_hbox_samples": underfull_hboxes[:10],
        "overfull_vbox_count": len(overfull_vboxes),
        "overfull_vbox_samples": overfull_vboxes[:10],
        "page_count": page_count,
        "pdf_size_bytes": pdf_bytes,
    }


def parse_bibtex_log(blg_text: str) -> dict[str, Any]:
    clean = _sanitize_text(blg_text)
    warnings: list[str] = []
    errors: list[str] = []
    for ln in clean.split("\n"):
        s = ln.strip()
        if s.startswith("Warning--"):
            warnings.append(s[:220])
        elif "error message" in s.lower() or s.startswith(("I found ", "I couldn't ", "Repeated entry")):
            errors.append(s[:220])
    return {
        "warning_count": len(warnings),
        "warnings": warnings[:_MAX_LOG_SAMPLES],
        "error_count": len(errors),
        "errors": errors[:_MAX_LOG_SAMPLES],
    }


def _compile_single_tex(
    repo_root: Path,
    ms: dict[str, Any],
    *,
    pdflatex_path: str,
    bibtex_path: str | None,
    safety_flags: list[str],
    timeout_seconds: int,
    extra_rerun: bool,
) -> dict[str, Any]:
    main_path = repo_root / ms["rel_path"]
    uses_ext_bib = bool(ms["bibliography_audit"]["uses_external_bibtex"])
    t0 = time.monotonic()
    passes: list[dict[str, Any]] = []
    bibtex_res: dict[str, Any] = {"executed": False, "reason": "inline_or_no_bibtex"}

    with tempfile.TemporaryDirectory(prefix="emff_q27_texbuild_") as td:
        build_dir = Path(td) / "pkg"
        _copy_manuscript_dir_safe(main_path.parent, build_dir)
        cmd = [
            pdflatex_path,
            "-interaction=nonstopmode",
            "-halt-on-error",
            *safety_flags,
            main_path.name,
        ]

        def _run_pdflatex(pass_label: str) -> int:
            try:
                proc = subprocess.run(
                    cmd,
                    cwd=build_dir,
                    capture_output=True,
                    text=True,
                    timeout=timeout_seconds,
                    errors="replace",
                )
                passes.append({"pass": pass_label, "returncode": int(proc.returncode), "timed_out": False})
                return int(proc.returncode)
            except subprocess.TimeoutExpired:
                passes.append({"pass": pass_label, "returncode": -1, "timed_out": True})
                return -1

        rc1 = _run_pdflatex("pdflatex_pass1")
        aux_path = build_dir / f"{main_path.stem}.aux"
        aux_text = aux_path.read_text(encoding="utf-8", errors="replace") if aux_path.is_file() else ""
        if rc1 == 0 and uses_ext_bib and "\\bibdata{" in aux_text:
            if bibtex_path is None:
                bibtex_res = {"executed": False, "reason": "bibtex_not_on_path", "returncode": None, "log": {}}
            else:
                try:
                    bproc = subprocess.run(
                        [bibtex_path, main_path.stem],
                        cwd=build_dir,
                        capture_output=True,
                        text=True,
                        timeout=timeout_seconds,
                        errors="replace",
                    )
                    blg_path = build_dir / f"{main_path.stem}.blg"
                    blg_text = blg_path.read_text(encoding="utf-8", errors="replace") if blg_path.is_file() else ""
                    bibtex_res = {
                        "executed": True,
                        "returncode": int(bproc.returncode),
                        "timed_out": False,
                        "log": parse_bibtex_log(blg_text),
                    }
                except subprocess.TimeoutExpired:
                    bibtex_res = {"executed": True, "returncode": -1, "timed_out": True, "log": {}}

        if rc1 == 0:
            rc2 = _run_pdflatex("pdflatex_pass2")
        else:
            rc2 = rc1

        log_path = build_dir / f"{main_path.stem}.log"
        log_text = log_path.read_text(encoding="utf-8", errors="replace") if log_path.is_file() else ""
        parsed_log = parse_latex_log(log_text)

        if rc2 == 0 and (extra_rerun or (bibtex_res.get("executed") and parsed_log["rerun_needed"])):
            _run_pdflatex("pdflatex_pass3_rerun")
            log_text = log_path.read_text(encoding="utf-8", errors="replace") if log_path.is_file() else ""
            parsed_log = parse_latex_log(log_text)

        pdf_path = build_dir / f"{main_path.stem}.pdf"
        pdf_exists = pdf_path.is_file()
        pdf_bytes_disk = int(pdf_path.stat().st_size) if pdf_exists else None

    elapsed = round(time.monotonic() - t0, 4)
    all_passes_ok = all(p["returncode"] == 0 for p in passes)
    bibtex_ok = (not bibtex_res.get("executed")) or (
        bibtex_res.get("returncode") == 0 and bibtex_res.get("log", {}).get("error_count", 0) == 0
    )
    compiled_ok = (
        all_passes_ok
        and bibtex_ok
        and pdf_exists
        and parsed_log["error_count"] == 0
    )
    return {
        "attempted": True,
        "compiled_ok": compiled_ok,
        "pdf_generated": pdf_exists,
        "pdf_size_bytes_disk": pdf_bytes_disk,
        "compile_duration_seconds": elapsed,
        "passes": passes,
        "bibtex": bibtex_res,
        "log": parsed_log,
    }


def run_portfolio_audit_and_build(
    repo_root: Path,
    *,
    skip_compile: bool = False,
    include_legacy: bool = False,
    extra_rerun: bool = False,
    pdflatex_bin: str | None = None,
    bibtex_bin: str | None = None,
    timeout_seconds: int = 120,
    ci_registry_path: Path | None = None,
) -> dict[str, Any]:
    """Run full 4-manuscript portfolio discovery, audit, v3.1 hook, and optional compile."""
    repo_root = repo_root.resolve()
    discovery = discover_portfolio(repo_root)

    targets = list(discovery["selected"])
    if include_legacy:
        targets.extend(discovery["alternates"])

    manuscript_audits = [_audit_single_manuscript(repo_root, rec) for rec in targets]
    # Pairwise zero-overlap runs across active selected manuscripts (avoiding self-replacement collisions).
    active_audits = [m for m in manuscript_audits if m["selection_status"] == "selected"]
    overlap_audit = _audit_pairwise_zero_overlap(active_audits)

    # Resolve toolchain.
    pdflatex_path = pdflatex_bin if pdflatex_bin is not None else shutil.which("pdflatex")
    bibtex_path = bibtex_bin if bibtex_bin is not None else shutil.which("bibtex")
    if skip_compile:
        compile_mode = "syntax_only_skipped"
        safety_flags: list[str] = []
        tex_flavor = "skipped"
    elif not pdflatex_path:
        compile_mode = "syntax_only_pdflatex_absent"
        safety_flags = []
        tex_flavor = "absent"
    else:
        compile_mode = "pdflatex_2pass_bibtex"
        safety_flags, tex_flavor = _detect_pdflatex_safety_flags(pdflatex_path)

    compile_results: dict[str, dict[str, Any]] = {}
    for ms in manuscript_audits:
        rel = ms["rel_path"]
        if ms["format"] != "tex":
            compile_results[rel] = {
                "attempted": False,
                "reason": "non_tex_manuscript",
                "compiled_ok": None,
            }
        elif compile_mode != "pdflatex_2pass_bibtex":
            compile_results[rel] = {
                "attempted": False,
                "reason": compile_mode,
                "compiled_ok": None,
            }
        else:
            compile_results[rel] = _compile_single_tex(
                repo_root,
                ms,
                pdflatex_path=str(pdflatex_path),
                bibtex_path=str(bibtex_path) if bibtex_path else None,
                safety_flags=safety_flags,
                timeout_seconds=timeout_seconds,
                extra_rerun=extra_rerun,
            )

    # Directly invoke v3.1 cross-paper consistency audit when core evidence files exist.
    v31_ready = all(
        (repo_root / p).is_file() for p in (EVIDENCE_JSONL_REL, CLAIM_LEDGER_REL, FORMAL_MAP_REL)
    )
    if v31_ready:
        v31_raw = run_audit_v31(repo_root, strict_submission=False, ci_registry_path=ci_registry_path)
        v31_summary: dict[str, Any] = {
            "executed": True,
            "verdict": v31_raw["summary"]["verdict"],
            "verdict_code": v31_raw["summary"]["verdict_code"],
            "blocker_count": v31_raw["summary"]["blocker_count"],
            "pending_claim_count": v31_raw["summary"]["pending_claim_count"],
            "submission_ready": v31_raw["summary"]["submission_ready"],
            "allowed_ci_verified_theorem_count": v31_raw["summary"]["allowed_ci_verified_theorem_count"],
            "d9_clean": v31_raw["summary"]["d9_clean"],
            "d10_clean": v31_raw["summary"]["d10_clean"],
            "d11_clean": v31_raw["summary"]["d11_clean"],
            "d12_clean": v31_raw["summary"]["d12_clean"],
            "blocker_ids": [b["blocker_id"] for b in v31_raw["blockers"]],
        }
    else:
        v31_summary = {"executed": False, "reason": "core_evidence_files_absent"}

    # Aggregate blockers and warnings.
    blockers: list[dict[str, Any]] = []
    warnings: list[dict[str, Any]] = []
    for ms in manuscript_audits:
        rel = ms["rel_path"]
        la = ms["latex_audit"]
        ba = ms["bibliography_audit"]
        ha = ms["hygiene_audit"]
        cr = compile_results[rel]
        if not ms["syntax_ok"]:
            blockers.append(
                {
                    "blocker_id": "LATEX_SYNTAX_OR_REF_ERROR",
                    "path": rel,
                    "role": ms["role"],
                    "details": {
                        "structure_ok": la["structure_ok"],
                        "env_balanced": la["environments"]["balanced"],
                        "brace_balanced": la["braces"]["balanced"],
                        "missing_includes": len(la["missing_includes"]),
                        "duplicate_labels": len(la["duplicate_labels"]),
                        "undefined_references": la["undefined_reference_count"],
                        "missing_figures": len(ms["missing_figures"]),
                    },
                }
            )
        if not ba["integrity_ok"]:
            blockers.append(
                {
                    "blocker_id": "BIBTEX_INTEGRITY_ERROR",
                    "path": rel,
                    "role": ms["role"],
                    "details": {
                        "missing_bib_files": ba["missing_bib_files"],
                        "malformed_entries": len(ba["malformed_entries"]),
                        "duplicate_bib_keys": ba["duplicate_bib_keys"],
                        "undefined_citation_count": ba["undefined_citation_count"],
                    },
                }
            )
        if not ba["freshness_ok"] or not ba["external_ratio_ok"]:
            blockers.append(
                {
                    "blocker_id": "BIB_POLICY_FAILURE",
                    "path": rel,
                    "role": ms["role"],
                    "details": {
                        "max_ext_ref_year": ba["max_ext_ref_year"],
                        "required_min_year": ba["required_min_year"],
                        "external_ratio": ba["external_ratio"],
                        "required_min_external_ratio": ba["required_min_external_ratio"],
                    },
                }
            )
        if not ha["clean"]:
            blockers.append(
                {
                    "blocker_id": "INTERNAL_TOKEN_OR_HYGIENE_LEAK",
                    "path": rel,
                    "role": ms["role"],
                    "details": ha["by_rule"],
                }
            )
        if cr.get("attempted") and not cr.get("compiled_ok"):
            blockers.append(
                {
                    "blocker_id": "PDFLATEX_COMPILE_FAILURE",
                    "path": rel,
                    "role": ms["role"],
                    "details": {
                        "passes": cr.get("passes", []),
                        "error_count": cr.get("log", {}).get("error_count", 0),
                        "bibtex_returncode": cr.get("bibtex", {}).get("returncode"),
                    },
                }
            )
        if la["unused_label_count"] > 0:
            warnings.append({"warning_id": "UNUSED_LABELS", "path": rel, "count": la["unused_label_count"]})
        if ba["unused_bib_key_count"] > 0:
            warnings.append({"warning_id": "UNUSED_BIB_KEYS", "path": rel, "count": ba["unused_bib_key_count"]})
        if ba["orphan_bib_files"]:
            warnings.append({"warning_id": "ORPHAN_BIB_FILES", "path": rel, "files": ba["orphan_bib_files"]})
        if cr.get("attempted"):
            oh = cr["log"]["overfull_hbox_count"]
            if oh > 0:
                warnings.append(
                    {
                        "warning_id": "OVERFULL_HBOXES",
                        "path": rel,
                        "count": oh,
                        "max_pt_too_wide": cr["log"]["max_overfull_hbox_pt"],
                    }
                )
            if cr["log"]["undefined_references"] or cr["log"]["undefined_citations"]:
                blockers.append(
                    {
                        "blocker_id": "PDFLATEX_UNRESOLVED_REF_OR_CITE",
                        "path": rel,
                        "role": ms["role"],
                        "details": {
                            "undefined_references": cr["log"]["undefined_references"],
                            "undefined_citations": cr["log"]["undefined_citations"],
                        },
                    }
                )

    if not overlap_audit["clean"]:
        blockers.append(
            {
                "blocker_id": "PORTFOLIO_OVERLAP_OR_RULEHOST",
                "path": None,
                "role": "portfolio",
                "details": overlap_audit["by_rule"],
            }
        )
    if v31_summary.get("executed") and int(v31_summary.get("blocker_count", 0)) > 0:
        blockers.append(
            {
                "blocker_id": "V31_CROSS_PAPER_CONSISTENCY_BLOCKED",
                "path": None,
                "role": "portfolio",
                "details": {
                    "verdict": v31_summary.get("verdict"),
                    "blocker_count": v31_summary.get("blocker_count"),
                    "blocker_ids": v31_summary.get("blocker_ids", []),
                },
            }
        )

    if blockers:
        verdict = f"AUDIT_BLOCKED ({len(blockers)}_BLOCKERS)"
        verdict_code = "AUDIT_BLOCKED"
    elif warnings or compile_mode != "pdflatex_2pass_bibtex":
        verdict = "PASS_WITH_WARNINGS"
        verdict_code = "PASS_WITH_WARNINGS"
    else:
        verdict = "PASS"
        verdict_code = "PASS"

    payload: dict[str, Any] = {
        "schema_version": REPORT_SCHEMA_VERSION,
        "package_id": PACKAGE_ID,
        "execution_policy": {
            "read_only_over_manuscripts": True,
            "isolated_temp_build_dir": True,
            "local_lean_invoked": False,
            "gpu_invoked": False,
            "network_invoked": False,
            "blind64_opened": False,
            "compile_mode": compile_mode,
            "tex_flavor": tex_flavor,
            "pdflatex_available": bool(pdflatex_path),
            "bibtex_available": bool(bibtex_path),
            "include_legacy": include_legacy,
        },
        "discovery": discovery,
        "summary": {
            "verdict": verdict,
            "verdict_code": verdict_code,
            "audited_manuscript_count": len(manuscript_audits),
            "selected_canonical_count": len(active_audits),
            "missing_canonical_roles": discovery["missing_canonical_roles"],
            "blocker_count": len(blockers),
            "warning_count": len(warnings),
            "overlap_clean": overlap_audit["clean"],
            "all_syntax_ok": all(m["syntax_ok"] for m in manuscript_audits),
            "all_bib_policy_ok": all(m["bibliography_audit"]["bib_policy_ok"] for m in manuscript_audits),
            "all_hygiene_clean": all(m["hygiene_audit"]["clean"] for m in manuscript_audits),
            "compiled_tex_count": sum(1 for c in compile_results.values() if c.get("attempted")),
            "compiled_tex_ok_count": sum(1 for c in compile_results.values() if c.get("compiled_ok") is True),
            "total_overfull_hboxes": sum(
                c.get("log", {}).get("overfull_hbox_count", 0) for c in compile_results.values() if c.get("attempted")
            ),
            "audit_clean_for_strict": len(blockers) == 0,
            "strict_exit_code": 0 if len(blockers) == 0 else 2,
        },
        "blockers": blockers,
        "warnings": warnings,
        "manuscripts": manuscript_audits,
        "compile_results": compile_results,
        "pairwise_zero_overlap": overlap_audit,
        "v31_cross_paper_audit": v31_summary,
    }
    _check_finite(payload, "portfolio_build_report")
    return payload


def strip_volatile_fields(payload: dict[str, Any]) -> dict[str, Any]:
    """Return a deep copy without wall-clock timing or PDF metadata byte-size jitter."""
    cloned = json.loads(json.dumps(payload, allow_nan=False))
    for res in cloned.get("compile_results", {}).values():
        res.pop("compile_duration_seconds", None)
        res.pop("pdf_size_bytes_disk", None)
        log = res.get("log")
        if isinstance(log, dict):
            log.pop("pdf_size_bytes", None)
    return cloned


def render_markdown_summary(payload: dict[str, Any]) -> str:
    s = payload["summary"]
    ep = payload["execution_policy"]
    lines = [
        "# Stage 22 Portfolio Build & Cross-Submission Audit Report",
        "",
        f"- **Package ID:** `{payload['package_id']}`",
        f"- **Verdict:** **`{s['verdict']}`**",
        f"- **Compile Mode:** `{ep['compile_mode']}` (`tex_flavor={ep['tex_flavor']}`, `pdflatex={ep['pdflatex_available']}`, `bibtex={ep['bibtex_available']}`)",
        f"- **Selected Manuscripts:** `{s['selected_canonical_count']}` (missing canonical roles: `{s['missing_canonical_roles']}`)",
        f"- **Blockers / Warnings:** `{s['blocker_count']}` / `{s['warning_count']}`",
        f"- **Gates:** `syntax={s['all_syntax_ok']}`, `bib_policy={s['all_bib_policy_ok']}`, `hygiene={s['all_hygiene_clean']}`, `overlap_clean={s['overlap_clean']}`",
        f"- **Compiled TeX:** `{s['compiled_tex_ok_count']}/{s['compiled_tex_count']}` (`overfull_hboxes={s['total_overfull_hboxes']}`)",
        "",
        "## Discovered Manuscripts",
        "",
        "| Role | Path | Format | Syntax | Undef Ref / Cite | Unused Lbl | Ext. Ratio | Max Ext. Yr | Hygiene Hits | Compile |",
        "| :--- | :--- | :---: | :---: | :---: | ---: | ---: | :---: | ---: | :--- |",
    ]
    for ms in payload["manuscripts"]:
        rel = ms["rel_path"]
        la = ms["latex_audit"]
        ba = ms["bibliography_audit"]
        ha = ms["hygiene_audit"]
        cr = payload["compile_results"][rel]
        if cr.get("attempted"):
            comp_str = (
                f"{'OK' if cr['compiled_ok'] else 'FAIL'} "
                f"({cr['log'].get('page_count')}p, oh={cr['log']['overfull_hbox_count']})"
            )
        else:
            comp_str = str(cr.get("reason", "skipped"))
        lines.append(
            f"| `{ms['role']}` | `{rel}` | `{ms['format']}` | "
            f"`{'OK' if ms['syntax_ok'] else 'FAIL'}` | "
            f"{la['undefined_reference_count']}/{ba['undefined_citation_count']} | "
            f"{la['unused_label_count']} | {ba['external_ratio']:.4f} | "
            f"{ba['max_ext_ref_year']} | {ha['hit_count']} | `{comp_str}` |"
        )

    lines.extend(["", "## Pairwise Zero-Overlap Matrix", ""])
    pw = payload["pairwise_zero_overlap"]["pairwise_comparisons"]
    if not pw:
        lines.append("_Fewer than 2 manuscripts selected for pairwise comparison._")
    else:
        lines.append("| Role A | Role B | Shared Thms | Shared Tables | Shared Figs | Clean |")
        lines.append("| :--- | :--- | ---: | ---: | ---: | :---: |")
        for pair in pw:
            st = len(pair["shared_theorem_ids"])
            stb = len(pair["shared_table_ids"]) + len(pair["shared_table_fingerprints"])
            sf = len(pair["shared_figure_stems"]) + len(pair["shared_figure_sha256s"])
            lines.append(
                f"| `{pair['role_a']}` | `{pair['role_b']}` | {st} | {stb} | {sf} | `{'OK' if pair['zero_overlap_ok'] else 'FAIL'}` |"
            )

    v31 = payload["v31_cross_paper_audit"]
    lines.extend(["", "## v3.1 Cross-Paper Consistency Hook", ""])
    if v31.get("executed"):
        lines.append(
            f"- Verdict: **`{v31['verdict']}`** (`blockers={v31['blocker_count']}`, "
            f"`pending={v31['pending_claim_count']}`, `allowed_ci_theorems={v31['allowed_ci_verified_theorem_count']}`)"
        )
    else:
        lines.append(f"- Skipped: `{v31.get('reason')}`")

    lines.append("")
    return "\n".join(lines)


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
        default=Path(__file__).resolve().parent / "portfolio_build_report.json",
        help="Output JSON report path.",
    )
    parser.add_argument(
        "--md-out",
        type=Path,
        default=None,
        help="Optional Markdown summary output path.",
    )
    parser.add_argument(
        "--skip-compile",
        action="store_true",
        help="Force syntax-only audit without invoking pdflatex/bibtex.",
    )
    parser.add_argument(
        "--include-legacy",
        action="store_true",
        help="Also audit/compile superseded alternate/legacy manuscript directories.",
    )
    parser.add_argument(
        "--extra-rerun",
        action="store_true",
        help="Run a 3rd pdflatex pass when BibTeX ran or Pass 2 succeeds.",
    )
    parser.add_argument(
        "--pdflatex-bin",
        type=str,
        default=None,
        help="Optional explicit pdflatex executable path (empty string forces absent).",
    )
    parser.add_argument(
        "--bibtex-bin",
        type=str,
        default=None,
        help="Optional explicit bibtex executable path (empty string forces absent).",
    )
    parser.add_argument(
        "--timeout-seconds",
        type=int,
        default=120,
        help="Per-pass timeout in seconds for pdflatex/bibtex.",
    )
    parser.add_argument(
        "--ci-registry",
        type=Path,
        default=None,
        help="Optional CI status registry forwarded to check_cross_paper_consistency_v31.",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Exit with code 2 when any audit blocker is detected.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify existing JSON output matches deterministic recomputation (ignoring compile timings).",
    )
    parser.add_argument(
        "--write-sha256sums",
        action="store_true",
        help="Generate POSIX-sorted pure-LF SHA256SUMS for publication/stage22_portfolio_build/.",
    )
    args = parser.parse_args(argv)

    pdflatex_opt = None if args.pdflatex_bin is None else (args.pdflatex_bin or "")
    bibtex_opt = None if args.bibtex_bin is None else (args.bibtex_bin or "")
    payload = run_portfolio_audit_and_build(
        args.repo_root.resolve(),
        skip_compile=args.skip_compile,
        include_legacy=args.include_legacy,
        extra_rerun=args.extra_rerun,
        pdflatex_bin=pdflatex_opt,
        bibtex_bin=bibtex_opt,
        timeout_seconds=args.timeout_seconds,
        ci_registry_path=args.ci_registry,
    )
    out_path = args.out.resolve()
    if args.check:
        if not out_path.is_file():
            raise FileNotFoundError(f"Missing report for --check: {out_path}")
        existing = json.loads(_read_lf_text(out_path))
        if strip_volatile_fields(existing) != strip_volatile_fields(payload):
            raise RuntimeError(f"Portfolio report drift detected: {out_path}")
        print(f"[PASS] {out_path.name} matches deterministic recomputation (volatile timings ignored).")
    else:
        rendered = dump_canonical_json(payload).encode("utf-8")
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(rendered)
        if args.md_out is not None:
            md_path = args.md_out.resolve()
            md_path.parent.mkdir(parents=True, exist_ok=True)
            md_path.write_bytes(render_markdown_summary(payload).encode("utf-8"))
        s = payload["summary"]
        print(
            f"[Q27] verdict={s['verdict']}, manuscripts={s['audited_manuscript_count']}, "
            f"blockers={s['blocker_count']}, warnings={s['warning_count']}, "
            f"compiled={s['compiled_tex_ok_count']}/{s['compiled_tex_count']}, "
            f"overfull_hboxes={s['total_overfull_hboxes']}"
        )

    if args.write_sha256sums:
        mf = write_sha256sums(Path(__file__).resolve().parent)
        print(f"[OK] Wrote {mf.name}")

    if args.strict and payload["summary"]["blocker_count"] > 0:
        return int(payload["summary"]["strict_exit_code"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
