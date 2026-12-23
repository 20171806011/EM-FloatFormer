#!/usr/bin/env python3
"""
Static Pre-Flight, LaTeX Build/Parity, and Cross-Deliverable Consistency Auditor
for R304 Formalization & Manuscripts (Milestone M4).

HARD CONSTRAINTS:
- NEVER runs `lean`, `lake build`, `verify.ps1`, or heavy archive recomputations.
- Treats `.lean`, `.tex`, `.yml`, and archive files strictly as read-only inputs
  (only invokes `pdflatex` inside the paper directories to verify buildability).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


DEFAULT_AUTHOR_ROOT = Path(
    r"C:\Users\李则徐\.gemini\antigravity\scratch\r304_formalization_and_papers"
)
DEFAULT_WORKTREE_ROOT = Path(
    r"C:\Users\李则徐\.gemini\antigravity\scratch\EM-FloatFormer-r304-formalization"
)
WORKTREE_SUBDIR = Path("research") / "lv5-r304-adaptive-double-read"
SOURCE_COMMIT = "7e0530139c809a635365b05af8cb982a094f0959"

# Frozen Exported Lean 4 Symbol Registry (SPEC.md §4.5)
FROZEN_REGISTRY: Dict[str, Dict[str, List[str]]] = {
    "R304S79.Structure": {
        "file": ["R304S79/Structure.lean"],
        "decls": [
            "TwoBankGraph",
            "ReadTree",
            "evalTree",
            "essDep",
            "IsSCC",
            "IsPADecomp",
            "ValidRewrite",
            "ExtremalRewriteBound",
            "CrossingEnclosure",
            "StructuralCert",
            "Z_part",
            "W_weight",
            "Omega_part",
            "gibbsLaw",
        ],
        "theorems": [
            "no_incoming_scc_factorization",
            "extremal_is_scc",
            "pa_forward_determines_backward",
            "reducible_eq_one_decomposition",
            "rewrite_expectation_le_zero",
            "extremal_no_unary_const",
            "sum_GA_nonneg",
            "sum_GB_nonneg",
        ],
    },
    "R304S79.Entropy": {
        "file": ["R304S79/Entropy.lean"],
        "decls": [
            "rankP",
            "rankE",
            "binomP",
            "binomE",
            "yUnionWeight",
        ],
        "theorems": [
            "gibbs_variational_identity",
            "adaptive_order_entropy_le_logloss",
            "reporting_channel_loss_identity",
            "y_root_union_bound",
            "x_root_extra_hint_prob",
            "thinning_layer_regularity",
        ],
    },
    "R304S79.Bounds": {
        "file": ["R304S79/Bounds.lean"],
        "decls": [],
        "theorems": [
            "unilateral_edge_charge_bound",
            "reciprocal_pair_sum_zero",
            "delayed_host_sum_zero",
            "two_site_cond_expectation",
            "bilinear_grid_nonneg",
            "tail_pos_step",
            "tail_neg_step",
        ],
    },
    "R304S79.MainTheorem": {
        "file": ["R304S79/MainTheorem.lean"],
        "decls": [
            "CertificateBridge",
            "CodingScheme",
        ],
        "theorems": [
            "extremal_scc_impossible",
            "omega_le_one",
            "scc_eq_one_is_PA",
            "omega_eq_one_iff_PA",
            "one_shot_converse_and_kl_decomposition",
        ],
    },
}

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


@dataclass
class CheckResult:
    name: str
    passed: bool
    details: List[str] = field(default_factory=list)
    warnings: List[str] = field(default_factory=list)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_lean_comments(src: str) -> str:
    """
    Strip Lean 4 nested block comments `/- ... -/` and line comments `-- ...`
    while respecting double-quoted string literals `"..."`.
    Newlines inside stripped comments are preserved so line numbers remain aligned.
    """
    out: List[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def check_lean_static(author_root: Path, worktree_root: Path) -> CheckResult:
    res = CheckResult(name="Lean Static Pre-Flight", passed=True)
    wt_lean = worktree_root / WORKTREE_SUBDIR / "lean4"
    au_lean = author_root / "lean4"
    workflow_file = worktree_root / ".github" / "workflows" / "r304-lean-and-audit.yml"

    if not wt_lean.is_dir():
        res.passed = False
        res.details.append(f"Missing worktree lean4 directory: {wt_lean}")
        return res
    if not au_lean.is_dir():
        res.passed = False
        res.details.append(f"Missing authoring lean4 directory: {au_lean}")
        return res

    # Required Lean toolchain/manifest files
    for req in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        p = wt_lean / req
        if not p.is_file():
            res.passed = False
            res.details.append(f"Missing required Lean package file: {p}")

    # 1. Enumerate .lean files & verify UTF-8 without BOM + forbidden tokens + umbrella imports
    lean_files = sorted(wt_lean.rglob("*.lean"))
    if not lean_files:
        res.passed = False
        res.details.append(f"No .lean files found under {wt_lean}")
        return res

    stripped_by_rel: Dict[str, str] = {}
    forbidden_patterns: List[Tuple[str, re.Pattern[str]]] = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("implemented_by", re.compile(r"\bimplemented_by\b")),
        (
            "global axiom declaration",
            re.compile(
                r"(?:^|\n)[^\S\n]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|local|scoped|noncomputable|unsafe|partial)\s+)*axiom\b"
            ),
        ),
        ("axiom declaration keyword", re.compile(r"(?<!\.)\baxiom\s+[A-Za-z_']")),
    ]
    umbrella_patterns: List[Tuple[str, re.Pattern[str]]] = [
        ("umbrella import Mathlib", re.compile(r"(?m)^\s*import\s+Mathlib\s*$")),
        (
            "umbrella import Mathlib.Tactic",
            re.compile(r"(?m)^\s*import\s+Mathlib\.Tactic\s*$"),
        ),
    ]

    for lf in lean_files:
        rel = lf.relative_to(wt_lean).as_posix()
        raw = lf.read_bytes()
        if raw.startswith(b"\xef\xbb\xbf"):
            res.passed = False
            res.details.append(f"UTF-8 BOM detected in {rel}")
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            res.passed = False
            res.details.append(f"Invalid UTF-8 in {rel}: {exc}")
            continue

        stripped = strip_lean_comments(text)
        stripped_by_rel[rel] = stripped

        for label, pat in forbidden_patterns:
            m = pat.search(stripped)
            if m:
                line_no = stripped[: m.start()].count("\n") + 1
                res.passed = False
                res.details.append(f"Forbidden `{label}` in {rel}:{line_no}")

        for label, pat in umbrella_patterns:
            m = pat.search(stripped)
            if m:
                line_no = stripped[: m.start()].count("\n") + 1
                res.passed = False
                res.details.append(f"Forbidden `{label}` in {rel}:{line_no}")

    res.details.append(f"Checked {len(lean_files)} .lean files for UTF-8 no-BOM, forbidden tokens, and minimal imports.")

    # 2. Verify Frozen Exported Lean 4 Symbol Registry (§4.5)
    decl_kw = r"(?:structure|class|inductive|def|abbrev|theorem|lemma|opaque|noncomputable\s+def|noncomputable\s+abbrev)"
    mods = r"(?:(?:private|protected|local|scoped|noncomputable|partial|unsafe)\s+)*"
    all_theorems: List[Tuple[str, str]] = []
    missing_decls: List[str] = []

    for mod_name, spec in FROZEN_REGISTRY.items():
        rel_path = spec["file"][0]
        src = stripped_by_rel.get(rel_path)
        if src is None:
            res.passed = False
            res.details.append(f"Missing module file {rel_path} for {mod_name}")
            continue

        for sym in spec["decls"]:
            pat = re.compile(
                rf"(?:^|\n)[^\S\n]*(?:@\[[^\]]*\]\s*)*{mods}{decl_kw}\s+{re.escape(sym)}\b"
            )
            if not pat.search(src):
                missing_decls.append(f"{mod_name}.{sym} (in {rel_path})")

        for thm in spec["theorems"]:
            all_theorems.append((mod_name, thm))
            pat = re.compile(
                rf"(?:^|\n)[^\S\n]*(?:@\[[^\]]*\]\s*)*{mods}(?:theorem|lemma)\s+{re.escape(thm)}\b"
            )
            if not pat.search(src):
                missing_decls.append(f"{mod_name}.{thm} [theorem] (in {rel_path})")

    if missing_decls:
        res.passed = False
        res.details.append("Missing §4.5 Lean declarations: " + ", ".join(missing_decls))
    else:
        total_syms = sum(len(v["decls"]) + len(v["theorems"]) for v in FROZEN_REGISTRY.values())
        res.details.append(f"All {total_syms} §4.5 Lean symbols verified verbatim in their modules.")

    # 3. Verify AxiomAudit.lean audits all 26 theorems via #print axioms
    audit_rel = "R304S79/AxiomAudit.lean"
    audit_src = stripped_by_rel.get(audit_rel)
    if audit_src is None:
        res.passed = False
        res.details.append(f"Missing {audit_rel}")
    else:
        missing_audits: List[str] = []
        for mod_name, thm in all_theorems:
            pat = re.compile(rf"#print\s+axioms\s+(?:[\w.]+\.)?{re.escape(thm)}\b")
            if not pat.search(audit_src):
                missing_audits.append(f"{mod_name}.{thm}")
        if missing_audits:
            res.passed = False
            res.details.append(
                f"Theorems missing `#print axioms` in {audit_rel}: " + ", ".join(missing_audits)
            )
        else:
            res.details.append(f"{audit_rel} covers all {len(all_theorems)} §4.5 theorems.")

    # 4. Byte-for-byte mirror parity between authoring lean4/ and worktree lean4/
    def collect_tree(root: Path) -> Dict[str, Path]:
        files: Dict[str, Path] = {}
        for p in sorted(root.rglob("*")):
            if not p.is_file():
                continue
            rel_parts = p.relative_to(root).parts
            if ".lake" in rel_parts or "build" in rel_parts:
                continue
            files[p.relative_to(root).as_posix()] = p
        return files

    au_tree = collect_tree(au_lean)
    wt_tree = collect_tree(wt_lean)
    only_au = sorted(set(au_tree) - set(wt_tree))
    only_wt = sorted(set(wt_tree) - set(au_tree))
    diffs: List[str] = []
    for rel in sorted(set(au_tree) & set(wt_tree)):
        if au_tree[rel].read_bytes() != wt_tree[rel].read_bytes():
            diffs.append(rel)

    if only_au or only_wt or diffs:
        res.passed = False
        if only_au:
            res.details.append("Files only in authoring lean4/: " + ", ".join(only_au))
        if only_wt:
            res.details.append("Files only in worktree lean4/: " + ", ".join(only_wt))
        if diffs:
            res.details.append("Byte mismatches between authoring and worktree lean4/: " + ", ".join(diffs))
    else:
        res.details.append(f"Byte-for-byte mirror parity confirmed across {len(wt_tree)} files in lean4/.")

    # 5. CI Workflow existence & essential checks
    if not workflow_file.is_file():
        res.passed = False
        res.details.append(f"Missing CI workflow: {workflow_file}")
    else:
        wf_text = workflow_file.read_text(encoding="utf-8", errors="replace")
        for needle in ("research/r304-formalization-and-papers", "lake build", "AxiomAudit.lean"):
            if needle not in wf_text:
                res.passed = False
                res.details.append(f"CI workflow missing expected token `{needle}`")
        if res.passed:
            res.details.append(f"CI workflow present and valid: {workflow_file.relative_to(worktree_root).as_posix()}")

    return res


def compile_latex_twice(paper_dir: Path, strict_overfull: bool = False) -> Tuple[bool, List[str], List[str]]:
    details: List[str] = []
    warnings: List[str] = []
    tex_path = paper_dir / "main.tex"

    if not tex_path.is_file():
        return False, [f"Missing {tex_path}"], warnings

    with tempfile.TemporaryDirectory(prefix=f"r304_{paper_dir.name}_") as tmp_str:
        tmp_dir = Path(tmp_str)
        for item in paper_dir.iterdir():
            if item.is_file() and item.suffix.lower() not in {".aux", ".log", ".out", ".toc", ".pdf", ".fls", ".fdb_latexmk", ".synctex"}:
                shutil.copy2(item, tmp_dir / item.name)
            elif item.is_dir():
                shutil.copytree(item, tmp_dir / item.name)

        pdf_path = tmp_dir / "main.pdf"
        log_path = tmp_dir / "main.log"

        for pass_idx in (1, 2):
            proc = subprocess.run(
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "main.tex"],
                cwd=str(tmp_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=180,
            )
            if proc.returncode != 0:
                tail = "\n".join(proc.stdout.splitlines()[-25:])
                return (
                    False,
                    [f"pdflatex pass {pass_idx} failed in {paper_dir} (exit {proc.returncode}):\n{tail}"],
                    warnings,
                )

        if log_path.is_file():
            pass2_log = log_path.read_text(encoding="utf-8", errors="replace")
            if "Rerun to get cross-references right" in pass2_log or "Rerun to get outlines right" in pass2_log:
                proc3 = subprocess.run(
                    ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "main.tex"],
                    cwd=str(tmp_dir),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=180,
                )
                if proc3.returncode != 0:
                    tail = "\n".join(proc3.stdout.splitlines()[-25:])
                    return (
                        False,
                        [f"pdflatex pass 3 (TOC settle) failed in {paper_dir} (exit {proc3.returncode}):\n{tail}"],
                        warnings,
                    )

        if not pdf_path.is_file() or pdf_path.stat().st_size == 0:
            return False, [f"Missing or empty PDF after compilation: {pdf_path}"], warnings

        if not log_path.is_file():
            return False, [f"Missing compilation log: {log_path}"], warnings

        log_text = log_path.read_text(encoding="utf-8", errors="replace")
        ok = True

        hard_checks = [
            ("Undefined control sequence", re.compile(r"Undefined control sequence")),
            ("Undefined reference warning", re.compile(r"LaTeX Warning: Reference .* undefined")),
            ("There were undefined references", re.compile(r"There were undefined references")),
            ("Undefined citation warning", re.compile(r"LaTeX Warning: Citation .* undefined")),
            ("Rerun cross-references warning", re.compile(r"Rerun to get cross-references right")),
        ]
        for label, pat in hard_checks:
            hits = pat.findall(log_text)
            if hits:
                ok = False
                details.append(f"{paper_dir.name}: {label} ({len(hits)} occurrence(s))")

        overfulls = [float(x) for x in re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log_text)]
        large_overfulls = [x for x in overfulls if x > 10.0]
        if large_overfulls:
            msg = (
                f"{paper_dir.name}: {len(large_overfulls)} overfull \\hbox > 10pt "
                f"(max={max(large_overfulls):.2f}pt)"
            )
            if strict_overfull:
                ok = False
                details.append(msg)
            else:
                warnings.append(msg)

        if ok:
            pdf_sha = sha256_bytes(pdf_path.read_bytes())
            details.append(
                f"{paper_dir.name}: 2-pass pdflatex OK (PDF {pdf_path.stat().st_size} bytes, sha256={pdf_sha[:16]}..., "
                f"overfull>10pt={len(large_overfulls)})"
            )

        return ok, details, warnings


def check_latex_build_and_parity(
    author_root: Path, worktree_root: Path, skip_latex: bool = False, strict_overfull: bool = False
) -> CheckResult:
    res = CheckResult(name="LaTeX Build & Parity", passed=True)
    wt_papers = worktree_root / WORKTREE_SUBDIR / "papers"

    for pname in ("paper1_cap_core", "paper2_analytical"):
        au_dir = author_root / pname
        wt_dir = wt_papers / pname

        if not au_dir.is_dir():
            res.passed = False
            res.details.append(f"Missing authoring paper directory: {au_dir}")
            continue
        if not wt_dir.is_dir():
            res.passed = False
            res.details.append(f"Missing worktree paper directory: {wt_dir}")
            continue

        if not skip_latex:
            ok, det, warn = compile_latex_twice(au_dir, strict_overfull=strict_overfull)
            res.details.extend(det)
            res.warnings.extend(warn)
            if not ok:
                res.passed = False

        # Byte-for-byte parity for main.tex and main.pdf
        for fname in ("main.tex", "main.pdf"):
            au_f = au_dir / fname
            wt_f = wt_dir / fname
            if not au_f.is_file():
                res.passed = False
                res.details.append(f"Missing authoring file: {au_f}")
                continue
            if not wt_f.is_file():
                res.passed = False
                res.details.append(f"Missing worktree file: {wt_f}")
                continue
            au_b = au_f.read_bytes()
            wt_b = wt_f.read_bytes()
            if au_b != wt_b:
                res.passed = False
                res.details.append(
                    f"Byte mismatch for {pname}/{fname}: authoring={sha256_bytes(au_b)[:12]} vs worktree={sha256_bytes(wt_b)[:12]}"
                )
            else:
                res.details.append(f"Parity OK: {pname}/{fname} ({len(au_b)} bytes, sha256={sha256_bytes(au_b)[:12]}...)")

    return res


def strip_latex_comments(tex: str) -> str:
    lines: List[str] = []
    for line in tex.splitlines():
        out = []
        i = 0
        while i < len(line):
            if line[i] == "\\" and i + 1 < len(line):
                out.append(line[i : i + 2])
                i += 2
                continue
            if line[i] == "%":
                break
            out.append(line[i])
            i += 1
        lines.append("".join(out))
    return "\n".join(lines)


def normalize_tex_for_symbols(tex: str) -> str:
    s = strip_latex_comments(tex)
    s = s.replace(r"\_", "_").replace(r"\-", "")
    return s


def normalize_tex_for_numbers(tex: str) -> str:
    s = strip_latex_comments(tex)
    s = s.replace("{,}", ",").replace(r"\,", "").replace(r"\ ", "").replace(r"\textminus", "-").replace("−", "-")
    s = re.sub(r"\}\\allowbreak\\texttt\{", "", s)
    return s


def check_cross_deliverable_consistency(author_root: Path, worktree_root: Path) -> CheckResult:
    res = CheckResult(name="Cross-Deliverable Consistency", passed=True)
    wt_arch = worktree_root / WORKTREE_SUBDIR
    wt_lean = wt_arch / "lean4"
    p1_tex_path = author_root / "paper1_cap_core" / "main.tex"
    p2_tex_path = author_root / "paper2_analytical" / "main.tex"

    if not p1_tex_path.is_file() or not p2_tex_path.is_file():
        res.passed = False
        res.details.append("Missing Paper 1 or Paper 2 main.tex")
        return res

    p1_raw = p1_tex_path.read_text(encoding="utf-8", errors="replace")
    p2_raw = p2_tex_path.read_text(encoding="utf-8", errors="replace")

    # 1. Extract every R304S79.* symbol cited in Paper 1 and verify verbatim in .lean sources
    lean_stripped: Dict[str, str] = {}
    all_lean_decls: Dict[str, set[str]] = {}
    decl_pat = re.compile(
        r"(?:^|\n)[^\S\n]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|local|scoped|noncomputable|partial|unsafe)\s+)*(?:structure|class|inductive|def|abbrev|theorem|lemma|opaque)\s+([A-Za-z_'][A-Za-z0-9_']*)\b"
    )
    for lf in sorted(wt_lean.rglob("*.lean")):
        rel = lf.relative_to(wt_lean).as_posix()
        st = strip_lean_comments(lf.read_text(encoding="utf-8", errors="replace"))
        lean_stripped[rel] = st
        all_lean_decls[rel] = set(decl_pat.findall(st))

    p1_sym_text = normalize_tex_for_symbols(p1_raw)
    cited_raw = sorted(set(re.findall(r"\bR304S79(?:\.[A-Za-z0-9_']+)+", p1_sym_text)))

    module_map = {
        "Structure": "R304S79/Structure.lean",
        "Entropy": "R304S79/Entropy.lean",
        "Bounds": "R304S79/Bounds.lean",
        "MainTheorem": "R304S79/MainTheorem.lean",
        "AxiomAudit": "R304S79/AxiomAudit.lean",
    }
    all_decls_flat = set().union(*all_lean_decls.values()) if all_lean_decls else set()

    if not cited_raw:
        res.passed = False
        res.details.append("Paper 1 cites ZERO `R304S79.*` symbols.")
    else:
        bad_cites: List[str] = []
        verified_cites: List[str] = []
        for tok in cited_raw:
            parts = tok.split(".")
            if len(parts) == 2:
                # Either R304S79.<Module> or R304S79.<Symbol>
                sub = parts[1]
                if sub in module_map:
                    if module_map[sub] not in lean_stripped:
                        bad_cites.append(tok)
                    else:
                        verified_cites.append(tok)
                elif sub in all_decls_flat:
                    verified_cites.append(tok)
                else:
                    bad_cites.append(tok)
            else:
                mod = parts[1]
                sym = parts[2]
                if mod in module_map:
                    mod_file = module_map[mod]
                    decls = all_lean_decls.get(mod_file, set())
                    if sym in decls:
                        verified_cites.append(tok)
                    else:
                        bad_cites.append(tok)
                else:
                    # Fallback: check last segment across all modules
                    if parts[-1] in all_decls_flat:
                        verified_cites.append(tok)
                    else:
                        bad_cites.append(tok)

        if bad_cites:
            res.passed = False
            res.details.append("Paper 1 cites unknown/missing Lean symbols: " + ", ".join(bad_cites))
        else:
            res.details.append(
                f"All {len(verified_cites)} `R304S79.*` citations in Paper 1 exist verbatim in `.lean` sources."
            )

    # Also check any §4.5 symbols cited inside \texttt{...} without R304S79. prefix
    registry_syms = {
        sym
        for spec in FROZEN_REGISTRY.values()
        for sym in (spec["decls"] + spec["theorems"])
    }
    bare_cited = sorted(
        s for s in registry_syms if re.search(rf"\b{re.escape(s)}\b", p1_sym_text)
    )
    missing_bare = [s for s in bare_cited if s not in all_decls_flat]
    if missing_bare:
        res.passed = False
        res.details.append("Paper 1 cites §4.5 symbols missing from Lean files: " + ", ".join(missing_bare))

    # 2. Archive ground-truth verification + Paper 1 & 2 constant consistency
    p1_num = normalize_tex_for_numbers(p1_raw)
    p2_num = normalize_tex_for_numbers(p2_raw)

    # Load read-only archive texts once for lightweight string matching
    archive_files = [
        wt_arch / "MANUSCRIPT.md",
        wt_arch / "FRONTIER.md",
        wt_arch / "REPRODUCE.md",
        wt_arch / "records" / "frontier.txt",
        wt_arch / "repro" / "s79" / "run.txt",
        wt_arch / "repro" / "s81" / "run.txt",
        wt_arch / "repro" / "s83" / "run.txt",
        wt_arch / "supplements" / "78.md",
        wt_arch / "supplements" / "79.md",
        wt_arch / "supplements" / "81.md",
        wt_arch / "supplements" / "83.md",
        wt_arch / "supplements" / "84.md",
        wt_arch / "supplements" / "85.md",
        wt_arch / "supplements" / "87.md",
    ]
    archive_corpus = "\n".join(
        p.read_text(encoding="utf-8", errors="replace") for p in archive_files if p.is_file()
    )

    # Check source commit exists in git repo history
    git_commit_check = subprocess.run(
        ["git", "-C", str(worktree_root), "cat-file", "-e", f"{SOURCE_COMMIT}^{{commit}}"],
        capture_output=True,
        text=True,
    )
    if git_commit_check.returncode != 0:
        res.passed = False
        res.details.append(f"Source archive commit {SOURCE_COMMIT} not found in git object database.")

    # (label, regex_in_archive, regex_in_paper, target_papers: ("p1",), ("p2",), or ("p1","p2"))
    constant_specs: List[Tuple[str, str, str, Tuple[str, ...]]] = [
        (
            "source commit 7e053013...",
            r"__GIT_CHECK__",
            re.escape(SOURCE_COMMIT),
            ("p1",),
        ),
        (
            "merged JSON SHA-256 643bc4b9...",
            r"643bc4b97b6d55a8a4dd454d3618be9cb0a41e3c66cad9b25aa104278e75fa8f",
            r"643bc4b97b6d55a8a4dd454d3618be9cb0a41e3c66cad9b25aa104278e75fa8f",
            ("p1",),
        ),
        (
            "bounds.txt SHA-256 0cf85876...",
            r"0cf8587609bb052ae2256595bafcc0d94982458153f96cbd99c13f40afe1dbb5",
            r"0cf8587609bb052ae2256595bafcc0d94982458153f96cbd99c13f40afe1dbb5",
            ("p1",),
        ),
        (
            "gamma_* lower 0.06665445259774145192403842",
            r"0\.06665445259774145192403842",
            r"0\.06665445259774145192403842",
            ("p1", "p2"),
        ),
        (
            "gamma_* upper 0.06665445259774145192403843",
            r"0\.06665445259774145192403843",
            r"0\.06665445259774145192403843",
            ("p1", "p2"),
        ),
        (
            "17,782 local keys",
            r"17,?782",
            r"17,?782",
            ("p1",),
        ),
        (
            "4,082,376 columns",
            r"4,?082,?376",
            r"4,?082,?376",
            ("p1",),
        ),
        (
            "68,054,953 probabilities",
            r"68,?054,?953",
            r"68,?054,?953",
            ("p1",),
        ),
        (
            "2,076,284 multipliers",
            r"2,?076,?284",
            r"2,?076,?284",
            ("p1",),
        ),
        (
            "tightest key bound -6.54725",
            r"-6\.54725",
            r"-6\.54725",
            ("p1",),
        ),
        (
            "1/(4 S_*) = 0.1217851762796899",
            r"0\.1217851762796899",
            r"0\.1217851762796899",
            ("p2",),
        ),
        (
            "general max switching gain 0.05247325",
            r"0\.05247325",
            r"(?:0\.05247325|5\.247325)",
            ("p2",),
        ),
        (
            "SCC max switching gain 0.04574641",
            r"0\.04574641",
            r"(?:0\.04574641|4\.574641)",
            ("p2",),
        ),
    ]

    for label, arch_pat, paper_pat, targets in constant_specs:
        if arch_pat != "__GIT_CHECK__":
            if not re.search(arch_pat, archive_corpus):
                res.passed = False
                res.details.append(f"Archive ground-truth missing expected constant `{label}`")
                continue

        for t in targets:
            txt = p1_num if t == "p1" else p2_num
            pname = "Paper 1" if t == "p1" else "Paper 2"
            if not re.search(paper_pat, txt):
                res.passed = False
                res.details.append(f"{pname} missing archive constant `{label}`")

    if res.passed:
        res.details.append(
            f"All {len(constant_specs)} archive constants & SHA-256 digests verified against archive and Papers 1 & 2."
        )

    return res


def parse_ci_log(log_path: Path) -> CheckResult:
    """
    Validate downloaded GitHub Actions log for `r304-lean-and-audit.yml`:
    - Confirms `AxiomAudit.lean` output exists for all 26 §4.5 theorems.
    - Confirms emitted axioms are strictly a subset of {propext, Classical.choice, Quot.sound}.
    - Rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
    """
    res = CheckResult(name="Cloud CI Axiom Audit Log", passed=True)
    if not log_path.is_file():
        res.passed = False
        res.details.append(f"Missing CI log file: {log_path}")
        return res

    raw = log_path.read_text(encoding="utf-8", errors="replace")

    # Strip GitHub Actions log prefix (`job\tstep\ttimestamp `) and skip echoed shell commands (`\x1b[36;1m` or literal `^[[36;1m`)
    cleaned_lines: List[str] = []
    ts_prefix = re.compile(r"^.*?\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d+Z\s?")
    ansi_re = re.compile(r"(?:\x1b|\^\[)\[[0-9;]*m")
    for line in raw.splitlines():
        rest = ts_prefix.sub("", line)
        if rest.startswith("\x1b[36;1m") or rest.startswith("^[[36;1m") or rest.startswith("[command]"):
            continue
        cleaned_lines.append(ansi_re.sub("", rest))
    cleaned = "\n".join(cleaned_lines)

    for bad in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        if re.search(rf"\b{re.escape(bad)}\b", cleaned):
            res.passed = False
            res.details.append(f"Forbidden axiom `{bad}` detected in CI output!")

    # Parse Lean `#print axioms` output blocks:
    # Format in Lean 4: `'R304S79.MainTheorem.omega_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]`
    # or `'...' does not depend on any axioms`
    dep_pat = re.compile(
        r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]"
    )
    nodep_pat = re.compile(
        r"'([^']+)'\s+does not depend on any axioms"
    )

    found_axioms: Dict[str, List[str]] = {}
    axiom_lines: List[str] = []
    for m in dep_pat.finditer(cleaned):
        name = m.group(1).strip()
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        found_axioms[name] = axs
        axiom_lines.append(f"'{name}' depends on axioms: [{', '.join(axs)}]")
    for m in nodep_pat.finditer(cleaned):
        name = m.group(1).strip()
        found_axioms[name] = []
        axiom_lines.append(f"'{name}' does not depend on any axioms")

    all_theorems = [
        f"{mod}.{thm}"
        for mod, spec in FROZEN_REGISTRY.items()
        for thm in spec["theorems"]
    ]

    missing: List[str] = []
    bad_axioms: List[str] = []
    for full_thm in all_theorems:
        short_thm = full_thm.split(".")[-1]
        matched_key = None
        if full_thm in found_axioms:
            matched_key = full_thm
        else:
            for k in found_axioms:
                if k == short_thm or k.endswith(f".{short_thm}"):
                    matched_key = k
                    break
        if matched_key is None:
            missing.append(full_thm)
            continue

        axs = found_axioms[matched_key]
        disallowed = [a for a in axs if a not in ALLOWED_AXIOMS]
        if disallowed:
            bad_axioms.append(f"{matched_key}: {disallowed}")

    if missing:
        res.passed = False
        res.details.append("CI log missing `#print axioms` output for: " + ", ".join(missing))
    if bad_axioms:
        res.passed = False
        res.details.append("Disallowed axioms emitted: " + "; ".join(bad_axioms))

    if res.passed:
        res.details.append(
            f"All {len(all_theorems)} §4.5 theorems verified in CI log with axioms subset of {sorted(ALLOWED_AXIOMS)}."
        )
        res.details.extend(axiom_lines)

    return res


def format_markdown_summary(results: Sequence[CheckResult]) -> str:
    lines = ["## Static Pre-Flight, LaTeX & Cross-Deliverable Audit Summary", ""]
    for r in results:
        status = "PASS" if r.passed else "FAIL"
        lines.append(f"### [{status}] {r.name}")
        for d in r.details:
            lines.append(f"- {d}")
        for w in r.warnings:
            lines.append(f"- WARNING: {w}")
        lines.append("")
    return "\n".join(lines)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="R304 Static Pre-Flight & Consistency Auditor")
    parser.add_argument("--author-root", type=Path, default=DEFAULT_AUTHOR_ROOT)
    parser.add_argument("--worktree-root", type=Path, default=DEFAULT_WORKTREE_ROOT)
    parser.add_argument("--skip-latex", action="store_true", help="Skip pdflatex compilation (parity still checked)")
    parser.add_argument("--strict-overfull", action="store_true", help="Fail if any Overfull \\hbox > 10pt")
    parser.add_argument("--parse-ci-log", type=Path, default=None, help="Parse & audit downloaded GitHub Actions log instead of local static checks")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional path to write JSON audit report")
    parser.add_argument("--md-out", type=Path, default=None, help="Optional path to write Markdown summary")
    args = parser.parse_args(argv)

    if args.parse_ci_log is not None:
        results = [parse_ci_log(args.parse_ci_log)]
    else:
        results = [
            check_lean_static(args.author_root, args.worktree_root),
            check_latex_build_and_parity(
                args.author_root,
                args.worktree_root,
                skip_latex=args.skip_latex,
                strict_overfull=args.strict_overfull,
            ),
            check_cross_deliverable_consistency(args.author_root, args.worktree_root),
        ]

    overall_passed = all(r.passed for r in results)
    md = format_markdown_summary(results)
    print(md)

    if args.md_out is not None:
        args.md_out.parent.mkdir(parents=True, exist_ok=True)
        args.md_out.write_text(md, encoding="utf-8")

    if args.json_out is not None:
        payload = {
            "overall_passed": overall_passed,
            "checks": [
                {
                    "name": r.name,
                    "passed": r.passed,
                    "details": r.details,
                    "warnings": r.warnings,
                }
                for r in results
            ],
        }
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")

    return 0 if overall_passed else 1


if __name__ == "__main__":
    sys.exit(main())
