#!/usr/bin/env python3
"""LaTeX hygiene, citation integrity, dynamic SSOT, zero-leak, and optional compile checker for Paper A v2."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter

PKG_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = PKG_DIR.parents[1]
MAIN_TEX = PKG_DIR / "main.tex"
REFS_BIB = PKG_DIR / "refs.bib"
PROV_MD = PKG_DIR / "ARTIFACT_PROVENANCE.md"
SHA_FILE = PKG_DIR / "SHA256SUMS"

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

try:
    from research.stage22_formal_sync.sync_formal_theorem_map_v3 import load_formal_ssot_counts
except Exception:  # pragma: no cover - defensive fallback
    load_formal_ssot_counts = None  # type: ignore[assignment]

INTERNAL_BIB_KEYS = {
    "stage22statsbnb",
    "stage22unwrap",
    "stage22cfo",
    "stage2021ci",
    "stage10ci",
    "stage9q3ci",
    "stage21o",
    "emffprior",
}

FORBIDDEN_SUBSTRINGS = [
    "519",
    "29,991",
    "29991",
    "342",
    "STATIC_ONLY",
    "Stage12Math",
    "C1_RMSNormSaturation",
    "C2_NumeralManifold",
    "C3_SimplexSaddleSoftmax",
    "C4_WriteCollisionWindow",
    "C5_PhaseBlindCoherentLift",
    "Stage19_20",
    "Fleet-",
    "Dot2API",
    "dot2api",
    "Dot #",
    "Track 1A",
    "T_ORACLE",
    "rsLoRA",
    "Colab",
    "colab",
    "CU/hr",
    "2,430.99",
    "b4ef0414",
    "CAMERA_READY_PASS",
    "blind64",
    "blind128_v2",
    "A-S1",
    "A-D0R",
    "A-S2",
    "Wave-B",
    "Wave-0",
    "Helium-16",
    "Astra",
    "Q16_",
    "PENDING_CLOUD_CI_RUN",
    "PENDING_CLOUD_CI",
    "coprime_two_lag_crt",
    "193 new theorems",
    "201 new theorems",
    "0.6386",
    "-0.002594",
    "f2450_snr20_QPSK",
    "f708_snr10_QPSK",
    "USRP X310",
    chr(67) + ":" + chr(92),
    "/" + "Users/",
    "/" + "home/",
    "__pycache__",
]

FORBIDDEN_REGEX = [
    (r"\b185\b", "must not claim 185 verified theorems"),
    (r"\b(?:193|201)\s+new\s+theorems\b", "must not claim 193/201 new theorems"),
    (r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}", "email address leak"),
    (r"\b[0-9]+\.[0-9]+\s*CU\b", "CU balance leak"),
    (r"Users[/\\][^\s\"']+", "host path username leak"),
    (r"\bC1\.\.C5\b|\bC1--C5\b", "Stage12Math C1..C5 reference"),
    (r"\b(?:wait|Wait)\s*[:\-—]", "draft note left inside prose"),
    (r"https?://github\.com/[^\s}]+/actions/runs/\d+", "raw GitHub Actions Run-ID URL leak"),
    (r"(?i)\b312[34][0-9a-f]{3}\b", "raw 7-char ORACLE USRP serial leak"),
]

TEX_BIB_ONLY_REGEX = [
    (r"\*\*", "stray Markdown bold syntax"),
    (r"\b(?:46439135970|47431585826|50237236911|50266044723|50314913121|50444329180|50444329234|50447271747|50456494325|155202368183|155647741376)\b", "raw Cloud-CI Run/Job ID must live in ARTIFACT_PROVENANCE.md, not main.tex/refs.bib"),
    (r"\b[0-9a-f]{40,64}\b", "raw full commit/SHA digest must live in ARTIFACT_PROVENANCE.md"),
]


def strip_latex_comments(text: str) -> str:
    out_lines = []
    for line in text.splitlines():
        i = 0
        while i < len(line):
            if line[i] == "%" and (i == 0 or line[i - 1] != "\\"):
                line = line[:i]
                break
            i += 1
        out_lines.append(line)
    return "\n".join(out_lines)


def count_words_prose(tex: str) -> int:
    body = tex
    m_start = re.search(r"[\x5c]begin\{document\}", body)
    m_end = re.search(r"[\x5c]end\{document\}", body)
    if m_start and m_end:
        body = body[m_start.end() : m_end.start()]
    body = strip_latex_comments(body)
    body = re.sub(r"[\x5c]begin\{tikzpicture\}.*?\\end\{tikzpicture\}", " ", body, flags=re.S)
    body = re.sub(r"\\\[.*?\\\]", " EQ ", body, flags=re.S)
    body = re.sub(r"\$[^$]+\$", " MATH ", body)
    body = re.sub(r"[\x5c]cite\{[^}]*\}", " ", body)
    body = re.sub(r"\\(?:ref|eqref|label|bibliographystyle|bibliography)\{[^}]*\}", " ", body)
    body = re.sub(r"[\x5c]code\{[^}]*\}", " ID ", body)
    body = re.sub(r"\\[a-zA-Z]+\*?(?:\[[^\]]*\])?", " ", body)
    body = re.sub(r"[{}~&\\]", " ", body)
    return len(re.findall(r"[A-Za-z][A-Za-z'\-]*", body))


def count_words_detex(tex: str) -> int:
    body = tex
    m_start = re.search(r"[\x5c]begin\{document\}", body)
    m_end = re.search(r"[\x5c]end\{document\}", body)
    if m_start and m_end:
        body = body[m_start.end() : m_end.start()]
    body = strip_latex_comments(body)
    body = re.sub(r"[\x5c]begin\{tikzpicture\}.*?\\end\{tikzpicture\}", " ", body, flags=re.S)
    body = re.sub(r"[\x5c]cite\{[^}]*\}", " ", body)
    body = re.sub(r"\\(?:ref|eqref|label|bibliographystyle|bibliography)\{[^}]*\}", " ", body)
    body = re.sub(r"[\x5c]code\{([^}]*)\}", lambda m: m.group(1).replace("\\_", " ").replace("_", " "), body)
    body = re.sub(r"\\[a-zA-Z]+\*?(?:\[[^\]]*\])?", " ", body)
    body = re.sub(r"[{}~&\\$]", " ", body)
    tokens = re.findall(r"[A-Za-z0-9][A-Za-z0-9'\-]*", body)
    return len(tokens)


def parse_bib(bib_text: str) -> list[dict]:
    entries = []
    for m in re.finditer(r"@(\w+)\s*\{\s*([^,\s]+)\s*,", bib_text):
        etype, key = m.group(1).lower(), m.group(2)
        start = m.end()
        depth = 1
        pos = start
        while pos < len(bib_text) and depth > 0:
            if bib_text[pos] == "{":
                depth += 1
            elif bib_text[pos] == "}":
                depth -= 1
            pos += 1
        block = bib_text[start : pos - 1]
        ym = re.search(r"\byear\s*=\s*\{?(\d{4})\}?", block, re.I)
        year = int(ym.group(1)) if ym else 0
        entries.append({"type": etype, "key": key, "year": year, "block": block})
    return entries


def check_balanced_env_and_braces(tex: str) -> list[str]:
    errs = []
    clean = strip_latex_comments(tex)
    clean_b = re.sub(r"\\[{}]", "", clean)
    depth = 0
    for ch in clean_b:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                errs.append("negative brace depth detected")
                break
    if depth != 0:
        errs.append(f"unbalanced braces: final depth {depth}")

    stack: list[str] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", clean):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            stack.append(env)
        else:
            if not stack or stack[-1] != env:
                errs.append(f"mismatched \\end{{{env}}} (stack top={stack[-1] if stack else 'EMPTY'})")
            else:
                stack.pop()
    if stack:
        errs.append(f"unclosed environments: {stack}")
    return errs


def check_hygiene(pkg_dir: pathlib.Path) -> tuple[list[str], list[pathlib.Path]]:
    errs = []
    files = sorted(
        (p for p in pkg_dir.rglob("*") if p.is_file()),
        key=lambda p: p.relative_to(pkg_dir).as_posix(),
    )
    for p in files:
        rel = p.relative_to(pkg_dir).as_posix()
        if "__pycache__" in rel or p.suffix == ".pyc":
            errs.append(f"forbidden cache artifact: {rel}")
            continue
        raw = p.read_bytes()
        if raw.startswith(b"\xef\xbb\xbf"):
            errs.append(f"UTF-8 BOM present: {rel}")
        if b"\r\n" in raw or b"\r" in raw:
            errs.append(f"non-LF line ending present: {rel}")
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            errs.append(f"invalid UTF-8 in {rel}: {exc}")
            continue
        if p.suffix == ".json":
            def bad_const(tok: str) -> None:
                raise ValueError(f"non-finite JSON token: {tok}")
            try:
                json.loads(text, parse_constant=bad_const)
            except Exception as exc:
                errs.append(f"invalid/non-finite JSON in {rel}: {exc}")
        if p.name in {"main.tex", "refs.bib", "README.md"}:
            scan_text = text if p.name == "README.md" else strip_latex_comments(text)
            for sub in FORBIDDEN_SUBSTRINGS:
                if sub in scan_text:
                    errs.append(f"forbidden token {sub!r} in {rel}")
            for pat, reason in FORBIDDEN_REGEX:
                for mm in re.finditer(pat, scan_text):
                    errs.append(f"forbidden pattern ({reason}) in {rel}: {mm.group(0)!r}")
            if p.name in {"main.tex", "refs.bib"}:
                for pat, reason in TEX_BIB_ONLY_REGEX:
                    for mm in re.finditer(pat, scan_text):
                        errs.append(f"forbidden pattern ({reason}) in {rel}: {mm.group(0)!r}")
        elif p.name == "ARTIFACT_PROVENANCE.md":
            # Provenance supplement holds Run/Job IDs and commit hashes, but must stay host/email/URL-clean.
            for pat, reason in [
                (r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}", "email address leak"),
                (r"Users[/\\][^\s\"']+", "host path username leak"),
                (r"https?://github\.com/[^\s}]+/actions/runs/\d+", "raw GitHub Actions Run-ID URL leak"),
                (r"(?i)\b312[34][0-9a-f]{3}\b", "raw 7-char ORACLE USRP serial leak"),
            ]:
                for mm in re.finditer(pat, text):
                    errs.append(f"forbidden pattern ({reason}) in {rel}: {mm.group(0)!r}")
    return errs, files


def check_sha256sums(pkg_dir: pathlib.Path, files: list[pathlib.Path]) -> list[str]:
    sha_path = pkg_dir / "SHA256SUMS"
    if not sha_path.exists():
        return ["missing SHA256SUMS"]
    lines = sha_path.read_text(encoding="utf-8").splitlines()
    entries = []
    errs = []
    for line in lines:
        m = re.fullmatch(r"([0-9a-f]{64})  ([^\s].*)", line)
        if not m:
            errs.append(f"malformed SHA256SUMS line: {line!r}")
            continue
        entries.append((m.group(2), m.group(1)))
    names = [n for n, _ in entries]
    if names != sorted(names):
        errs.append("SHA256SUMS entries are not POSIX-sorted")
    expected_files = [
        p.relative_to(pkg_dir).as_posix()
        for p in files
        if p.relative_to(pkg_dir).as_posix() != "SHA256SUMS"
        and "__pycache__" not in p.parts
        and p.suffix != ".pyc"
    ]
    if names != expected_files:
        errs.append(f"SHA256SUMS file list mismatch: got={names}, expected={expected_files}")
    for rel, digest in entries:
        target = pkg_dir / rel
        if not target.exists():
            errs.append(f"SHA256SUMS target missing: {rel}")
            continue
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        if actual != digest:
            errs.append(f"SHA256 mismatch for {rel}: got={actual}, expected={digest}")
    return errs


def compile_latex(pkg_dir: pathlib.Path) -> tuple[list[str], str]:
    pdflatex = shutil.which("pdflatex")
    bibtex = shutil.which("bibtex")
    if not pdflatex or not bibtex:
        return [], "SKIPPED (pdflatex/bibtex not installed)"
    errs = []
    with tempfile.TemporaryDirectory(prefix="paper_a_v2_") as td:
        tdir = pathlib.Path(td)
        shutil.copy2(pkg_dir / "main.tex", tdir / "main.tex")
        shutil.copy2(pkg_dir / "refs.bib", tdir / "refs.bib")
        cmds = [
            [pdflatex, "-interaction=nonstopmode", "-halt-on-error", "main.tex"],
            [bibtex, "main"],
            [pdflatex, "-interaction=nonstopmode", "-halt-on-error", "main.tex"],
            [pdflatex, "-interaction=nonstopmode", "-halt-on-error", "main.tex"],
        ]
        for idx, cmd in enumerate(cmds, 1):
            proc = subprocess.run(cmd, cwd=tdir, capture_output=True, text=True, timeout=120)
            if proc.returncode != 0:
                tail = "\n".join((proc.stdout + "\n" + proc.stderr).splitlines()[-35:])
                errs.append(f"step {idx} ({cmd[0]}) failed rc={proc.returncode}:\n{tail}")
                return errs, "FAILED"
        log = (tdir / "main.log").read_text(encoding="utf-8", errors="replace")
        blg = (tdir / "main.blg").read_text(encoding="utf-8", errors="replace")
        if re.search(r"Undefined control sequence|LaTeX Error:", log):
            errs.append("LaTeX error found in main.log")
        if "There were undefined references" in log:
            errs.append("undefined references in main.log")
        if "There were undefined citations" in log or "Warning--I didn't find a database entry" in blg:
            errs.append("undefined citations in main.log/main.blg")
        if "Warning--empty" in blg:
            errs.append("empty field warning in main.blg")
        overfull_lines = [ln for ln in log.splitlines() if "Overfull \\hbox" in ln]
        overfull = len(overfull_lines)
        if overfull > 0:
            errs.append(f"Overfull \\hbox warnings present ({overfull}): {overfull_lines[:5]}")
        pages_m = re.search(r"Output written on main\.pdf \((\d+) page", log)
        pages = pages_m.group(1) if pages_m else "?"
        pdf_size = (tdir / "main.pdf").stat().st_size if (tdir / "main.pdf").exists() else 0
        return errs, f"PASS ({pages} pages, {pdf_size} bytes, overfull_hbox={overfull})"


def check_math_and_ssot_invariants() -> tuple[list[str], dict]:
    errs: list[str] = []
    ssot: dict = {}
    if load_formal_ssot_counts is None:
        errs.append("unable to import load_formal_ssot_counts from research.stage22_formal_sync")
    else:
        ssot = load_formal_ssot_counts(REPO_ROOT)
        baseline_11 = int(ssot.get("frozen_11file_baseline", 0))
        approved_e1 = int(ssot.get("approved_e1_baseline", 0))
        p04_supp = int(ssot.get("supplemental_p04_cloud_ci", 0))
        total_verified = int(ssot.get("verified_public_declarations_count", 0))
        paper_a_total = int(ssot.get("paper_a_total_verified", 0))
        companion_total = int(ssot.get("companion_note_frozen_baseline", 0))
        priv_total = int(ssot.get("verified_private_lemma_count", 0))
        hw_excluded = int(ssot.get("hardware_assumptions_excluded", 0))
        by_kind = ssot.get("verified_public_by_kind", {}) or {}
        thm_cnt = int(by_kind.get("theorem", 0))
        lem_cnt = int(by_kind.get("lemma", 0))
        prop_cnt = int(by_kind.get("proposition", 0))
        p04_sec34 = int(ssot.get("p04_sec34_eval_cert_bridge", 0))
        p04_app = int(ssot.get("p04_appendix_optimizer_micro_lemmas", 0))

        if approved_e1 != baseline_11 + 16:
            errs.append(f"SSOT approved_e1 ({approved_e1}) != baseline_11 ({baseline_11}) + 16")
        if p04_sec34 + p04_app != p04_supp:
            errs.append(f"SSOT P04 split ({p04_sec34} + {p04_app}) != supplemental ({p04_supp})")
        if total_verified != approved_e1 + p04_supp:
            errs.append(f"SSOT total_verified ({total_verified}) != approved_e1 ({approved_e1}) + p04_supp ({p04_supp})")
        if paper_a_total + companion_total != total_verified:
            errs.append(f"SSOT partition ({paper_a_total} + {companion_total}) != total_verified ({total_verified})")
        if thm_cnt + lem_cnt + prop_cnt != total_verified:
            errs.append(f"SSOT editorial roles ({thm_cnt}+{lem_cnt}+{prop_cnt}) != {total_verified}")
        if (baseline_11, approved_e1, p04_supp, total_verified, paper_a_total, companion_total, priv_total, hw_excluded) != (
            177, 193, 8, 201, 62, 139, 456, 6
        ):
            errs.append(f"SSOT counts drifted from Paper A v2 split-promote contract: {ssot}")

    # 1. Exact split-promote arithmetic: 177 + 16 = 193 approved baseline; + 8 P04 (4 Sec. 3.4 + 4 App. B) = 201
    if (
        5 + 7 + 5 + 7 + 3 + 11 != 38
        or 38 + 139 != 177
        or 14 + 1 + 1 != 16
        or 38 + 16 != 54
        or 177 + 16 != 193
        or 4 + 4 != 8
        or 54 + 8 != 62
        or 193 + 8 != 201
        or 62 + 139 != 201
        or 198 + 1 + 2 != 201
        or 345 + 109 + 2 != 456
        or 57 + 109 + 2 != 168
    ):
        errs.append("theorem/declaration count arithmetic mismatch")
    # 2. Alias ratio 0.05 / (pi/128)
    ratio = 0.05 / (math.pi / 128.0)
    if abs(ratio - 2.03718327) > 1e-5:
        errs.append(f"alias ratio mismatch: {ratio}")
    # 3. 8W-FFT mainlobe LB and eps_ISI
    g_w = 1.0 - (math.pi / 16.0) ** 2 / 6.0
    if abs(g_w - 0.993574) > 1e-5:
        errs.append(f"g_w mismatch: {g_w}")
    eps_isi = (g_w - 0.75) / (1.0 + g_w)
    if abs(eps_isi - 0.122180) > 1e-5:
        errs.append(f"eps_isi mismatch: {eps_isi}")
    # 4. EM2 linearized contraction eigenvalue
    mu = 0.65 / (3.0 + 0.25 / math.sqrt(512.0))
    lam = ((1.0 - 2.0 * mu) / (1.0 + 2.0 * mu)) ** 2
    if abs(lam - 0.157528) > 1e-5:
        errs.append(f"lambda_EM2 mismatch: {lam}")
    # 5. CRT(256,255) margin at 30 dB
    margin_30 = (math.pi / 256.0) / (1.0 / (16.0 * math.sqrt(1000.0)))
    if abs(margin_30 - 6.2088) > 1e-3:
        errs.append(f"CRT 30dB margin mismatch: {margin_30}")
    return errs, ssot


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-compile", action="store_true", help="skip pdflatex/bibtex compile")
    ap.add_argument("--skip-sha", action="store_true", help="skip SHA256SUMS verification")
    args = ap.parse_args()

    errors: list[str] = []
    tex = MAIN_TEX.read_text(encoding="utf-8")
    bib = REFS_BIB.read_text(encoding="utf-8")
    if not PROV_MD.exists():
        errors.append("missing ARTIFACT_PROVENANCE.md supplement")

    # 1. Word count (report both strict prose and expanded detex)
    wc_prose = count_words_prose(tex)
    wc = count_words_detex(tex)
    print(f"[INFO] Word counts: strict_prose={wc_prose} (math/code=1 tok), expanded_detex={wc}")

    # 2. Balanced LaTeX
    errors.extend(check_balanced_env_and_braces(tex))

    # 3. Citations
    entries = parse_bib(bib)
    keys = [e["key"] for e in entries]
    dups = [k for k, c in Counter(keys).items() if c > 1]
    if dups:
        errors.append(f"duplicate BibTeX keys: {dups}")
    key_set = set(keys)
    cited: set[str] = set()
    for m in re.finditer(r"[\x5c]cite\{([^}]*)\}", strip_latex_comments(tex)):
        for k in m.group(1).split(","):
            ks = k.strip()
            if ks:
                cited.add(ks)
    missing = sorted(cited - key_set)
    uncited = sorted(key_set - cited)
    ext_entries = [e for e in entries if e["key"] not in INTERNAL_BIB_KEYS]
    ext_frac = len(ext_entries) / len(entries) if entries else 0.0
    modern_ext = [e for e in ext_entries if e["year"] >= 2022]
    print(
        f"[INFO] BibTeX entries: {len(entries)} total, {len(ext_entries)} external "
        f"({ext_frac:.1%}), {len(modern_ext)} external >= 2022; cited={len(cited)}"
    )
    if len(entries) < 40:
        errors.append(f"fewer than 40 BibTeX entries: {len(entries)}")
    if ext_frac < 0.65:
        errors.append(f"external citation fraction < 65%: {ext_frac:.1%}")
    if not modern_ext:
        errors.append("no external >= 2022 citations")
    if missing:
        errors.append(f"missing BibTeX keys: {missing}")
    if uncited:
        errors.append(f"uncited BibTeX keys: {uncited}")

    # 4. Internal refs & labels
    labels = set(re.findall(r"[\x5c]label\{([^}]+)\}", strip_latex_comments(tex)))
    refs = set(re.findall(r"\\(?:ref|eqref)\{([^}]+)\}", strip_latex_comments(tex)))
    bad_refs = sorted(refs - labels)
    if bad_refs:
        errors.append(f"unresolved {chr(92)}ref / {chr(92)}eqref labels: {bad_refs}")

    # 5. Hygiene & zero-leak
    h_errs, files = check_hygiene(PKG_DIR)
    errors.extend(h_errs)

    # 6. Numeric & dynamic SSOT invariants
    m_errs, ssot = check_math_and_ssot_invariants()
    errors.extend(m_errs)
    if ssot:
        print(
            f"[INFO] Dynamic SSOT ({ssot.get('source')}): "
            f"approved_e1={ssot.get('approved_e1_baseline')}, "
            f"p04={ssot.get('supplemental_p04_cloud_ci')}, "
            f"total={ssot.get('verified_public_declarations_count')} "
            f"(paper_a={ssot.get('paper_a_total_verified')}, companion={ssot.get('companion_note_frozen_baseline')})"
        )

    # 7. Required content assertions (split-promoted 193 + 8 = 201, segregated provenance)
    norm_tex = tex.replace("\\_", "_")
    for req in [
        "177",
        "193",
        "201",
        "198",
        "456",
        "62",
        "139",
        "109",
        "P04-1",
        "P04-4",
        "P04-5",
        "P04-8",
        "Stage22_Stats_BnB_Proofs.lean",
        "stage22_cfo_unwrap_cert.json",
        "FORMAL_THEOREM_MAP_V3.json",
        "ARTIFACT_PROVENANCE.md",
        "Proposition",
        "CRT(256,255)",
        "30",
        "\\anonymizetrue",
    ]:
        if req not in norm_tex:
            errors.append(f"required string missing in main.tex: {req}")

    if PROV_MD.exists():
        prov_text = PROV_MD.read_text(encoding="utf-8")
        for req_prov in [
            "50444329180",
            "155647741376",
            "50456494325",
            "50314913121",
            "50237236911",
            "50266044723",
            "46439135970",
            "47431585826",
            "FORMAL_THEOREM_MAP_V3.json",
        ]:
            if req_prov not in prov_text:
                errors.append(f"required provenance anchor missing in ARTIFACT_PROVENANCE.md: {req_prov}")

    # 8. SHA256SUMS
    if not args.skip_sha:
        errors.extend(check_sha256sums(PKG_DIR, files))

    # 9. Optional pdflatex + bibtex compile
    if not args.no_compile:
        c_errs, c_status = compile_latex(PKG_DIR)
        print(f"[INFO] LaTeX compile: {c_status}")
        errors.extend(c_errs)

    if errors:
        for e in errors:
            print(f"[FAIL] {e}")
        return 1
    print("[PASS] All Paper A v2 hygiene, citation, dynamic SSOT, invariant, and build checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
