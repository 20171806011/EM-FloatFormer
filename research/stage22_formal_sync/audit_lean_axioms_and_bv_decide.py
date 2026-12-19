#!/usr/bin/env python3
"""Additive Static Lean 4 Axiom & bv_decide/ofReduceBool Auditor (Zero Local Lean).

Pure-Python ``--static-only`` auditor that scans Lean 4 source files and JSON
proof certificates across the repository and fails closed (non-zero exit code 2)
on any prohibited token or disallowed kernel axiom:

  - Lean source banned tokens (comment-stripped):
      ``sorry``, ``admit``, ``axiom`` (outside explicitly flagged HW-assumption
      whitelists, which default to empty), ``bv_decide``, ``native_decide``,
      ``Lean.ofReduceBool``, ``Lean.trustCompiler``, ``sorryAx``,
      ``implemented_by``, ``unsafe``, ``extern``, ``opaque``.
  - JSON proof certificate axiom audit:
      Every declared theorem's axiom dependency list must be a subset of
      ``{Classical.choice, Quot.sound, propext}``; ``sorryAx``,
      ``Lean.ofReduceBool``, ``Lean.trustCompiler``, or any external axiom
      causes an immediate fail-closed violation.

Design invariants:
  1. NEVER invokes ``lean``, ``lake``, ``elan``, GPU/CUDA, or network APIs.
  2. Computes LF-normalized SHA-256 (``sha256_lf``) alongside ``sha256_raw``.
  3. Handles multi-line ``@[attr]\\ntheorem`` declarations and 1:1
     ``#print axioms`` parity checks when requested.
  4. Emits deterministic, finite, pure-LF, UTF-8 (no BOM) JSON with
     POSIX-relative paths only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
from pathlib import Path
from typing import Any, Sequence

SCHEMA_VERSION = "stage22_static_lean_axiom_bv_decide_audit_v1"
ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"Classical.choice", "Quot.sound", "propext"}
)
PROHIBITED_KERNEL_AXIOMS: frozenset[str] = frozenset(
    {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
)

BANNED_TOKEN_SPECS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("Lean.trustCompiler", re.compile(r"\bLean\.trustCompiler\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("opaque", re.compile(r"\bopaque\b")),
)

AXIOM_DECL_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s+)*(?:(?:private|protected|noncomputable)\s+)*axiom\s+([A-Za-z0-9_.']+)"
)
AXIOM_WORD_RE = re.compile(r"\baxiom\b")
ATTR_ONLY_LINE_RE = re.compile(r"^@\[[^\]]+\]\s*$")
DECL_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s+)*(?:(private|protected)\s+)?(?:noncomputable\s+)?(theorem|lemma)\s+([A-Za-z0-9_.']+)"
)
PRINT_AXIOMS_RE = re.compile(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)")
NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)")
SECTION_RE = re.compile(r"^section(?:\s+([A-Za-z0-9_.']+))?")
END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.']+))?")
IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.M)

SKIP_DIR_NAMES: frozenset[str] = frozenset(
    {".git", ".lake", "__pycache__", ".venv", "node_modules"}
)


def lf_bytes(raw: bytes) -> bytes:
    """Normalize CRLF/CR line endings to LF without altering UTF-8 payload."""
    return raw.replace(b"\r\n", b"\n").replace(b"\r", b"\n")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def ensure_finite_json(value: Any, path: str = "$") -> None:
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError(f"Non-finite float {value!r} at {path}")
    elif isinstance(value, dict):
        for k, v in value.items():
            ensure_finite_json(v, f"{path}.{k}")
    elif isinstance(value, (list, tuple)):
        for idx, v in enumerate(value):
            ensure_finite_json(v, f"{path}[{idx}]")


def _unique_object_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments and nested `/- -/` block comments, preserving strings and newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                out.append(text[i])
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def parse_public_decls_and_prints(clean_code: str) -> tuple[set[str], list[str]]:
    """Parse public theorem/lemma names (supporting multi-line @[attr]) and #print axioms targets."""
    scope_stack: list[tuple[str, str]] = []
    public_decls: set[str] = set()
    printed_targets: list[str] = []

    def current_namespace() -> str:
        return ".".join(name for kind, name in scope_stack if kind == "namespace")

    def qualify(ident: str) -> str:
        ns = current_namespace()
        if not ns or ident == ns or ident.startswith(ns + "."):
            return ident
        return f"{ns}.{ident}"

    pending_attr = False
    for line in clean_code.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        if ATTR_ONLY_LINE_RE.match(stripped):
            pending_attr = True
            continue
        if pending_attr:
            pending_attr = False
        m_ns = NAMESPACE_RE.match(stripped)
        if m_ns:
            scope_stack.append(("namespace", m_ns.group(1)))
            continue
        m_sec = SECTION_RE.match(stripped)
        if m_sec:
            scope_stack.append(("section", m_sec.group(1) or ""))
            continue
        m_end = END_RE.match(stripped)
        if m_end:
            end_name = m_end.group(1)
            if scope_stack:
                if not end_name:
                    scope_stack.pop()
                else:
                    for idx in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[idx][1] == end_name:
                            del scope_stack[idx:]
                            break
            continue
        m_decl = DECL_RE.match(stripped)
        if m_decl:
            vis = m_decl.group(1) or "public"
            if vis != "private":
                public_decls.add(qualify(m_decl.group(3)))
            continue
        m_print = PRINT_AXIOMS_RE.match(stripped)
        if m_print:
            printed_targets.append(qualify(m_print.group(1)))
    return public_decls, printed_targets


def audit_lean_source_text(
    text: str,
    rel_path: str,
    *,
    whitelisted_hw_axioms: frozenset[str] = frozenset(),
    require_print_axioms: bool = False,
) -> dict[str, Any]:
    """Audit comment-stripped Lean 4 source text for banned tokens and axioms."""
    text_lf = text.replace("\r\n", "\n").replace("\r", "\n")
    clean = strip_lean_comments(text_lf)
    violations: list[dict[str, Any]] = []
    whitelisted_used: list[dict[str, Any]] = []

    for line_no, line in enumerate(clean.splitlines(), start=1):
        stripped = line.strip()
        if not stripped:
            continue
        for token, pattern in BANNED_TOKEN_SPECS:
            if pattern.search(line):
                violations.append(
                    {
                        "kind": "banned_lean_token",
                        "file": rel_path,
                        "line": line_no,
                        "token": token,
                        "snippet": stripped[:140],
                    }
                )
        m_ax = AXIOM_DECL_RE.match(stripped)
        if m_ax:
            ax_name = m_ax.group(1)
            if ax_name in whitelisted_hw_axioms:
                whitelisted_used.append(
                    {
                        "file": rel_path,
                        "line": line_no,
                        "axiom_name": ax_name,
                    }
                )
            else:
                violations.append(
                    {
                        "kind": "disallowed_axiom_declaration",
                        "file": rel_path,
                        "line": line_no,
                        "token": "axiom ",
                        "axiom_name": ax_name,
                        "snippet": stripped[:140],
                    }
                )
        elif AXIOM_WORD_RE.search(line):
            violations.append(
                {
                    "kind": "banned_lean_token",
                    "file": rel_path,
                    "line": line_no,
                    "token": "axiom",
                    "snippet": stripped[:140],
                }
            )

    public_decls, printed_targets = parse_public_decls_and_prints(clean)
    printed_set = set(printed_targets)
    dup_prints = len(printed_targets) != len(printed_set)
    missing_prints = sorted(public_decls - printed_set)
    extra_prints = sorted(printed_set - public_decls)
    print_parity_ok = (not dup_prints) and (not missing_prints) and (not extra_prints)

    if require_print_axioms and not print_parity_ok:
        violations.append(
            {
                "kind": "print_axioms_parity_mismatch",
                "file": rel_path,
                "missing": missing_prints,
                "extra": extra_prints,
                "duplicate": dup_prints,
            }
        )

    mathlib_modules = sorted(
        {
            imp.replace(".", "/") + ".lean"
            for imp in IMPORT_RE.findall(clean)
            if imp == "Mathlib" or imp.startswith("Mathlib.")
        }
    )

    return {
        "file": rel_path,
        "public_declaration_count": len(public_decls),
        "public_declarations": sorted(public_decls),
        "print_axioms_count": len(printed_targets),
        "print_axioms_parity_ok": print_parity_ok,
        "mathlib_import_count": len(mathlib_modules),
        "whitelisted_hw_axioms_used": whitelisted_used,
        "violation_count": len(violations),
        "violations": violations,
        "clean": len(violations) == 0,
    }


def audit_lean_file(
    path: Path,
    *,
    repo_root: Path | None = None,
    whitelisted_hw_axioms: frozenset[str] = frozenset(),
    require_print_axioms: bool = False,
) -> dict[str, Any]:
    resolved = path.resolve()
    if repo_root is not None:
        try:
            rel = resolved.relative_to(repo_root.resolve()).as_posix()
        except ValueError:
            rel = resolved.name
    else:
        rel = resolved.name

    if not resolved.is_file():
        return {
            "file": rel,
            "clean": False,
            "violation_count": 1,
            "violations": [{"kind": "missing_lean_file", "file": rel}],
        }

    raw = resolved.read_bytes()
    extra_violations: list[dict[str, Any]] = []
    if raw.startswith(b"\xef\xbb\xbf"):
        extra_violations.append({"kind": "utf8_bom_detected", "file": rel})
        raw_decode = raw[3:]
    else:
        raw_decode = raw
    raw_lf = lf_bytes(raw_decode)
    text = raw_lf.decode("utf-8")

    res = audit_lean_source_text(
        text,
        rel,
        whitelisted_hw_axioms=whitelisted_hw_axioms,
        require_print_axioms=require_print_axioms,
    )
    res["sha256_lf"] = sha256_hex(raw_lf)
    res["sha256_raw"] = sha256_hex(raw)
    res["working_tree_eol"] = "CRLF" if b"\r\n" in raw else "LF"
    if extra_violations:
        res["violations"] = extra_violations + res["violations"]
        res["violation_count"] = len(res["violations"])
        res["clean"] = False
    return res


def _is_lean_proof_cert(obj: Any) -> bool:
    if not isinstance(obj, dict):
        return False
    if isinstance(obj.get("theorems"), dict):
        return True
    files = obj.get("files")
    if isinstance(files, list) and files:
        if any(isinstance(f, dict) and isinstance(f.get("theorems"), dict) for f in files):
            return True
    if "lean_version" in obj and "allowed_axioms" in obj:
        return True
    return False


def audit_proof_cert_json(
    cert_path: Path,
    *,
    repo_root: Path | None = None,
    verify_file_sha: bool = True,
) -> dict[str, Any]:
    """Audit a Lean 4 JSON proof certificate for strict 3-axiom whitelist compliance."""
    resolved = cert_path.resolve()
    if repo_root is not None:
        try:
            rel = resolved.relative_to(repo_root.resolve()).as_posix()
        except ValueError:
            rel = resolved.name
    else:
        rel = resolved.name

    if not resolved.is_file():
        return {
            "cert_file": rel,
            "clean": False,
            "violation_count": 1,
            "violations": [{"kind": "missing_cert_file", "file": rel}],
        }

    raw = resolved.read_bytes()
    violations: list[dict[str, Any]] = []
    if raw.startswith(b"\xef\xbb\xbf"):
        violations.append({"kind": "utf8_bom_detected", "file": rel})
        raw_clean = raw[3:]
    else:
        raw_clean = raw

    raw_lf = lf_bytes(raw_clean)
    try:
        data = json.loads(
            raw_lf.decode("utf-8"),
            object_pairs_hook=_unique_object_hook,
            parse_constant=lambda c: (_ for _ in ()).throw(
                ValueError(f"Non-finite JSON token {c!r}")
            ),
        )
        ensure_finite_json(data, rel)
    except Exception as exc:
        return {
            "cert_file": rel,
            "sha256_lf": sha256_hex(raw_lf),
            "clean": False,
            "violation_count": 1,
            "violations": [{"kind": "invalid_cert_json", "file": rel, "error": str(exc)}],
        }

    if not _is_lean_proof_cert(data):
        violations.append(
            {
                "kind": "not_a_lean_proof_cert",
                "file": rel,
                "message": "Certificate JSON lacks theorem axiom map.",
            }
        )
        return {
            "cert_file": rel,
            "sha256_lf": sha256_hex(raw_lf),
            "audited_theorem_count": 0,
            "violation_count": len(violations),
            "violations": violations,
            "clean": False,
        }

    status = data.get("status")
    if status is not None and status != "PASS":
        violations.append(
            {
                "kind": "cert_status_not_pass",
                "file": rel,
                "status": status,
            }
        )

    declared_allowed = data.get("allowed_axioms")
    if declared_allowed is not None:
        if not isinstance(declared_allowed, list) or not all(
            isinstance(a, str) for a in declared_allowed
        ):
            violations.append(
                {
                    "kind": "invalid_allowed_axioms_field",
                    "file": rel,
                }
            )
        else:
            extra_allowed = sorted(set(declared_allowed) - ALLOWED_AXIOMS)
            if extra_allowed:
                violations.append(
                    {
                        "kind": "cert_declares_disallowed_axioms",
                        "file": rel,
                        "disallowed_axioms": extra_allowed,
                    }
                )

    entries_to_check: list[tuple[str, dict[str, Any], str | None]] = []
    if isinstance(data.get("files"), list):
        for fobj in data["files"]:
            if not isinstance(fobj, dict):
                violations.append({"kind": "malformed_cert_file_entry", "file": rel})
                continue
            thms = fobj.get("theorems")
            if not isinstance(thms, dict):
                violations.append(
                    {
                        "kind": "missing_theorems_map",
                        "file": rel,
                        "target_lean_file": fobj.get("file"),
                    }
                )
                continue
            entries_to_check.append((str(fobj.get("file") or rel), thms, fobj.get("sha256")))
    elif isinstance(data.get("theorems"), dict):
        entries_to_check.append((str(data.get("file") or rel), data["theorems"], data.get("sha256")))

    audited_theorems = 0
    observed_axioms: set[str] = set()
    for target_file, thms, cert_sha in entries_to_check:
        if verify_file_sha and repo_root is not None and cert_sha and target_file != rel:
            lean_disk = repo_root / target_file
            if lean_disk.is_file():
                disk_lf = lf_bytes(lean_disk.read_bytes())
                disk_crlf = disk_lf.replace(b"\n", b"\r\n")
                valid_shas = {sha256_hex(disk_lf), sha256_hex(disk_crlf)}
                if cert_sha not in valid_shas:
                    violations.append(
                        {
                            "kind": "cert_lean_sha256_mismatch",
                            "file": rel,
                            "target_lean_file": target_file,
                            "cert_sha256": cert_sha,
                            "disk_sha256_lf": sha256_hex(disk_lf),
                        }
                    )
        for thm_name, ax_list in sorted(thms.items()):
            audited_theorems += 1
            if not isinstance(ax_list, list) or not all(isinstance(a, str) for a in ax_list):
                violations.append(
                    {
                        "kind": "malformed_theorem_axiom_list",
                        "file": rel,
                        "theorem": thm_name,
                    }
                )
                continue
            ax_set = set(ax_list)
            observed_axioms.update(ax_set)
            prohibited_hits = sorted(ax_set & PROHIBITED_KERNEL_AXIOMS)
            disallowed_hits = sorted(ax_set - ALLOWED_AXIOMS)
            if prohibited_hits:
                violations.append(
                    {
                        "kind": "prohibited_kernel_axiom_in_cert",
                        "file": rel,
                        "target_lean_file": target_file,
                        "theorem": thm_name,
                        "prohibited_axioms": prohibited_hits,
                    }
                )
            elif disallowed_hits:
                violations.append(
                    {
                        "kind": "disallowed_axiom_in_cert",
                        "file": rel,
                        "target_lean_file": target_file,
                        "theorem": thm_name,
                        "disallowed_axioms": disallowed_hits,
                    }
                )

    return {
        "cert_file": rel,
        "sha256_lf": sha256_hex(raw_lf),
        "lean_version": data.get("lean_version"),
        "status": status,
        "audited_theorem_count": audited_theorems,
        "observed_axioms": sorted(observed_axioms),
        "violation_count": len(violations),
        "violations": violations,
        "clean": len(violations) == 0,
    }


def discover_repo_lean_files(repo_root: Path) -> list[Path]:
    research_dir = repo_root / "research"
    if not research_dir.is_dir():
        return []
    found: list[Path] = []
    for p in research_dir.rglob("*.lean"):
        if any(part in SKIP_DIR_NAMES for part in p.parts):
            continue
        if p.is_file():
            found.append(p)
    found.sort(key=lambda p: p.relative_to(repo_root).as_posix())
    return found


def discover_repo_lean_certs(repo_root: Path) -> list[Path]:
    candidates: list[Path] = []
    for base in (repo_root / "docs" / "ci_certs", repo_root / "research" / "stage22_formal_sync"):
        if not base.is_dir():
            continue
        for p in base.rglob("*.json"):
            if any(part in SKIP_DIR_NAMES for part in p.parts):
                continue
            if not p.is_file():
                continue
            try:
                raw = lf_bytes(p.read_bytes())
                if raw.startswith(b"\xef\xbb\xbf"):
                    raw = raw[3:]
                obj = json.loads(raw.decode("utf-8"))
            except Exception:
                continue
            if _is_lean_proof_cert(obj):
                candidates.append(p)
    candidates.sort(key=lambda p: p.relative_to(repo_root).as_posix())
    return candidates


def run_static_audit(
    repo_root: Path,
    *,
    lean_files: Sequence[Path] | None = None,
    cert_files: Sequence[Path] | None = None,
    whitelisted_hw_axioms: frozenset[str] = frozenset(),
    require_print_axioms: bool = False,
    verify_cert_sha: bool = True,
) -> dict[str, Any]:
    """Execute full static-only Lean source and proof-certificate axiom audit."""
    repo_root = repo_root.resolve()
    target_lean = (
        list(lean_files)
        if lean_files is not None
        else discover_repo_lean_files(repo_root)
    )
    target_certs = (
        list(cert_files)
        if cert_files is not None
        else discover_repo_lean_certs(repo_root)
    )

    lean_results = [
        audit_lean_file(
            p,
            repo_root=repo_root,
            whitelisted_hw_axioms=whitelisted_hw_axioms,
            require_print_axioms=require_print_axioms,
        )
        for p in target_lean
    ]
    cert_results = [
        audit_proof_cert_json(
            p,
            repo_root=repo_root,
            verify_file_sha=verify_cert_sha,
        )
        for p in target_certs
    ]

    all_violations: list[dict[str, Any]] = []
    for r in lean_results:
        all_violations.extend(r["violations"])
    for r in cert_results:
        all_violations.extend(r["violations"])

    all_clean = len(all_violations) == 0
    report: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "static_only": True,
        "local_lean_invoked": False,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "prohibited_kernel_axioms": sorted(PROHIBITED_KERNEL_AXIOMS),
        "banned_tokens_checked": [name for name, _ in BANNED_TOKEN_SPECS] + ["axiom ", "axiom"],
        "whitelisted_hw_axioms": sorted(whitelisted_hw_axioms),
        "summary": {
            "status": "STATIC_PASS" if all_clean else "STATIC_FAIL",
            "all_clean": all_clean,
            "exit_code": 0 if all_clean else 2,
            "lean_files_audited": len(lean_results),
            "lean_files_clean": sum(1 for r in lean_results if r["clean"]),
            "cert_files_audited": len(cert_results),
            "cert_files_clean": sum(1 for r in cert_results if r["clean"]),
            "cert_theorems_audited": sum(int(r.get("audited_theorem_count", 0)) for r in cert_results),
            "total_violations": len(all_violations),
        },
        "violations": all_violations,
        "lean_files": lean_results,
        "cert_files": cert_results,
    }
    ensure_finite_json(report)
    return report


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Additive static-only Lean 4 axiom and bv_decide/Lean.ofReduceBool auditor "
            "(NEVER invokes lean, lake, or elan)."
        )
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root directory.",
    )
    parser.add_argument(
        "--static-only",
        action="store_true",
        default=True,
        help="Enforce pure-Python static audit without invoking lean/lake/elan (always enabled).",
    )
    parser.add_argument(
        "--files",
        nargs="*",
        default=None,
        help="Explicit Lean files to audit (defaults to scanning all *.lean under research/).",
    )
    parser.add_argument(
        "--certs",
        nargs="*",
        default=None,
        help="Explicit JSON proof certificates to audit (defaults to scanning docs/ci_certs/ & stage22_formal_sync/).",
    )
    parser.add_argument(
        "--allow-hw-axioms",
        type=str,
        default="",
        help="Optional comma-separated whitelist of explicitly flagged HW assumption axiom names.",
    )
    parser.add_argument(
        "--require-print-axioms",
        action="store_true",
        help="Fail closed if any audited Lean file lacks 1:1 #print axioms parity on public declarations.",
    )
    parser.add_argument(
        "--no-verify-cert-sha",
        action="store_true",
        help="Skip comparing certificate file SHA-256 against local Lean files on disk.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional path to write pure-LF JSON audit report.",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    lean_paths: list[Path] | None = None
    if args.files is not None:
        lean_paths = [
            Path(f) if Path(f).is_absolute() else (repo_root / f) for f in args.files
        ]
    cert_paths: list[Path] | None = None
    if args.certs is not None:
        cert_paths = [
            Path(c) if Path(c).is_absolute() else (repo_root / c) for c in args.certs
        ]

    wl = frozenset(tok.strip() for tok in args.allow_hw_axioms.split(",") if tok.strip())

    report = run_static_audit(
        repo_root,
        lean_files=lean_paths,
        cert_files=cert_paths,
        whitelisted_hw_axioms=wl,
        require_print_axioms=args.require_print_axioms,
        verify_cert_sha=not args.no_verify_cert_sha,
    )

    if args.out is not None:
        payload = json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(payload.encode("utf-8"))

    s = report["summary"]
    if s["all_clean"]:
        print(
            f"[STATIC PASS] lean_files={s['lean_files_audited']}, "
            f"cert_files={s['cert_files_audited']}, "
            f"cert_theorems={s['cert_theorems_audited']}, violations=0"
        )
        return 0

    for v in report["violations"][:20]:
        print(f"[STATIC FAIL] {v}", file=sys.stderr)
    print(
        f"[STATIC FAIL] total_violations={s['total_violations']} "
        f"(lean_clean={s['lean_files_clean']}/{s['lean_files_audited']}, "
        f"cert_clean={s['cert_files_clean']}/{s['cert_files_audited']})",
        file=sys.stderr,
    )
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
