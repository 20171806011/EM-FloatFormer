#!/usr/bin/env python3
"""Fail-Closed 4-Paper v2 Portfolio Build & D12 Corpus/Metric Firewall (v2).

Strictly fail-closed: exits with non-zero status (exit code 2) on ANY blocker
from:
  - Missing canonical v2 manuscript(s) (retires legacy V1 fallbacks completely)
  - LaTeX syntax, environment/brace balance, missing includes/figures, or
    undefined references / duplicate labels
  - BibTeX integrity, undefined citations, or D11 freshness/external ratio
  - 3-layer D12 corpus/metric zero-overlap firewall across BOTH .tex AND .bib
    (including raw 7-char ORACLE USRP serial ban and 3-way corpus partition)
  - D10 internal-token / Run-ID URL / host-path / email hygiene across .tex & .bib
  - v3.2 cross-paper consistency (D9 negation-aware, dynamic V3 formal SSOT,
    static Lean axiom & bv_decide/ofReduceBool audit, scoped PENDING claims)
  - Isolated pdflatex + bibtex compilation failure or unresolved refs/cites

Strictly read-only over all manuscript directories; all LaTeX compilation runs
inside an isolated temporary directory with -no-shell-escape. NEVER invokes
lean, lake, elan, GPU/CUDA, Colab, network services, or sealed blind splits.
"""

from __future__ import annotations

import argparse
import shutil
import sys
from pathlib import Path
from typing import Any

REPO_ROOT_DEFAULT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT_DEFAULT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT_DEFAULT))

from publication.stage22_portfolio_build.audit_and_build_portfolio import (
    _audit_single_manuscript,
    _compile_single_tex,
    _detect_pdflatex_safety_flags,
)
from publication.stage22_portfolio_build.d12_firewall import (
    DEFAULT_POLICY_PATH,
    load_corpus_policy,
)
from publication.stage22_review_v31.check_cross_paper_consistency_v32 import (
    ALL_ROLES,
    DAY0_ROLES,
    discover_v2_manuscripts,
    run_audit_v32,
)
from publication.stage22_review_v31.check_cross_paper_consistency_v31 import (
    _check_finite,
    dump_canonical_json,
)

BUILD_V2_SCHEMA_VERSION = "stage22_portfolio_build_report_v2"
BUILD_V2_PACKAGE_ID = "EMFF-S22-PORTFOLIO-BUILD-V2-FAIL-CLOSED"


def run_build_and_audit_v2(
    repo_root: Path,
    *,
    mode: str = "full",
    roles: list[str] | tuple[str, ...] | None = None,
    policy_path: Path | None = None,
    compile_tex: bool = False,
    fail_on_overfull: bool | None = None,
    run_lean_static_audit: bool = True,
    pdflatex_bin: str | None = None,
    bibtex_bin: str | None = None,
    timeout_seconds: int = 120,
) -> dict[str, Any]:
    """Run strictly fail-closed v2 portfolio build and cross-paper audit."""
    repo_root = repo_root.resolve()
    pol = load_corpus_policy(policy_path or DEFAULT_POLICY_PATH)

    if roles is not None:
        selected_roles = list(roles)
    elif mode == "day0":
        selected_roles = list(DAY0_ROLES)
    elif mode == "full":
        selected_roles = list(ALL_ROLES)
    else:
        raise ValueError(f"Unsupported mode: {mode!r} (expected 'day0' or 'full')")

    if fail_on_overfull is None:
        fail_on_overfull = mode == "day0"

    manuscripts, missing_roles = discover_v2_manuscripts(repo_root, roles=selected_roles, policy=pol)
    blockers: list[dict[str, Any]] = []
    warnings: list[dict[str, Any]] = []

    if missing_roles:
        blockers.append(
            {
                "blocker_id": "V2_MISSING_CANONICAL_MANUSCRIPT",
                "role": "portfolio",
                "path": None,
                "details": {"missing_roles": missing_roles, "v1_fallback_retired": True},
            }
        )

    # 1. Per-manuscript structural syntax, BibTeX integrity/freshness, and .tex hygiene
    manuscript_audits: list[dict[str, Any]] = []
    for ms in manuscripts:
        role = ms["role"]
        rel = ms["rel_path"]
        rec = {
            "role": role,
            "rel_path": rel,
            "dir_rel": str(Path(rel).parent.as_posix()),
            "format": "tex",
            "status": "canonical_v2",
        }
        audited = _audit_single_manuscript(repo_root, rec)
        latex_audit = audited["latex_audit"]
        bib_audit = audited["bibliography_audit"]
        hygiene_audit = audited["hygiene_audit"]
        syntax_ok = bool(audited["syntax_ok"])
        manuscript_audits.append(audited)
        if not syntax_ok:
            blockers.append(
                {
                    "blocker_id": "V2_LATEX_SYNTAX_OR_REF_ERROR",
                    "role": role,
                    "path": rel,
                    "details": {
                        "structure_ok": latex_audit["structure_ok"],
                        "env_balanced": latex_audit["environments"]["balanced"],
                        "brace_balanced": latex_audit["braces"]["balanced"],
                        "missing_includes": latex_audit["missing_includes"],
                        "duplicate_labels": latex_audit["duplicate_labels"],
                        "undefined_references": latex_audit["undefined_reference_count"],
                        "missing_figures": audited["missing_figures"],
                    },
                }
            )
        if not bib_audit["integrity_ok"]:
            blockers.append(
                {
                    "blocker_id": "V2_BIBTEX_INTEGRITY_ERROR",
                    "role": role,
                    "path": rel,
                    "details": {
                        "missing_bib_files": bib_audit["missing_bib_files"],
                        "malformed_entries": len(bib_audit["malformed_entries"]),
                        "duplicate_bib_keys": bib_audit["duplicate_bib_keys"],
                        "undefined_citation_count": bib_audit["undefined_citation_count"],
                    },
                }
            )
        if not bib_audit["freshness_ok"] or not bib_audit["external_ratio_ok"]:
            blockers.append(
                {
                    "blocker_id": "V2_BIB_POLICY_FAILURE",
                    "role": role,
                    "path": rel,
                    "details": {
                        "max_ext_ref_year": bib_audit["max_ext_ref_year"],
                        "external_ratio": bib_audit["external_ratio"],
                    },
                }
            )
        if not hygiene_audit["clean"]:
            blockers.append(
                {
                    "blocker_id": "V2_TEX_HYGIENE_LEAK",
                    "role": role,
                    "path": rel,
                    "details": hygiene_audit["by_rule"],
                }
            )

    # 2. v3.2 cross-paper consistency + 3-layer D12 firewall (.tex & .bib) + static Lean axiom/bv_decide audit
    v32_report = run_audit_v32(
        repo_root,
        roles=selected_roles,
        policy_path=policy_path or DEFAULT_POLICY_PATH,
        run_lean_static_audit=run_lean_static_audit,
    )
    for b in v32_report["blockers"]:
        blockers.append(
            {
                "blocker_id": b["blocker_id"],
                "role": b.get("category", "v32"),
                "path": None,
                "details": {
                    "summary": b.get("summary"),
                    "hit_count": b.get("hit_count"),
                    "details": b.get("details"),
                },
            }
        )

    # 3. Optional isolated pdflatex + bibtex compilation
    compile_results: dict[str, dict[str, Any]] = {}
    resolved_pdflatex = pdflatex_bin if pdflatex_bin is not None else shutil.which("pdflatex")
    resolved_bibtex = bibtex_bin if bibtex_bin is not None else shutil.which("bibtex")

    if compile_tex:
        if not resolved_pdflatex:
            blockers.append(
                {
                    "blocker_id": "V2_PDFLATEX_NOT_FOUND",
                    "role": "portfolio",
                    "path": None,
                    "details": {"message": "--compile requested but pdflatex is unavailable."},
                }
            )
        else:
            safety_flags, _tex_flavor = _detect_pdflatex_safety_flags(resolved_pdflatex)
            for audited in manuscript_audits:
                rel = audited["rel_path"]
                role = audited["role"]
                res = _compile_single_tex(
                    repo_root,
                    audited,
                    pdflatex_path=resolved_pdflatex,
                    bibtex_path=resolved_bibtex,
                    safety_flags=safety_flags,
                    timeout_seconds=timeout_seconds,
                    extra_rerun=True,
                )
                compile_results[rel] = res
                if not res.get("compiled_ok"):
                    blockers.append(
                        {
                            "blocker_id": "V2_PDFLATEX_COMPILE_FAILURE",
                            "role": role,
                            "path": rel,
                            "details": {
                                "passes": res.get("passes", []),
                                "error_count": res.get("log", {}).get("error_count", 0),
                                "bibtex_returncode": res.get("bibtex", {}).get("returncode"),
                            },
                        }
                    )
                else:
                    log_info = res.get("log", {})
                    if log_info.get("undefined_references") or log_info.get("undefined_citations"):
                        blockers.append(
                            {
                                "blocker_id": "V2_PDFLATEX_UNRESOLVED_REF_OR_CITE",
                                "role": role,
                                "path": rel,
                                "details": {
                                    "undefined_references": log_info.get("undefined_references", []),
                                    "undefined_citations": log_info.get("undefined_citations", []),
                                },
                            }
                        )
                    oh = int(log_info.get("overfull_hbox_count", 0))
                    if oh > 0:
                        if fail_on_overfull:
                            blockers.append(
                                {
                                    "blocker_id": "V2_PDFLATEX_OVERFULL_HBOX",
                                    "role": role,
                                    "path": rel,
                                    "details": {
                                        "overfull_hbox_count": oh,
                                        "max_pt_too_wide": log_info.get("max_overfull_hbox_pt"),
                                    },
                                }
                            )
                        else:
                            warnings.append(
                                {
                                    "warning_id": "OVERFULL_HBOXES",
                                    "role": role,
                                    "path": rel,
                                    "count": oh,
                                }
                            )
    else:
        for ms in manuscripts:
            compile_results[ms["rel_path"]] = {"attempted": False, "reason": "skip_compile"}

    # Deduplicate blocker IDs only in summary, preserve full blocker list
    fail_closed_exit_code = 0 if len(blockers) == 0 else 2
    verdict = "PASS" if len(blockers) == 0 else f"AUDIT_BLOCKED ({len(blockers)}_BLOCKERS)"
    payload: dict[str, Any] = {
        "schema_version": BUILD_V2_SCHEMA_VERSION,
        "package_id": BUILD_V2_PACKAGE_ID,
        "execution_policy": {
            "mode": mode,
            "selected_roles": selected_roles,
            "fail_closed_always": True,
            "legacy_v1_fallbacks_retired": True,
            "local_lean_invoked": False,
            "gpu_invoked": False,
            "network_invoked": False,
            "blind64_opened": False,
            "compile_tex": compile_tex,
            "fail_on_overfull": fail_on_overfull,
            "pdflatex_available": bool(resolved_pdflatex),
            "bibtex_available": bool(resolved_bibtex),
        },
        "summary": {
            "verdict": verdict,
            "passed": len(blockers) == 0,
            "exit_code": fail_closed_exit_code,
            "manuscript_count": len(manuscript_audits),
            "missing_roles": missing_roles,
            "blocker_count": len(blockers),
            "warning_count": len(warnings),
            "blocker_ids": sorted({b["blocker_id"] for b in blockers}),
            "v32_verdict": v32_report["summary"]["verdict"],
            "d12_and_d10_clean": v32_report["summary"]["d12_and_d10_clean"],
            "lean_static_audit_passed": v32_report["summary"]["lean_static_audit_passed"],
            "ssot_total_verified": v32_report["summary"]["ssot_total_verified"],
            "compiled_tex_ok_count": sum(1 for c in compile_results.values() if c.get("compiled_ok") is True),
            "compiled_tex_count": sum(1 for c in compile_results.values() if c.get("attempted")),
            "total_overfull_hboxes": sum(
                int(c.get("log", {}).get("overfull_hbox_count", 0))
                for c in compile_results.values()
                if c.get("attempted")
            ),
        },
        "blockers": blockers,
        "warnings": warnings,
        "manuscripts": manuscript_audits,
        "compile_results": compile_results,
        "v32_cross_paper_audit": v32_report,
    }
    _check_finite(payload, "portfolio_build_v2")
    return payload


def render_markdown_report_v2(payload: dict[str, Any]) -> str:
    s = payload["summary"]
    ep = payload["execution_policy"]
    lines = [
        "# Stage 22 Portfolio Build & D12 Firewall Audit Report (v2, Fail-Closed)",
        "",
        f"- **Package ID:** `{payload['package_id']}`",
        f"- **Mode:** `{ep['mode']}` (roles: `{', '.join(ep['selected_roles'])}`)",
        f"- **Verdict:** **`{s['verdict']}`** (`exit_code={s['exit_code']}`)",
        f"- **Legacy V1 Fallbacks Retired:** `{ep['legacy_v1_fallbacks_retired']}`",
        f"- **Static Lean Axiom & `bv_decide` Audit:** `passed={s['lean_static_audit_passed']}`, `ssot_total_verified={s['ssot_total_verified']}`",
        f"- **D12 Firewall & `.tex`/`.bib` D10 Hygiene Clean:** `{s['d12_and_d10_clean']}`",
        f"- **Blockers / Warnings:** `{s['blocker_count']}` / `{s['warning_count']}`",
        f"- **Compiled TeX:** `{s['compiled_tex_ok_count']}/{s['compiled_tex_count']}` (`overfull_hboxes={s['total_overfull_hboxes']}`)",
        "",
        "## Canonical v2 Manuscripts Audited",
        "",
        "| Role | Path | Syntax | Bib Policy | Hygiene | Compile |",
        "| :--- | :--- | :---: | :---: | :---: | :--- |",
    ]
    for ms in payload["manuscripts"]:
        rel = ms["rel_path"]
        ba = ms["bibliography_audit"]
        ha = ms["hygiene_audit"]
        cr = payload["compile_results"][rel]
        if cr.get("attempted"):
            cstr = f"{'OK' if cr['compiled_ok'] else 'FAIL'} ({cr['log'].get('page_count')}p, oh={cr['log']['overfull_hbox_count']})"
        else:
            cstr = str(cr.get("reason", "skipped"))
        lines.append(
            f"| `{ms['role']}` | `{rel}` | `{'OK' if ms['syntax_ok'] else 'FAIL'}` | "
            f"`{'OK' if ba['bib_policy_ok'] else 'FAIL'}` | `{'OK' if ha['clean'] else 'FAIL'}` | `{cstr}` |"
        )
    if payload["blockers"]:
        lines.extend(["", "## Blockers", ""])
        for b in payload["blockers"]:
            lines.append(f"- **`{b['blocker_id']}`** (`role={b['role']}`, `path={b['path']}`): `{b['details']}`")
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT_DEFAULT)
    ap.add_argument("--mode", choices=("day0", "full"), default="full")
    ap.add_argument("--roles", type=str, default=None, help="Optional comma-separated role override.")
    ap.add_argument("--policy", type=Path, default=DEFAULT_POLICY_PATH)
    ap.add_argument("--compile", action="store_true", help="Compile discovered .tex manuscripts in isolated temp dirs.")
    ap.add_argument("--skip-compile", action="store_true", help="Skip pdflatex/bibtex compilation (default unless --compile).")
    ap.add_argument("--fail-on-overfull", action="store_true", default=None, help="Treat Overfull hboxes as blockers.")
    ap.add_argument("--skip-lean-static", action="store_true", help="Skip repo-wide static Lean audit.")
    ap.add_argument("--strict", action="store_true", default=True, help="Fail closed (rc=2) on ANY blocker (always enabled).")
    ap.add_argument("--out", type=Path, default=None, help="Optional JSON output report path.")
    ap.add_argument("--md-out", type=Path, default=None, help="Optional Markdown report path.")
    ap.add_argument("--pdflatex-bin", type=str, default=None)
    ap.add_argument("--bibtex-bin", type=str, default=None)
    ap.add_argument("--timeout-seconds", type=int, default=120)
    args = ap.parse_args(argv)

    roles = [r.strip() for r in args.roles.split(",") if r.strip()] if args.roles else None
    do_compile = bool(args.compile) and not bool(args.skip_compile)
    payload = run_build_and_audit_v2(
        args.repo_root.resolve(),
        mode=args.mode,
        roles=roles,
        policy_path=args.policy,
        compile_tex=do_compile,
        fail_on_overfull=args.fail_on_overfull,
        run_lean_static_audit=not args.skip_lean_static,
        pdflatex_bin=args.pdflatex_bin,
        bibtex_bin=args.bibtex_bin,
        timeout_seconds=args.timeout_seconds,
    )
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(dump_canonical_json(payload).encode("utf-8"))
    if args.md_out is not None:
        args.md_out.parent.mkdir(parents=True, exist_ok=True)
        args.md_out.write_bytes(render_markdown_report_v2(payload).encode("utf-8"))

    s = payload["summary"]
    print(
        f"[BUILD-V2:{args.mode}] verdict={s['verdict']} manuscripts={s['manuscript_count']} "
        f"blockers={s['blocker_count']} warnings={s['warning_count']} "
        f"d12_d10={s['d12_and_d10_clean']} lean_static={s['lean_static_audit_passed']} "
        f"ssot={s['ssot_total_verified']} compiled={s['compiled_tex_ok_count']}/{s['compiled_tex_count']} "
        f"overfull={s['total_overfull_hboxes']}"
    )
    if not s["passed"]:
        for b in payload["blockers"]:
            print(f"[BLOCKER] {b['blocker_id']} ({b['role']}): {b['details']}", file=sys.stderr)
    return int(s["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
