"""Deterministic Stage 22 adversarial red-team audit package (`stage22_redteam_audit`).

Provides pure-stdlib static, AST, prose, CRLF-brittleness, and cross-package
semantic detectors targeting Dot2API #59-class defects across all Stage 22 v2
research and publication packages. Read-only against the audited repository;
never executes GPU workloads, never touches `blind64`/`blind128_v2`, and never
invokes `lean`, `lake`, or `elan`.
"""
from __future__ import annotations

from .redteam_scanner import (
    AUDIT_SCHEMA_ID,
    TARGET_PACKAGES,
    Finding,
    scan_crlf_test_source,
    scan_cross_package_semantics,
    scan_prose_text,
    scan_python_source,
    scan_repository,
    write_findings_json,
)

__all__ = [
    "AUDIT_SCHEMA_ID",
    "Finding",
    "TARGET_PACKAGES",
    "scan_crlf_test_source",
    "scan_cross_package_semantics",
    "scan_prose_text",
    "scan_python_source",
    "scan_repository",
    "write_findings_json",
]
