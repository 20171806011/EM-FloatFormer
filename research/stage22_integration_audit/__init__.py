"""Stage 22 Wave-0 and Dot #58 cross-package master integration audit."""
from __future__ import annotations

AUDIT_SCHEMA_VERSION = "stage22_wave0_dot58_integration_audit_v1"
AUDIT_PACKAGE_REL = "research/stage22_integration_audit"
DEFAULT_REPORT_REL = f"{AUDIT_PACKAGE_REL}/wave0_integration_report.json"
DEFAULT_BASELINE_COMMIT = "1155372a"
PINNED_CFO_NONDEG_REL = "research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean"
PINNED_CFO_NONDEG_LF_SHA256 = (
    "a2924313147a83b1c84c7265848202407113fabe2340eb61eafc5812c578b235"
)

__all__ = [
    "AUDIT_PACKAGE_REL",
    "AUDIT_SCHEMA_VERSION",
    "DEFAULT_BASELINE_COMMIT",
    "DEFAULT_REPORT_REL",
    "PINNED_CFO_NONDEG_LF_SHA256",
    "PINNED_CFO_NONDEG_REL",
]
