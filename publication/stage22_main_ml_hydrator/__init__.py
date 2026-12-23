"""Zero-hallucination LaTeX macro and table hydrator for stage22_main_ml_v2."""

from .hydrate_main_ml_macros import (
    HYDRATOR_SPEC_ID,
    PENDING_MACRO_REGISTRY,
    ROW_ZERO_REQUIRED_TABLES,
    SYNTHETIC_WATERMARK,
    HydrationRefusalError,
    PendingMacroSpec,
    audit_registry_coverage,
    extract_pending_macros,
    format_lean_cfo_unwrap_summary,
    hydrate_main_ml,
    main,
    verify_hydrated_outputs,
)

__all__ = [
    "HYDRATOR_SPEC_ID",
    "PENDING_MACRO_REGISTRY",
    "ROW_ZERO_REQUIRED_TABLES",
    "SYNTHETIC_WATERMARK",
    "HydrationRefusalError",
    "PendingMacroSpec",
    "audit_registry_coverage",
    "extract_pending_macros",
    "format_lean_cfo_unwrap_summary",
    "hydrate_main_ml",
    "main",
    "verify_hydrated_outputs",
]
