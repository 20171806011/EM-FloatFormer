"""Model Manifest Verification, CPU/Colab Feasibility & Colab BF16 Orchestration (Stage 16 M4)."""
from __future__ import annotations

import importlib
from typing import Any

from .model_manifest import (
    COLUMN_TO_REPO,
    PINNED_MODEL_MANIFESTS,
    PinnedFileSpec,
    PinnedModelManifest,
    get_model_manifest,
    hf_model_cache_dir,
    hf_snapshot_dir,
    total_manifest_bytes,
    verify_file_digest,
    verify_snapshot_dir,
)

_LAZY_EXPORTS: dict[str, tuple[str, str]] = {
    "verified_fetcher": (".verified_fetcher", ""),
    "default_hf_hub_root": (".verified_fetcher", "default_hf_hub_root"),
    "default_modelscope_staging_root": (".verified_fetcher", "default_modelscope_staging_root"),
    "fetch_verified_model": (".verified_fetcher", "fetch_verified_model"),
    "inspect_local_hf_cache": (".verified_fetcher", "inspect_local_hf_cache"),
    "stage_and_promote_verified_files": (".verified_fetcher", "stage_and_promote_verified_files"),
    "feasibility_plan": (".feasibility_plan", ""),
    "HardwareProbe": (".feasibility_plan", "HardwareProbe"),
    "build_feasibility_report": (".feasibility_plan", "build_feasibility_report"),
    "evaluate_model_feasibility": (".feasibility_plan", "evaluate_model_feasibility"),
    "probe_local_hardware": (".feasibility_plan", "probe_local_hardware"),
    "colab_three_tracks_launcher": (".colab_three_tracks_launcher", ""),
}


def __getattr__(name: str) -> Any:
    if name in _LAZY_EXPORTS:
        mod_name, attr = _LAZY_EXPORTS[name]
        mod = importlib.import_module(mod_name, __name__)
        return mod if not attr else getattr(mod, attr)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = [
    "COLUMN_TO_REPO",
    "PINNED_MODEL_MANIFESTS",
    "PinnedFileSpec",
    "PinnedModelManifest",
    "get_model_manifest",
    "hf_model_cache_dir",
    "hf_snapshot_dir",
    "total_manifest_bytes",
    "verify_file_digest",
    "verify_snapshot_dir",
    "default_hf_hub_root",
    "default_modelscope_staging_root",
    "fetch_verified_model",
    "inspect_local_hf_cache",
    "stage_and_promote_verified_files",
    "HardwareProbe",
    "build_feasibility_report",
    "evaluate_model_feasibility",
    "probe_local_hardware",
]
