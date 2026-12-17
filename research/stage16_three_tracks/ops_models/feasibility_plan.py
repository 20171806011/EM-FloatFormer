"""Hardware Probe & CPU vs Colab BF16 GPU Feasibility Planner (Stage 16 M4).

Enforces SPEC §7.2 feasibility routing:
  - `Qwen/Qwen2.5-0.5B-Instruct`: Feasible on local CPU FP32 (~2.0 GB weights) AND fast on Colab BF16 GPU.
  - `Qwen/Qwen2.5-3B-Instruct`: FP32 (~12.4 GB weights alone) marginal/slow on 16-17 GB RAM CPU;
    MUST execute Track 1 Column B and Track 2 on Colab BF16 GPU.
  - `Qwen/Qwen3.5-4B`: FP32 (~18.0 GB weights alone) exceeds 16-17 GB local RAM;
    MUST execute Track 1 Column C (`Qwen3_5ForConditionalGeneration`) and Track 2 Stage 3B
    on Colab BF16 GPU (`A100` / `L4` / `A100-HM` / `H100` / `G4`, native BF16, `allow_tf32=False`).
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from typing import Any, Sequence

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage14_open_signal.colab_utils import (  # noqa: E402
    DEFAULT_BF16_POOLS,
    resolve_colab_exe,
    sanitize_for_hygiene,
)
from research.stage16_three_tracks.ops_models.model_manifest import (  # noqa: E402
    PINNED_MODEL_MANIFESTS,
    PinnedModelManifest,
)
from research.stage16_three_tracks.ops_models.verified_fetcher import (  # noqa: E402
    default_hf_hub_root,
    inspect_local_hf_cache,
)

GIB = float(1024**3)


@dataclass(frozen=True)
class HardwareProbe:
    os_name: str
    cpu_cores: int
    ram_total_gb: float
    ram_available_gb: float
    free_disk_gb: float
    cuda_available: bool
    cuda_device_name: str | None
    cuda_vram_gb: float
    bf16_supported: bool
    colab_cli_available: bool
    colab_cli_exe_sanitized: str
    colab_balance_cu: float | None
    colab_active_assignments: int | None


def _get_ram_gb() -> tuple[float, float]:
    try:
        import psutil  # type: ignore

        vm = psutil.virtual_memory()
        return round(vm.total / GIB, 2), round(vm.available / GIB, 2)
    except Exception:
        return 0.0, 0.0


def _get_free_disk_gb(path: Path) -> float:
    try:
        usage = shutil.disk_usage(str(path))
        return round(usage.free / GIB, 2)
    except Exception:
        return 0.0


def _probe_colab_usage(colab_exe: str, timeout_s: int = 15) -> tuple[float | None, int | None]:
    try:
        cp = subprocess.run(
            [colab_exe, "usage"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
            check=False,
        )
        txt = cp.stdout or ""
    except Exception:
        return None, None

    bal: float | None = None
    active: int | None = None
    for line in txt.splitlines():
        low = line.lower()
        if "current balance:" in low:
            for tok in line.split():
                try:
                    bal = float(tok)
                    break
                except ValueError:
                    continue
        elif "active assignments:" in low:
            try:
                active = int(line.split(":")[-1].strip())
            except ValueError:
                pass
    return bal, active


def probe_local_hardware(
    *,
    disk_probe_path: Path | None = None,
    check_colab: bool = False,
) -> HardwareProbe:
    """Collect sanitized local CPU/RAM/disk/CUDA/Colab probe metrics."""
    ram_total, ram_avail = _get_ram_gb()
    free_disk = _get_free_disk_gb(disk_probe_path or default_hf_hub_root().parent)

    cuda_avail = False
    cuda_name: str | None = None
    cuda_vram = 0.0
    bf16_ok = False
    try:
        import torch

        cuda_avail = bool(torch.cuda.is_available())
        if cuda_avail:
            cuda_name = str(torch.cuda.get_device_name(0))
            cuda_vram = round(torch.cuda.get_device_properties(0).total_memory / GIB, 2)
            bf16_ok = bool(torch.cuda.is_bf16_supported())
    except Exception:
        pass

    colab_exe = resolve_colab_exe()
    colab_found = shutil.which(colab_exe) is not None or Path(colab_exe).is_file()
    bal: float | None = None
    active: int | None = None
    if check_colab and colab_found:
        bal, active = _probe_colab_usage(colab_exe)

    return HardwareProbe(
        os_name=platform.system(),
        cpu_cores=int(os.cpu_count() or 1),
        ram_total_gb=ram_total,
        ram_available_gb=ram_avail,
        free_disk_gb=free_disk,
        cuda_available=cuda_avail,
        cuda_device_name=cuda_name,
        cuda_vram_gb=cuda_vram,
        bf16_supported=bf16_ok,
        colab_cli_available=colab_found,
        colab_cli_exe_sanitized=sanitize_for_hygiene(colab_exe, preserve_json_escapes=False),
        colab_balance_cu=bal,
        colab_active_assignments=active,
    )


def evaluate_model_feasibility(
    manifest: PinnedModelManifest,
    hw: HardwareProbe,
) -> dict[str, Any]:
    """Compute FP32 CPU vs BF16 GPU memory budget and execution target recommendation."""
    bf16_weights_gb = round(manifest.weight_bytes / GIB, 2)
    # Safetensors weights for Qwen2.5/Qwen3.5 are stored in BF16 (2 bytes/param),
    # so FP32 CPU weights require ~2x weight_bytes plus runtime/KV headroom (~1.5 GB).
    fp32_weights_gb = round((2.0 * manifest.weight_bytes) / GIB, 2)
    fp32_runtime_gb = round(fp32_weights_gb + 1.5, 2)
    bf16_gpu_runtime_gb = round(bf16_weights_gb + 2.5, 2)

    if hw.ram_total_gb > 0:
        cpu_fp32_fits_ram = fp32_runtime_gb <= (0.85 * hw.ram_total_gb)
    else:
        cpu_fp32_fits_ram = manifest.approx_param_billions < 1.0

    # Even if 3B barely fits in 16-17 GB swap, FP32 full blind/training on CPU is infeasible;
    # enforce SPEC §7.2 rule: only <1B runs locally on CPU, >=3B requires Colab BF16 GPU.
    local_cpu_feasible = bool(cpu_fp32_fits_ram and manifest.approx_param_billions < 1.0)
    local_gpu_bf16_feasible = bool(
        hw.cuda_available and hw.bf16_supported and hw.cuda_vram_gb >= bf16_gpu_runtime_gb
    )

    if local_gpu_bf16_feasible:
        target = "local_cuda_bf16"
    elif local_cpu_feasible:
        target = "local_cpu_fp32_or_colab_bf16"
    else:
        target = "colab_bf16_gpu_required"

    min_gpu_vram = 22.0 if manifest.approx_param_billions >= 3.5 else (16.0 if manifest.approx_param_billions >= 2.0 else 8.0)

    return {
        "column": manifest.column,
        "repo_id": manifest.repo_id,
        "revision": manifest.revision,
        "architecture": manifest.architecture,
        "hidden_size": manifest.hidden_size,
        "num_layers": manifest.num_layers,
        "thinking_lock": manifest.thinking_lock,
        "approx_param_billions": manifest.approx_param_billions,
        "disk_snapshot_gb": round(manifest.total_bytes / GIB, 2),
        "bf16_weights_gb": bf16_weights_gb,
        "fp32_weights_gb": fp32_weights_gb,
        "fp32_estimated_runtime_gb": fp32_runtime_gb,
        "bf16_estimated_gpu_vram_gb": bf16_gpu_runtime_gb,
        "min_recommended_gpu_vram_gb": min_gpu_vram,
        "local_cpu_feasible": local_cpu_feasible,
        "local_gpu_bf16_feasible": local_gpu_bf16_feasible,
        "colab_bf16_recommended": True,
        "recommended_target": target,
        "allow_tf32": False,
        "qualifying_bf16_pools": [label for label, _flags, _w in DEFAULT_BF16_POOLS],
    }


def build_feasibility_report(
    *,
    hub_root: Path | None = None,
    check_colab: bool = False,
    verify_local_hashes: bool = False,
) -> dict[str, Any]:
    """Build complete sanitized CPU vs Colab BF16 GPU feasibility report."""
    resolved_hub = Path(hub_root) if hub_root is not None else default_hf_hub_root()
    hw = probe_local_hardware(disk_probe_path=resolved_hub.parent, check_colab=check_colab)

    per_model: list[dict[str, Any]] = []
    pending_download_bytes = 0
    for manifest in PINNED_MODEL_MANIFESTS.values():
        entry = evaluate_model_feasibility(manifest, hw)
        cache_info = inspect_local_hf_cache(
            manifest.repo_id,
            hub_root=resolved_hub,
            verify_hashes=verify_local_hashes,
        )
        entry["local_cache_status"] = cache_info["status"]
        if cache_info["status"] not in ("CACHED_VERIFIED", "PRESENT_UNHASHED"):
            pending_download_bytes += manifest.total_bytes
        per_model.append(entry)

    pending_gb = round(pending_download_bytes / GIB, 2)
    return {
        "schema": "stage16_feasibility_plan_v1",
        "hardware": asdict(hw),
        "pending_download_gb": pending_gb,
        "disk_sufficient_for_pending": hw.free_disk_gb >= (pending_gb + 5.0),
        "bf16_only_policy": True,
        "t4_fp16_forbidden": True,
        "models": per_model,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 16 CPU vs Colab BF16 feasibility report")
    ap.add_argument("--check-colab", action="store_true", help="Also run `colab usage` probe")
    ap.add_argument("--verify-hashes", action="store_true", help="Hash local cached model files")
    ap.add_argument("--out", type=Path, default=None, help="Optional JSON output path")
    args = ap.parse_args(argv)

    report = build_feasibility_report(
        check_colab=bool(args.check_colab),
        verify_local_hashes=bool(args.verify_hashes),
    )
    text = json.dumps(report, indent=2, allow_nan=False) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
