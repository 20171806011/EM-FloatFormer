"""CLI runner for Track A (Reduced A: Zero-Training 4-Arm + 3-Stage Host + Algebra Diagnostics)."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

if __package__ is None or __package__ == "":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from track_a.comparator_4arm import (
        evaluate_frozen_checkpoint_adapter,
        run_baseband_192sym_4arm_diagnostic,
        run_engineered_calibration,
    )
    from track_a.grad_and_algebra_checks import run_all_grad_and_algebra_checks
    from track_a.host_3stage_decoupler import archived_v41_v48_3stage_ledger
else:
    from .comparator_4arm import (
        evaluate_frozen_checkpoint_adapter,
        run_baseband_192sym_4arm_diagnostic,
        run_engineered_calibration,
    )
    from .grad_and_algebra_checks import run_all_grad_and_algebra_checks
    from .host_3stage_decoupler import archived_v41_v48_3stage_ledger


def run_all(*, roots_per_snr: int = 8, checkpoint: str = "", panel: str = "") -> dict:
    return {
        "suite": "stage15_track_a_reduced_zero_training_diagnostics",
        "zero_gpu_zero_training": True,
        "gpu_cu_spent": 0.0,
        "new_training_steps": 0,
        "engineered_4arm_calibration": run_engineered_calibration(),
        "upstream_192sym_4arm_diagnostic": run_baseband_192sym_4arm_diagnostic(roots_per_snr=roots_per_snr),
        "frozen_private_checkpoint_adapter": evaluate_frozen_checkpoint_adapter(checkpoint or None, panel or None),
        "host_3stage_archived_v41_v48_audit": archived_v41_v48_3stage_ledger(),
        "grad_and_algebra_checks": run_all_grad_and_algebra_checks(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Track A (Reduced A) zero-training diagnostic suite.")
    parser.add_argument("--out", type=str, default="", help="Optional JSON output path.")
    parser.add_argument("--roots-per-snr", type=int, default=8)
    parser.add_argument("--checkpoint", type=str, default="", help="Optional authorized frozen checkpoint path.")
    parser.add_argument("--panel", type=str, default="", help="Optional authorized sealed panel path.")
    args = parser.parse_args()

    result = run_all(roots_per_snr=args.roots_per_snr, checkpoint=args.checkpoint, panel=args.panel)
    text = json.dumps(result, indent=2, sort_keys=True, allow_nan=False)
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text + "\n", encoding="utf-8", newline="\n")
    else:
        print(text)


if __name__ == "__main__":
    main()
