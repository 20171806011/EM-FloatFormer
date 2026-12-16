"""CLI runner for Track C (Dual-Exam Segregation + LV5 Controlled RF Bridge)."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

# Allow direct execution as `python research/stage15_track_ca/track_c/run_track_c_suite.py`
if __package__ is None or __package__ == "":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from track_c.exam1_codeword_stress import run_exam1_benchmark
    from track_c.exam2_physical_inference import run_exam2_benchmark
    from track_c.lv5_rf_budget_bridge import run_lv5_rf_bridge
    from track_c.taxonomy import assert_no_cross_exam_conflation
else:
    from .exam1_codeword_stress import run_exam1_benchmark
    from .exam2_physical_inference import run_exam2_benchmark
    from .lv5_rf_budget_bridge import run_lv5_rf_bridge
    from .taxonomy import assert_no_cross_exam_conflation


def run_all(*, exam1_roots_per_cond: int = 3, exam2_roots: int = 24, lv5_trials: int = 8000) -> dict:
    v1 = run_exam1_benchmark(roots_per_condition=exam1_roots_per_cond)
    v2 = run_exam2_benchmark(n_roots=exam2_roots)
    v3 = run_lv5_rf_bridge(n_trials=lv5_trials)
    payload = assert_no_cross_exam_conflation([v1, v2, v3])
    payload["suite"] = "stage15_track_c_dual_exam_and_lv5_bridge"
    payload["zero_gpu_zero_training"] = True
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Track C dual-exam and LV5 RF bridge suite.")
    parser.add_argument("--out", type=str, default="", help="Optional JSON output path.")
    parser.add_argument("--exam1-roots-per-cond", type=int, default=3)
    parser.add_argument("--exam2-roots", type=int, default=24)
    parser.add_argument("--lv5-trials", type=int, default=8000)
    args = parser.parse_args()

    result = run_all(
        exam1_roots_per_cond=args.exam1_roots_per_cond,
        exam2_roots=args.exam2_roots,
        lv5_trials=args.lv5_trials,
    )
    text = json.dumps(result, indent=2, sort_keys=True, allow_nan=False)
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text + "\n", encoding="utf-8", newline="\n")
    else:
        print(text)


if __name__ == "__main__":
    main()
