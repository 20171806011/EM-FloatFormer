"""Standalone E2E Test Runner for EM-FloatFormer Stage 13 (`research/stage13_pilot/tests_e2e/`).

Compatible with both direct execution and ``pytest`` discovery:
    python -B research/stage13_pilot/tests_e2e/run_e2e.py --tier all --verbose
    python -B -m pytest research/stage13_pilot/tests_e2e -v
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
import unittest
from pathlib import Path
from typing import Any

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[2]
for _p in (str(_REPO_ROOT), str(_THIS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

TIER_MODULES: dict[str, str] = {
    "1": "research.stage13_pilot.tests_e2e.test_tier1_features",
    "2": "research.stage13_pilot.tests_e2e.test_tier2_boundaries",
    "3": "research.stage13_pilot.tests_e2e.test_tier3_interactions",
    "4": "research.stage13_pilot.tests_e2e.test_tier4_scenarios",
}


def _iter_tests(suite: unittest.TestSuite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from _iter_tests(item)
        else:
            yield item


def build_suite(tier: str = "all", feature_filter: str | None = None) -> unittest.TestSuite:
    loader = unittest.TestLoader()
    selected_keys = ("1", "2", "3", "4") if tier == "all" else (tier,)
    root_suite = unittest.TestSuite()
    needle = feature_filter.lower() if feature_filter else None
    for key in selected_keys:
        mod_name = TIER_MODULES[key]
        loaded = loader.loadTestsFromName(mod_name)
        if needle is None:
            root_suite.addTests(loaded)
        else:
            for case in _iter_tests(loaded):
                if needle in case.id().lower():
                    root_suite.addTest(case)
    return root_suite


def _assert_finite(obj: Any) -> None:
    if isinstance(obj, dict):
        for v in obj.values():
            _assert_finite(v)
    elif isinstance(obj, (list, tuple)):
        for v in obj:
            _assert_finite(v)
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float in E2E summary: {obj!r}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Stage 13 Opaque-Box E2E Test Suite.")
    parser.add_argument(
        "--tier",
        choices=("all", "1", "2", "3", "4"),
        default="all",
        help="Test tier to execute (default: all).",
    )
    parser.add_argument(
        "--feature",
        default=None,
        help="Optional substring filter (e.g. F01, f13, t4_s10).",
    )
    parser.add_argument(
        "--verbose",
        action="store_true",
        help="Enable verbosity=2 test output.",
    )
    parser.add_argument(
        "--json-summary",
        type=Path,
        default=None,
        help="Optional path to write a finite JSON execution summary.",
    )
    parser.add_argument(
        "--strict-no-skip",
        action="store_true",
        help="Return exit code 1 if any test is skipped (used at M4 final gate).",
    )
    args = parser.parse_args(argv)

    t0 = time.perf_counter()
    tier_keys = ("1", "2", "3", "4") if args.tier == "all" else (args.tier,)
    per_tier: dict[str, dict[str, int]] = {}
    total_run = 0
    total_passed = 0
    total_skipped = 0
    total_failed = 0
    total_errors = 0

    verbosity = 2 if args.verbose else 1
    for t_key in tier_keys:
        suite = build_suite(tier=t_key, feature_filter=args.feature)
        runner = unittest.TextTestRunner(verbosity=verbosity)
        result = runner.run(suite)
        n_run = int(result.testsRun)
        n_skip = len(result.skipped)
        n_fail = len(result.failures)
        n_err = len(result.errors)
        n_pass = max(0, n_run - n_skip - n_fail - n_err)
        per_tier[f"tier{t_key}"] = {
            "total": n_run,
            "passed": n_pass,
            "skipped": n_skip,
            "failed": n_fail,
            "errors": n_err,
        }
        total_run += n_run
        total_passed += n_pass
        total_skipped += n_skip
        total_failed += n_fail
        total_errors += n_err

    duration_s = round(time.perf_counter() - t0, 3)
    summary = {
        "tier": args.tier,
        "feature_filter": args.feature,
        "total": total_run,
        "passed": total_passed,
        "skipped": total_skipped,
        "failed": total_failed,
        "errors": total_errors,
        "duration_s": duration_s,
        "per_tier": per_tier,
        "strict_no_skip": bool(args.strict_no_skip),
    }
    _assert_finite(summary)

    print(
        f"[E2E SUMMARY] total={total_run} passed={total_passed} "
        f"skipped={total_skipped} failed={total_failed} errors={total_errors} "
        f"duration_s={duration_s}"
    )

    if args.json_summary is not None:
        args.json_summary.parent.mkdir(parents=True, exist_ok=True)
        args.json_summary.write_text(
            json.dumps(summary, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )

    if total_failed > 0 or total_errors > 0:
        return 1
    if args.strict_no_skip and total_skipped > 0:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
