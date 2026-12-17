"""Post-hoc power-audit sensitivity check for Stage 7 E3 (explicitly separated from
the locked pre-registered N=65,536 run in phase1_e3_stage3.json).

Uses identical frozen Stage 3 encoders, identical formulas, identical Bonferroni
counts (L_cal=160, L_test=256), identical tolerances (delta=0.015 / 0.020), and
disjoint fresh seeds (20261800 + 100*idx) at 4x test/calibration-estimation size
(N_cal_fit=65,536, N_cal_est=262,144, N_test=262,144) to test whether the 53
INCONCLUSIVE cells in the locked N=65,536 run were pure finite-sample CI-radius
power deficits (turning PASS) or true model bias (turning FAIL).
"""
from __future__ import annotations

import json
import time
from pathlib import Path

from run_e3_stage3 import (
    ALPHA_CAL,
    ALPHA_TEST,
    CONDITIONS,
    evaluate_condition,
    load_stage3_encoders,
)


def main() -> None:
    n_cal_fit = 65536
    n_cal_est = 262144
    n_test = 262144
    tau = 2.0
    L_cal = 4 * (4 + 6 * 6)
    L_test = 4 * (4 + 6 * 10)

    t0 = time.perf_counter()
    models, hashes = load_stage3_encoders()

    cond_results = {}
    all_verdicts = {}
    for idx, cname in enumerate(CONDITIONS.keys()):
        res = evaluate_condition(
            cname,
            models,
            n_cal_fit=n_cal_fit,
            n_cal_est=n_cal_est,
            n_test=n_test,
            tau=tau,
            base_seed=20261800 + idx * 100,
            L_cal=L_cal,
            L_test=L_test,
        )
        cond_results[cname] = res
        all_verdicts.update(res["verdicts"])

    overall = (
        "FAIL"
        if any(v == "FAIL" for v in all_verdicts.values())
        else ("PASS" if all(v == "PASS" for v in all_verdicts.values()) else "INCONCLUSIVE")
    )

    payload = {
        "mode": "posthoc_power_audit_sensitivity",
        "protocol_tag": "frozen-real-cache / controlled-feedback (disjoint fresh seeds, 4x N power audit)",
        "tau": tau,
        "N_cal_fit": n_cal_fit,
        "N_cal_est": n_cal_est,
        "N_test": n_test,
        "alpha_cal": ALPHA_CAL,
        "alpha_test": ALPHA_TEST,
        "L_cal_bonferroni": L_cal,
        "L_test_bonferroni": L_test,
        "frozen_encoder_sha256": hashes,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "overall_verdict": overall,
        "verdict_counts": {
            k: sum(1 for v in all_verdicts.values() if v == k)
            for k in ("PASS", "FAIL", "INCONCLUSIVE")
        },
        "conditions": cond_results,
    }

    out = Path(__file__).resolve().parent / "results" / "phase1_e3_power_audit.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"DONE mode={payload['mode']} overall={overall} counts={payload['verdict_counts']} elapsed={payload['elapsed_seconds']}s")


if __name__ == "__main__":
    main()
