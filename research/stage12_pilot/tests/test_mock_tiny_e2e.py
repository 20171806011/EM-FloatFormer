"""Tier 4 E2E Tests: Full `--mock-tiny` CLI Pipeline & `stage12_report.json` Schema/Invariants."""
from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from conftest import EXPECTED_ALLOWLIST, REPO_ROOT


def _assert_all_finite(obj: Any, path: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_all_finite(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _assert_all_finite(v, f"{path}[{i}]")
    elif isinstance(obj, float):
        assert math.isfinite(obj), f"Non-finite float at {path}: {obj!r}"


def _snapshot_tree(root: Path) -> set[str]:
    if not root.exists():
        return set()
    return {
        str(p.relative_to(root)).replace("\\", "/")
        for p in root.rglob("*")
        if p.is_file() and "__pycache__" not in p.parts
    }


@pytest.fixture(scope="module")
def mock_tiny_run_result(
    tmp_path_factory: pytest.TempPathFactory,
    run_stage12_pilot_mod,
) -> tuple[Path, subprocess.CompletedProcess[str], dict[str, Any], set[str], set[str]]:
    out_dir = tmp_path_factory.mktemp("stage12_mock_tiny_e2e")
    pilot_dir = REPO_ROOT / "research" / "stage12_pilot"
    before_pilot = _snapshot_tree(pilot_dir)

    script_path = Path(run_stage12_pilot_mod.__file__).resolve()
    cmd = [
        sys.executable,
        str(script_path),
        "--mock-tiny",
        "--output-dir",
        str(out_dir),
        "--seed",
        "12001",
        "--budget-minutes",
        "30.0",
    ]
    proc = subprocess.run(cmd, cwd=str(REPO_ROOT), capture_output=True, text=True, check=False)
    after_pilot = _snapshot_tree(pilot_dir)

    report_path = out_dir / "stage12_report.json"
    report: dict[str, Any] = {}
    if report_path.is_file():
        report = json.loads(report_path.read_text(encoding="utf-8"))
    return out_dir, proc, report, before_pilot, after_pilot


def test_mock_tiny_e2e_cli_executes_in_tmp_dir(
    mock_tiny_run_result: tuple[Path, subprocess.CompletedProcess[str], dict[str, Any], set[str], set[str]],
) -> None:
    out_dir, proc, report, before_pilot, after_pilot = mock_tiny_run_result
    assert proc.returncode == 0, (
        f"run_stage12_pilot.py --mock-tiny failed with code {proc.returncode}\n"
        f"STDOUT:\n{proc.stdout[-2000:]}\nSTDERR:\n{proc.stderr[-2000:]}"
    )
    assert (out_dir / "stage12_report.json").is_file()
    assert isinstance(report, dict) and len(report) > 0
    # Zero files written inside research/stage12_pilot/ source tree (all outputs in out_dir)
    assert after_pilot == before_pilot, f"Unexpected writes outside tmp output dir: {after_pilot - before_pilot}"


def test_mock_tiny_report_complete_schema_and_invariants(
    mock_tiny_run_result: tuple[Path, subprocess.CompletedProcess[str], dict[str, Any], set[str], set[str]],
) -> None:
    out_dir, proc, report, _, _ = mock_tiny_run_result
    assert proc.returncode == 0
    _assert_all_finite(report)

    # 1. Top-level metadata
    assert "schema_version" in report
    assert int(report["seed"]) == 12001
    assert report["mock_tiny"] is True
    assert isinstance(report["status"], str) and len(report["status"]) > 0
    assert isinstance(report["promote_to_seed2"], bool)

    report_str = json.dumps(report)
    for fname, meta in EXPECTED_ALLOWLIST.items():
        assert meta["sha256"] in report_str, f"Allowlisted SHA256 for {fname} missing from report"

    # 2. Locked challenge set & shortcut pre-checks
    cs = report.get("locked_challenge_set") or report.get("challenge_set")
    assert isinstance(cs, dict)
    cs_str = json.dumps(cs).lower()
    assert "p1" in cs_str and "p2" in cs_str and "p3" in cs_str
    assert "123" in cs_str or "constant" in cs_str
    assert "equal" in cs_str or "support" in cs_str

    # 3. Four arms (A, O, B0, B+)
    arms = report.get("arms") or report.get("arm_results")
    assert isinstance(arms, dict)
    for arm_name in ("A", "O", "B0", "B+"):
        assert arm_name in arms, f"Missing arm {arm_name} in report"
        arm_obj = arms[arm_name]
        wl = arm_obj["whitelist"]
        assert int(wl["backbone_trainable_params"]) == 0

        # G0 audits per arm
        g0_obj = arm_obj.get("g0_audits") or arm_obj
        gate0 = g0_obj.get("gate0_pure_text") or g0_obj.get("gate0")
        assert gate0 is not None
        assert float(gate0["max_abs_logit_diff"]) == 0.0
        kl_val = gate0.get("max_kl_nat", gate0.get("kl", gate0.get("KL")))
        assert float(kl_val) == 0.0
        assert bool(gate0.get("gate0_pass", gate0.get("pass"))) is True

        ka = g0_obj.get("fp64_kernel_audit") or g0_obj.get("kernel_audit")
        assert ka is not None
        assert int(ka["n_points"]) >= 512
        assert int(ka["violations"]) == 0
        assert bool(ka.get("kernel_audit_pass", ka.get("pass"))) is True

        if arm_name in ("O", "B0", "B+"):
            tse = g0_obj.get("two_sided_erased_check") or g0_obj.get("two_sided_erased")
            assert tse is not None
            assert tse["outputs_bitwise_equal"] is True
            assert bool(tse.get("half_identity_exact_pass", tse.get("pass"))) is True

            ndr = g0_obj.get("ndr_eq_keep_flags")
            assert ndr is not None
            assert float(ndr["max_first_step_abs_logit_diff"]) == 0.0
            assert ndr["all_generated_tokens_equal"] is True
            assert bool(ndr.get("pass", ndr.get("ndr_eq_pass"))) is True

        w0 = (
            arm_obj.get("w0_final")
            or (arm_obj.get("eval") or {}).get("w0_final")
            or (arm_obj.get("metrics") or {}).get("w0_final")
        )
        assert isinstance(w0, dict), f"Missing w0_final metrics in arm {arm_name}"
        for k in ("safe_recall", "old_recall", "L_mean_nat", "L_lcb95_nat"):
            assert k in w0 and isinstance(w0[k], (int, float)) and not isinstance(w0[k], bool) and math.isfinite(float(w0[k])), (
                f"Missing/non-finite w0_final[{k!r}] in arm {arm_name}"
            )

    # Explicit supervised-grounding vs control provenance labels
    bp_str = json.dumps(arms["B+"]).lower()
    b0_str = json.dumps(arms["B0"]).lower()
    assert "supervised" in bp_str
    assert "control" in b0_str or "end_to_end" in b0_str
    assert "inference_parser_used" in arms["B+"] and arms["B+"]["inference_parser_used"] is False
    assert "inference_parser_used" in arms["B0"] and arms["B0"]["inference_parser_used"] is False

    # 4. Zero-training text-numerical diagnostic
    diag = report.get("zero_training_text_numerical_diagnostic") or report.get("text_numerical_diagnostic")
    assert isinstance(diag, dict)
    for subkey in ("free_generation", "legal_log_odds"):
        sub = diag.get(subkey)
        assert isinstance(sub, dict) and len(sub) > 0, f"Diagnostic {subkey!r} must be non-empty"
        nums = [v for v in sub.values() if isinstance(v, (int, float)) and not isinstance(v, bool)]
        assert len(nums) > 0 and all(math.isfinite(float(v)) for v in nums)

    # 5. 2x2 attribution & certificates for BOTH B0 and B+
    attr = report.get("attribution_2x2") or report.get("attribution")
    assert isinstance(attr, dict)
    for arm_name in ("B0", "B+"):
        a_obj = attr[arm_name]
        mat = a_obj.get("matrix") or a_obj.get("cells") or a_obj
        for cell_cands in (
            ("p_star_c_star", "pstar_cstar", "(p*, C*)", "p_star__C_star"),
            ("p_star_c_theta", "pstar_ctheta", "(p*, C_theta)", "p_star__C_theta"),
            ("p_hat_c_star", "phat_cstar", "(p_hat, C*)", "p_hat__C_star"),
            ("p_hat_c_theta", "phat_ctheta", "(p_hat, C_theta)", "p_hat__C_theta"),
        ):
            cell_obj = next((mat[k] for k in cell_cands if k in mat), None)
            assert cell_obj is not None, f"Missing 2x2 cell {cell_cands[0]} in {arm_name} attribution"
            acc_val = float(cell_obj["exact_acc"] if isinstance(cell_obj, dict) else cell_obj)
            assert 0.0 <= acc_val <= 1.0
            if cell_cands[0] == "p_star_c_star":
                assert acc_val == 1.0

        certs = a_obj.get("per_item_certificates") or a_obj.get("certificates") or a_obj.get("items")
        assert isinstance(certs, list) and len(certs) > 0, f"Missing per_item_certificates in {arm_name}"
        for c_item in certs[:5]:
            assert "cert_pass" in c_item and isinstance(c_item["cert_pass"], bool)
            assert "bound" in c_item and "margin" in c_item
            assert ("tv" in c_item) or ("tv_1" in c_item)

        row_lists = a_obj.get("row_lists", a_obj)
        for req_list in (
            "rows_fixed_by_true_query",
            "rows_broken_by_true_query",
            "rows_fixed_by_exact_comparator",
            "rows_broken_by_exact_comparator",
            "rows_wrong_under_both_single_replacements",
            "certificate_verified_error_rows",
        ):
            assert req_list in row_lists, f"Missing {req_list} in {arm_name} attribution"

    # 6. Gates G0-G5 & Seed 2 promotion consistency
    gates = report.get("gates") or report
    for gname in ("G0", "G1", "G2", "G3", "G4", "G5"):
        assert gname in gates, f"Missing gate {gname}"
        assert isinstance(gates[gname]["pass"], bool)

    g5_obj = gates["G5"]
    bd_search = (
        g5_obj.get("breakdowns")
        or g5_obj.get("condition_breakdowns")
        or report.get("g5_breakdowns")
        or arms["B+"].get("g5_breakdowns")
        or g5_obj
    )

    def _has_bd(d: dict[str, Any], aliases: tuple[str, ...]) -> bool:
        for k, v in d.items():
            if any(a in str(k).lower() for a in aliases) and (
                (isinstance(v, (dict, int, float)) and not isinstance(v, bool))
                or (isinstance(v, list) and len(v) > 0)
            ):
                return True
            if isinstance(v, dict) and _has_bd(v, aliases):
                return True
        return False

    assert _has_bd(bd_search, ("coeff", "4_coeff_flip")), "Missing G5 coefficient breakdown"
    assert _has_bd(bd_search, ("thresh", "5_thresh_dir_flip")), "Missing G5 threshold breakdown"
    assert _has_bd(bd_search, ("ood", "8_ood_template")), "Missing G5 OOD breakdown"

    expected_promo = bool(
        gates["G0"]["pass"]
        and gates["G1"]["pass"]
        and gates["G3"]["pass"]
        and gates["G4"]["pass"]
        and gates["G5"]["pass"]
    )
    assert report["promote_to_seed2"] == expected_promo

    # Checkpoints exported inside out_dir (not repo root)
    ckpt_files = list(out_dir.rglob("*.pt")) + list(out_dir.rglob("*.pth"))
    assert len(ckpt_files) >= 4


def test_mock_tiny_budget_guard_incomplete_budget(
    tmp_path: Path,
    run_stage12_pilot_mod,
) -> None:
    out_dir = tmp_path / "budget_guard_out"
    pilot_dir = REPO_ROOT / "research" / "stage12_pilot"
    before_pilot = _snapshot_tree(pilot_dir)
    script_path = Path(run_stage12_pilot_mod.__file__).resolve()
    cmd = [
        sys.executable,
        str(script_path),
        "--mock-tiny",
        "--output-dir",
        str(out_dir),
        "--seed",
        "12001",
        "--budget-minutes",
        "0.0001",
    ]
    proc = subprocess.run(cmd, cwd=str(REPO_ROOT), capture_output=True, text=True, check=False)
    after_pilot = _snapshot_tree(pilot_dir)
    assert after_pilot == before_pilot
    assert "Traceback (most recent call last)" not in proc.stderr
    report_path = out_dir / "stage12_report.json"
    assert report_path.is_file(), f"Expected stage12_report.json on INCOMPLETE_BUDGET; stderr={proc.stderr[-1000:]}"
    report = json.loads(report_path.read_text(encoding="utf-8"))
    _assert_all_finite(report)
    assert "INCOMPLETE_BUDGET" in str(report.get("status", "")).upper() or report.get("incomplete_budget") is True
    assert report.get("promote_to_seed2") is False
