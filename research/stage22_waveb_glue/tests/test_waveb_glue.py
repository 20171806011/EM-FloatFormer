"""Dot2API #60 Zero-GPU Counterexample Test Matrix for `stage22_waveb_glue`.

Covers all 7 dedicated counterexample tests asserting expensive calls stay at
`call_count == 0` when fail-closed gates trip:
1. `test_dot60_ce01_q0_diagnostic_ticket_blocked_by_default_before_q1`
2. `test_dot60_ce02_q4_q5_overlapping_splits_blocked_before_paid_eval`
3. `test_dot60_ce03_ckpt_codec_and_runtime_tokenizer_mismatch_blocked_before_paid_eval`
4. `test_dot60_ce04_missing_or_shrunk_control_ledger_blocks_formal_q5_gate`
5. `test_dot60_ce05_hol_partial_or_invalid_or_holm_fail_blocks_q5_formal_pass`
6. `test_dot60_ce06_q1_serial_mode_propagates_to_q5_hol_zero_cached_batched`
7. `test_dot60_ce07_missing_directed_rounding_cert_blocks_q5`
"""
from __future__ import annotations

import copy
from pathlib import Path
import tempfile
import unittest
from unittest import mock as umock

import torch

torch.set_num_threads(1)

from research.stage20_rcg_rnd.lora_cache_s20 import S20MockTokenizer, load_s20_host_bundle
from research.stage22_colab_driver.colab_waveb_driver import (
    DriverConfig,
    ColabWaveBDriver,
    ReceiptVerificationError,
    verify_stage_receipt,
)
from research.stage22_host_1a_v2 import S22A_V2_DOMAIN_PREFIX, S22A_V2_SPEC_ID
from research.stage22_host_1a_v2.train_eval_s22a_v2 import hash_lora_snapshot
from research.stage22_l4_engine.l4_accel_primitives import lock_backend_tuple
from research.stage22_phys_1b_v2 import (
    COPRIMARY_FRONTENDS_V2,
    DEPLOYABLE_FRONTENDS_V2,
    STAGE22_1B_V2_Q4_CALIB_SPLIT,
    STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
)
from research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2 import (
    evaluate_1bt_hol_on_frozen_host_v2,
    run_frozen_host_paired_eval_v2,
)
from research.stage22_phys_1b_v2.panels_1bt_hol import (
    ALL_PANELS_1BT_V2,
    build_1bt_hol_suite,
    build_shared_panels_for_cell_v2,
)
from research.stage22_stats_v2.paired_nonzero_inference import evaluate_primary_k2_family
from research.stage22_waveb_glue import (
    Q0_DIAGNOSTIC_OPT_IN_MODE,
    Q5_EXPECTED_CONTROL_MODES,
    Q5_PREREGISTERED_LIVE_CTRL_N,
    Q5_PREREGISTERED_LIVE_FRONTENDS,
    Q5_PREREGISTERED_LIVE_N_ROOTS,
    Q5_PREREGISTERED_LIVE_PANELS,
    WAVEB_GLUE_SCHEMA_VERSION,
    WAVEB_GLUE_SPEC_ID,
    read_json,
    write_finite_json_lf,
)
from research.stage22_waveb_glue.waveb_q0_q5_pipeline import (
    _execution_mode_params_for,
    _extract_tokenizer_binding_metadata,
    _map_q1_mode_to_hol_mode,
    _run_sign_orientation_probe,
    run_stage_q1,
    run_stage_q2,
    run_stage_q3,
    run_stage_q4,
    run_stage_q5,
    run_waveb_pipeline,
    select_q4_winning_codec,
)

_MOD = "research.stage22_waveb_glue.waveb_q0_q5_pipeline"
_EVAL_MOD = "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2"
_HOST_MOD = "research.stage22_phys_1b.eval_1bt_frozen_host"


def _make_tok(*, tok_sha: str = "tok_sha_dot60", eos_id: int = 6, vocab_delta: int = 0):
    tok = S20MockTokenizer()
    tok.eos_token_id = int(eos_id)
    tok.vocab_size = int(tok.vocab_size) + int(vocab_delta)
    tok.tokenizer_json_sha256 = tok_sha  # type: ignore[attr-defined]
    meta = {
        "available": True,
        "is_real_qwen_tokenizer": True,
        "repo_id": "Qwen/Qwen3.5-4B",
        "revision": "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a",
        "tokenizer_json_sha256": tok_sha,
        "vocab_size": int(tok.vocab_size),
        "eos_token_id": int(eos_id),
    }
    return tok, meta


def _fake_hol_bundle(tok_obj: object):
    class _FakeHolBundle:
        tokenizer = tok_obj
    return _FakeHolBundle()


def _write_ckpt(
    path: Path,
    *,
    stage: str,
    codec_name: str | None = "dense_signed_no_delim_155",
    source_sha: str | None = None,
    val: float = 0.25,
) -> str:
    lora_state = {"layers.0.q_proj.lora_A": torch.full((2, 2), float(val), dtype=torch.float32)}
    sha = hash_lora_snapshot(lora_state)
    payload: dict = {
        "spec_id": S22A_V2_SPEC_ID,
        "domain_prefix": S22A_V2_DOMAIN_PREFIX,
        "stage": stage,
        "step": 4,
        "total_steps": 4,
        "is_mock": False,
        "init_seed": 22100,
        "config_fingerprint": "cfg_fp_dot60",
        "config": {},
        "lora_state": lora_state,
        "lora_sha256": sha,
        "source_checkpoint_sha256": source_sha,
    }
    if codec_name is not None:
        payload["codec_name"] = codec_name
    path.parent.mkdir(parents=True, exist_ok=True)
    torch.save(payload, path)
    return sha


def _write_live_q1(
    out_dir: Path,
    bt: dict,
    bt_sha: str,
    *,
    exec_mode: str = "BATCHED_CACHED",
) -> None:
    write_finite_json_lf(
        out_dir / "q1" / "q1_receipt.json",
        {
            "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
            "spec_id": WAVEB_GLUE_SPEC_ID,
            "stage": "q1",
            "is_mock": False,
            "is_synthetic_toy": False,
            "host_model_verified": True,
            "compute_dtype": "torch.float32",
            "serial_reference_verified_uncached_unbatched": True,
            "backend_tuple": bt,
            "backend_tuple_sha256": bt_sha,
            "q14_strict_6criterion_cert": {
                "passed": (exec_mode == "BATCHED_CACHED"),
                "is_synthetic_toy": False,
                "host_model_verified": True,
                "serial_reference_verified_uncached_unbatched": True,
            },
            "execution_mode_locked": exec_mode,
            "downstream_ticket_issued": True,
            "verdict": "PASS" if exec_mode == "BATCHED_CACHED" else "PASS_FALLBACK_SERIAL",
            "passed": True,
        },
    )


def _write_live_q4(
    out_dir: Path,
    bt: dict,
    bt_sha: str,
    *,
    winning_codec: str = "dense_signed_no_delim_155",
    winning_ckpt_relpath: str,
    a_s1_sha: str,
    a_s2_sha: str,
    tok_obj: object,
    tok_meta: dict,
    q4_calib_split: str = STAGE22_1B_V2_Q4_CALIB_SPLIT,
    q4_calib_n_roots: int = 16,
    q4_calib_root_ids: list[str] | None = None,
) -> dict:
    bind = _extract_tokenizer_binding_metadata(tok_obj, tok_meta, winning_codec)
    payload = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q4",
        "is_mock": False,
        "backend_tuple": bt,
        "backend_tuple_sha256": bt_sha,
        "winning_codec": winning_codec,
        "winning_ckpt_relpath": winning_ckpt_relpath,
        "champion_selection_ticket": {
            "winning_codec": winning_codec,
            "winning_ckpt_relpath": winning_ckpt_relpath,
            "a_s1_lora_sha256": a_s1_sha,
            "a_s2_lora_sha256": a_s2_sha,
            "tokenizer_json_sha256": bind["tokenizer_json_sha256"],
            "tokenizer_vocab_size": bind["tokenizer_vocab_size"],
            "tokenizer_eos_token_id": bind["tokenizer_eos_token_id"],
            "codec_splice_sha256": bind["codec_splice_sha256"],
            "q4_calibration_split": q4_calib_split,
            "q4_calibration_n_roots": int(q4_calib_n_roots),
            "q4_calibration_panels": ["B2_NONDEG64"],
            "q4_calibration_root_ids": list(q4_calib_root_ids or []),
            "backend_tuple_sha256": bt_sha,
            "dual_t_oracle_passed": True,
            "is_mock": False,
            "downstream_ticket_issued": True,
        },
        "downstream_ticket_issued": True,
        "verdict": "PASS",
        "passed": True,
    }
    write_finite_json_lf(out_dir / "q4" / "q4_receipt.json", payload)
    return payload


def _raw_controls(*, panels: tuple[str, ...], ctrl_n: int, k_events: int = 0) -> dict:
    out: dict = {}
    for panel in panels:
        by_mode: dict = {}
        for cm in Q5_EXPECTED_CONTROL_MODES:
            by_arm: dict = {}
            for fn in DEPLOYABLE_FRONTENDS_V2:
                revs = {
                    f"{STAGE22_1B_V2_Q5_CONFIRM_SPLIT}|ctrl_r{i:06d}": {
                        "any_event": False,
                        "any_query_hit": False,
                        "strict_whole_root": False,
                        "twin_mismatch": False,
                        "cache_mutated": False,
                    }
                    for i in range(ctrl_n)
                }
                if k_events > 0 and panel == panels[0] and cm == Q5_EXPECTED_CONTROL_MODES[0] and fn == "T_EM2":
                    for i in range(min(k_events, ctrl_n)):
                        key = f"{STAGE22_1B_V2_Q5_CONFIRM_SPLIT}|ctrl_r{i:06d}"
                        revs[key]["any_event"] = True
                        revs[key]["any_query_hit"] = True
                by_arm[fn] = {
                    "n_roots_checked": ctrl_n,
                    "root_events": revs,
                    "passed": not (
                        k_events > 0 and panel == panels[0] and cm == Q5_EXPECTED_CONTROL_MODES[0] and fn == "T_EM2"
                    ),
                }
            by_mode[cm] = by_arm
        out[panel] = {"controls": by_mode, "all_controls_passed": (k_events == 0)}
    return out


def _fake_eval(
    *,
    n_roots: int = 128,
    ctrl_n: int = 128,
    base_split: str = STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
    controls_clean: dict | None = None,
    controls_deg: dict | None = None,
    controls_passed: bool = True,
    exec_mode: str = "BATCHED_CACHED",
    q1_mode_honored: bool = True,
) -> dict:
    deg_em2 = [True] * n_roots
    deg_b0 = [False] * n_roots
    cln_em2 = [True] * n_roots
    cln_b0 = [True] * n_roots
    panel_fe = {
        "T_EM2": {
            "is_deployable": True,
            "rule_host_row0_strict_acc": 1.0,
            "rule_host_row0_mean_ms": 0.1,
            "root_strict_acc": 1.0,
            "coupling_loss_rule_minus_llm": 0.0,
            "n_roots": n_roots,
        },
        "T_B0_PHYS": {
            "is_deployable": True,
            "rule_host_row0_strict_acc": 1.0,
            "rule_host_row0_mean_ms": 0.1,
            "root_strict_acc": 0.0,
            "coupling_loss_rule_minus_llm": 1.0,
            "n_roots": n_roots,
        },
    }
    eval_panels = ALL_PANELS_1BT_V2
    c_clean = controls_clean if controls_clean is not None else _raw_controls(panels=eval_panels, ctrl_n=ctrl_n)
    c_deg = controls_deg if controls_deg is not None else _raw_controls(panels=eval_panels, ctrl_n=ctrl_n)
    return {
        "base_split": base_split,
        "n_roots_per_panel": n_roots,
        "ctrl_n_requested": ctrl_n,
        "panels": list(eval_panels),
        "frontends": list(COPRIMARY_FRONTENDS_V2),
        "execution_mode_locked": exec_mode,
        "execution_mode_executed": exec_mode,
        "used_cached_batched_path": (exec_mode == "BATCHED_CACHED"),
        "used_serial_no_cache_path": (exec_mode == "SERIAL_NO_CACHE"),
        "q1_execution_mode_honored": q1_mode_honored,
        "runtime_tokenizer_binding_audit": {"checked": True, "verified": True},
        "controls_passed": controls_passed,
        "integrity_passed": True,
        "c3_triangle_cut_audit": {"passed": True},
        "holm_k2_summary": {},
        "verdict": "PASS",
        "passed": True,
        "clean": {
            "controls": c_clean,
            "panels": {
                pn: {
                    "frontends": panel_fe,
                    "root_strict_vectors": {"T_EM2": cln_em2, "T_B0_PHYS": cln_b0},
                }
                for pn in eval_panels
            },
        },
        "degraded": {
            "controls": c_deg,
            "panels": {
                pn: {
                    "frontends": panel_fe,
                    "root_strict_vectors": {"T_EM2": deg_em2, "T_B0_PHYS": deg_b0},
                }
                for pn in eval_panels
            },
        },
        "independent_control_event_summary": {
            "alpha_1s": 0.05,
            "deduplication_key": "canonical_physical_root_id_core",
            "overall_unique_root_union": {
                "n_independent_roots": ctrl_n,
                "k_any_false_admission_or_leak_events": 0,
                "root_id_cores_count": ctrl_n,
            },
        },
    }


def _fake_hol(
    *,
    full_suite_passed: bool = True,
    full_coverage_verified: bool = True,
    em2_ok: list[int] | None = None,
    edge_ok: list[int] | None = None,
    b0_ok: list[int] | None = None,
    exec_mode: str = "BATCHED_CACHED",
    q1_mode_honored: bool = True,
) -> dict:
    a_em2 = em2_ok if em2_ok is not None else [1] * 8
    a_edge = edge_ok if edge_ok is not None else [0] * 8
    a_b0 = b0_ok if b0_ok is not None else [0] * 8
    b_em2 = em2_ok if em2_ok is not None else [1] * 8
    b_edge = edge_ok if edge_ok is not None else [0] * 8
    b_b0 = b0_ok if b0_ok is not None else [0] * 8
    return {
        "host_evaluated": True,
        "execution_mode_locked": exec_mode,
        "execution_mode_executed": exec_mode,
        "used_cached_batched_path": (exec_mode == "BATCHED_CACHED"),
        "used_serial_no_cache_path": (exec_mode == "SERIAL_NO_CACHE"),
        "q1_execution_mode_honored": q1_mode_honored,
        "full_coverage_verified": full_coverage_verified,
        "full_suite_passed": full_suite_passed,
        "common_physical_root_ids": {
            "subpanel_a": [f"HOL_A|r{i:06d}" for i in range(len(a_em2))],
            "subpanel_b": [f"HOL_B|r{i:06d}" for i in range(len(b_em2))],
        },
        "integrity_passed": True,
        "all_seals_verified": True,
        "all_parent_caches_intact": True,
        "nyquist_rejection_passed": True,
        "runtime_tokenizer_binding_audit": {"checked": True, "verified": True},
        "root_binary_vectors": {
            "subpanel_a": {
                "em2_host_ok": a_em2,
                "edge_host_ok": a_edge,
                "b0_host_ok": a_b0,
            },
            "subpanel_b": {
                "em2_host_ok": b_em2,
                "edge_host_ok": b_edge,
                "b0_host_ok": b_b0,
            },
        },
    }


def _setup_live_q5_dir(
    out_dir: Path,
    *,
    exec_mode: str = "BATCHED_CACHED",
    ckpt_codec: str | None = "dense_signed_no_delim_155",
    ticket_codec: str = "dense_signed_no_delim_155",
    tok_sha: str = "tok_sha_dot60",
    q4_calib_split: str = STAGE22_1B_V2_Q4_CALIB_SPLIT,
    q4_calib_n_roots: int = 16,
    q4_calib_root_ids: list[str] | None = None,
):
    bt_obj = lock_backend_tuple("cpu")
    bt = bt_obj.to_dict()
    bt_sha = bt_obj.digest_sha256()
    _write_live_q1(out_dir, bt, bt_sha, exec_mode=exec_mode)
    s1_sha = _write_ckpt(
        out_dir / "q3" / "a_s1" / "checkpoints" / "a_s1_final.pt",
        stage="a_s1",
        codec_name=ticket_codec,
        val=0.31,
    )
    rel_s2 = f"q4/arms/{ticket_codec}/a_s2/checkpoints/a_s2_final.pt"
    s2_sha = _write_ckpt(
        out_dir / rel_s2,
        stage="a_s2",
        codec_name=ckpt_codec,
        source_sha=s1_sha,
        val=0.42,
    )
    tok_obj, tok_meta = _make_tok(tok_sha=tok_sha)
    _write_live_q4(
        out_dir,
        bt,
        bt_sha,
        winning_codec=ticket_codec,
        winning_ckpt_relpath=rel_s2,
        a_s1_sha=s1_sha,
        a_s2_sha=s2_sha,
        tok_obj=tok_obj,
        tok_meta=tok_meta,
        q4_calib_split=q4_calib_split,
        q4_calib_n_roots=q4_calib_n_roots,
        q4_calib_root_ids=q4_calib_root_ids,
    )
    return tok_obj, tok_meta


class TestDot60WaveBGlueCounterexamples(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_dot60_ce01_q0_diagnostic_ticket_blocked_by_default_before_q1(self) -> None:
        def _write_diag_q0(*, out_dir: Path, **_kw):
            rec = {
                "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
                "spec_id": WAVEB_GLUE_SPEC_ID,
                "stage": "q0",
                "is_mock": False,
                "is_diagnostic_only": True,
                "full_q0_qualification_proven": False,
                "downstream_ticket_issued": False,
                "diagnostic_ok": True,
                "authorized_to_advance": False,
                "production_eligible": False,
                "q0_scientific_ticket_issued": False,
                "verdict": "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT",
                "passed": True,
            }
            write_finite_json_lf(out_dir / "q0" / "q0_receipt.json", rec)
            return rec

        def _fake_ok(stage_id: str):
            def _fn(*, out_dir: Path, **_kw):
                rec = {"stage": stage_id, "passed": True, "verdict": "PASS"}
                write_finite_json_lf(out_dir / stage_id / f"{stage_id}_receipt.json", rec)
                return rec
            return _fn

        # Default (no opt-in): MUST block BEFORE run_stage_q1 (call_count == 0)!
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            with (
                umock.patch(f"{_MOD}.run_stage_q0", side_effect=_write_diag_q0) as spy_q0,
                umock.patch(f"{_MOD}.run_stage_q1") as spy_q1,
            ):
                with self.assertRaises(RuntimeError):
                    run_waveb_pipeline(stage="all", out_dir=out_dir, device="cpu", dtype_str="float32", mock=False)
                self.assertEqual(spy_q0.call_count, 1)
                self.assertEqual(spy_q1.call_count, 0)

        # Explicit opt-in: advances ONLY with downgraded metadata (q0_scientific_ticket_issued=False)!
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            bt_obj = lock_backend_tuple("cpu")
            bt_sha = bt_obj.digest_sha256()

            def _fake_q1(*, out_dir: Path, **_kw):
                _write_live_q1(out_dir, bt_obj.to_dict(), bt_sha)
                return read_json(out_dir / "q1" / "q1_receipt.json")

            with (
                umock.patch(f"{_MOD}.run_stage_q0", side_effect=_write_diag_q0),
                umock.patch(f"{_MOD}.run_stage_q1", side_effect=_fake_q1) as spy_q1,
                umock.patch(f"{_MOD}.run_stage_q2", side_effect=_fake_ok("q2")),
                umock.patch(f"{_MOD}.run_stage_q3", side_effect=_fake_ok("q3")),
                umock.patch(f"{_MOD}.run_stage_q4", side_effect=_fake_ok("q4")),
                umock.patch(f"{_MOD}.run_stage_q5", side_effect=_fake_ok("q5")),
                umock.patch(f"{_MOD}._verify_q3_receipt_for_q4", return_value={}),
                umock.patch(
                    f"{_MOD}._verify_q4_champion_for_q5",
                    return_value=("dense_signed_no_delim_155", None, None, {}, None),
                ),
            ):
                res = run_waveb_pipeline(
                    stage="all",
                    out_dir=out_dir,
                    device="cpu",
                    dtype_str="float32",
                    mock=False,
                    allow_diagnostic_q0_no_ckpt=True,
                )
            self.assertEqual(spy_q1.call_count, 1)
            self.assertFalse(res["summary"]["q0_scientific_ticket_issued"])
            self.assertEqual(res["summary"]["q0_advancement_mode"], Q0_DIAGNOSTIC_OPT_IN_MODE)

    def test_dot60_ce02_q4_q5_overlapping_splits_blocked_before_paid_eval(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            q4_roots = build_shared_panels_for_cell_v2(
                0.0, 10.0, base_split=STAGE22_1B_V2_Q4_CALIB_SPLIT, n_roots=8,
                panels=("B2_NONDEG64",), verify_oracle=False,
            )["B2_NONDEG64"]
            q4_rids = sorted({str(r.root_id_core) for r in q4_roots})
            tok_obj, tok_meta = _setup_live_q5_dir(
                out_dir,
                q4_calib_split=STAGE22_1B_V2_Q4_CALIB_SPLIT,
                q4_calib_n_roots=8,
                q4_calib_root_ids=q4_rids,
            )
            with (
                umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2") as spy_eval,
                umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2") as spy_hol,
                umock.patch(f"{_MOD}._load_frozen_host_for_eval") as spy_load,
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q5(
                        out_dir=out_dir,
                        device="cpu",
                        dtype_str="float32",
                        mock=False,
                        n_roots=8,
                        ctrl_n=8,
                        base_split=STAGE22_1B_V2_Q4_CALIB_SPLIT,
                    )
                self.assertEqual(spy_eval.call_count, 0)
                self.assertEqual(spy_hol.call_count, 0)
                self.assertEqual(spy_load.call_count, 0)

    def test_dot60_ce03_ckpt_codec_and_runtime_tokenizer_mismatch_blocked_before_paid_eval(self) -> None:
        # Sub-case A: wrong checkpoint codec_name
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            tok_obj, tok_meta = _setup_live_q5_dir(
                out_dir, ckpt_codec="base352", ticket_codec="dense_signed_no_delim_155"
            )
            with (
                umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2") as spy_eval,
                umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2") as spy_hol,
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, n_roots=8, ctrl_n=8)
                self.assertEqual(spy_eval.call_count, 0)
                self.assertEqual(spy_hol.call_count, 0)

        # Sub-case B: wrong runtime tokenizer_json_sha256
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            _setup_live_q5_dir(out_dir, ckpt_codec="dense_signed_no_delim_155", tok_sha="tok_sha_q4")
            wrong_tok, wrong_meta = _make_tok(tok_sha="tok_sha_wrong_runtime")
            with (
                umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(wrong_tok, wrong_meta)),
                umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2") as spy_eval,
                umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2") as spy_hol,
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, n_roots=8, ctrl_n=8)
                self.assertEqual(spy_eval.call_count, 0)
                self.assertEqual(spy_hol.call_count, 0)

    def test_dot60_ce04_missing_or_shrunk_control_ledger_blocks_formal_q5_gate(self) -> None:
        # Sub-case A: missing raw root_events with summary counts only (must NOT synthesize placeholder IDs!)
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            tok_obj, tok_meta = _setup_live_q5_dir(out_dir)
            ev_missing = _fake_eval(n_roots=128, ctrl_n=128, controls_clean={}, controls_deg={})
            with (
                umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2", return_value=ev_missing),
                umock.patch(f"{_MOD}._load_frozen_host_for_eval", return_value=(_fake_hol_bundle(tok_obj), {})),
                umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2", return_value=_fake_hol()),
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, n_roots=128, ctrl_n=128)
            rec = read_json(out_dir / "q5" / "q5_receipt.json")
            self.assertEqual(rec["verdict"], "FAIL_CONTROLS")
            self.assertFalse(rec["independent_control_event_audit"]["controls_ok"])
            self.assertFalse(rec["independent_control_event_audit"]["formal_control_gate_eligible"])
            self.assertEqual(
                rec["independent_control_event_audit"]["control_audit_verdict"],
                "DIAGNOSTIC_ONLY_INCOMPLETE_CONTROLS",
            )
            self.assertIsNone(rec["independent_control_event_audit"]["evaluate_independent_control_events"])

        # Sub-case B: missing panel/mode cell and shrunk ctrl_n
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            tok_obj, tok_meta = _setup_live_q5_dir(out_dir)
            c_shrunk = _raw_controls(panels=ALL_PANELS_1BT_V2, ctrl_n=64)
            del c_shrunk[ALL_PANELS_1BT_V2[0]]["controls"]["power_ood_perturb"]
            ev_shrunk = _fake_eval(n_roots=128, ctrl_n=128, controls_clean=c_shrunk)
            with (
                umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2", return_value=ev_shrunk),
                umock.patch(f"{_MOD}._load_frozen_host_for_eval", return_value=(_fake_hol_bundle(tok_obj), {})),
                umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2", return_value=_fake_hol()),
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, n_roots=128, ctrl_n=128)
            rec = read_json(out_dir / "q5" / "q5_receipt.json")
            self.assertEqual(rec["verdict"], "FAIL_CONTROLS")
            self.assertFalse(rec["independent_control_event_audit"]["controls_ok"])
            self.assertFalse(rec["independent_control_event_audit"]["formal_control_gate_eligible"])
            self.assertGreater(len(rec["independent_control_event_audit"]["missing_cells"]), 0)
            self.assertGreater(len(rec["independent_control_event_audit"]["shrunk_cells"]), 0)

    def test_dot60_ce05_hol_partial_or_invalid_or_holm_fail_blocks_q5_formal_pass(self) -> None:
        subcases = [
            ("full_suite_false", _fake_hol(full_suite_passed=False)),
            ("full_coverage_false", _fake_hol(full_coverage_verified=False)),
            ("holm_not_rejected", _fake_hol(em2_ok=[1, 0, 1, 0, 1, 0, 1, 0], edge_ok=[0, 1, 0, 1, 0, 1, 0, 1], b0_ok=[0, 1, 0, 1, 0, 1, 0, 1])),
        ]
        for label, bad_hol in subcases:
            with self.subTest(subcase=label):
                with tempfile.TemporaryDirectory() as td:
                    out_dir = Path(td)
                    tok_obj, tok_meta = _setup_live_q5_dir(out_dir)
                    with (
                        umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                        umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2", return_value=_fake_eval(n_roots=128, ctrl_n=128)),
                        umock.patch(f"{_MOD}._load_frozen_host_for_eval", return_value=(_fake_hol_bundle(tok_obj), {})),
                        umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2", return_value=bad_hol),
                    ):
                        with self.assertRaises(RuntimeError):
                            run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, n_roots=128, ctrl_n=128)
                    rec = read_json(out_dir / "q5" / "q5_receipt.json")
                    self.assertNotEqual(rec["verdict"], "PASS")
                    self.assertFalse(rec["e1_signoff_ready"])
                    self.assertFalse(rec["hol_preregistered_ticket"]["e1_hol_mechanism_passed"])
                    self.assertFalse(rec["hol_frontend_synthetic_fixtures"]["is_host_evidence"])

    def test_dot60_ce06_q1_serial_mode_propagates_to_q5_hol_zero_cached_batched(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            tok_obj, tok_meta = _setup_live_q5_dir(out_dir, exec_mode="SERIAL_B1_UNCACHED")
            bundle = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
            bundle.tokenizer.tokenizer_json_sha256 = tok_meta["tokenizer_json_sha256"]  # type: ignore[attr-defined]
            small_suite = build_1bt_hol_suite(n_roots_abc=2, n_roots_d=2)
            captured_modes: list[str] = []

            def _wrapped_hol(*args, **kwargs):
                captured_modes.append(str(kwargs.get("execution_mode_locked")))
                return evaluate_1bt_hol_on_frozen_host_v2(*args, **kwargs)

            with (
                umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                umock.patch(
                    f"{_MOD}.run_frozen_host_paired_eval_v2",
                    return_value=_fake_eval(n_roots=128, ctrl_n=128, exec_mode="SERIAL_NO_CACHE"),
                ),
                umock.patch(f"{_MOD}.build_1bt_hol_suite", return_value=small_suite),
                umock.patch(f"{_MOD}._load_frozen_host_for_eval", return_value=(bundle, {})),
                umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2", side_effect=_wrapped_hol),
                umock.patch(f"{_EVAL_MOD}.batched_fork_and_generate_s20_strict") as spy_batched,
                umock.patch(f"{_EVAL_MOD}._prefill_sealed_v2") as spy_prefill,
            ):
                # Real HOL runs in SERIAL_NO_CACHE mode with zero batched/cached calls!
                with self.assertRaises(RuntimeError):
                    run_stage_q5(
                        out_dir=out_dir,
                        device="cpu",
                        dtype_str="float32",
                        mock=False,
                        n_roots=128,
                        ctrl_n=128,
                    )
                self.assertEqual(captured_modes, ["SERIAL_NO_CACHE"])
                self.assertEqual(spy_batched.call_count, 0)
                self.assertEqual(spy_prefill.call_count, 0)

            rec = read_json(out_dir / "q5" / "q5_receipt.json")
            self.assertEqual(rec["hol_frozen_host_eval"]["execution_mode_locked"], "SERIAL_NO_CACHE")
            self.assertFalse(rec["hol_frozen_host_eval"]["used_cached_batched_path"])
            self.assertTrue(rec["hol_preregistered_ticket"]["q1_execution_mode_honored"])
            self.assertTrue(rec["q1_execution_mode_honored_all_branches"])

    def test_dot60_ce07_missing_directed_rounding_cert_blocks_q5(self) -> None:
        real_k2_fn = evaluate_primary_k2_family

        def _make_tampered_k2(mode: str):
            def _wrapped(*args, **kwargs):
                res = copy.deepcopy(real_k2_fn(*args, **kwargs))
                first_key = next(iter(res["contrasts"].keys()))
                eu = res["contrasts"][first_key]["methods"]["exact_unconditional"]
                if mode == "missing_cert":
                    eu.pop("outward_rounding_certificate", None)
                elif mode == "float_log_exp_used":
                    eu["outward_rounding_certificate"]["zero_float_log_exp_used"] = False
                return res
            return _wrapped

        for mode in ("missing_cert", "float_log_exp_used"):
            with self.subTest(mode=mode):
                with tempfile.TemporaryDirectory() as td:
                    out_dir = Path(td)
                    tok_obj, tok_meta = _setup_live_q5_dir(out_dir)
                    with (
                        umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                        umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2", return_value=_fake_eval(n_roots=128, ctrl_n=128)),
                        umock.patch(f"{_MOD}._load_frozen_host_for_eval", return_value=(_fake_hol_bundle(tok_obj), {})),
                        umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2", return_value=_fake_hol()),
                        umock.patch(f"{_MOD}.evaluate_primary_k2_family", side_effect=_make_tampered_k2(mode)),
                    ):
                        with self.assertRaises(RuntimeError):
                            run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, n_roots=128, ctrl_n=128)
                    rec = read_json(out_dir / "q5" / "q5_receipt.json")
                    self.assertEqual(rec["verdict"], "FAIL_Q5_UNCONDITIONAL_CERT")
                    self.assertFalse(rec["q12_bnb_global_supremum_certified"])
                    self.assertFalse(rec["e1_signoff_ready"])


class TestDot61WaveBGlueCounterexamples(unittest.TestCase):
    """Dot2API #61 integrated zero-GPU counterexample tests (Items 1..4)."""

    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_dot61_ce01_live_q1_q0_end_to_end_4cases(self) -> None:
        bt_obj = lock_backend_tuple("cpu")
        bt = bt_obj.to_dict()
        bt_sha = bt_obj.digest_sha256()

        def _write_q0(out_dir: Path, *, verdict: str, diag_ok: bool, full_qual: bool) -> None:
            write_finite_json_lf(
                out_dir / "q0" / "q0_receipt.json",
                {
                    "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
                    "spec_id": WAVEB_GLUE_SPEC_ID,
                    "stage": "q0",
                    "is_mock": False,
                    "is_diagnostic_only": (not full_qual),
                    "full_q0_qualification_proven": full_qual,
                    "downstream_ticket_issued": full_qual,
                    "diagnostic_ok": diag_ok,
                    "authorized_to_advance": full_qual,
                    "production_eligible": full_qual,
                    "q0_scientific_ticket_issued": full_qual,
                    "backend_tuple": bt,
                    "backend_tuple_sha256": bt_sha,
                    "verdict": verdict,
                    "passed": (not verdict.startswith(("FAIL", "BLOCKED"))),
                },
            )

        def _q1_patches():
            class _DummyBundle:
                model = object()
                tokenizer = object()
                device = torch.device("cpu")
                dtype = torch.float32

            fake_m14 = {"passed": True, "summary": "mock_m14_ok"}
            fake_cert = {
                "passed": True,
                "is_synthetic_toy": False,
                "host_model_verified": True,
                "compute_dtype": "torch.float32",
                "serial_reference_mode": {
                    "micro_batch_size": 1,
                    "use_prefix_cache": False,
                    "use_batched_kernel": False,
                },
                "criteria": {"3_loss_scalar_abs_diff": {"serial_loss": 0.5}},
            }
            return (
                umock.patch(f"{_MOD}.lock_backend_tuple", return_value=bt_obj),
                umock.patch(f"{_MOD}.run_phase0_parity_suite", return_value=fake_m14),
                umock.patch(f"{_MOD}.load_s20_host_bundle", return_value=_DummyBundle()),
                umock.patch(f"{_MOD}.inject_s22a_v2_lora", return_value={}),
                umock.patch(f"{_MOD}._build_q1_live_host_cert_views", return_value=[object()]),
                umock.patch(f"{_MOD}.certify_live_host_batch_vs_serial_6criterion", return_value=fake_cert),
                umock.patch(
                    f"{_MOD}.audit_jump_spike_decoupling",
                    return_value={"assertions": {"ok": True}},
                ),
                umock.patch(f"{_MOD}.run_swiglu_dtype_bench", return_value={"summary_table": []}),
            )

        # (a) Missing q0_receipt.json in live q1 MUST fail closed BEFORE host load (even with opt-in=True)!
        for opt_in in (False, True):
            with self.subTest(case="missing_q0", opt_in=opt_in):
                with tempfile.TemporaryDirectory() as td:
                    out_dir = Path(td)
                    with umock.patch(f"{_MOD}.load_s20_host_bundle") as spy_load:
                        with self.assertRaisesRegex(RuntimeError, "missing q0/q0_receipt.json"):
                            run_stage_q1(
                                out_dir=out_dir,
                                device="cpu",
                                dtype_str="float32",
                                mock=False,
                                allow_diagnostic_q0_no_ckpt=opt_in,
                            )
                        with self.assertRaisesRegex(RuntimeError, "missing q0/q0_receipt.json"):
                            run_waveb_pipeline(
                                stage="q1",
                                out_dir=out_dir,
                                device="cpu",
                                dtype_str="float32",
                                mock=False,
                                allow_diagnostic_q0_no_ckpt=opt_in,
                            )
                        self.assertEqual(spy_load.call_count, 0)

        # (b) Diagnostic Q0 WITHOUT opt-in MUST fail closed BEFORE host load!
        with self.subTest(case="diag_q0_no_opt_in"):
            with tempfile.TemporaryDirectory() as td:
                out_dir = Path(td)
                _write_q0(out_dir, verdict="DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT", diag_ok=True, full_qual=False)
                with umock.patch(f"{_MOD}.load_s20_host_bundle") as spy_load:
                    with self.assertRaises(RuntimeError):
                        run_stage_q1(
                            out_dir=out_dir,
                            device="cpu",
                            dtype_str="float32",
                            mock=False,
                            allow_diagnostic_q0_no_ckpt=False,
                        )
                    self.assertEqual(spy_load.call_count, 0)

        # (c) Failed Q0 diagnostic MUST fail closed BEFORE host load EVEN WITH opt-in=True!
        for fail_verdict, diag_ok in (
            ("FAIL_SIGN_PROBE_DIAGNOSTIC", False),
            ("DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT", False),
        ):
            with self.subTest(case="failed_diag_q0", verdict=fail_verdict):
                with tempfile.TemporaryDirectory() as td:
                    out_dir = Path(td)
                    _write_q0(out_dir, verdict=fail_verdict, diag_ok=diag_ok, full_qual=False)
                    with umock.patch(f"{_MOD}.load_s20_host_bundle") as spy_load:
                        with self.assertRaises(RuntimeError):
                            run_stage_q1(
                                out_dir=out_dir,
                                device="cpu",
                                dtype_str="float32",
                                mock=False,
                                allow_diagnostic_q0_no_ckpt=True,
                            )
                        self.assertEqual(spy_load.call_count, 0)

        # (d) Successful diagnostic Q0 WITH opt-in forwards via driver AND persists non-ticket provenance!
        with self.subTest(case="diag_q0_with_opt_in_end_to_end"):
            with tempfile.TemporaryDirectory() as td:
                base_dir = Path(td)
                drv_dir = base_dir / "driver"
                cfg = DriverConfig(
                    local_out_dir=drv_dir,
                    commit_sha="0" * 40,
                    stages=("q0", "q1"),
                    allow_q0_sign_probe_only=True,
                    dry_run=True,
                )
                drv = ColabWaveBDriver(cfg)
                rendered = drv.render_all_scripts()
                self.assertIn("--allow-diagnostic-q0-no-ckpt", rendered["q1"]["extra_args"])
                q1_script = (drv_dir / rendered["q1"]["path"]).read_text(encoding="utf-8")
                self.assertIn("--allow-diagnostic-q0-no-ckpt", q1_script)

                out_dir = base_dir / "run"
                _write_q0(out_dir, verdict="DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT", diag_ok=True, full_qual=False)
                p = _q1_patches()
                with p[0], p[1], p[2] as spy_load, p[3], p[4], p[5], p[6], p[7]:
                    q1_rec = run_stage_q1(
                        out_dir=out_dir,
                        device="cpu",
                        dtype_str="float32",
                        mock=False,
                        allow_diagnostic_q0_no_ckpt=True,
                    )
                    self.assertEqual(spy_load.call_count, 1)
                self.assertFalse(q1_rec["q0_scientific_ticket_issued"])
                self.assertTrue(q1_rec["q0_opt_in_diagnostic_only"])
                self.assertEqual(q1_rec["q0_advancement_mode"], Q0_DIAGNOSTIC_OPT_IN_MODE)
                self.assertEqual(q1_rec["q0_receipt_verdict"], "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT")

                persisted_q1 = read_json(out_dir / "q1" / "q1_receipt.json")
                self.assertFalse(persisted_q1["q0_scientific_ticket_issued"])
                self.assertTrue(persisted_q1["q0_opt_in_diagnostic_only"])
                self.assertEqual(persisted_q1["q0_advancement_mode"], Q0_DIAGNOSTIC_OPT_IN_MODE)

                # Cross-check with colab_waveb_driver.verify_stage_receipt("q1"):
                write_finite_json_lf(
                    out_dir / "q1" / "q1_telemetry.json",
                    {
                        "stage": "q1",
                        "exit_code": 0,
                        "wall_seconds": 1.0,
                        "peak_cuda_allocated_gib": 0.0,
                        "peak_cuda_reserved_gib": 0.0,
                    },
                )
                ver_ok = verify_stage_receipt(
                    "q1",
                    out_dir,
                    expected_commit_sha="0" * 40,
                    allow_q0_sign_probe_only=True,
                    q0_diagnostic_opt_in=True,
                )
                self.assertFalse(ver_ok["q0_scientific_ticket_issued"])
                self.assertEqual(ver_ok["q0_advancement_mode"], Q0_DIAGNOSTIC_OPT_IN_MODE)
                with self.assertRaises(ReceiptVerificationError):
                    verify_stage_receipt(
                        "q1",
                        out_dir,
                        expected_commit_sha="0" * 40,
                        allow_q0_sign_probe_only=False,
                        q0_diagnostic_opt_in=False,
                    )

        # Confirm full Q0 archived ckpt sets q0_scientific_ticket_issued=True and FULL_Q0_ARCHIVED_CKPT_QUALIFIED.
        with self.subTest(case="full_q0_archived_ckpt"):
            with tempfile.TemporaryDirectory() as td:
                out_dir = Path(td)
                _write_q0(out_dir, verdict="PASS", diag_ok=True, full_qual=True)
                p = _q1_patches()
                with p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]:
                    q1_rec = run_stage_q1(
                        out_dir=out_dir,
                        device="cpu",
                        dtype_str="float32",
                        mock=False,
                        allow_diagnostic_q0_no_ckpt=False,
                    )
                self.assertTrue(q1_rec["q0_scientific_ticket_issued"])
                self.assertFalse(q1_rec["q0_opt_in_diagnostic_only"])
                self.assertEqual(q1_rec["q0_advancement_mode"], "FULL_Q0_ARCHIVED_CKPT_QUALIFIED")
                self.assertEqual(q1_rec["q0_receipt_verdict"], "PASS")

    def test_dot61_ce02_integrated_serial_no_cache_primary_controls_and_hol(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            tok_obj, tok_meta = _setup_live_q5_dir(out_dir, exec_mode="SERIAL_B1_UNCACHED")
            bundle_primary = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
            bundle_primary.tokenizer.tokenizer_json_sha256 = tok_meta["tokenizer_json_sha256"]  # type: ignore[attr-defined]
            for param in bundle_primary.model.parameters():
                param.requires_grad_(False)
            bundle_primary.model.eval()
            bundle_hol = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
            bundle_hol.tokenizer.tokenizer_json_sha256 = tok_meta["tokenizer_json_sha256"]  # type: ignore[attr-defined]
            small_suite = build_1bt_hol_suite(n_roots_abc=2, n_roots_d=2)

            captured_primary_kwargs: dict[str, object] = {}
            captured_hol_kwargs: dict[str, object] = {}

            def _wrapped_primary(*_args, **kwargs):
                captured_primary_kwargs.update(kwargs)
                return run_frozen_host_paired_eval_v2(
                    preloaded_bundle=bundle_primary,
                    device="cpu",
                    dtype_str="float32",
                    mock=True,
                    n_roots=2,
                    ctrl_n=2,
                    panels=("B2_NONDEG64",),
                    frontends=("T_EM2", "T_B0_PHYS"),
                    base_split=kwargs["base_split"],
                    clean_g=kwargs["clean_g"],
                    clean_snr=kwargs["clean_snr"],
                    degraded_g=kwargs["degraded_g"],
                    degraded_snr=kwargs["degraded_snr"],
                    split_tier=kwargs["split_tier"],
                    include_controls=True,
                    verify_parent_immutable=True,
                    use_batched_decode=kwargs["use_batched_decode"],
                    execution_mode_locked=kwargs["execution_mode_locked"],
                    codec_name=kwargs["codec_name"],
                    codec_renderer=kwargs["codec_renderer"],
                    expected_tokenizer_binding=kwargs["expected_tokenizer_binding"],
                    jsonl_stream=kwargs["jsonl_stream"],
                    resume=False,
                )

            def _wrapped_hol(*args, **kwargs):
                captured_hol_kwargs.update(kwargs)
                return evaluate_1bt_hol_on_frozen_host_v2(*args, **kwargs)

            with (
                umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2", side_effect=_wrapped_primary),
                umock.patch(f"{_MOD}.build_1bt_hol_suite", return_value=small_suite),
                umock.patch(f"{_MOD}._load_frozen_host_for_eval", return_value=(bundle_hol, {})),
                umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2", side_effect=_wrapped_hol),
                umock.patch(f"{_EVAL_MOD}._prefill_sealed_v2") as spy_prefill,
                umock.patch(f"{_EVAL_MOD}.fork_and_generate_s20_strict") as spy_fork,
                umock.patch(f"{_EVAL_MOD}.batched_fork_and_generate_s20_strict") as spy_batched,
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q5(
                        out_dir=out_dir,
                        device="cpu",
                        dtype_str="float32",
                        mock=False,
                        n_roots=128,
                        ctrl_n=128,
                    )
                self.assertEqual(captured_primary_kwargs.get("execution_mode_locked"), "SERIAL_NO_CACHE")
                self.assertFalse(captured_primary_kwargs.get("use_batched_decode"))
                self.assertEqual(captured_hol_kwargs.get("execution_mode_locked"), "SERIAL_NO_CACHE")
                self.assertEqual(spy_prefill.call_count, 0)
                self.assertEqual(spy_fork.call_count, 0)
                self.assertEqual(spy_batched.call_count, 0)

            rec = read_json(out_dir / "q5" / "q5_receipt.json")
            self.assertEqual(rec["primary_execution_mode_executed"], "SERIAL_NO_CACHE")
            self.assertTrue(rec["q1_execution_mode_honored_all_branches"])
            self.assertFalse(rec["eval_1bt_pub128_full"]["used_cached_batched_path"])
            self.assertTrue(rec["eval_1bt_pub128_full"]["used_serial_no_cache_path"])
            self.assertEqual(rec["eval_1bt_pub128_full"]["clean"]["controls"]["B2_NONDEG64"]["controls"]["power_68"]["T_EM2"]["n_roots_checked"], 2)
            self.assertEqual(rec["hol_frozen_host_eval"]["execution_mode_executed"], "SERIAL_NO_CACHE")
            self.assertFalse(rec["hol_frozen_host_eval"]["used_cached_batched_path"])
            self.assertTrue(rec["hol_frozen_host_eval"]["used_serial_no_cache_path"])

    def test_dot61_ce03_preflight_tok_ok_but_runtime_bundle_tok_changed_blocks_q5(self) -> None:
        # Subcase A: preflight tokenizer matches Q4, but runtime primary bundle.tokenizer mutated!
        with self.subTest(subcase="primary_runtime_bundle_tokenizer_mutated"):
            with tempfile.TemporaryDirectory() as td:
                out_dir = Path(td)
                tok_obj, tok_meta = _setup_live_q5_dir(out_dir, exec_mode="BATCHED_CACHED")
                bad_bundle = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
                bad_bundle.tokenizer.tokenizer_json_sha256 = tok_meta["tokenizer_json_sha256"]  # type: ignore[attr-defined]
                bad_bundle.tokenizer.eos_token_id = 99
                bad_bundle.tokenizer.vocab_size = 257

                with (
                    umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                    umock.patch(f"{_HOST_MOD}.load_s20_host_bundle", return_value=bad_bundle),
                    umock.patch(f"{_HOST_MOD}.inject_s20_lora"),
                    umock.patch(f"{_HOST_MOD}.load_s20_lora_weights"),
                    umock.patch(f"{_HOST_MOD}.collect_s20_lora_params", return_value={}),
                    umock.patch(f"{_EVAL_MOD}._evaluate_paired_condition_v2") as spy_eval_cond,
                    umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2") as spy_hol,
                ):
                    with self.assertRaisesRegex(RuntimeError, "Runtime tokenizer binding failed"):
                        run_stage_q5(
                            out_dir=out_dir,
                            device="cpu",
                            dtype_str="float32",
                            mock=False,
                            n_roots=128,
                            ctrl_n=128,
                        )
                    self.assertEqual(spy_eval_cond.call_count, 0)
                    self.assertEqual(spy_hol.call_count, 0)

        # Subcase B: preflight & primary OK, but HOL _load_frozen_host_for_eval returns mutated bundle.tokenizer!
        with self.subTest(subcase="hol_runtime_bundle_tokenizer_mutated"):
            with tempfile.TemporaryDirectory() as td:
                out_dir = Path(td)
                tok_obj, tok_meta = _setup_live_q5_dir(out_dir, exec_mode="BATCHED_CACHED")
                bad_hol_bundle = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
                bad_hol_bundle.tokenizer.tokenizer_json_sha256 = tok_meta["tokenizer_json_sha256"]  # type: ignore[attr-defined]
                bad_hol_bundle.tokenizer.eos_token_id = 99
                bad_hol_bundle.tokenizer.vocab_size = 257

                with (
                    umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                    umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2", return_value=_fake_eval(n_roots=128, ctrl_n=128)),
                    umock.patch(f"{_MOD}._load_frozen_host_for_eval", return_value=(bad_hol_bundle, {})),
                    umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2") as spy_hol,
                ):
                    with self.assertRaisesRegex(RuntimeError, "Runtime tokenizer binding failed"):
                        run_stage_q5(
                            out_dir=out_dir,
                            device="cpu",
                            dtype_str="float32",
                            mock=False,
                            n_roots=128,
                            ctrl_n=128,
                        )
                    self.assertEqual(spy_hol.call_count, 0)

    def test_dot61_ce04_reduced_q5_support_blocks_formal_e1_and_separates_verdicts(self) -> None:
        cases = (
            ("reduced_n_roots_64", 64, 128, "DIAGNOSTIC_ONLY_REDUCED_SUPPORT"),
            ("reduced_ctrl_n_64", 128, 64, "FAIL_CONTROLS"),
        )
        for label, n_r, c_n, expected_verdict in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as td:
                    out_dir = Path(td)
                    tok_obj, tok_meta = _setup_live_q5_dir(out_dir)
                    with (
                        umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                        umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2", return_value=_fake_eval(n_roots=n_r, ctrl_n=c_n)),
                        umock.patch(f"{_MOD}._load_frozen_host_for_eval", return_value=(_fake_hol_bundle(tok_obj), {})),
                        umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2", return_value=_fake_hol()),
                    ):
                        with self.assertRaises(RuntimeError):
                            run_stage_q5(
                                out_dir=out_dir,
                                device="cpu",
                                dtype_str="float32",
                                mock=False,
                                n_roots=n_r,
                                ctrl_n=c_n,
                            )
                    rec = read_json(out_dir / "q5" / "q5_receipt.json")
                    self.assertEqual(rec["verdict"], expected_verdict)
                    self.assertNotEqual(rec["verdict"], "PASS")
                    self.assertFalse(rec["formal_pub128_support_verified"])
                    self.assertTrue(rec["is_diagnostic_only"])
                    self.assertFalse(rec["authorized_to_advance"])
                    self.assertFalse(rec["e1_signoff_ready"])
                    self.assertFalse(rec["downstream_ticket_issued"])
                    self.assertEqual(rec["independent_control_event_audit"]["expected_min_roots_per_cell"], Q5_PREREGISTERED_LIVE_CTRL_N)

                    # Verify the 3 verdict blocks are explicitly present and strictly separated!
                    v_iut = rec["q12_nonzero_margin_iut_verdict"]
                    v_pub = rec["public_evaluator_gate_verdict"]
                    v_hol = rec["hol_zero_margin_mechanism_verdict"]
                    self.assertEqual(v_iut["method"], "exact_unconditional_directed_rounding_iut")
                    self.assertIn("rejection region and nuisance interval only", v_iut["certificate_scope_note"])
                    self.assertEqual(v_pub["evaluator"], "eval_1bt_frozen_host_v2")
                    self.assertFalse(v_pub["formal_pub128_support_verified"])
                    self.assertEqual(
                        v_pub["preregistered_support"],
                        {
                            "n_roots": Q5_PREREGISTERED_LIVE_N_ROOTS,
                            "ctrl_n": Q5_PREREGISTERED_LIVE_CTRL_N,
                            "panels": list(Q5_PREREGISTERED_LIVE_PANELS),
                            "frontends": list(Q5_PREREGISTERED_LIVE_FRONTENDS),
                        },
                    )
                    self.assertEqual(v_pub["actual_support"]["n_roots"], n_r)
                    self.assertEqual(v_pub["actual_support"]["ctrl_n"], c_n)
                    self.assertEqual(v_hol["test_family"], "exact_mcnemar_zero_diff_holm")
                    self.assertEqual(v_hol["margin"], 0.0)
                    self.assertTrue(v_hol["separate_from_q12_nonzero_iut"])
                    self.assertTrue(v_hol["frontend_fixtures_quarantined_non_host"])

    def test_dot62_ce01_q4_serial_no_cache_honored_zero_cached_prefill(self) -> None:
        from research.stage20_rcg_rnd.lora_cache_s20 import load_s20_host_bundle
        from research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2 import _serial_no_cache_generate_s20_strict
        from research.stage22_waveb_glue.waveb_q0_q5_pipeline import run_stage_q4

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            bt = lock_backend_tuple("cpu")
            bt_sha = bt.digest_sha256()
            _write_live_q1(out_dir, bt.to_dict(), bt_sha, exec_mode="SERIAL_B1_UNCACHED")
            tok_obj, tok_meta = _make_tok()

            s1_ckpt = out_dir / "q3" / "a_s1" / "checkpoints" / "a_s1_final.pt"
            s2_ckpt = out_dir / "q3" / "a_s2" / "checkpoints" / "a_s2_final.pt"
            s1_sha = _write_ckpt(s1_ckpt, stage="a_s1", codec_name="base352", source_sha=None, val=0.2)
            s2_sha = _write_ckpt(s2_ckpt, stage="a_s2", codec_name="base352", source_sha=s1_sha, val=0.3)

            write_finite_json_lf(
                out_dir / "q3" / "a_s1" / "a_s1_v2_receipt.json",
                {
                    "is_mock": False,
                    "codec_name": "base352",
                    "checkpoint_lora_sha256": s1_sha,
                    "val_audit": {
                        "SIGN": {"n": 64, "strict_correct": 64},
                        "JUMP": {"n": 64, "strict_correct": 64},
                        "PHASE": {"n": 64, "strict_correct": 64},
                        "CONJ": {"n": 64, "strict_correct": 64},
                        "POWER_68": {"n": 64, "false_admission": 0},
                        "NULL_68": {"n": 64, "false_admission": 0},
                        "bypass_max_abs_diff": 0.0,
                    },
                },
            )
            write_finite_json_lf(
                out_dir / "q3" / "a_s2" / "a_s2_v2_receipt.json",
                {
                    "is_mock": False,
                    "codec_name": "base352",
                    "d0r_weights_migrated": False,
                    "source_a_s1_lora_sha256": s1_sha,
                    "checkpoint_lora_sha256": s2_sha,
                    "a_s2_gate": {"passed": True},
                    "field_metrics": {"a_exact": 0.95, "u_gt_v_n": 32, "u_gt_v_err_a": 0.0},
                },
            )
            write_finite_json_lf(
                out_dir / "q3" / "q3_receipt.json",
                {
                    "stage": "q3",
                    "is_mock": False,
                    "passed": True,
                    "verdict": "PASS",
                    "downstream_ticket_issued": True,
                    "backend_tuple_sha256": bt_sha,
                    "a_d0r_3seed": {
                        "seeds": [22100, 22101, 22102],
                        "seed_records": [
                            {"seed": s, "b2_n_roots": 16, "power_68_count": 0, "null_68_count": 0}
                            for s in (22100, 22101, 22102)
                        ],
                    },
                    "a_s2_wsd512": {
                        "d0r_weights_migrated": False,
                        "t12_independent_eval": {"n_items": 16, "strict_correct": 16},
                        "power_68_eval": {"power_68_count": 0, "panel_eval": {"B2": {"n_roots": 64}}},
                        "null_68_eval": {"null_68_count": 0, "panel_eval": {"B2": {"n_roots": 64}}},
                        "a_s2_gate": {"passed": True, "b2_n": 64, "cf64_n": 64, "nondeg64_n": 64},
                    },
                },
            )

            bundle = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
            real_build = build_shared_panels_for_cell_v2

            def _tiny_panels(g_rad, snr_db, **kwargs):
                kwargs["n_roots"] = 1
                return real_build(g_rad, snr_db, **kwargs)

            serial_calls = 0

            def _wrapped_serial(*args, **kwargs):
                nonlocal serial_calls
                serial_calls += 1
                return _serial_no_cache_generate_s20_strict(*args, **kwargs)

            with (
                umock.patch(f"{_MOD}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                umock.patch(f"{_MOD}.build_shared_panels_for_cell_v2", side_effect=_tiny_panels),
                umock.patch(
                    f"{_MOD}.evaluate_as1_strict_6_intersection",
                    return_value={"passed": True, "downstream_ticket_issued": True},
                ),
                umock.patch(f"{_MOD}._load_frozen_host_for_eval", return_value=(bundle, {})),
                umock.patch(f"{_EVAL_MOD}._serial_no_cache_generate_s20_strict", side_effect=_wrapped_serial),
                umock.patch(f"{_EVAL_MOD}._prefill_sealed_v2") as spy_prefill,
                umock.patch(f"{_EVAL_MOD}.batched_fork_and_generate_s20_strict") as spy_batched,
            ):
                # Mock host fails dual T_ORACLE accuracy threshold (expected), while exercising live Q4 serial path!
                with self.assertRaises(RuntimeError):
                    run_stage_q4(
                        out_dir=out_dir,
                        device="cpu",
                        dtype_str="float32",
                        mock=False,
                        codecs=("base352",),
                    )
                self.assertGreater(serial_calls, 0)
                self.assertEqual(spy_prefill.call_count, 0)
                self.assertEqual(spy_batched.call_count, 0)

            rec = read_json(out_dir / "q4" / "q4_receipt.json")
            self.assertEqual(rec["q4_t_oracle_execution_mode_executed"], "SERIAL_NO_CACHE")
            self.assertFalse(rec["q4_t_oracle_used_cached_batched_path"])
            self.assertTrue(rec["q4_t_oracle_used_serial_no_cache_path"])
            self.assertTrue(rec["q1_execution_mode_honored"])
            l3 = rec["arm_metrics"]["base352"]["layer3_frozen_host_free_run"]
            self.assertEqual(l3["execution_mode_executed"], "SERIAL_NO_CACHE")
            self.assertFalse(l3["used_cached_batched_path"])
            self.assertTrue(l3["q1_execution_mode_honored"])

    def test_p0_1_batched_b4_uncached_propagation_q0_cap_q4_parity_canon_and_q5_hol(self) -> None:
        """Prove BATCHED_B4_UNCACHED Q1->Q5 propagation, Q0 mbs=2 cap, Q4 -2/64 parity + CANON-v1, & Q5 HOL."""
        # 1. 3-state execution mode parameter table & HOL mapping
        p_b4 = _execution_mode_params_for("BATCHED_B4_UNCACHED")
        self.assertEqual(p_b4["micro_batch_size"], 4)
        self.assertEqual(p_b4["selected_micro_batch_size"], 4)
        self.assertFalse(p_b4["use_prefix_cache"])
        self.assertTrue(p_b4["use_batched_kernel"])
        self.assertFalse(p_b4["use_batched_decode"])
        self.assertEqual(_map_q1_mode_to_hol_mode("BATCHED_B4_UNCACHED"), "SERIAL_NO_CACHE")
        self.assertEqual(_map_q1_mode_to_hol_mode("BATCHED_CACHED"), "BATCHED_CACHED")
        self.assertEqual(_map_q1_mode_to_hol_mode("SERIAL_B1_UNCACHED"), "SERIAL_NO_CACHE")

        # 2. Q0 _run_sign_orientation_probe caps BOTH paired & pos_only arms to micro_batch_size=2
        probe_res = _run_sign_orientation_probe(device="cpu", dtype_str="float32", mock=True, probe_steps=2)
        self.assertEqual(probe_res["micro_batch_size_cap"], 2)
        self.assertEqual(probe_res["arms"]["paired"]["micro_batch_size"], 2)
        self.assertEqual(probe_res["arms"]["pos_only"]["micro_batch_size"], 2)

        # 3. Q4 -2/64 compact-codec parity guard vs base352
        within_2 = select_q4_winning_codec(
            {
                "base352": {
                    "dual_t_oracle_gate": {"passed": True, "n_roots": 64},
                    "t_oracle_hits_by_snr": {"10dB": 64, "5dB": 63, "0dB": 62},
                },
                "dense_signed_no_delim_155": {
                    "dual_t_oracle_gate": {"passed": True, "n_roots": 64},
                    "t_oracle_hits_by_snr": {"10dB": 63, "5dB": 61, "0dB": 60},  # max drop = 2/64 <= 2/64
                },
            }
        )
        self.assertEqual(within_2["winner"], "dense_signed_no_delim_155")
        self.assertTrue(within_2["compact_parity_guard"]["compact_arms"]["dense_signed_no_delim_155"]["within_2_of_64_parity"])

        trails_3 = select_q4_winning_codec(
            {
                "base352": {
                    "dual_t_oracle_gate": {"passed": True, "n_roots": 64},
                    "t_oracle_hits_by_snr": {"10dB": 64, "5dB": 64, "0dB": 64},
                },
                "dense_signed_no_delim_155": {
                    "dual_t_oracle_gate": {"passed": True, "n_roots": 64},
                    "t_oracle_hits_by_snr": {"10dB": 64, "5dB": 61, "0dB": 61},  # max drop = 3/64 > 2/64
                },
            }
        )
        self.assertEqual(trails_3["winner"], "base352")
        self.assertEqual(trails_3["promotion_rule"], "BASE352_COMPACT_PARITY_GUARD_FALLBACK")
        self.assertFalse(trails_3["compact_parity_guard"]["compact_arms"]["dense_signed_no_delim_155"]["within_2_of_64_parity"])

        # 4. Full Q1 -> Q2 -> Q3 -> Q4 -> Q5 propagation of BATCHED_B4_UNCACHED (use_prefix_cache=False, HOL=SERIAL_NO_CACHE)
        bt_obj = lock_backend_tuple("cpu")
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            fake_c15_only_cert = {
                "passed": False,
                "c1_to_c5_passed": True,
                "is_synthetic_toy": False,
                "host_model_verified": True,
                "compute_dtype": "torch.float32",
                "serial_reference_mode": {
                    "micro_batch_size": 1,
                    "use_prefix_cache": False,
                    "use_batched_kernel": False,
                },
                "criteria": {
                    "1_param_bytes": {"passed": True},
                    "2_logits": {"passed": True},
                    "3_loss_scalar_abs_diff": {"passed": True, "serial_loss": 0.4},
                    "4_grad_cos": {"passed": True},
                    "5_zero_grad": {"passed": True},
                    "6_kv_fork": {"passed": False},
                },
            }
            with umock.patch(
                f"{_MOD}.certify_live_host_batch_vs_serial_6criterion", return_value=fake_c15_only_cert
            ):
                q1_rec = run_stage_q1(out_dir=out_dir, device="cpu", dtype_str="float32", mock=True)
            self.assertTrue(q1_rec["passed"])
            self.assertEqual(q1_rec["execution_mode_locked"], "BATCHED_B4_UNCACHED")
            self.assertEqual(q1_rec["verdict"], "PASS_BATCHED_B4_UNCACHED")
            self.assertFalse(q1_rec["use_prefix_cache"])
            self.assertFalse(q1_rec["fallback_to_serial_triggered"])
            self.assertEqual(q1_rec["execution_mode_params"]["micro_batch_size"], 4)

            q2_rec = run_stage_q2(out_dir=out_dir, device="cpu", dtype_str="float32", mock=True, q2_steps=1)
            self.assertTrue(q2_rec["passed"])
            self.assertEqual(q2_rec["execution_mode_locked"], "BATCHED_B4_UNCACHED")
            self.assertEqual(q2_rec["micro_batch_size_used"], 4)
            self.assertFalse(q2_rec["use_prefix_cache"])

            # Verify Q3 forwards micro_batch_size=4 & use_prefix_cache=False
            q3_rec = run_stage_q3(out_dir=out_dir, device="cpu", dtype_str="float32", mock=True)
            self.assertEqual(q3_rec["execution_mode_locked"], "BATCHED_B4_UNCACHED")
            self.assertEqual(q3_rec["micro_batch_size_used"], 4)
            self.assertFalse(q3_rec["use_prefix_cache"])

            # Verify Q4 wires CANON-v1 on compact arms, records wall_seconds, and respects Dot #60 mock isolation
            q4_3arm = run_stage_q4(out_dir=out_dir, device="cpu", dtype_str="float32", mock=True)
            self.assertEqual(q4_3arm["execution_mode_locked"], "BATCHED_B4_UNCACHED")
            self.assertFalse(q4_3arm["use_prefix_cache"])
            self.assertEqual(q4_3arm["q4_t_oracle_execution_mode_executed"], "SERIAL_NO_CACHE")
            self.assertFalse(q4_3arm["arm_metrics"]["base352"]["canon_v1_wired"])
            self.assertTrue(q4_3arm["arm_metrics"]["dense_signed_no_delim_155"]["canon_v1_wired"])
            self.assertTrue(q4_3arm["arm_metrics"]["arrow_colon_209"]["canon_v1_wired"])
            for cname in ("base352", "dense_signed_no_delim_155", "arrow_colon_209"):
                self.assertIn("wall_seconds", q4_3arm["arm_metrics"][cname])
                self.assertGreaterEqual(q4_3arm["arm_metrics"][cname]["wall_seconds"], 0.0)
            # In mock 3-arm mode, compact winner has no mock ckpt and MUST NOT bind Q3's base352 ckpt (Dot #60)
            self.assertIsNone(q4_3arm["champion_lora_rel_path"])

            # Verify Q4 exports slim champion_lora_rel_path when winning arm owns a checkpoint (base352)
            q4_rec = run_stage_q4(
                out_dir=out_dir, device="cpu", dtype_str="float32", mock=True, codecs=("base352",)
            )
            self.assertEqual(q4_rec["winning_codec"], "base352")
            self.assertTrue(q4_rec["champion_lora_rel_path"])
            self.assertEqual(
                q4_rec["champion_lora_rel_path"],
                q4_rec["champion_selection_ticket"]["champion_lora_rel_path"],
            )
            lora_only_path = out_dir / q4_rec["champion_lora_rel_path"]
            self.assertTrue(lora_only_path.is_file())
            slim_ckpt = torch.load(lora_only_path, map_location="cpu", weights_only=False)
            self.assertTrue(slim_ckpt.get("lora_only_export"))
            self.assertIsNone(slim_ckpt.get("optimizer_state"))

            # Verify Q5 propagates use_prefix_cache=False, keeps HOL SERIAL_NO_CACHE, drops hol_1bt_suite_a_to_d alias
            captured_primary: dict[str, object] = {}
            captured_hol: dict[str, object] = {}

            def _spy_primary(*_a, **kw):
                captured_primary.update(kw)
                return _fake_eval(n_roots=4, ctrl_n=4, exec_mode="SERIAL_NO_CACHE")

            def _spy_hol(*_a, **kw):
                captured_hol.update(kw)
                return _fake_hol(exec_mode="SERIAL_NO_CACHE")

            with (
                umock.patch(f"{_MOD}.run_frozen_host_paired_eval_v2", side_effect=_spy_primary),
                umock.patch(f"{_MOD}.evaluate_1bt_hol_on_frozen_host_v2", side_effect=_spy_hol),
            ):
                q5_rec = run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=True, n_roots=4, ctrl_n=4)
            self.assertEqual(q5_rec["execution_mode_locked"], "BATCHED_B4_UNCACHED")
            self.assertFalse(q5_rec["use_prefix_cache"])
            self.assertFalse(captured_primary["use_prefix_cache"])
            self.assertEqual(captured_primary["execution_mode_locked"], "SERIAL_NO_CACHE")
            self.assertEqual(captured_hol["execution_mode_locked"], "SERIAL_NO_CACHE")
            self.assertNotIn("hol_1bt_suite_a_to_d", q5_rec)
            self.assertFalse(q5_rec["hol_frontend_synthetic_fixtures"]["is_host_evidence"])
            self.assertTrue(q5_rec["hol_frozen_host_eval"]["host_evaluated"])
            self.assertEqual(q5_rec["champion_lora_rel_path"], q4_rec["champion_lora_rel_path"])

    def test_dot67_q4_compact_incomparable_base352_fails_closed_and_separates_banners(self) -> None:
        """Dot #67 Item 2: incomparable base352 blocks compact promotion; matched failed base352 is distinct."""
        # A. Missing base352 SNR count -> fail-closed when require_matched_base352_parity=True
        incomp = select_q4_winning_codec(
            {
                "base352": {
                    "dual_t_oracle_gate": {"passed": False, "n_roots": 64},
                    "t_oracle_hits_by_snr": {"10dB": 62, "5dB": 60},  # missing 0dB!
                },
                "dense_signed_no_delim_155": {
                    "dual_t_oracle_gate": {"passed": True, "n_roots": 64},
                    "t_oracle_hits_by_snr": {"10dB": 63, "5dB": 62, "0dB": 61},
                },
            },
            require_matched_base352_parity=True,
        )
        self.assertIsNone(incomp["winner"])
        self.assertEqual(incomp["promotion_rule"], "FAIL_CLOSED_BASE352_INCOMPARABLE")
        self.assertEqual(
            incomp["compact_qualification_mode"],
            "BLOCKED_BASE352_INCOMPARABLE_MISSING_MATCHED_COUNTS",
        )
        self.assertFalse(incomp["compact_parity_guard"]["evaluated"])

        # B. Complete matched-root base352 counts (all 3 SNRs, n=64), base352 failed gate, compact beats it
        beat_failed = select_q4_winning_codec(
            {
                "base352": {
                    "dual_t_oracle_gate": {"passed": False, "n_roots": 64},
                    "t_oracle_hits_by_snr": {"10dB": 62, "5dB": 59, "0dB": 57},
                },
                "dense_signed_no_delim_155": {
                    "dual_t_oracle_gate": {"passed": True, "n_roots": 64},
                    "t_oracle_hits_by_snr": {"10dB": 63, "5dB": 62, "0dB": 61},
                },
            },
            require_matched_base352_parity=True,
        )
        self.assertEqual(beat_failed["winner"], "dense_signed_no_delim_155")
        self.assertTrue(beat_failed["compact_parity_guard"]["evaluated"])
        self.assertTrue(beat_failed["compact_parity_guard"]["matched_root_count_64"])
        self.assertEqual(
            beat_failed["compact_qualification_mode"],
            "MATCHED_COMPARISON_BEAT_FAILED_BASE352",
        )


if __name__ == "__main__":
    unittest.main()
