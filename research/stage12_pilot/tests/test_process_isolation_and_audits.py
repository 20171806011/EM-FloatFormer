"""Tier 2/3 Tests: Process-Isolated Neural Worker & Fixed Implementation Audits."""
from __future__ import annotations

import ast
import inspect
import json
import math
import subprocess
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pytest
import torch

import baselines
import contracts
import research.stage10.common.contracts as stage10_contracts

from conftest import (
    REPO_ROOT,
    instantiate_tiny_mock,
    read_jsonl,
    write_jsonl,
)


def _export_mock_checkpoint(
    tmp_path: Path,
    bridge_v12_mod,
    train_stats: dict[str, Any],
    arm: str,
    *,
    num_layers: int = 32,
    hidden_size: int = 64,
) -> Path:
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=num_layers, hidden_size=hidden_size, seed=12001)
    bridge = bridge_v12_mod.Stage12Bridge(
        mock_lm,
        mock_tok,
        train_stats,
        arm=arm,
        device=torch.device("cpu"),
        dtype=torch.float32,
        use_grad_ckpt=True,
    )
    with torch.no_grad():
        for name, param in bridge.named_parameters():
            if name == "P" or "r_e" in name.lower() or "p_" in name.lower():
                param.normal_(0.0, 0.05)
    for param in bridge.parameters():
        param.requires_grad_(False)
    ckpt_path = tmp_path / f"ckpt_{arm}.pt"
    bridge.export_checkpoint(ckpt_path)
    return ckpt_path


def _run_neural_worker_subprocess(
    *,
    checkpoint: Path,
    input_jsonl: Path,
    output_jsonl: Path,
    arm: str,
    neural_worker_mod: Any = None,
    inspect_modules: bool = False,
) -> subprocess.CompletedProcess[str]:
    canonical_path = (REPO_ROOT / "research" / "stage12_pilot" / "neural_worker.py").resolve()
    worker_path = (
        Path(neural_worker_mod.__file__).resolve()
        if neural_worker_mod is not None
        else canonical_path
    )
    if not inspect_modules:
        cmd = [
            sys.executable,
            str(worker_path),
            "--checkpoint",
            str(checkpoint),
            "--sanitized-input-jsonl",
            str(input_jsonl),
            "--output-jsonl",
            str(output_jsonl),
            "--arm",
            arm,
            "--mock-tiny",
        ]
        return subprocess.run(cmd, cwd=str(REPO_ROOT), capture_output=True, text=True, check=False)

    if worker_path == canonical_path:
        load_stmt = "import research.stage12_pilot.neural_worker as nw\n"
    else:
        load_stmt = (
            "import importlib.util, research.stage12_pilot\n"
            f"_spec = importlib.util.spec_from_file_location('research.stage12_pilot.neural_worker', {str(worker_path)!r})\n"
            "assert _spec is not None and _spec.loader is not None\n"
            "nw = importlib.util.module_from_spec(_spec)\n"
            "sys.modules['research.stage12_pilot.neural_worker'] = nw\n"
            "_spec.loader.exec_module(nw)\n"
        )

    probe_code = (
        "import json, sys\n"
        f"sys.path.insert(0, {str(REPO_ROOT)!r})\n"
        f"{load_stmt}"
        f"sys.argv = ['neural_worker.py', '--checkpoint', {str(checkpoint)!r}, "
        f"'--sanitized-input-jsonl', {str(input_jsonl)!r}, '--output-jsonl', {str(output_jsonl)!r}, "
        f"'--arm', {arm!r}, '--mock-tiny']\n"
        "nw.main()\n"
        "print('__MODULES_JSON__:' + json.dumps(sorted(sys.modules.keys())))\n"
    )
    return subprocess.run(
        [sys.executable, "-c", probe_code],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )


def _find_opposite_truth_pairs(
    dev_rows: list[dict[str, Any]], max_pairs: int = 8
) -> list[tuple[dict[str, Any], dict[str, Any]]]:
    pairs: list[tuple[dict[str, Any], dict[str, Any]]] = []
    all_pkts = [str(r["packet_hex"]) for r in dev_rows]
    for i, r in enumerate(dev_rows):
        if r.get("primitive") != "P1":
            continue
        orig_ans = baselines.parse_kv_fields(str(r["target"]))["ANS"]
        for j, cand_hex in enumerate(all_pkts):
            if j == i or bytes.fromhex(cand_hex)[32:34] == b"\x00\x00":
                continue
            cf = baselines.run_a3_atomic_single(str(r["prompt"]), cand_hex)
            if not cf.get("parse_ok"):
                continue
            cf_ans = baselines.parse_kv_fields(str(cf["raw_output"]))["ANS"]
            if cf_ans != orig_ans:
                row_pos = dict(r)
                row_neg = dict(r)
                row_neg["example_id"] = f"{r['example_id']}__opp"
                row_neg["packet_hex"] = cand_hex
                row_neg["target"] = str(cf["raw_output"])
                pairs.append((row_pos, row_neg))
                break
        if len(pairs) >= max_pairs:
            break
    assert len(pairs) >= 6
    return pairs


def _extract_bool(d: dict[str, Any], *keys: str) -> bool:
    for k in keys:
        if k in d:
            return bool(d[k])
    raise KeyError(f"None of {keys} found in {sorted(d.keys())}")


# ---------------------------------------------------------------------------
# 7 Process Isolation & Fixed Audit Tests
# ---------------------------------------------------------------------------


def test_neural_worker_subprocess_import_isolation(
    tmp_path: Path,
    dev_rows: list[dict[str, Any]],
    train_stats: dict[str, Any],
    data_loader_mod,
    bridge_v12_mod,
    neural_worker_mod,
) -> None:
    worker_file = Path(neural_worker_mod.__file__).resolve()
    tree = ast.parse(worker_file.read_text(encoding="utf-8"))
    forbidden_tokens = {
        "baselines",
        "eval_v12",
        "challenge_set",
        "attribution_v12",
        "run_stage12_pilot",
        "extract_true_queries_from_prompt",
        "run_a3_atomic_single",
        "score_predictions_against_targets",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                for tok in forbidden_tokens:
                    assert tok not in alias.name, f"Forbidden static import {alias.name} in neural_worker.py"
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            for tok in forbidden_tokens:
                assert tok not in mod, f"Forbidden static import from {mod} in neural_worker.py"
            for alias in node.names:
                assert alias.name not in forbidden_tokens, f"Forbidden imported symbol {alias.name} in neural_worker.py"

    ckpt = _export_mock_checkpoint(tmp_path, bridge_v12_mod, train_stats, "B0")
    sanitized = data_loader_mod.sanitize_rows_for_neural_worker(dev_rows[:4])
    inp = tmp_path / "sanitized.jsonl"
    out = tmp_path / "out.jsonl"
    write_jsonl(inp, sanitized)

    proc = _run_neural_worker_subprocess(
        checkpoint=ckpt,
        input_jsonl=inp,
        output_jsonl=out,
        arm="B0",
        neural_worker_mod=neural_worker_mod,
        inspect_modules=True,
    )
    assert proc.returncode == 0, f"neural_worker subprocess failed:\nSTDERR:\n{proc.stderr}\nSTDOUT:\n{proc.stdout}"
    mod_line = [ln for ln in proc.stdout.splitlines() if ln.startswith("__MODULES_JSON__:")]
    assert len(mod_line) == 1
    loaded_mods = set(json.loads(mod_line[0].split("__MODULES_JSON__:", 1)[1]))

    banned_mod_substrings = (
        "baselines",
        "eval_v12",
        "challenge_set",
        "attribution_v12",
        "run_stage12_pilot",
        "data_loader",
        "transformers",
    )
    for m in loaded_mods:
        for bad in banned_mod_substrings:
            assert bad not in m.split("."), f"Banned module {m!r} loaded in neural_worker subprocess"


def test_neural_worker_input_sanitization_and_arm_guards(
    tmp_path: Path,
    dev_rows: list[dict[str, Any]],
    train_stats: dict[str, Any],
    data_loader_mod,
    bridge_v12_mod,
    neural_worker_mod,
) -> None:
    sanitized = data_loader_mod.sanitize_rows_for_neural_worker(dev_rows[:8])
    assert len(sanitized) == 8
    for row in sanitized:
        assert set(row.keys()) == {"example_id", "prompt", "packet_hex"}

    ckpt = _export_mock_checkpoint(tmp_path, bridge_v12_mod, train_stats, "B+")
    clean_inp = tmp_path / "clean.jsonl"
    write_jsonl(clean_inp, sanitized[:4])

    # Polluted JSONL must be rejected with non-zero exit code
    for extra_key, extra_val in (
        ("target", "S1:HI ANS:YES"),
        ("primitive", "P1"),
        ("threshold", 1.23),
        ("oracle_p", [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]),
        ("chosen_window", "safe"),
        ("threshold_diff", 0.25),
        ("task_type_id", 1),
        ("true_probe", [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]),
    ):
        polluted = [dict(r, **{extra_key: extra_val}) for r in sanitized[:2]]
        poll_inp = tmp_path / f"polluted_{extra_key}.jsonl"
        write_jsonl(poll_inp, polluted)
        proc = _run_neural_worker_subprocess(
            checkpoint=ckpt,
            input_jsonl=poll_inp,
            output_jsonl=tmp_path / f"out_{extra_key}.jsonl",
            arm="B+",
            neural_worker_mod=neural_worker_mod,
        )
        assert proc.returncode != 0, f"neural_worker accepted polluted input containing {extra_key!r}"

    # Arms A and O must be rejected by neural_worker
    for forbidden_arm in ("A", "O"):
        proc = _run_neural_worker_subprocess(
            checkpoint=ckpt,
            input_jsonl=clean_inp,
            output_jsonl=tmp_path / f"out_{forbidden_arm}.jsonl",
            arm=forbidden_arm,
            neural_worker_mod=neural_worker_mod,
        )
        assert proc.returncode != 0, f"neural_worker accepted forbidden arm {forbidden_arm!r}"


def test_neural_worker_output_schema_and_zero_parser(
    tmp_path: Path,
    dev_rows: list[dict[str, Any]],
    train_stats: dict[str, Any],
    data_loader_mod,
    bridge_v12_mod,
    neural_worker_mod,
) -> None:
    sanitized = data_loader_mod.sanitize_rows_for_neural_worker(dev_rows[:6])
    inp = tmp_path / "sanitized_6.jsonl"
    write_jsonl(inp, sanitized)

    for arm in ("B0", "B+"):
        ckpt = _export_mock_checkpoint(tmp_path, bridge_v12_mod, train_stats, arm)
        out_path = tmp_path / f"preds_{arm}.jsonl"
        proc = _run_neural_worker_subprocess(
            checkpoint=ckpt,
            input_jsonl=inp,
            output_jsonl=out_path,
            arm=arm,
            neural_worker_mod=neural_worker_mod,
        )
        assert proc.returncode == 0, f"neural_worker --arm {arm} failed:\n{proc.stderr}"
        preds = read_jsonl(out_path)
        assert len(preds) == 6
        for src, pred in zip(sanitized, preds):
            assert pred["example_id"] == src["example_id"]
            assert isinstance(pred["raw_text"], str)
            p_hat = np.asarray(pred["p_hat"], dtype=np.float64)
            assert p_hat.shape == (2, 8)
            assert np.all(np.isfinite(p_hat))
            assert np.all(p_hat >= -1e-9)
            assert np.allclose(p_hat.sum(axis=-1), 1.0, atol=1e-5)
            assert isinstance(pred["fallback_count"], int) and pred["fallback_count"] >= 0

    # Zero-parser proof: prompt without any P=... waveform equation + two different packets
    pkt_a = contracts.pack_record_packet(np.ones(8) * 0.5, np.ones(8) * 1.0, flags_0=0x13, flags_1=0x22).hex()
    pkt_b = contracts.pack_record_packet(np.ones(8) * 1.5, np.ones(8) * 0.25, flags_0=0x13, flags_1=0x22).hex()
    no_eq_rows = [
        {"example_id": "no_eq_0", "prompt": "Evaluate generic channel state.", "packet_hex": pkt_a},
        {"example_id": "no_eq_1", "prompt": "Evaluate generic channel state.", "packet_hex": pkt_b},
    ]
    no_eq_inp = tmp_path / "no_eq.jsonl"
    no_eq_out = tmp_path / "no_eq_out.jsonl"
    write_jsonl(no_eq_inp, no_eq_rows)
    ckpt_b0 = tmp_path / "ckpt_B0.pt"
    proc = _run_neural_worker_subprocess(
        checkpoint=ckpt_b0,
        input_jsonl=no_eq_inp,
        output_jsonl=no_eq_out,
        arm="B0",
        neural_worker_mod=neural_worker_mod,
    )
    assert proc.returncode == 0, f"neural_worker crashed without waveform equation (parser dependency?): {proc.stderr}"
    no_eq_preds = read_jsonl(no_eq_out)
    assert len(no_eq_preds) == 2
    assert np.allclose(no_eq_preds[0]["p_hat"], no_eq_preds[1]["p_hat"], atol=1e-6)


def test_two_sided_erased_passes_with_session_exit_and_cache_reset(
    dev_rows: list[dict[str, Any]],
    train_stats: dict[str, Any],
    bridge_v12_mod,
    eval_v12_mod,
) -> None:
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    bridge = bridge_v12_mod.Stage12Bridge(
        mock_lm, mock_tok, train_stats, arm="B0", device=torch.device("cpu"), dtype=torch.float32
    )
    pairs = _find_opposite_truth_pairs(dev_rows, max_pairs=6)

    # Run a dirty physical session before calling the two-sided erased check
    dirty_pkt = dev_rows[0]["packet_hex"]
    _ = bridge.greedy_generate_batch([dev_rows[0]["prompt"]], [dirty_pkt], max_new_tokens=4, use_cache=True)

    fn = eval_v12_mod.run_two_sided_erased_check
    sig = inspect.signature(fn)
    kw: dict[str, Any] = {}
    for pname in sig.parameters:
        if pname in ("bridge", "wrapper"):
            kw[pname] = bridge
        elif pname in ("pairs", "opp_pairs", "opposite_pairs"):
            kw[pname] = pairs
        elif pname in ("rows", "dev_rows"):
            kw[pname] = dev_rows[:24]
    res = fn(**kw)
    assert isinstance(res, dict)
    assert res["inputs_bitwise_equal"] is True
    assert res["outputs_bitwise_equal"] is True
    assert _extract_bool(res, "half_identity_exact_pass", "pass") is True
    if "valid_subset_ans_acc" in res and res.get("valid_binary_rate", 0.0) > 0.0:
        assert abs(float(res["valid_subset_ans_acc"]) - 0.5) < 1e-12


def test_two_sided_erased_detects_injected_mismatch_and_flag_leak(
    dev_rows: list[dict[str, Any]],
    train_stats: dict[str, Any],
    monkeypatch: pytest.MonkeyPatch,
    data_loader_mod,
    bridge_v12_mod,
    eval_v12_mod,
) -> None:
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    bridge = bridge_v12_mod.Stage12Bridge(
        mock_lm, mock_tok, train_stats, arm="B0", device=torch.device("cpu"), dtype=torch.float32
    )
    pairs = _find_opposite_truth_pairs(dev_rows, max_pairs=6)
    fn = eval_v12_mod.run_two_sided_erased_check
    sig = inspect.signature(fn)

    def _call_check():
        kw: dict[str, Any] = {}
        for pname in sig.parameters:
            if pname in ("bridge", "wrapper"):
                kw[pname] = bridge
            elif pname in ("pairs", "opp_pairs", "opposite_pairs"):
                kw[pname] = pairs
            elif pname in ("rows", "dev_rows"):
                kw[pname] = dev_rows[:24]
        return fn(**kw)

    # 1. Inject unequal outputs between side 1 and side 2 (guards against Stage 11 hardcoded True bug)
    orig_gen = bridge.greedy_generate_batch
    call_counter = {"n": 0}

    def _mismatch_gen(prompts, packets_hex, *args, **kwargs):
        call_counter["n"] += 1
        out = orig_gen(prompts, packets_hex, *args, **kwargs)
        is_tup = isinstance(out, tuple) and len(out) == 2
        results, first_logits = out if is_tup else (out, None)
        side_txt = "S1:HI ANS:YES" if (call_counter["n"] % 2 == 1) else "S1:LO ANS:NO"
        for item in results:
            item["raw_output"] = side_txt
            item["raw_text"] = side_txt
            if "full_decoded" in item:
                item["full_decoded"] = side_txt
            if "token_ids" in item:
                item["token_ids"] = [10, 11] if (call_counter["n"] % 2 == 1) else [12, 13]
        if first_logits is not None and (call_counter["n"] % 2 == 0):
            first_logits = [
                (fl + 1e-3 if torch.is_tensor(fl) else np.asarray(fl) + 1e-3)
                for fl in first_logits
            ]
        return (results, first_logits) if is_tup else results

    with monkeypatch.context() as mp:
        mp.setattr(bridge, "greedy_generate_batch", _mismatch_gen)
        res_mismatch = _call_check()
    assert res_mismatch["outputs_bitwise_equal"] is False
    assert _extract_bool(res_mismatch, "half_identity_exact_pass", "pass") is False

    # 2. Inject flag leak on erased packet (non-zeroed bytes 32..33)
    def _leaky_erase(packet, *, keep_public_flags: bool = False, keep_flags: bool | None = None):
        del keep_public_flags, keep_flags
        raw = bytes(packet)
        return bytes(32) + raw[32:34]

    with monkeypatch.context() as mp:
        mp.setattr(contracts, "erase_record_packet", _leaky_erase)
        mp.setattr(stage10_contracts, "erase_record_packet", _leaky_erase)
        if hasattr(data_loader_mod, "erase_record_packet"):
            mp.setattr(data_loader_mod, "erase_record_packet", _leaky_erase)
        if hasattr(eval_v12_mod, "erase_record_packet"):
            mp.setattr(eval_v12_mod, "erase_record_packet", _leaky_erase)
        res_leak = _call_check()
    assert res_leak["inputs_bitwise_equal"] is False
    assert _extract_bool(res_leak, "half_identity_exact_pass", "pass") is False


def test_ndr_eq_keep_flags_exact_equivalence_and_perturbation(
    dev_rows: list[dict[str, Any]],
    train_stats: dict[str, Any],
    monkeypatch: pytest.MonkeyPatch,
    bridge_v12_mod,
    eval_v12_mod,
) -> None:
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    sample_rows = dev_rows[:8]
    fn = eval_v12_mod.run_ndr_eq_keep_flags
    sig = inspect.signature(fn)

    for arm in ("O", "B0", "B+"):
        bridge = bridge_v12_mod.Stage12Bridge(
            mock_lm, mock_tok, train_stats, arm=arm, device=torch.device("cpu"), dtype=torch.float32
        )
        kw: dict[str, Any] = {}
        for pname in sig.parameters:
            if pname in ("bridge", "wrapper"):
                kw[pname] = bridge
            elif pname in ("rows", "dev_rows"):
                kw[pname] = sample_rows
        res = fn(**kw)
        assert float(res["max_first_step_abs_logit_diff"]) == 0.0
        assert res["all_generated_tokens_equal"] is True
        assert _extract_bool(res, "pass", "ndr_eq_pass") is True

    # Negative perturbation test: perturb first-step logits / tokens for ndr vs keep_flags
    bridge_b0 = bridge_v12_mod.Stage12Bridge(
        mock_lm, mock_tok, train_stats, arm="B0", device=torch.device("cpu"), dtype=torch.float32
    )
    orig_gen = bridge_b0.greedy_generate_batch
    gen_calls = {"n": 0}

    def _perturbed_gen(prompts, packets_hex, *args, **kwargs):
        gen_calls["n"] += 1
        out = orig_gen(prompts, packets_hex, *args, **kwargs)
        is_tup = isinstance(out, tuple) and len(out) == 2
        results, first_logits = out if is_tup else (out, None)
        if gen_calls["n"] % 2 == 0:
            for item in results:
                base_txt = str(item.get("raw_output", item.get("raw_text", "")))
                new_txt = f"{base_txt} PERTURBED".strip()
                item["raw_output"] = new_txt
                item["raw_text"] = new_txt
                if "full_decoded" in item:
                    item["full_decoded"] = new_txt
                if "token_ids" in item and len(item["token_ids"]) > 0:
                    item["token_ids"] = list(item["token_ids"])[:-1] + [int(item["token_ids"][-1]) + 1]
                elif "token_ids" in item:
                    item["token_ids"] = [999]
                if "first_step_logits" in item:
                    item["first_step_logits"] = np.asarray(item["first_step_logits"]) + 1e-4
            if first_logits is not None:
                first_logits = [
                    (fl + 1e-4 if torch.is_tensor(fl) else np.asarray(fl) + 1e-4)
                    for fl in first_logits
                ]
        return (results, first_logits) if is_tup else results

    with monkeypatch.context() as mp:
        mp.setattr(bridge_b0, "greedy_generate_batch", _perturbed_gen)
        kw = {}
        for pname in sig.parameters:
            if pname in ("bridge", "wrapper"):
                kw[pname] = bridge_b0
            elif pname in ("rows", "dev_rows"):
                kw[pname] = sample_rows
        res_bad = fn(**kw)
    assert _extract_bool(res_bad, "pass", "ndr_eq_pass") is False


def test_fp64_kernel_audit_512_points_zero_violations(
    dev_rows: list[dict[str, Any]],
    train_stats: dict[str, Any],
    monkeypatch: pytest.MonkeyPatch,
    bridge_v12_mod,
    eval_v12_mod,
) -> None:
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    fn = eval_v12_mod.run_fp64_kernel_audit
    sig = inspect.signature(fn)

    for arm in ("A", "O", "B0"):
        bridge = bridge_v12_mod.Stage12Bridge(
            mock_lm, mock_tok, train_stats, arm=arm, device=torch.device("cpu"), dtype=torch.float32
        )
        kw: dict[str, Any] = {}
        for pname in sig.parameters:
            if pname in ("bridge", "wrapper"):
                kw[pname] = bridge
            elif pname in ("rows", "dev_rows"):
                kw[pname] = dev_rows
            elif pname == "train_stats":
                kw[pname] = train_stats
            elif pname == "min_points":
                kw[pname] = 512
        res = fn(**kw)
        assert int(res["n_points"]) >= 512
        assert int(res["violations"]) == 0
        assert _extract_bool(res, "kernel_audit_pass", "pass") is True

        # Negative test 1: < 512 points must fail (no silent skip)
        rows_param = next((p for p in ("rows", "dev_rows") if p in sig.parameters), None)
        assert rows_param is not None, f"run_fp64_kernel_audit missing rows param: {list(sig.parameters)}"
        short_kw = {**kw, rows_param: dev_rows[:10]}
        if "min_points" in sig.parameters:
            short_kw["min_points"] = 512
        try:
            res_short = fn(**short_kw)
        except (ValueError, AssertionError):
            pass  # Cleanly rejected < 512 points
        else:
            assert int(res_short["n_points"]) < 512
            assert _extract_bool(res_short, "kernel_audit_pass", "pass") is False

        # Negative test 2: mismatch between bridge's train_stats and independent FP64 reference stats
        if "train_stats" in sig.parameters:
            perturbed_stats = dict(train_stats)
            perturbed_stats["mu_old"] = float(train_stats["mu_old"]) + 0.25
            res_mismatch = fn(**{**kw, "train_stats": perturbed_stats})
            assert int(res_mismatch["violations"]) >= 1
            assert _extract_bool(res_mismatch, "kernel_audit_pass", "pass") is False

        # Negative test 3: 1e-2 numerical perturbation inside bridge kernel must fail audit
        orig_cqe = bridge.compute_queries_and_energies

        def _perturbed_cqe(*cqe_args, **cqe_kwargs):
            p_hat, z_slots, f_scaled = orig_cqe(*cqe_args, **cqe_kwargs)
            return p_hat, z_slots + 1e-2, f_scaled

        with monkeypatch.context() as mp:
            mp.setattr(bridge, "compute_queries_and_energies", _perturbed_cqe)
            res_bad = fn(**kw)
        assert int(res_bad["violations"]) >= 1
        assert _extract_bool(res_bad, "kernel_audit_pass", "pass") is False


def test_zero_train_text_numerical_diagnostic_contract(
    dev_rows: list[dict[str, Any]],
    bridge_v12_mod,
    eval_v12_mod,
) -> None:
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    # Balanced 6-row slice (2 P1, 2 P2, 2 P3)
    sample_rows: list[dict[str, Any]] = []
    for prim in ("P1", "P2", "P3"):
        sample_rows.extend([r for r in dev_rows if r["primitive"] == prim][:2])
    assert len(sample_rows) == 6

    fn = eval_v12_mod.run_zero_train_text_numerical_diagnostic
    sig = inspect.signature(fn)
    kw: dict[str, Any] = {}
    for pname in sig.parameters:
        if pname in ("backbone", "lm", "model", "bridge_or_lm"):
            kw[pname] = mock_lm
        elif pname in ("tokenizer", "tok"):
            kw[pname] = mock_tok
        elif pname in ("rows", "dev_rows", "eval_rows"):
            kw[pname] = sample_rows
        elif pname == "device":
            kw[pname] = torch.device("cpu")
        elif pname == "dtype":
            kw[pname] = torch.float32
        elif pname == "precision":
            kw[pname] = 4
        elif pname == "max_new_tokens":
            kw[pname] = 24
    res = fn(**kw)
    assert isinstance(res, dict)
    for subkey in ("free_generation", "legal_log_odds"):
        sub = res.get(subkey)
        assert isinstance(sub, dict) and len(sub) > 0, f"Missing/empty {subkey} in diagnostic result"
        nums = [v for v in sub.values() if isinstance(v, (int, float)) and not isinstance(v, bool)]
        assert len(nums) > 0 and all(math.isfinite(float(v)) for v in nums)
    # Zero training & zero hooks left on frozen backbone
    assert all(not p.requires_grad for p in mock_lm.parameters())
    for _, m in mock_lm.named_modules():
        assert len(m._forward_hooks) == 0 and len(m._forward_pre_hooks) == 0
