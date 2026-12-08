"""CPU-import-safe unit tests for M3B.1d Q7 runtime dispatch tracer, admission gate, and hygiene."""
from __future__ import annotations

import functools
import json
import types
import warnings
from pathlib import Path

import pytest
import torch
import torch.nn as nn

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal import launch_colab_stage15 as launcher
from research.stage14_open_signal import q7_kernel_benchmark as q7
from research.stage14_open_signal.colab_utils import _validate_bf16_pools


def _make_hub_fallback_fn(impl_fn, *, is_new: bool, extra_wrap: bool = False):
    """Build a callable mimicking @use_kernel_func_from_hub_with_fallback closure nonlocals."""
    implementation = impl_fn
    is_new_implementation = bool(is_new)

    def _wrapped(*args, **kwargs):
        _ = is_new_implementation
        return implementation(*args, **kwargs)

    if extra_wrap:
        @functools.wraps(_wrapped)
        def _outer(*args, **kwargs):
            return _wrapped(*args, **kwargs)

        return _outer
    return _wrapped


class _DummyLinearAttn(nn.Module):
    def __init__(self, mod_ref: types.SimpleNamespace) -> None:
        super().__init__()
        self._mod_ref = mod_ref

    def forward(self, hidden_states: torch.Tensor, *, use_cache: bool = False, has_prev_state: bool = False):
        if hidden_states.shape[1] == 1 and use_cache and has_prev_state:
            a = self._mod_ref.causal_conv1d_update(hidden_states)
            b = self._mod_ref.torch_recurrent_gated_delta_rule(a)
            return b
        a = self._mod_ref.causal_conv1d_fn(hidden_states)
        b = self._mod_ref.torch_chunk_gated_delta_rule(a)
        return b


class _DummyQwen35Model(nn.Module):
    def __init__(self, mod_ref: types.SimpleNamespace, num_linear_attn: int = 24) -> None:
        super().__init__()
        self.layers = nn.ModuleList([nn.Module() for _ in range(num_linear_attn)])
        for idx in range(num_linear_attn):
            self.layers[idx].linear_attn = _DummyLinearAttn(mod_ref)

    def forward(self, hidden_states: torch.Tensor, *, use_cache: bool = False, has_prev_state: bool = False):
        x = hidden_states
        for layer in self.layers:
            x = layer.linear_attn(x, use_cache=use_cache, has_prev_state=has_prev_state)
        return x


def _make_mock_modeling_module(*, fla_fast: bool, conv_fast: bool, emit_fla_warning: bool = False) -> types.SimpleNamespace:
    def _tf_conv_fn(x):
        return x

    _tf_conv_fn.__module__ = "transformers.models.qwen3_5.modeling_qwen3_5"

    def _tf_conv_upd(x):
        return x

    _tf_conv_upd.__module__ = "transformers.models.qwen3_5.modeling_qwen3_5"

    def _tf_chunk(x):
        if emit_fla_warning:
            warnings.warn("`chunk_gated_delta_rule` is falling back to its reference PyTorch implementation")
        return x

    _tf_chunk.__module__ = "transformers.models.qwen3_5.modeling_qwen3_5"

    def _tf_rec(x):
        return x

    _tf_rec.__module__ = "transformers.models.qwen3_5.modeling_qwen3_5"

    def _fast_conv_fn(x):
        return x

    _fast_conv_fn.__module__ = "causal_conv1d.causal_conv1d_interface"

    def _fast_conv_upd(x):
        return x

    _fast_conv_upd.__module__ = "causal_conv1d.causal_conv1d_interface"

    def _fast_chunk(x):
        if emit_fla_warning:
            warnings.warn("`chunk_gated_delta_rule` is falling back to its reference PyTorch implementation")
        return x

    _fast_chunk.__module__ = "fla.ops.gated_delta_rule.chunk"

    def _fast_rec(x):
        return x

    _fast_rec.__module__ = "fla.ops.gated_delta_rule.fused_recurrent"

    return types.SimpleNamespace(
        causal_conv1d_fn=_make_hub_fallback_fn(_fast_conv_fn if conv_fast else _tf_conv_fn, is_new=conv_fast, extra_wrap=True),
        causal_conv1d_update=_make_hub_fallback_fn(_fast_conv_upd if conv_fast else _tf_conv_upd, is_new=conv_fast),
        torch_chunk_gated_delta_rule=_make_hub_fallback_fn(_fast_chunk if fla_fast else _tf_chunk, is_new=fla_fast, extra_wrap=True),
        torch_recurrent_gated_delta_rule=_make_hub_fallback_fn(_fast_rec if fla_fast else _tf_rec, is_new=fla_fast),
    )


def test_inspect_kernel_binding_unwraps_closures_and_checks_origin() -> None:
    mod_ref = _make_mock_modeling_module(fla_fast=True, conv_fast=False)
    b_conv = q7.inspect_kernel_binding(mod_ref.causal_conv1d_fn, "causal_conv1d_fn")
    assert b_conv["closure_found"] is True
    assert b_conv["is_new_implementation"] is False
    assert b_conv["is_fast_kernel"] is False
    assert b_conv["impl_module"] == "transformers.models.qwen3_5.modeling_qwen3_5"

    b_fla = q7.inspect_kernel_binding(mod_ref.torch_chunk_gated_delta_rule, "torch_chunk_gated_delta_rule")
    assert b_fla["closure_found"] is True
    assert b_fla["is_new_implementation"] is True
    assert b_fla["is_fast_kernel"] is True
    assert b_fla["impl_module"] == "fla.ops.gated_delta_rule.chunk"

    # Deceptive is_new_implementation=True pointing to transformers.* must NOT count as fast
    def _sneaky_tf(x):
        return x

    _sneaky_tf.__module__ = "transformers.models.qwen3_5.modeling_qwen3_5"
    wrapped_sneaky = _make_hub_fallback_fn(_sneaky_tf, is_new=True)
    b_sneaky = q7.inspect_kernel_binding(wrapped_sneaky, "torch_chunk_gated_delta_rule")
    assert b_sneaky["is_fast_kernel"] is False


def test_dispatch_tracer_routing_and_cleanup_across_three_phases() -> None:
    mod_fla = _make_mock_modeling_module(fla_fast=True, conv_fast=False)
    orig_chunk = mod_fla.torch_chunk_gated_delta_rule
    model = _DummyQwen35Model(mod_fla, num_linear_attn=24)

    rec = q7.DispatchTraceRecorder(model, modeling_module=mod_fla)
    x_train = torch.randn(1, 32, 8)
    with rec.phase("train_fwd_bwd"):
        _ = model(x_train, use_cache=False)
        _ = model(x_train, use_cache=False)  # mimics gradient checkpointing 2x calls (48)
    with rec.phase("prefill"):
        _ = model(x_train, use_cache=True, has_prev_state=False)
    x_dec = torch.randn(1, 1, 8)
    with rec.phase("decode_1tok"):
        _ = model(x_dec, use_cache=True, has_prev_state=True)
        _ = model(x_dec, use_cache=True, has_prev_state=True)

    # Ensure globals were restored cleanly
    assert mod_fla.torch_chunk_gated_delta_rule is orig_chunk

    summary = rec.summary()
    assert summary["fast_stack_status"] == "partial_fla_only"
    assert summary["phases"]["train_fwd_bwd"]["linear_attn_calls"] == 48
    assert summary["phases"]["prefill"]["linear_attn_calls"] == 24
    assert summary["phases"]["decode_1tok"]["linear_attn_calls"] == 48

    ev_ok = q7.evaluate_dispatch_trace(
        summary,
        expected_backend="fast_stack",
        expected_num_linear_attn=24,
        installed_packages={"causal_conv1d": {"installed": False}, "flash_linear_attention": {"installed": True}},
    )
    assert ev_ok["passed"] is True, ev_ok

    # Same trace must fail if expected_backend="pytorch_ref"
    ev_wrong = q7.evaluate_dispatch_trace(summary, expected_backend="pytorch_ref", expected_num_linear_attn=24)
    assert ev_wrong["passed"] is False

    # Fallback warning on installed fast op must fail dispatch_eval
    mod_warn = _make_mock_modeling_module(fla_fast=True, conv_fast=False, emit_fla_warning=True)
    m_warn = _DummyQwen35Model(mod_warn, num_linear_attn=24)
    rec_w = q7.DispatchTraceRecorder(m_warn, modeling_module=mod_warn)
    with rec_w.phase("train_fwd_bwd"):
        _ = m_warn(x_train, use_cache=False)
    with rec_w.phase("prefill"):
        _ = m_warn(x_train, use_cache=True, has_prev_state=False)
    with rec_w.phase("decode_1tok"):
        _ = m_warn(x_dec, use_cache=True, has_prev_state=True)
    ev_warn = q7.evaluate_dispatch_trace(
        rec_w.summary(),
        expected_backend="fast_stack",
        expected_num_linear_attn=24,
        installed_packages={"causal_conv1d": {"installed": False}, "flash_linear_attention": {"installed": True}},
    )
    assert ev_warn["passed"] is False
    assert any("fallback warning" in f for f in ev_warn["failures"])


def test_trace_context_restores_globals_on_exception() -> None:
    mod_ref = _make_mock_modeling_module(fla_fast=False, conv_fast=False)
    orig_fn = mod_ref.causal_conv1d_fn
    model = _DummyQwen35Model(mod_ref, num_linear_attn=24)
    with pytest.raises(RuntimeError, match="boom"):
        with q7.trace_qwen35_deltanet_dispatch(model, modeling_module=mod_ref, phase="prefill"):
            raise RuntimeError("boom")
    assert mod_ref.causal_conv1d_fn is orig_fn


def _make_backend_rep(
    *,
    backend: str,
    gpu_tier: str = "L4",
    all_ok: bool = True,
    fast_status: str = "none",
    composite_wall_s: float = 100.0,
    s5_tok_s: float = 340.0,
    gate_c_ok: bool = True,
) -> dict:
    return {
        "backend": backend,
        "gpu_tier": gpu_tier,
        "gpu_name": f"NVIDIA {gpu_tier}",
        "core_stack_pinned": True,
        "gate_c": {"passed": gate_c_ok, "bitwise_exact_matches": 528 if gate_c_ok else 527, "total_full_logit_tensor_checks": 528, "batch0_max_abs_diff": 0.0 if gate_c_ok else 0.1},
        "gate_d": {"passed": all_ok},
        "gate_q1": {"passed": all_ok, "total_distinct_pointers": 192},
        "dispatch_trace": {"fast_stack_status": fast_status},
        "dispatch_eval": {"passed": all_ok, "fast_stack_status": fast_status, "failures": [] if all_ok else ["err"]},
        "grad_determinism": {"passed": all_ok},
        "pristine_reload": {"passed": all_ok},
        "step5": {"passed": all_ok, "tokens_per_sec": s5_tok_s},
        "e2e_summary": {
            "train_arm_a_tok_per_s": s5_tok_s,
            "train_arm_b_tok_per_s": s5_tok_s * 0.95,
            "primary_gen_examples_per_sec": 2.0,
            "ebq_b1_wall_s": 20.0,
            "composite_measured_wall_s": composite_wall_s,
        },
        "all_gates_passed": all_ok and gate_c_ok,
    }


def test_evaluate_q7_admission_rules() -> None:
    ref = _make_backend_rep(backend="pytorch_ref", composite_wall_s=100.0, s5_tok_s=340.0)

    # 1. None fast_report -> pytorch_ref
    adm_none = q7.evaluate_q7_admission(ref, None)
    assert adm_none["selected_backend"] == "pytorch_ref"
    assert adm_none["fast_stack_admitted"] is False

    # 2. Faster & all gates pass (partial_fla_only) -> fast_stack admitted
    fast_ok = _make_backend_rep(backend="fast_stack", fast_status="partial_fla_only", composite_wall_s=75.0, s5_tok_s=450.0)
    adm_ok = q7.evaluate_q7_admission(ref, fast_ok)
    assert adm_ok["selected_backend"] == "fast_stack"
    assert adm_ok["fast_stack_admitted"] is True
    assert adm_ok["speedup_metrics"]["e2e_workload_speedup"] > 1.2

    # 3. Faster but Gate C fails -> pytorch_ref
    fast_bad_c = _make_backend_rep(backend="fast_stack", fast_status="partial_fla_only", composite_wall_s=70.0, gate_c_ok=False)
    adm_bad_c = q7.evaluate_q7_admission(ref, fast_bad_c)
    assert adm_bad_c["selected_backend"] == "pytorch_ref"
    assert adm_bad_c["fast_stack_admitted"] is False

    # 4. All gates pass but slower e2e -> pytorch_ref
    fast_slow = _make_backend_rep(backend="fast_stack", fast_status="partial_fla_only", composite_wall_s=105.0)
    adm_slow = q7.evaluate_q7_admission(ref, fast_slow)
    assert adm_slow["selected_backend"] == "pytorch_ref"
    assert adm_slow["fast_stack_admitted"] is False


def test_q7_summary_and_json_sanitization_hygiene(tmp_path: Path) -> None:
    ref = _make_backend_rep(backend="pytorch_ref", composite_wall_s=100.0)
    fast = _make_backend_rep(backend="fast_stack", fast_status="partial_fla_only", composite_wall_s=80.0)
    adm = q7.evaluate_q7_admission(ref, fast)
    synthetic_leak = "Maintainer leak " + "C" + ":/" + "Us" + "ers/SomeUser/test.whl " + "user" + "@" + "example.com"
    adm["admission_reasons"].append(synthetic_leak)

    json_p = q7.write_sanitized_json(tmp_path / "q7_test.json", adm)
    md_text = q7.render_q7_admission_summary_md(adm, None, None, None)
    md_p = tmp_path / "summary.md"
    md_p.write_text(md_text + "\n", encoding="utf-8")

    hyg = check_hygiene([json_p, md_p], repo_root=tmp_path)
    assert hyg["hygiene_hits"] == 0, hyg
    loaded = json.loads(json_p.read_text(encoding="utf-8"))
    assert loaded["selected_backend"] == "fast_stack"


def test_launcher_pools_and_bundle_files_valid() -> None:
    _validate_bf16_pools(launcher.L4_ONLY_POOLS)
    _validate_bf16_pools(launcher.A100_ONLY_POOLS)
    repo_root = Path(__file__).resolve().parents[3]
    bundle = launcher._build_stage14_bundle_files(repo_root)
    assert len(bundle) >= 14
    for local_p, _arc in bundle:
        assert local_p.is_file(), f"Missing bundle file: {local_p}"


def test_evaluate_dispatch_trace_hardened_none_and_pep503_normalization() -> None:
    x_train = torch.randn(1, 32, 8)
    x_dec = torch.randn(1, 1, 8)

    def _collect_summary(*, fla_fast: bool, conv_fast: bool, emit_fla_warning: bool = False) -> dict:
        mod = _make_mock_modeling_module(fla_fast=fla_fast, conv_fast=conv_fast, emit_fla_warning=emit_fla_warning)
        model = _DummyQwen35Model(mod, num_linear_attn=24)
        rec = q7.DispatchTraceRecorder(model, modeling_module=mod)
        with rec.phase("train_fwd_bwd"):
            _ = model(x_train, use_cache=False)
        with rec.phase("prefill"):
            _ = model(x_train, use_cache=True, has_prev_state=False)
        with rec.phase("decode_1tok"):
            _ = model(x_dec, use_cache=True, has_prev_state=True)
        return rec.summary()

    # 1. installed_packages=None and {} with partial_fla_only still reject DeltaNet fallback warning
    warn_partial = _collect_summary(fla_fast=True, conv_fast=False, emit_fla_warning=True)
    for empty_pkgs in (None, {}):
        ev = q7.evaluate_dispatch_trace(
            warn_partial,
            expected_backend="fast_stack",
            expected_num_linear_attn=24,
            installed_packages=empty_pkgs,
        )
        assert ev["passed"] is False
        assert any("DeltaNet fallback warning" in f for f in ev["failures"])

    # 2. installed_packages=None with full fast_stack still rejects causal_conv1d fallback warning
    full_ok = _collect_summary(fla_fast=True, conv_fast=True, emit_fla_warning=False)
    full_ok["phases"]["prefill"]["fallback_warnings"] = ["causal-conv1d falling back to reference"]
    ev_conv_warn = q7.evaluate_dispatch_trace(
        full_ok,
        expected_backend="fast_stack",
        expected_num_linear_attn=24,
        installed_packages=None,
    )
    assert ev_conv_warn["passed"] is False
    assert any("causal_conv1d fallback warning" in f for f in ev_conv_warn["failures"])

    # 3. Half-bound pair with installed_packages=None is rejected
    half_bound = _collect_summary(fla_fast=True, conv_fast=False, emit_fla_warning=False)
    half_bound["fast_stack_status"] = "none"
    half_bound["active_fast_kernels"]["torch_recurrent_gated_delta_rule"] = False
    ev_half = q7.evaluate_dispatch_trace(
        half_bound,
        expected_backend="fast_stack",
        expected_num_linear_attn=24,
        installed_packages=None,
    )
    assert ev_half["passed"] is False
    assert any("DeltaNet fast kernels inactive" in f for f in ev_half["failures"])

    # 4. PEP-503 normalization recognizes hyphenated & underscore package names
    clean_partial = _collect_summary(fla_fast=True, conv_fast=False, emit_fla_warning=False)
    for pkg_map in (
        {"flash-linear-attention": {"installed": True}, "causal-conv1d": {"installed": False}},
        {"fla-core": {"installed": True}, "causal_conv1d": {"installed": False}},
        {"fla_core": {"installed": True}},
    ):
        ev_pep = q7.evaluate_dispatch_trace(
            clean_partial,
            expected_backend="fast_stack",
            expected_num_linear_attn=24,
            installed_packages=pkg_map,
        )
        assert ev_pep["passed"] is True, (pkg_map, ev_pep)

    ev_hyphen_warn = q7.evaluate_dispatch_trace(
        warn_partial,
        expected_backend="fast_stack",
        expected_num_linear_attn=24,
        installed_packages={"flash-linear-attention": {"installed": True}, "causal-conv1d": {"installed": False}},
    )
    assert ev_hyphen_warn["passed"] is False
    assert any("DeltaNet fallback warning" in f for f in ev_hyphen_warn["failures"])

    # 5. Non-empty installed_packages with neither conv nor fla installed fails clearly
    ev_none_inst = q7.evaluate_dispatch_trace(
        clean_partial,
        expected_backend="fast_stack",
        expected_num_linear_attn=24,
        installed_packages={"flash-linear-attention": {"installed": False}, "causal-conv1d": {"installed": False}},
    )
    assert ev_none_inst["passed"] is False
    assert any("neither flash-linear-attention" in f for f in ev_none_inst["failures"])


def test_stage15_pilot_v2_b8_parity_config_matches_q7_report() -> None:
    s14_dir = Path(__file__).resolve().parents[1]
    cfg = json.loads((s14_dir / "configs" / "stage15_pilot_v2.json").read_text(encoding="utf-8"))
    parity_rep = json.loads((s14_dir / "results_stage15" / "b_gt_1_parity_report.json").read_text(encoding="utf-8"))

    p_cfg = cfg["b_gt_1_parity"]
    assert int(p_cfg["authoritative_ebq_batch_size"]) == 1
    assert int(p_cfg["authoritative_qualification_batch_size"]) == 1
    assert int(parity_rep["authoritative_ebq_batch_size"]) == 1
    assert int(parity_rep["authoritative_qualification_batch_size"]) == 1

    for w_name in ("intact", "swap"):
        w_cfg = p_cfg["workloads"][w_name]
        assert int(w_cfg["selected_batch_size"]) == 8
        assert w_cfg["selected_equal_length_buckets"] is True
        assert w_cfg["selected_strategy"] == "equal_len_scored_exact"

    for gpu_key in ("L4", "A100"):
        gpu_blk = parity_rep["by_gpu"][gpu_key]
        assert gpu_blk["selected_backend"] == "fast_stack"
        for mode_name in ("frozen", "prefix_latched"):
            m_blk = gpu_blk["modes"][mode_name]
            for w_name in ("intact", "swap"):
                w_blk = m_blk["workloads"][w_name]
                assert int(w_blk["selected_batch_size"]) == 8
                assert w_blk["selected_equal_length_buckets"] is True
                assert w_blk["selected_strategy"] == "equal_len_scored_exact"
                eq_blk = w_blk["equal_len"]
                assert eq_blk["admitted"] is True
                assert eq_blk["score_agreement_rate"] == 1.0
                assert eq_blk["parse_agreement_rate"] == 1.0

