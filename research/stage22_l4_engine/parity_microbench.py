"""Phase-0 L4 Parity Verification Suite & Checksum Microbenchmark (`parity_microbench.py`).

CLI usage:
    python -B -m research.stage22_l4_engine.parity_microbench --mock --output receipt.json
    python -B -m research.stage22_l4_engine.parity_microbench --device cuda --dtype bfloat16 --output receipt.json
    python -B -m research.stage22_l4_engine.parity_microbench --device cuda --attempt-build-causal-conv1d

Strict fail-closed gates (MASTER_BLUEPRINT Dispute D2/D4, Ruling H6):
- `bypass == 0.0` byte-exact (both `prefix_latched` empty mask and `state=None`).
- FP32 parity: `max|dlogit| <= 1e-4` and `cos >= 0.99999`.
- BF16 parity: `max|dlogit| <= 0.125` (`<= 0.25` when `max(|z_ref|, |z_cand|) > 24.0`), `0/32` argmax flips.
- Train gradient parity: `cos_sim(g_batch, g_serial) >= 0.9999` (right-padded `B=4` vs `4x B=1`).
- `verify_parent_intact == True` across `repeat_interleave(Q, dim=0).contiguous()` forks.
- Peak VRAM `< 19.5 GiB` (accounting for `mamba_ssm_dtype='float32'` -> `49.50 MiB/page`).
- Checksum benchmark: full CPU SHA-256 vs keyed 128-bit SplitMix/AR-mul digest, auto-selecting
  full CPU SHA-256 everywhere if projected `1B-T` total `<= 45.0s`.
"""
from __future__ import annotations

import argparse
import copy
import importlib
import importlib.util
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from typing import Any

import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage20_rcg_rnd.lora_cache_s20 import (
    ModalityGateState,
    build_causal_gate_mask,
    build_mock_host_bundle,
    hash_s20_cache_bytes,
    inject_s20_lora,
    modality_gate_context,
    verify_deceptive_text_native_bypass_s20,
)

from . import (
    S22_L4_BF16_LARGE_LOGIT_THRESH,
    S22_L4_BF16_LARGE_MAX_ABS_LOGIT,
    S22_L4_BF16_MAX_ABS_LOGIT,
    S22_L4_BF16_MAX_ARGMAX_FLIPS,
    S22_L4_BYPASS_MAX_ABS,
    S22_L4_CAUSAL_CONV1D_TIMEOUT_S,
    S22_L4_ENGINE_SPEC_ID,
    S22_L4_FP32_MAX_ABS_LOGIT,
    S22_L4_FP32_MIN_COS,
    S22_L4_FULL_SHA_MAX_SECONDS,
    S22_L4_GDN_PAGE_MIB,
    S22_L4_TRAIN_GRAD_MIN_COS,
    S22_L4_VRAM_LIMIT_GIB,
)
from .l4_accel_primitives import (
    ActiveOnlyQProjLoRA,
    FP32FusedSwiGLULoRA,
    ImmutablePrefixKVCache,
    build_right_padded_batch,
    create_fused_adamw,
    estimate_hybrid_page_memory_mib,
    fast_grad_norm_and_fused_adamw,
    fp32_fused_swiglu_delta,
    frozen_weights_sha256,
    inject_l4_lora,
    keyed_splitmix_digest_128,
    lock_backend_tuple,
)


def _write_json_lf(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)


def _cosine_sim(a: torch.Tensor, b: torch.Tensor) -> float:
    af = a.detach().to(dtype=torch.float64).reshape(-1)
    bf = b.detach().to(dtype=torch.float64).reshape(-1)
    denom = float(torch.linalg.vector_norm(af).item()) * float(torch.linalg.vector_norm(bf).item())
    if denom == 0.0:
        return 1.0 if torch.equal(af, bf) else 0.0
    return float(torch.dot(af, bf).item() / denom)


def _bf16_logit_gate(ref: torch.Tensor, cand: torch.Tensor) -> dict[str, Any]:
    r = ref.detach().to(dtype=torch.float32)
    c = cand.detach().to(dtype=torch.float32)
    abs_diff = (r - c).abs()
    mag = torch.maximum(r.abs(), c.abs())
    tol_mask = torch.where(
        mag > S22_L4_BF16_LARGE_LOGIT_THRESH,
        torch.full_like(abs_diff, S22_L4_BF16_LARGE_MAX_ABS_LOGIT),
        torch.full_like(abs_diff, S22_L4_BF16_MAX_ABS_LOGIT),
    )
    large_mask = mag > S22_L4_BF16_LARGE_LOGIT_THRESH
    normal_mask = ~large_mask
    max_normal = float(abs_diff[normal_mask].max().item()) if bool(normal_mask.any().item()) else 0.0
    max_large = float(abs_diff[large_mask].max().item()) if bool(large_mask.any().item()) else 0.0
    exceeded = int((abs_diff > tol_mask).sum().item())
    return {
        "max_abs_diff": float(abs_diff.max().item()),
        "max_abs_diff_normal": max_normal,
        "max_abs_diff_gt_24": max_large,
        "tol_violations": exceeded,
        "passed": exceeded == 0,
    }


def probe_or_build_causal_conv1d(
    *,
    device: torch.device,
    attempt_build: bool = False,
    timeout_s: float = S22_L4_CAUSAL_CONV1D_TIMEOUT_S,
) -> dict[str, Any]:
    """Check `causal-conv1d` / `fla`, with optional 5-min time-boxed SM 8.9 wheel build & automatic fallback."""
    importlib.invalidate_caches()
    has_conv1d = importlib.util.find_spec("causal_conv1d") is not None
    has_fla = (importlib.util.find_spec("fla") is not None) or (
        importlib.util.find_spec("flash_linear_attention") is not None
    )
    if has_conv1d:
        return {
            "status": "causal_conv1d_available",
            "causal_conv1d_available": True,
            "fla_available": has_fla,
            "fallback_active": False,
            "backend_choice": "causal_conv1d_sm89",
            "build_attempted": False,
            "build_elapsed_s": 0.0,
            "stderr_tail": "",
        }

    if (not attempt_build) or device.type != "cuda" or (not torch.cuda.is_available()):
        fallback = "fla_0.6.2_pytorch_conv" if has_fla else "pytorch_conv_reference"
        return {
            "status": "fallback_no_build_requested",
            "causal_conv1d_available": False,
            "fla_available": has_fla,
            "fallback_active": True,
            "backend_choice": fallback,
            "build_attempted": False,
            "build_elapsed_s": 0.0,
            "stderr_tail": "",
        }

    t0 = time.monotonic()
    env = dict(os.environ)
    env["TORCH_CUDA_ARCH_LIST"] = "8.9"
    env["MAX_JOBS"] = "4"
    env["CAUSAL_CONV1D_FORCE_BUILD"] = "TRUE"

    build_ok = False
    reason = ""
    stderr_tail = ""

    # Step 1: fast wheel-only probe before burning compile time
    wheel_cmd = [
        sys.executable,
        "-m",
        "pip",
        "install",
        "--only-binary=:all:",
        "--no-cache-dir",
        "causal-conv1d",
    ]
    try:
        wproc = subprocess.run(
            wheel_cmd,
            env=env,
            timeout=min(60.0, float(timeout_s)),
            capture_output=True,
            text=True,
            check=False,
        )
        if wproc.returncode == 0:
            build_ok = True
        else:
            stderr_tail = (wproc.stderr or "")[-800:]
    except Exception:
        pass

    # Step 2: source build if wheel unavailable and toolchain is present
    if not build_ok:
        remaining_s = max(1.0, float(timeout_s) - (time.monotonic() - t0))
        if shutil.which("nvcc") is None:
            reason = "nvcc_unavailable"
        else:
            cmd = [
                sys.executable,
                "-m",
                "pip",
                "install",
                "--no-build-isolation",
                "--no-cache-dir",
                "causal-conv1d",
            ]
            try:
                proc = subprocess.run(
                    cmd,
                    env=env,
                    timeout=remaining_s,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                build_ok = proc.returncode == 0
                stderr_tail = (proc.stderr or "")[-800:]
                if not build_ok:
                    reason = f"exit_code={proc.returncode}"
            except subprocess.TimeoutExpired:
                build_ok = False
                reason = f"timeout_after_{float(timeout_s):.1f}s"
            except Exception as exc:
                build_ok = False
                reason = f"exception={type(exc).__name__}"

    elapsed = time.monotonic() - t0
    importlib.invalidate_caches()
    has_conv1d_after = build_ok and (importlib.util.find_spec("causal_conv1d") is not None)
    if has_conv1d_after:
        return {
            "status": "causal_conv1d_built",
            "causal_conv1d_available": True,
            "fla_available": has_fla,
            "fallback_active": False,
            "backend_choice": "causal_conv1d_sm89",
            "build_attempted": True,
            "build_elapsed_s": round(elapsed, 3),
            "stderr_tail": stderr_tail,
        }
    return {
        "status": f"fallback_after_build_failure:{reason}",
        "causal_conv1d_available": False,
        "fla_available": has_fla,
        "fallback_active": True,
        "backend_choice": "fla_0.6.2_pytorch_conv" if has_fla else "pytorch_conv_reference",
        "build_attempted": True,
        "build_elapsed_s": round(elapsed, 3),
        "stderr_tail": stderr_tail,
    }


def _populate_nonzero_lora_b(model: nn.Module, *, seed: int = 777) -> None:
    """Fill `lora_B` with small non-zero values so parity checks test active LoRA paths, not 0*x."""
    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    with torch.no_grad():
        for name, p in sorted(model.named_parameters(), key=lambda x: x[0]):
            if name.endswith(".lora_B"):
                vals = torch.empty(p.shape, dtype=torch.float32).normal_(mean=0.0, std=0.02, generator=gen)
                p.copy_(vals.to(device=p.device, dtype=p.dtype))


def _sync_active_to_dense_lora_b(active_model: nn.Module, dense_model: nn.Module) -> None:
    """Copy exact active `lora_A` and expanded `lora_B` weights into dense reference model."""
    active_mods = {n: m for n, m in active_model.named_modules()}
    with torch.no_grad():
        for name, d_mod in dense_model.named_modules():
            if hasattr(d_mod, "lora_A") and hasattr(d_mod, "lora_B"):
                a_mod = active_mods[name]
                d_mod.lora_A.copy_(a_mod.lora_A.to(device=d_mod.lora_A.device, dtype=d_mod.lora_A.dtype))
                if isinstance(a_mod, ActiveOnlyQProjLoRA):
                    expanded = a_mod.export_dense_lora_B()
                    d_mod.lora_B.copy_(expanded.to(device=d_mod.lora_B.device, dtype=d_mod.lora_B.dtype))
                else:
                    d_mod.lora_B.copy_(a_mod.lora_B.to(device=d_mod.lora_B.device, dtype=d_mod.lora_B.dtype))


def _build_mock_pair(
    *,
    dtype: torch.dtype,
    device: torch.device,
    hidden_size: int = 64,
    num_layers: int = 2,
    rank: int = 8,
    seed: int = 22100,
) -> tuple[nn.Module, nn.Module, Any, dict[str, Any]]:
    bundle_active = build_mock_host_bundle(hidden_size=hidden_size, num_layers=num_layers, dtype=dtype, seed=seed)
    model_dense = copy.deepcopy(bundle_active.model).to(device=device, dtype=dtype)
    model_active = bundle_active.model.to(device=device, dtype=dtype)
    for p in model_active.parameters():
        p.requires_grad_(False)
    for p in model_dense.parameters():
        p.requires_grad_(False)

    info_act = inject_l4_lora(
        model_active,
        init_seed=seed + 10,
        rank=rank,
        compact_q_only=True,
        isolate_q_gate=False,
        use_rslora=True,
        rslora_numerator=4.0,
    )
    inject_s20_lora(
        model_dense,
        init_seed=seed + 10,
        rank=rank,
        alpha=4.0 * math.sqrt(float(rank)),  # Match rsLoRA 4/sqrt(r) in dense reference
        isolate_q_gate=True,
    )
    _populate_nonzero_lora_b(model_active, seed=seed + 99)
    _sync_active_to_dense_lora_b(model_active, model_dense)
    return model_active, model_dense, bundle_active.tokenizer, info_act


@torch.no_grad()
def _forward_with_prefix_and_suffix(
    model: nn.Module,
    input_ids_list: list[list[int]],
    *,
    prefix_ids: list[int],
    device: torch.device,
    dtype: torch.dtype,
    use_prefix_cache: bool,
    gate_mode: str = "prefix_latched",
) -> tuple[torch.Tensor, bool]:
    embed = model.get_input_embeddings()
    p_len = len(prefix_ids)
    if use_prefix_cache:
        p_t = torch.tensor([prefix_ids], dtype=torch.long, device=device)
        p_emb = embed(p_t).to(dtype=dtype)
        p_mask = torch.ones((1, p_len), dtype=torch.long, device=device)
        p_pos = torch.arange(p_len, dtype=torch.long, device=device).unsqueeze(0)
        sig_m = torch.zeros((1, p_len), dtype=torch.bool, device=device)
        sig_m[:, max(1, p_len - 4) :] = True
        g_p, latched_p = build_causal_gate_mask(gate_mode, batch_size=1, seq_len=p_len, signal_token_mask=sig_m, device=device)
        with modality_gate_context(g_p):
            p_out = model(inputs_embeds=p_emb, attention_mask=p_mask, position_ids=p_pos, use_cache=True, return_dict=True)
        imm = ImmutablePrefixKVCache(
            p_out.past_key_values,
            prefix_seq_len=p_len,
            gate_latched=bool(latched_p[0].item()),
            use_full_sha256=True,
        )
        batch = build_right_padded_batch(
            input_ids_list,
            pad_token_id=0,
            padding_side="right",
            is_hybrid_gdn=True,
            position_offset=p_len,
            device=device,
        )
        bsz, s_max = batch.input_ids.shape  # type: ignore[union-attr]
        total_mask = torch.cat([torch.ones((bsz, p_len), dtype=torch.long, device=device), batch.attention_mask], dim=1)
        g_s, _ = build_causal_gate_mask(
            gate_mode,
            batch_size=bsz,
            seq_len=s_max,
            signal_token_mask=torch.zeros((bsz, s_max), dtype=torch.bool, device=device),
            prev_latched=torch.full((bsz,), bool(latched_p[0].item()), dtype=torch.bool, device=device),
            device=device,
        )
        with imm.guarded_fork(bsz, use_full_sha256=True) as child_cache:
            with modality_gate_context(g_s):
                out = model(
                    inputs_embeds=embed(batch.input_ids).to(dtype=dtype),
                    attention_mask=total_mask,
                    position_ids=batch.position_ids,
                    past_key_values=child_cache,
                    use_cache=True,
                    return_dict=True,
                )
        logits_last = batch.gather_last_hidden(out.logits)
        return logits_last, imm.verify_intact(use_full_sha256=True)

    full_seqs = [prefix_ids + seq for seq in input_ids_list]
    batch_full = build_right_padded_batch(
        full_seqs,
        pad_token_id=0,
        padding_side="right",
        is_hybrid_gdn=True,
        position_offset=0,
        device=device,
    )
    bsz, l_max = batch_full.input_ids.shape  # type: ignore[union-attr]
    sig_mask = torch.zeros((bsz, l_max), dtype=torch.bool, device=device)
    sig_mask[:, max(1, p_len - 4) : p_len] = True
    g_f, _ = build_causal_gate_mask(gate_mode, batch_size=bsz, seq_len=l_max, signal_token_mask=sig_mask, device=device)
    with modality_gate_context(g_f):
        out = model(
            inputs_embeds=embed(batch_full.input_ids).to(dtype=dtype),
            attention_mask=batch_full.attention_mask,
            position_ids=batch_full.position_ids,
            use_cache=False,
            return_dict=True,
        )
    return batch_full.gather_last_hidden(out.logits), True


def _check_train_grad_parity(
    model: nn.Module,
    seqs: list[list[int]],
    targets: list[int],
    *,
    prefix_len: int,
    device: torch.device,
    dtype: torch.dtype,
) -> dict[str, Any]:
    params = [p for p in model.parameters() if p.requires_grad]
    embed = model.get_input_embeddings()

    # Serial B=1 reference accumulation
    for p in params:
        p.grad = None
    bsz = len(seqs)
    serial_loss_sum = 0.0
    for seq, tgt in zip(seqs, targets):
        t_ids = torch.tensor([seq], dtype=torch.long, device=device)
        s_len = t_ids.shape[1]
        sig_m = torch.zeros((1, s_len), dtype=torch.bool, device=device)
        sig_m[:, max(1, prefix_len - 4) : prefix_len] = True
        g_s, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=s_len, signal_token_mask=sig_m, device=device)
        with modality_gate_context(g_s):
            out = model(
                inputs_embeds=embed(t_ids).to(dtype=dtype),
                attention_mask=torch.ones((1, s_len), dtype=torch.long, device=device),
                position_ids=torch.arange(s_len, dtype=torch.long, device=device).unsqueeze(0),
                use_cache=False,
                return_dict=True,
            )
        logits_last = out.logits[0, -1, :].to(dtype=torch.float32)
        loss = F.cross_entropy(logits_last.unsqueeze(0), torch.tensor([tgt], dtype=torch.long, device=device)) / float(bsz)
        serial_loss_sum += float(loss.detach().item())
        loss.backward()
    g_serial = torch.cat([p.grad.detach().float().reshape(-1) for p in params if p.grad is not None])

    # Right-padded B=4 micro-batch
    for p in params:
        p.grad = None
    batch = build_right_padded_batch(seqs, pad_token_id=0, padding_side="right", is_hybrid_gdn=True, device=device)
    l_max = batch.input_ids.shape[1]  # type: ignore[union-attr]
    sig_mb = torch.zeros((bsz, l_max), dtype=torch.bool, device=device)
    sig_mb[:, max(1, prefix_len - 4) : prefix_len] = True
    g_b, _ = build_causal_gate_mask("prefix_latched", batch_size=bsz, seq_len=l_max, signal_token_mask=sig_mb, device=device)
    with modality_gate_context(g_b):
        out_b = model(
            inputs_embeds=embed(batch.input_ids).to(dtype=dtype),
            attention_mask=batch.attention_mask,
            position_ids=batch.position_ids,
            use_cache=False,
            return_dict=True,
        )
    logits_b = batch.gather_last_hidden(out_b.logits).to(dtype=torch.float32)
    loss_b = F.cross_entropy(logits_b, torch.tensor(targets, dtype=torch.long, device=device))
    batch_loss = float(loss_b.detach().item())
    loss_b.backward()
    g_batch = torch.cat([p.grad.detach().float().reshape(-1) for p in params if p.grad is not None])

    cos = _cosine_sim(g_batch, g_serial)
    opt, fused_ok = create_fused_adamw(params, lr=2e-4, betas=(0.9, 0.98), weight_decay=0.01)
    step_info = fast_grad_norm_and_fused_adamw(params, opt, max_grad_norm=1.0, apply_step=True, zero_grad=True)

    return {
        "serial_loss": serial_loss_sum,
        "batch_loss": batch_loss,
        "abs_loss_diff": abs(batch_loss - serial_loss_sum),
        "grad_cos_sim": cos,
        "min_required_cos": S22_L4_TRAIN_GRAD_MIN_COS,
        "fused_adamw_enabled": fused_ok,
        "optimizer_step_info": step_info,
        "passed": bool(cos >= S22_L4_TRAIN_GRAD_MIN_COS and not step_info["nonfinite_grad"] and step_info["step_applied"]),
    }


def _check_fp32_swiglu_preservation(*, device: torch.device) -> dict[str, Any]:
    g0 = torch.tensor([1.0, -1.0, 2.0, 0.75], dtype=torch.bfloat16, device=device)
    u0 = torch.tensor([1.0, 1.0, -0.5, 1.25], dtype=torch.bfloat16, device=device)
    dg = torch.tensor([1e-3, 1e-3, 1e-3, 1e-3], dtype=torch.float32, device=device)
    du = torch.tensor([1e-3, -1e-3, 1e-3, 1e-3], dtype=torch.float32, device=device)

    naive_bf16 = F.silu((g0 + dg.to(torch.bfloat16))) * (u0 + du.to(torch.bfloat16)) - F.silu(g0) * u0
    fused_bf16 = fp32_fused_swiglu_delta(g0, u0, dg, du, out_dtype=torch.bfloat16)
    exact_fp32 = fp32_fused_swiglu_delta(g0, u0, dg, du, out_dtype=torch.float32)

    naive_zero_frac = float((naive_bf16 == 0.0).float().mean().item())
    fused_zero_frac = float((fused_bf16 == 0.0).float().mean().item())
    rel_err = float(((fused_bf16.float() - exact_fp32).abs() / exact_fp32.abs().clamp_min(1e-9)).max().item())

    # Module-level bypass == 0.0 check on FP32FusedSwiGLULoRA
    torch.manual_seed(22301)
    gp = nn.Linear(16, 32, bias=False).to(device=device, dtype=torch.bfloat16)
    up = nn.Linear(16, 32, bias=False).to(device=device, dtype=torch.bfloat16)
    dp = nn.Linear(32, 16, bias=False).to(device=device, dtype=torch.bfloat16)
    swiglu = FP32FusedSwiGLULoRA(gp, up, down_proj=dp, rank=4, seed=22301)
    with torch.no_grad():
        swiglu.lora_B_g.normal_(std=0.05)
        swiglu.lora_B_u.normal_(std=0.05)
    x = torch.randn((2, 5, 16), device=device, dtype=torch.bfloat16)
    ref_bypass = dp(F.silu(gp(x)) * up(x))
    with modality_gate_context(ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)):
        got_bypass = swiglu(x)
    bypass_diff = float((got_bypass.float() - ref_bypass.float()).abs().max().item())

    return {
        "naive_bf16_zero_frac": naive_zero_frac,
        "fused_bf16_zero_frac": fused_zero_frac,
        "fused_vs_fp32_max_rel_err": rel_err,
        "module_bypass_max_abs": bypass_diff,
        "passed": bool(fused_zero_frac == 0.0 and rel_err < 0.02 and bypass_diff == 0.0),
    }


def benchmark_checksums(
    *,
    device: torch.device,
    page_mib_sample: float = 4.0,
    repeats: int = 3,
    projected_unique_tables_1bt: int = 400,
    full_page_mib_1bt: float = S22_L4_GDN_PAGE_MIB,
    auto_sha_threshold_s: float = S22_L4_FULL_SHA_MAX_SECONDS,
) -> dict[str, Any]:
    """Benchmark full CPU SHA-256 vs keyed 128-bit SplitMix/AR-mul digest; auto-select per Dispute D2."""
    n_bytes = int(round(float(page_mib_sample) * 1024.0 * 1024.0))
    n_floats = max(8, n_bytes // 4)
    sample = torch.linspace(-1.0, 1.0, steps=n_floats, dtype=torch.float32, device=device)

    # Warmup
    _ = hash_s20_cache_bytes([sample])
    _ = keyed_splitmix_digest_128(sample, 0x123456789ABCDEF0, 0xFEDCBA9876543210)
    if device.type == "cuda" and torch.cuda.is_available():
        torch.cuda.synchronize(device)

    t0 = time.perf_counter()
    for _ in range(int(repeats)):
        sha_hex = hash_s20_cache_bytes([sample])
    if device.type == "cuda" and torch.cuda.is_available():
        torch.cuda.synchronize(device)
    sha_ms_sample = ((time.perf_counter() - t0) * 1000.0) / float(repeats)

    t1 = time.perf_counter()
    for _ in range(int(repeats)):
        sm_hex = keyed_splitmix_digest_128(sample, 0x123456789ABCDEF0, 0xFEDCBA9876543210)
    if device.type == "cuda" and torch.cuda.is_available():
        torch.cuda.synchronize(device)
    sm_ms_sample = ((time.perf_counter() - t1) * 1000.0) / float(repeats)

    scale = float(full_page_mib_1bt) / float(page_mib_sample)
    proj_sha_1bt_s = (sha_ms_sample * scale * float(projected_unique_tables_1bt)) / 1000.0
    proj_sm_1bt_s = (sm_ms_sample * scale * float(projected_unique_tables_1bt)) / 1000.0
    use_full_sha_everywhere = proj_sha_1bt_s <= float(auto_sha_threshold_s)

    return {
        "sample_mib": float(page_mib_sample),
        "full_page_mib_1bt": float(full_page_mib_1bt),
        "projected_unique_tables_1bt": int(projected_unique_tables_1bt),
        "cpu_sha256_ms_per_sample": round(sha_ms_sample, 3),
        "splitmix128_ms_per_sample": round(sm_ms_sample, 3),
        "projected_cpu_sha256_1bt_s": round(proj_sha_1bt_s, 3),
        "projected_splitmix128_1bt_s": round(proj_sm_1bt_s, 3),
        "auto_sha_threshold_s": float(auto_sha_threshold_s),
        "selected_inner_loop_digest": (
            "full_cpu_sha256" if use_full_sha_everywhere else "keyed_splitmix_digest_128"
        ),
        "boundary_digest": "full_cpu_sha256",
        "sample_sha256_prefix": sha_hex[:16],
        "sample_splitmix128_hex": sm_hex,
    }


def _init_and_reset_cuda_peak_memory(dev: torch.device) -> int | None:
    """Initialize CUDA allocator on an explicitly resolved device index before resetting peak stats."""
    if dev.type != "cuda" or not torch.cuda.is_available():
        return None
    torch.cuda.init()
    cuda_idx = int(dev.index) if dev.index is not None else int(torch.cuda.current_device())
    torch.cuda.set_device(cuda_idx)
    _init_t = torch.empty(1, device=torch.device("cuda", cuda_idx))
    del _init_t
    torch.cuda.reset_peak_memory_stats(cuda_idx)
    return cuda_idx


@torch.no_grad()
def _probe_live_bundle_cache_fork(live_bundle: Any) -> dict[str, Any]:
    """Exercise `ImmutablePrefixKVCache` fork & immutability on a real loaded host bundle (F2)."""
    model = live_bundle.model
    tok = live_bundle.tokenizer
    dev = live_bundle.device
    dt = live_bundle.dtype
    embed = model.get_input_embeddings()
    p_ids = tok.encode("System prefix live cache probe", add_special_tokens=False) or [1, 2, 3, 4]
    p_len = len(p_ids)
    p_t = torch.tensor([p_ids], dtype=torch.long, device=dev)
    p_emb = embed(p_t).to(dtype=dt)
    p_mask = torch.ones((1, p_len), dtype=torch.long, device=dev)
    p_pos = torch.arange(p_len, dtype=torch.long, device=dev).unsqueeze(0)
    with modality_gate_context(ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)):
        out = model(
            inputs_embeds=p_emb,
            attention_mask=p_mask,
            position_ids=p_pos,
            use_cache=True,
            return_dict=True,
        )
    raw_cache = getattr(out, "past_key_values", None)
    if raw_cache is None:
        raw_cache = getattr(out, "cache", None)
    text_cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
    imm = ImmutablePrefixKVCache(
        raw_cache,
        prefix_seq_len=p_len,
        text_config=text_cfg,
        use_full_sha256=True,
    )
    with imm.guarded_fork(1, use_full_sha256=True) as fork1:
        _ = fork1
    with imm.guarded_fork(2, use_full_sha256=True) as fork2:
        _ = fork2
    intact = imm.verify_intact(use_full_sha256=True)
    return {
        "executed": True,
        "prefix_seq_len": int(p_len),
        "actual_cache_mib": round(float(imm.actual_cache_mib), 4),
        "parent_intact": bool(intact),
        "passed": bool(intact),
    }


def run_phase0_parity_suite(
    *,
    device: str = "cpu",
    dtype_str: str = "bfloat16",
    mock: bool = True,
    attempt_build_causal_conv1d: bool = False,
    checksum_sample_mib: float = 4.0,
    live_bundle: Any | None = None,
    page_seq_len: int = 539,
) -> dict[str, Any]:
    """Run the full Phase-0 parity verification suite and return a strictly finite JSON receipt.

    F4 invariant: `probe_or_build_causal_conv1d` runs strictly BEFORE `lock_backend_tuple(dev)`
    so any newly built `causal_conv1d` wheel is captured in both `backend_tuple_sha256` and
    `compute_abi_sha256`.
    """
    if mock and str(device).startswith("cuda"):
        raise ValueError("--mock is strictly CPU-only and forbidden with CUDA")

    dev = torch.device(device)
    # F4: probe/build causal_conv1d FIRST, then invalidate import caches and lock backend_tuple!
    conv_probe = probe_or_build_causal_conv1d(
        device=dev,
        attempt_build=attempt_build_causal_conv1d,
    )
    importlib.invalidate_caches()
    backend = lock_backend_tuple(dev)
    compute_abi = backend.compute_abi_dict(dtype=dtype_str)
    compute_abi_sha = backend.compute_abi_sha256(dtype=dtype_str)
    cuda_idx = _init_and_reset_cuda_peak_memory(dev)

    # 1. Exact bypass == 0.0 (pre-LoRA vs post-LoRA ActiveOnlyQProjLoRA)
    ref_bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32, seed=22100)
    ref_model = ref_bundle.model.to(device=dev)
    tok = ref_bundle.tokenizer
    frozen_sha_start = frozen_weights_sha256(ref_model)
    ref_snaps = verify_deceptive_text_native_bypass_s20(ref_model, tok, device=dev)["snapshots"]
    inject_l4_lora(ref_model, init_seed=22110, rank=8, compact_q_only=True, isolate_q_gate=False, use_rslora=True)
    _populate_nonzero_lora_b(ref_model, seed=22199)
    bypass_res = verify_deceptive_text_native_bypass_s20(ref_model, tok, device=dev, ref_snapshots=ref_snaps)
    frozen_sha_end = frozen_weights_sha256(ref_model)
    frozen_sha_ok = frozen_sha_start == frozen_sha_end

    # 2. FP32 parity: ActiveOnlyQProjLoRA + S_sys fork + right-padded B=4 vs dense serial uncached
    m_act_f32, m_den_f32, _, info_act = _build_mock_pair(dtype=torch.float32, device=dev, hidden_size=64, num_layers=2, rank=8)
    prefix_ids = tok.encode("System prefix signal 10 20 30 40", add_special_tokens=False)
    suffix_batch = [
        tok.encode("Q0?", add_special_tokens=False),
        tok.encode("Q1 query longer?", add_special_tokens=False),
        tok.encode("Q2?", add_special_tokens=False),
        tok.encode("Q3 medium prompt?", add_special_tokens=False),
    ]
    logits_act_f32, intact_f32 = _forward_with_prefix_and_suffix(
        m_act_f32, suffix_batch, prefix_ids=prefix_ids, device=dev, dtype=torch.float32, use_prefix_cache=True
    )
    logits_den_f32, _ = _forward_with_prefix_and_suffix(
        m_den_f32, suffix_batch, prefix_ids=prefix_ids, device=dev, dtype=torch.float32, use_prefix_cache=False
    )
    fp32_max_abs = float((logits_act_f32 - logits_den_f32).abs().max().item())
    fp32_cos = _cosine_sim(logits_act_f32, logits_den_f32)
    fp32_ok = bool(
        fp32_max_abs <= S22_L4_FP32_MAX_ABS_LOGIT
        and fp32_cos >= S22_L4_FP32_MIN_COS
        and intact_f32
    )

    # 3. BF16 parity across 32 deterministic probes (0/32 argmax flips)
    m_act_bf16, m_den_bf16, _, _ = _build_mock_pair(dtype=torch.bfloat16, device=dev, hidden_size=64, num_layers=2, rank=8)
    probes = [tok.encode(f"Probe {i} opt A B C D?", add_special_tokens=False) for i in range(32)]
    logits_act_bf16_list: list[torch.Tensor] = []
    logits_den_bf16_list: list[torch.Tensor] = []
    for start in range(0, 32, 8):
        chunk = probes[start : start + 8]
        la, intact_b = _forward_with_prefix_and_suffix(
            m_act_bf16, chunk, prefix_ids=prefix_ids, device=dev, dtype=torch.bfloat16, use_prefix_cache=True
        )
        ld, _ = _forward_with_prefix_and_suffix(
            m_den_bf16, chunk, prefix_ids=prefix_ids, device=dev, dtype=torch.bfloat16, use_prefix_cache=False
        )
        intact_f32 = intact_f32 and intact_b
        logits_act_bf16_list.append(la)
        logits_den_bf16_list.append(ld)
    logits_act_bf16 = torch.cat(logits_act_bf16_list, dim=0)
    logits_den_bf16 = torch.cat(logits_den_bf16_list, dim=0)
    bf16_tol = _bf16_logit_gate(logits_den_bf16, logits_act_bf16)
    argmax_flips = int((logits_act_bf16.argmax(dim=-1) != logits_den_bf16.argmax(dim=-1)).sum().item())
    bf16_ok = bool(bf16_tol["passed"] and argmax_flips <= S22_L4_BF16_MAX_ARGMAX_FLIPS)

    # 4. Train gradient parity (right-padded B=4 vs 4x serial B=1)
    train_seqs = [prefix_ids + s for s in suffix_batch]
    train_targets = [16 + ord("A"), 16 + ord("B"), 16 + ord("C"), 16 + ord("D")]
    grad_parity = _check_train_grad_parity(
        m_act_f32, train_seqs, train_targets, prefix_len=len(prefix_ids), device=dev, dtype=torch.float32
    )

    # 5. FP32-fused SwiGLU preservation & clean bypass check
    swiglu_check = _check_fp32_swiglu_preservation(device=dev)

    # 6. Parent cache mutation negative self-check
    mutation_caught = False
    mock_parent = ImmutablePrefixKVCache(
        [(torch.randn(1, 2, 4, 8, device=dev), torch.randn(1, 2, 4, 8, device=dev))],
        prefix_seq_len=4,
    )
    mock_parent.verify_intact()
    with torch.no_grad():
        mock_parent._cache[0][0][0, 0, 0, 0] += 1.0  # Intentional test tamper
    try:
        mock_parent.verify_intact()
    except RuntimeError:
        mutation_caught = True

    # 6b. Optional live-bundle DynamicCache fork check (F2)
    if live_bundle is not None:
        live_cache_probe = _probe_live_bundle_cache_fork(live_bundle)
    else:
        live_cache_probe = {
            "executed": False,
            "prefix_seq_len": None,
            "actual_cache_mib": None,
            "parent_intact": None,
            "passed": True,
        }

    # 7. VRAM budget check (< 19.5 GiB, accounting for exact 49.50 + L / 32.0 MiB/page FP32 GDN + 4-head KV)
    page_mem = estimate_hybrid_page_memory_mib(mamba_ssm_dtype="float32", seq_len=int(page_seq_len))
    ref_pages_mib = {
        "L187": float(estimate_hybrid_page_memory_mib(mamba_ssm_dtype="float32", seq_len=187)["total_page_mib"]),
        "L250": float(estimate_hybrid_page_memory_mib(mamba_ssm_dtype="float32", seq_len=250)["total_page_mib"]),
        "L539": float(estimate_hybrid_page_memory_mib(mamba_ssm_dtype="float32", seq_len=539)["total_page_mib"]),
    }
    peak_vram_gib = (
        float(torch.cuda.max_memory_allocated(cuda_idx)) / float(1024 ** 3)
        if (cuda_idx is not None and torch.cuda.is_available())
        else 0.0
    )
    # Analytical peak estimate for L4 LRU=32 + fork=4 + 8 GiB BF16 weights + 6.5 GiB activations
    projected_l4_vram_gib = 8.0 + 6.5 + (page_mem["total_page_mib"] * (32 + 4)) / 1024.0
    vram_ok = bool(peak_vram_gib < S22_L4_VRAM_LIMIT_GIB and projected_l4_vram_gib < S22_L4_VRAM_LIMIT_GIB)

    # 8. Checksum microbenchmark (auto-select full CPU SHA-256 if projected 1B-T <= 45s)
    checksum_bench = benchmark_checksums(device=dev, page_mib_sample=checksum_sample_mib)

    all_passed = bool(
        bypass_res["passed"]
        and bypass_res["max_abs_diff"] == S22_L4_BYPASS_MAX_ABS
        and frozen_sha_ok
        and fp32_ok
        and bf16_ok
        and grad_parity["passed"]
        and swiglu_check["passed"]
        and intact_f32
        and mutation_caught
        and live_cache_probe["passed"]
        and vram_ok
    )

    return {
        "spec_id": S22_L4_ENGINE_SPEC_ID,
        "mode": "mock_cpu" if mock else f"live_{dev.type}_{dtype_str}",
        "backend_tuple": backend.to_dict(),
        "backend_tuple_sha256": backend.digest_sha256(),
        "compute_abi": compute_abi,
        "compute_abi_sha256": compute_abi_sha,
        "backend_tuple_locked_post_conv1d_probe": True,
        "causal_conv1d_probe": conv_probe,
        "active_qproj_info": {
            "q_proj_mode": info_act["q_proj_mode"],
            "q_gate_mode": info_act["q_gate_mode"],
            "scaling": info_act["scaling"],
            "saved_dead_params": info_act["saved_dead_params"],
            "saved_weight_plus_adam_mib": info_act["saved_weight_plus_adam_mib"],
        },
        "bypass_check": {
            "max_abs_diff": float(bypass_res["max_abs_diff"]),
            "passed": bool(bypass_res["passed"] and bypass_res["max_abs_diff"] == 0.0),
        },
        "frozen_weights_audit": {
            "sha256_start": frozen_sha_start,
            "sha256_end": frozen_sha_end,
            "intact": frozen_sha_ok,
        },
        "fp32_parity": {
            "max_abs_dlogit": fp32_max_abs,
            "cosine_sim": fp32_cos,
            "max_allowed_dlogit": S22_L4_FP32_MAX_ABS_LOGIT,
            "min_required_cos": S22_L4_FP32_MIN_COS,
            "passed": fp32_ok,
        },
        "bf16_parity": {
            "n_probes": 32,
            "argmax_flips": argmax_flips,
            "max_allowed_flips": S22_L4_BF16_MAX_ARGMAX_FLIPS,
            **bf16_tol,
            "passed": bf16_ok,
        },
        "train_grad_parity": grad_parity,
        "fp32_swiglu_check": swiglu_check,
        "cache_integrity": {
            "verify_parent_intact": bool(intact_f32),
            "tamper_detection_self_test": bool(mutation_caught),
            "live_cache_probe": live_cache_probe,
            "passed": bool(intact_f32 and mutation_caught and live_cache_probe["passed"]),
        },
        "vram_budget": {
            "device_peak_gib": round(peak_vram_gib, 4),
            "projected_l4_lru32_fork4_gib": round(projected_l4_vram_gib, 4),
            "limit_gib": S22_L4_VRAM_LIMIT_GIB,
            "page_accounting": page_mem,
            "reference_pages_mib": ref_pages_mib,
            "passed": vram_ok,
        },
        "checksum_benchmark": checksum_bench,
        "passed": all_passed,
    }


def _parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Stage 22 M14 Phase-0 L4 Parity Microbenchmark")
    p.add_argument("--mock", action="store_true", help="Run fast CPU mock parity suite")
    p.add_argument("--device", default="cpu", help="Target torch device (cpu or cuda)")
    p.add_argument("--dtype", default="bfloat16", choices=("bfloat16", "float32"))
    p.add_argument("--attempt-build-causal-conv1d", action="store_true")
    p.add_argument("--checksum-sample-mib", type=float, default=4.0)
    p.add_argument("--output", type=Path, default=None, help="Optional JSON receipt output path")
    return p.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = _parse_args(argv)
    if args.mock:
        torch.set_num_threads(1)
    receipt = run_phase0_parity_suite(
        device=args.device,
        dtype_str=args.dtype,
        mock=bool(args.mock),
        attempt_build_causal_conv1d=bool(args.attempt_build_causal_conv1d),
        checksum_sample_mib=float(args.checksum_sample_mib),
    )
    if args.output is not None:
        _write_json_lf(args.output, receipt)
    print(json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False))
    return 0 if receipt["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
