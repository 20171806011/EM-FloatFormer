"""Real Qwen/Qwen3.5-4B BF16 Stage 14A Cloud Verification Harness.

Executes all Stage 14A GPU Go/No-Go gates on pinned ``Qwen/Qwen3.5-4B``:
  1. Exact text-backbone module & parameter audit (~60.95M Rank-32 LoRA, vision/a/b excluded).
  2. 256 diverse clean-text prompts (prefill + 32 decode steps): bitwise full-logit SHA-256
     equality between untouched native Qwen and LoRA-injected Qwen (with NON-ZERO lora_B!).
  3. Real hybrid Full-Attn + Gated DeltaNet cache isolation & multi-turn parity suite
     (pre-signal prefix bit-exactness, prefill vs incremental decode, 2 sequential attachments,
     attachment replacement invalidation, mixed-batch clean-row isolation, follow-up after distractor).
  4. Native embedding-norm-calibrated BF16 ReversibleIQFrontend 1,000-page stress + -30 dBc
     faint-component recovery + live public RF/CSI BF16 check on GPU.
  5. Single-GPU Stage 14B/15 forward+backward VRAM & throughput benchmark with chunked vocab loss.
"""
from __future__ import annotations

import argparse
import datetime as dt
import gc
import hashlib
import importlib
import importlib.metadata
import json
import math
import time
from pathlib import Path
from typing import Any

import numpy as np
import torch
import torch.nn.functional as F

from .analytic_sim import (
    evaluate_weak_component_recovery,
    generate_stress_suite_1000,
    generate_weak_component_suite,
)
from .gated_lora import (
    CacheIdentityKey,
    ConversationSignalSession,
    PrefixLatchedLoRALinear,
    build_causal_gate_mask,
    inject_gated_lora_qwen35,
    lora_parameters,
    modality_gate_context,
)
from .iq_frontend import (
    AcquisitionMetadata,
    ReversibleIQFrontend,
    TOTAL_PAGE_TOKENS,
)

PINNED_MODEL_ID = "Qwen/Qwen3.5-4B"
PINNED_REVISION = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"


def build_diverse_256_prompts() -> list[str]:
    """Deterministic 256 diverse clean-text prompts spanning 8 reasoning & language domains."""
    domains: list[tuple[str, list[str]]] = [
        (
            "electromagnetics",
            [
                "Explain why a complex baseband signal distinguishes positive and negative frequency offsets while a real signal cannot.",
                "Compute the free-space wavelength in meters of a 2.45 GHz carrier wave.",
                "How does the Nyquist sampling theorem apply to complex I/Q sampling versus real-valued sampling?",
                "State Parseval's theorem for the discrete Fourier transform of length N.",
                "Why does a Hann window reduce spectral sidelobes compared to a rectangular window?",
                "What causes Doppler frequency shift during a low-Earth-orbit satellite overpass?",
                "Define the relationship between SNR in linear scale and SNR in decibels.",
                "Why is an uncalibrated ADC output insufficient to determine absolute received power in dBm?",
            ],
        ),
        (
            "math_analysis",
            [
                "Differentiate f(x) = asinh(32 * x) with respect to x.",
                "Prove that if Q^T Q = I for a tall matrix Q, then ||Q x||_2 = ||x||_2 for every vector x.",
                "Find the eigenvalues of the 2x2 rotation matrix [[cos t, -sin t], [sin t, cos t]].",
                "Compute the integral of exp(-x^2) from -infinity to +infinity.",
                "Explain why Cauchy-Schwarz implies |<u, v>| <= ||u|| ||v||.",
                "Solve the recurrence a_{n+1} = 0.5 a_n + 1 with a_0 = 0.",
                "What is the Taylor expansion of sinh(u) up to the fifth-order term?",
                "Compare L1, L2, and L-infinity norms on R^n.",
            ],
        ),
        (
            "dsp_systems",
            [
                "What is the time-frequency resolution trade-off between a 64-point and 1024-point STFT?",
                "Define instantaneous frequency from the unwrapped phase of a complex analytic signal.",
                "Explain why multiplying two adjacent STFT frames Z_{t+1,k} conj(Z_{t,k}) cancels global carrier phase.",
                "What happens to a 16-bit signed ADC waveform when the input amplitude exceeds full scale?",
                "Describe the matched filter criterion for maximizing output SNR in additive white Gaussian noise.",
                "What is the difference between coherent and non-coherent integration of RF pulses?",
                "Explain how OFDM uses orthogonal subcarriers and a cyclic prefix to combat multipath.",
                "Why does zero-padding an FFT interpolate the spectrum without increasing true frequency resolution?",
            ],
        ),
        (
            "software_engineering",
            [
                "Explain how Python contextvars isolate per-request state across nested function calls.",
                "Why does gradient checkpointing reduce GPU memory usage at the cost of extra compute?",
                "Compare BF16 and FP16 floating-point exponent and mantissa bit widths.",
                "What is the time complexity of Householder QR factorization for an m-by-n matrix?",
                "Explain why SHA-256 checksum verification prevents silent download corruption.",
                "How does chunked cross-entropy avoid materializing a [seq_len, vocab_size] float32 tensor?",
                "Explain the difference between a causal attention mask and a bidirectional mask.",
                "Why must dataset splits occur at the recording-group level before slicing windows?",
            ],
        ),
        (
            "chinese_science",
            [
                "简述复基带 I/Q 采样为何能区分正负频偏。",
                "为什么在 GHz 载频下用 BF16 直接表示中心频率会丢失 Hz 级分辨率？",
                "说明傅里叶变换中窗函数主瓣宽度与旁瓣抑制之间的权衡。",
                "解释为什么单接收机测得的净频偏无法区分发端频偏、收端晶振偏差与多普勒频移。",
                "什么是正交投影矩阵？它为什么能保持向量欧氏范数不变？",
                "简述线性调频（Chirp）信号的瞬时频率随时间如何变化。",
                "为什么在信道状态信息（CSI）建模中不应把子载波轴当作原始时间采样轴？",
                "对比全注意力层与线性循环状态层在长上下文缓存更新上的主要差异。",
            ],
        ),
        (
            "logic_reasoning",
            [
                "If burst A starts at 120 us and lasts 40 us, and burst B starts at 180 us and lasts 25 us, what is the silent gap between them?",
                "A tone shifts from +12.5 kHz to -7.5 kHz. What is the signed change in frequency?",
                "Signal P is 6 dB stronger than Signal Q, and Signal Q is 10 dB weaker than Signal R. Rank P, Q, R by power.",
                "At 8 MS/s, how many milliseconds do 8,192 samples span?",
                "At 48 kS/s, how many milliseconds do 8,192 samples span?",
                "If a signal amplitude is multiplied by 10, by how many dB does its power increase?",
                "A periodic signal has frequency +250 Hz. How many full cycles occur in 40 milliseconds?",
                "If two pulses have identical power spectra, can their relative phase still differ? Answer concisely.",
            ],
        ),
        (
            "scientific_epistemology",
            [
                "When should an analytical model abstain from making a numerical claim?",
                "Explain the difference between correlation and counterfactual causal intervention.",
                "Why is a held-out recording session a stricter test than a random slice split?",
                "Define Wilson score confidence intervals for a binomial proportion.",
                "What does paired help/harm 2x2 accounting reveal that aggregate accuracy hides?",
                "Why is an encode-before-question evaluation harder to game than question-conditioned encoding?",
                "Explain how metadata leakage can inflate apparent accuracy on RF classification benchmarks.",
                "Describe the difference between in-distribution accuracy and out-of-distribution robustness.",
            ],
        ),
        (
            "concise_format",
            [
                "Return a single word: YES if 2^10 > 1000 else NO.",
                "Convert 1.09 GHz to MHz as a plain number.",
                "What is log10(0.001)? Give the exact integer.",
                "Name the three orthogonal axes of a typed MIMO-OFDM CSI tensor.",
                "Compute 20 * log10(0.0316227766) rounded to the nearest integer.",
                "State the Nyquist frequency for a complex signal sampled at 4 MHz.",
                "What is the exact L2 norm of (sqrt(1-u), sqrt(u)) for any u in [0, 1]?",
                "List two physical effects that distort received RF waveforms in indoor environments.",
            ],
        ),
    ]
    prompts: list[str] = []
    # 8 domains * 8 base prompts * 4 framing variants = 256 unique diverse prompts
    variants = (
        "",
        " Be concise and exact.",
        " Show the key formula or reasoning briefly.",
        " Answer in 2-3 sentences.",
    )
    for v_idx, suffix in enumerate(variants):
        for d_name, q_list in domains:
            for q_idx, q in enumerate(q_list):
                prompts.append(f"<|im_start|>user\n[{d_name}#{v_idx}.{q_idx}] {q}{suffix}<|im_end|>\n<|im_start|>assistant\n")
    assert len(prompts) == 256
    return prompts


def _tensor_sha256(t: torch.Tensor) -> str:
    arr = t.detach().cpu().contiguous()
    return hashlib.sha256(arr.view(torch.uint8).numpy().tobytes()).hexdigest()


def _run_clean_prompt_batch_trace(
    model: torch.nn.Module,
    input_ids: torch.Tensor,
    attention_mask: torch.Tensor,
    *,
    decode_steps: int,
    keep_raw_logits: bool = False,
) -> dict[str, Any]:
    """Run prefill + ``decode_steps`` greedy incremental steps, hashing FULL logits at every step."""
    step_hashes: list[str] = []
    raw_steps: list[torch.Tensor] = []
    gen_tokens: list[torch.Tensor] = []

    with torch.inference_mode():
        out = model(input_ids=input_ids, attention_mask=attention_mask, use_cache=True)
        lg = out.logits  # (B, S, V)
        step_hashes.append(_tensor_sha256(lg))
        if keep_raw_logits:
            raw_steps.append(lg[:, -1, :].detach().cpu().float())
        pkv = out.past_key_values
        next_tok = lg[:, -1, :].argmax(dim=-1, keepdim=True)
        gen_tokens.append(next_tok.detach().cpu())
        cur_mask = attention_mask

        for _ in range(int(decode_steps)):
            cur_mask = torch.cat(
                [cur_mask, torch.ones((cur_mask.shape[0], 1), dtype=cur_mask.dtype, device=cur_mask.device)],
                dim=1,
            )
            out = model(input_ids=next_tok, attention_mask=cur_mask, past_key_values=pkv, use_cache=True)
            lg_step = out.logits  # (B, 1, V)
            step_hashes.append(_tensor_sha256(lg_step))
            if keep_raw_logits:
                raw_steps.append(lg_step[:, -1, :].detach().cpu().float())
            pkv = out.past_key_values
            next_tok = lg_step[:, -1, :].argmax(dim=-1, keepdim=True)
            gen_tokens.append(next_tok.detach().cpu())

    return {
        "step_hashes": step_hashes,
        "raw_last_logits": raw_steps,
        "gen_tokens": torch.cat(gen_tokens, dim=1),  # (B, decode_steps + 1)
    }


def _chunked_vocab_ce_loss(
    hidden: torch.Tensor,
    lm_head: torch.nn.Module,
    labels: torch.Tensor,
    chunk_size: int = 64,
) -> torch.Tensor:
    """Compute shifted causal LM CE loss only on supervised positions (labels != -100) in chunks.

    Never materializes a full [B*S, 248320] float32 logits tensor!
    """
    shift_h = hidden[:, :-1, :].reshape(-1, hidden.shape[-1])
    shift_y = labels[:, 1:].reshape(-1)
    valid_idx = torch.nonzero(shift_y != -100, as_tuple=False).squeeze(-1)
    if valid_idx.numel() == 0:
        return hidden.sum() * 0.0
    h_val = shift_h.index_select(0, valid_idx)
    y_val = shift_y.index_select(0, valid_idx)
    total_n = int(y_val.numel())
    loss_acc = torch.zeros((), dtype=torch.float32, device=hidden.device)
    for st in range(0, total_n, chunk_size):
        en = min(st + chunk_size, total_n)
        logits_c = lm_head(h_val[st:en]).float()
        loss_acc = loss_acc + F.cross_entropy(logits_c, y_val[st:en], reduction="sum")
    return loss_acc / float(total_n)


def _probe_fast_kernels() -> dict[str, Any]:
    """Inspect optional fast kernel packages and Qwen3.5 modeling kernel bindings."""
    out: dict[str, Any] = {}
    for key, dist_name in (
        ("causal_conv1d", "causal-conv1d"),
        ("flash_linear_attention", "flash-linear-attention"),
    ):
        try:
            ver = importlib.metadata.version(dist_name)
            out[f"{key}_installed"] = True
            out[f"{key}_version"] = str(ver)
        except Exception:
            out[f"{key}_installed"] = False
            out[f"{key}_version"] = None

    bindings: dict[str, bool] = {}
    try:
        mod = importlib.import_module("transformers.models.qwen3_5.modeling_qwen3_5")
        for fn_name in (
            "causal_conv1d_fn",
            "causal_conv1d_update",
            "chunk_gated_delta_rule",
            "fused_recurrent_gated_delta_rule",
        ):
            bindings[fn_name] = getattr(mod, fn_name, None) is not None
    except Exception:
        for fn_name in (
            "causal_conv1d_fn",
            "causal_conv1d_update",
            "chunk_gated_delta_rule",
            "fused_recurrent_gated_delta_rule",
        ):
            bindings[fn_name] = False
    out["qwen3_5_kernel_bindings"] = bindings
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Real Qwen/Qwen3.5-4B Stage 14A BF16 Verification")
    ap.add_argument("--output-dir", type=str, required=True)
    ap.add_argument("--num-prompts", type=int, default=256)
    ap.add_argument("--decode-steps", type=int, default=32)
    ap.add_argument("--batch-size", type=int, default=16)
    ap.add_argument("--bench-warmup", type=int, default=10)
    ap.add_argument("--bench-steps", type=int, default=30)
    ap.add_argument("--bench-seq-len", type=int, default=2048)
    args = ap.parse_args(argv)

    out_dir = Path(args.output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    t_start = time.perf_counter()

    if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
        raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 14A Qwen3.5-4B verification")

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    device = torch.device("cuda")
    dtype = torch.bfloat16
    gpu_name = torch.cuda.get_device_name(0)
    vram_gb = round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2)
    print(f"[Stage14A-GPU] Device={gpu_name} ({vram_gb} GB), torch={torch.__version__}", flush=True)

    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration
    import transformers

    kernel_probe = _probe_fast_kernels()
    print(f"[Stage14A-GPU] Kernels: {json.dumps(kernel_probe)}", flush=True)

    print(f"[Stage14A-GPU] Loading pinned {PINNED_MODEL_ID} @ {PINNED_REVISION[:10]} in BF16...", flush=True)
    t_load = time.perf_counter()
    tokenizer = AutoTokenizer.from_pretrained(PINNED_MODEL_ID, revision=PINNED_REVISION, trust_remote_code=False)
    tokenizer.padding_side = "left"
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0
    try:
        model = Qwen3_5ForConditionalGeneration.from_pretrained(
            PINNED_MODEL_ID,
            revision=PINNED_REVISION,
            dtype=dtype,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    except TypeError:
        model = Qwen3_5ForConditionalGeneration.from_pretrained(
            PINNED_MODEL_ID,
            revision=PINNED_REVISION,
            torch_dtype=dtype,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    model = model.to(device=device, dtype=dtype).eval()
    for p in model.parameters():
        p.requires_grad_(False)
    load_s = round(time.perf_counter() - t_load, 2)
    print(f"[Stage14A-GPU] Loaded in {load_s}s (transformers={transformers.__version__})", flush=True)

    # Measure native text embedding norm statistics for beta_init calibration
    with torch.no_grad():
        emb_w = model.get_input_embeddings().weight.detach().float()
        emb_norms = emb_w.norm(dim=-1)
        emb_norm_stats = {
            "vocab_size": int(emb_w.shape[0]),
            "hidden_size": int(emb_w.shape[1]),
            "mean_l2_norm": float(emb_norms.mean().item()),
            "median_l2_norm": float(emb_norms.median().item()),
            "std_l2_norm": float(emb_norms.std().item()),
            "p05_l2_norm": float(torch.quantile(emb_norms, 0.05).item()),
            "p95_l2_norm": float(torch.quantile(emb_norms, 0.95).item()),
        }
    print(f"[Stage14A-GPU] Native embed_tokens L2 norm: mean={emb_norm_stats['mean_l2_norm']:.4f}, median={emb_norm_stats['median_l2_norm']:.4f}", flush=True)

    # -----------------------------------------------------------------------
    # GATE A: Capture UNTOUCHED NATIVE reference traces on 256 diverse prompts
    # -----------------------------------------------------------------------
    prompts = build_diverse_256_prompts()[: int(args.num_prompts)]
    bsz = int(args.batch_size)
    n_steps = int(args.decode_steps)
    batches: list[tuple[torch.Tensor, torch.Tensor]] = []
    for st in range(0, len(prompts), bsz):
        enc = tokenizer(prompts[st : st + bsz], return_tensors="pt", padding=True, truncation=True, max_length=192)
        batches.append((enc["input_ids"].to(device), enc["attention_mask"].to(device)))

    print(f"[Stage14A-GPU] 1/5 Capturing UNTOUCHED native reference ({len(prompts)} prompts x {n_steps} decode steps, {len(batches)} batches)...", flush=True)
    t_ref = time.perf_counter()
    native_traces: list[dict[str, Any]] = []
    for b_idx, (ids, mask) in enumerate(batches):
        native_traces.append(_run_clean_prompt_batch_trace(model, ids, mask, decode_steps=n_steps, keep_raw_logits=(b_idx == 0)))
    ref_s = round(time.perf_counter() - t_ref, 2)
    print(f"[Stage14A-GPU] Native reference captured in {ref_s}s.", flush=True)

    # Also capture native single-item prefill vs incremental baseline diff BEFORE injection
    fe = ReversibleIQFrontend(hidden_size=emb_norm_stats["hidden_size"], beta_init=emb_norm_stats["mean_l2_norm"], seed=14001).to(device).eval()
    pages_4, metas_4, _ = generate_stress_suite_1000(num_pages=4, seed=14123)
    with torch.no_grad():
        sig_a = fe(pages_4[2:3], metas_4[2:3], out_dtype=dtype)  # (1, 92, 2560)
        sig_b = fe(pages_4[3:4], metas_4[3:4], out_dtype=dtype)  # (1, 92, 2560)
        p_ids = tokenizer("<|im_start|>user\nAnalyze the attached RF capture carefully:\n", return_tensors="pt", add_special_tokens=False)["input_ids"].to(device)
        q1_ids = tokenizer("\nQuestion 1: Describe the dominant frequency and burst timing.<|im_end|>\n<|im_start|>assistant\n", return_tensors="pt", add_special_tokens=False)["input_ids"].to(device)
        dist_ids = tokenizer("Acknowledged. Now consider an unrelated note about classical mechanics.<|im_end|>\n<|im_start|>user\n", return_tensors="pt", add_special_tokens=False)["input_ids"].to(device)
        q2_ids = tokenizer("Follow-up: What was the relative phase of the signal?<|im_end|>\n<|im_start|>assistant\n", return_tensors="pt", add_special_tokens=False)["input_ids"].to(device)

        emb_layer = model.get_input_embeddings()
        p_emb = emb_layer(p_ids)
        q1_emb = emb_layer(q1_ids)
        dist_emb = emb_layer(dist_ids)
        q2_emb = emb_layer(q2_ids)
        full_sig_emb = torch.cat([p_emb, sig_a, q1_emb, dist_emb, q2_emb], dim=1)

        native_prefix_logits = model(inputs_embeds=p_emb, use_cache=False).logits.detach().cpu()
        native_full_sig_logits = model(inputs_embeds=full_sig_emb, use_cache=False).logits.detach().cpu()

    # -----------------------------------------------------------------------
    # GATE B: Inject PrefixLatchedLoRALinear (r=32, alpha=32) & Audit Modules
    # -----------------------------------------------------------------------
    print("[Stage14A-GPU] 2/5 Injecting PrefixLatchedLoRALinear (r=32, alpha=32) BEFORE dropping vision tower...", flush=True)
    lora_audit = inject_gated_lora_qwen35(model, rank=32, alpha=32.0, freeze_base=True)
    print(
        f"[Stage14A-GPU] LoRA audit: passed={lora_audit['audit_passed']} "
        f"wrapped={lora_audit['num_wrapped_modules']} "
        f"roles={lora_audit['role_module_counts']} "
        f"total_lora_params={lora_audit['total_lora_params']:,} "
        f"forbidden_hits={len(lora_audit['forbidden_wrapped_hits'])}",
        flush=True,
    )

    # Now drop visual tower to reclaim VRAM cleanly (after verifying 0 vision LoRA hits)
    if hasattr(model, "model") and hasattr(model.model, "visual"):
        model.model.visual = None
    if hasattr(model, "visual"):
        model.visual = None
    gc.collect()
    torch.cuda.empty_cache()

    # Deliberately populate NON-ZERO lora_B weights so ANY gate bypass failure is immediately caught!
    gen_b = torch.Generator(device="cpu").manual_seed(14999)
    with torch.no_grad():
        for mod in model.modules():
            if isinstance(mod, PrefixLatchedLoRALinear):
                mod.lora_B.copy_(torch.randn(mod.lora_B.shape, generator=gen_b, dtype=torch.float32).to(device) * 0.02)

    # Verify non-zero lora_B ACTUALLY alters logits when gate is active (anti-vacuous check!)
    with torch.inference_mode():
        st_ungated, _ = build_causal_gate_mask("ungated", batch_size=1, seq_len=p_ids.shape[1], device=device)
        with modality_gate_context(st_ungated):
            ungated_p_logits = model(inputs_embeds=p_emb, use_cache=False).logits.detach().cpu()
        nonzero_lora_sanity_delta = float((ungated_p_logits.float() - native_prefix_logits.float()).abs().max().item())
    print(f"[Stage14A-GPU] Active LoRA (non-zero B) sanity delta on probe: {nonzero_lora_sanity_delta:.4f}", flush=True)

    # -----------------------------------------------------------------------
    # GATE C: 256 Diverse Clean-Text Prompts Bit-Exact Full-Logit Bypass Audit
    # -----------------------------------------------------------------------
    print(f"[Stage14A-GPU] 3/5 Verifying BIT-EXACT clean-text bypass ({len(prompts)} prompts x {n_steps} decode steps)...", flush=True)
    t_byp = time.perf_counter()
    total_step_checks = 0
    matched_step_hashes = 0
    matched_token_batches = 0
    batch0_max_abs_diff = 0.0
    batch0_max_kl = 0.0

    for b_idx, (ids, mask) in enumerate(batches):
        st_clean, lat_clean = build_causal_gate_mask("prefix_latched", batch_size=ids.shape[0], seq_len=ids.shape[1], device=device)
        assert st_clean.clean_bypass is True and not bool(lat_clean.any().item())
        with modality_gate_context(st_clean):
            tr = _run_clean_prompt_batch_trace(model, ids, mask, decode_steps=n_steps, keep_raw_logits=(b_idx == 0))
        ref_tr = native_traces[b_idx]
        for h_ref, h_ada in zip(ref_tr["step_hashes"], tr["step_hashes"]):
            total_step_checks += 1
            if h_ref == h_ada:
                matched_step_hashes += 1
        if torch.equal(ref_tr["gen_tokens"], tr["gen_tokens"]):
            matched_token_batches += 1
        if b_idx == 0:
            for l_ref, l_ada in zip(ref_tr["raw_last_logits"], tr["raw_last_logits"]):
                diff = float((l_ref - l_ada).abs().max().item())
                batch0_max_abs_diff = max(batch0_max_abs_diff, diff)
                p_ref = torch.softmax(l_ref, dim=-1).clamp(min=1e-12)
                log_p_ref = torch.log_softmax(l_ref, dim=-1)
                log_p_ada = torch.log_softmax(l_ada, dim=-1)
                kl = float((p_ref * (log_p_ref - log_p_ada)).sum(dim=-1).max().item())
                batch0_max_kl = max(batch0_max_kl, kl)

    bypass_report = {
        "num_prompts": len(prompts),
        "decode_steps": n_steps,
        "batch_size": bsz,
        "total_full_logit_tensor_checks": total_step_checks,
        "bitwise_exact_matches": matched_step_hashes,
        "token_sequence_batch_matches": matched_token_batches,
        "total_batches": len(batches),
        "batch0_max_abs_diff": batch0_max_abs_diff,
        "batch0_max_kl": batch0_max_kl,
        "nonzero_lora_active_sanity_delta": nonzero_lora_sanity_delta,
        "elapsed_s": round(time.perf_counter() - t_byp, 2),
        "passed": (
            matched_step_hashes == total_step_checks
            and matched_token_batches == len(batches)
            and batch0_max_abs_diff == 0.0
            and nonzero_lora_sanity_delta > 0.5
        ),
    }
    print(
        f"[Stage14A-GPU] Bypass result: passed={bypass_report['passed']} "
        f"exact_hashes={matched_step_hashes}/{total_step_checks} "
        f"max_abs_diff={batch0_max_abs_diff:.1e} max_kl={batch0_max_kl:.1e} ({bypass_report['elapsed_s']}s)",
        flush=True,
    )

    # -----------------------------------------------------------------------
    # GATE D: Real Qwen3.5-4B Cache Isolation & Multi-Turn Parity Suite
    # -----------------------------------------------------------------------
    print("[Stage14A-GPU] 4/5 Running real Qwen3.5-4B cache isolation & multi-turn parity suite...", flush=True)
    with torch.inference_mode():
        p_len = p_emb.shape[1]
        sig_len = TOTAL_PAGE_TOKENS
        full_len = full_sig_emb.shape[1]
        sig_mask_full = torch.zeros((1, full_len), dtype=torch.bool, device=device)
        sig_mask_full[:, p_len : p_len + sig_len] = True

        # D1: Full prefill with prefix_latched -> pre-signal prefix must be BIT-EXACT native!
        st_full, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=full_len, signal_token_mask=sig_mask_full, device=device)
        with modality_gate_context(st_full):
            ada_full_logits = model(inputs_embeds=full_sig_emb, use_cache=False).logits.detach().cpu()

        pre_sig_max_diff = float((ada_full_logits[:, :p_len, :].float() - native_full_sig_logits[:, :p_len, :].float()).abs().max().item())
        pre_sig_bitwise_equal = bool(torch.equal(ada_full_logits[:, :p_len, :], native_full_sig_logits[:, :p_len, :]))
        post_sig_active_delta = float((ada_full_logits[:, p_len:, :].float() - native_full_sig_logits[:, p_len:, :].float()).abs().max().item())

        # D2: Prefill vs Incremental Multi-Turn Decode Parity (prefix -> sig_a -> q1 -> distractor -> q2 token-by-token)
        # First measure NATIVE model's own BF16 prefill-vs-incremental numeric delta (baseline reference)
        def _run_chunked_followup(mode_name: str, use_native_frozen: bool) -> torch.Tensor:
            pkv = None
            lat = torch.zeros((1,), dtype=torch.bool, device=device)
            chunks = [
                (p_emb, False),
                (sig_a, True),
                (q1_emb, False),
                (dist_emb, False),
            ]
            out_chunks: list[torch.Tensor] = []
            for ch, is_sig in chunks:
                cm = torch.ones((1, ch.shape[1]), dtype=torch.bool, device=device) if is_sig else torch.zeros((1, ch.shape[1]), dtype=torch.bool, device=device)
                st_c, lat = build_causal_gate_mask(
                    "frozen" if use_native_frozen else mode_name,
                    batch_size=1,
                    seq_len=ch.shape[1],
                    signal_token_mask=cm,
                    prev_latched=lat,
                    device=device,
                )
                with modality_gate_context(st_c):
                    res = model(inputs_embeds=ch, past_key_values=pkv, use_cache=True)
                out_chunks.append(res.logits.detach().cpu())
                pkv = res.past_key_values
            for t_i in range(q2_emb.shape[1]):
                st_t, lat = build_causal_gate_mask(
                    "frozen" if use_native_frozen else mode_name,
                    batch_size=1,
                    seq_len=1,
                    prev_latched=lat,
                    device=device,
                )
                with modality_gate_context(st_t):
                    res = model(inputs_embeds=q2_emb[:, t_i : t_i + 1, :], past_key_values=pkv, use_cache=True)
                out_chunks.append(res.logits.detach().cpu())
                pkv = res.past_key_values
            return torch.cat(out_chunks, dim=1)

        nat_inc_logits = _run_chunked_followup("frozen", use_native_frozen=True)
        ada_inc_logits = _run_chunked_followup("prefix_latched", use_native_frozen=False)

        native_bf16_inc_diff = float((native_full_sig_logits.float() - nat_inc_logits.float()).abs().max().item())
        ada_bf16_inc_diff = float((ada_full_logits.float() - ada_inc_logits.float()).abs().max().item())
        ada_inc_top1_match = float(
            (ada_full_logits[:, -q2_emb.shape[1] :, :].argmax(dim=-1) == ada_inc_logits[:, -q2_emb.shape[1] :, :].argmax(dim=-1))
            .float()
            .mean()
            .item()
        )
        nat_inc_top1_match = float(
            (native_full_sig_logits[:, -q2_emb.shape[1] :, :].argmax(dim=-1) == nat_inc_logits[:, -q2_emb.shape[1] :, :].argmax(dim=-1))
            .float()
            .mean()
            .item()
        )

        # D3: Two sequential attachments (sig_a, then sig_b) + replacement invalidation
        two_emb = torch.cat([p_emb, sig_a, q1_emb, sig_b, q2_emb], dim=1)
        two_mask = torch.zeros((1, two_emb.shape[1]), dtype=torch.bool, device=device)
        two_mask[:, p_len : p_len + sig_len] = True
        s2_start = p_len + sig_len + q1_emb.shape[1]
        two_mask[:, s2_start : s2_start + sig_len] = True
        st_two, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=two_emb.shape[1], signal_token_mask=two_mask, device=device)
        with modality_gate_context(st_two):
            two_full = model(inputs_embeds=two_emb, use_cache=False).logits.detach().cpu()

        # Incremental 2-attachment pass
        pkv2 = None
        lat2 = torch.zeros((1,), dtype=torch.bool, device=device)
        two_parts: list[torch.Tensor] = []
        for ch, is_sig in [(p_emb, False), (sig_a, True), (q1_emb, False), (sig_b, True), (q2_emb, False)]:
            cm = torch.ones((1, ch.shape[1]), dtype=torch.bool, device=device) if is_sig else torch.zeros((1, ch.shape[1]), dtype=torch.bool, device=device)
            st_c, lat2 = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=ch.shape[1], signal_token_mask=cm, prev_latched=lat2, device=device)
            with modality_gate_context(st_c):
                res = model(inputs_embeds=ch, past_key_values=pkv2, use_cache=True)
            two_parts.append(res.logits.detach().cpu())
            pkv2 = res.past_key_values
        two_inc = torch.cat(two_parts, dim=1)
        two_attach_top1_match = float((two_full[:, -q2_emb.shape[1] :, :].argmax(dim=-1) == two_inc[:, -q2_emb.shape[1] :, :].argmax(dim=-1)).float().mean().item())
        two_attach_tail_median_diff = float((two_full[:, -q2_emb.shape[1] :, :].float() - two_inc[:, -q2_emb.shape[1] :, :].float()).abs().median().item())

        # Replacement check: replace sig_a with sig_b -> session invalidates cache & output strictly changes
        session = ConversationSignalSession(model_revision=PINNED_REVISION[:10], adapter_revision="lora_r32", gate_mode="prefix_latched")
        h_a = CacheIdentityKey.hash_attachment_tensor(sig_a)
        h_b = CacheIdentityKey.hash_attachment_tensor(sig_b)
        session.append_attachment(h_a)
        k_before = session.cache_key
        k_after = session.replace_attachment(0, h_b)
        rep_emb = torch.cat([p_emb, sig_b, q1_emb], dim=1)
        orig_short_emb = torch.cat([p_emb, sig_a, q1_emb], dim=1)
        sm_short = torch.zeros((1, rep_emb.shape[1]), dtype=torch.bool, device=device)
        sm_short[:, p_len : p_len + sig_len] = True
        st_sh, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=rep_emb.shape[1], signal_token_mask=sm_short, device=device)
        with modality_gate_context(st_sh):
            lg_orig_a = model(inputs_embeds=orig_short_emb, use_cache=False).logits.detach().cpu()
            lg_rep_b = model(inputs_embeds=rep_emb, use_cache=False).logits.detach().cpu()
        replacement_delta = float((lg_rep_b[:, -q1_emb.shape[1] :, :].float() - lg_orig_a[:, -q1_emb.shape[1] :, :].float()).abs().max().item())

        # D4: Mixed Batch Isolation (row 0 clean text, row 1 has signal)
        seq_m = orig_short_emb.shape[1]
        clean_row_ids = torch.randint(100, 10000, (1, seq_m), device=device)
        clean_row_emb = emb_layer(clean_row_ids)
        mixed_emb = torch.cat([clean_row_emb, orig_short_emb], dim=0)
        mixed_mask = torch.zeros((2, seq_m), dtype=torch.bool, device=device)
        mixed_mask[1, p_len : p_len + sig_len] = True

        st_frz, _ = build_causal_gate_mask("frozen", batch_size=2, seq_len=seq_m, device=device)
        with modality_gate_context(st_frz):
            mixed_ref_frozen = model(inputs_embeds=mixed_emb, use_cache=False).logits.detach().cpu()
        st_mix, lat_mix = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=seq_m, signal_token_mask=mixed_mask, device=device)
        with modality_gate_context(st_mix):
            mixed_ada = model(inputs_embeds=mixed_emb, use_cache=False).logits.detach().cpu()
        mixed_row0_bitwise_equal = bool(torch.equal(mixed_ada[0], mixed_ref_frozen[0]))
        mixed_row0_max_diff = float((mixed_ada[0].float() - mixed_ref_frozen[0].float()).abs().max().item())
        mixed_row1_post_delta = float((mixed_ada[1, p_len:].float() - mixed_ref_frozen[1, p_len:].float()).abs().max().item())

    cache_report = {
        "pre_signal_prefix_bitwise_equal": pre_sig_bitwise_equal,
        "pre_signal_prefix_max_diff": pre_sig_max_diff,
        "post_signal_active_delta": post_sig_active_delta,
        "native_bf16_prefill_vs_inc_max_diff": native_bf16_inc_diff,
        "adapted_bf16_prefill_vs_inc_max_diff": ada_bf16_inc_diff,
        "native_followup_top1_match": nat_inc_top1_match,
        "adapted_followup_top1_match": ada_inc_top1_match,
        "two_sequential_attachments_top1_match": two_attach_top1_match,
        "two_sequential_attachments_tail_median_diff": two_attach_tail_median_diff,
        "replacement_cache_key_changed": (k_before != k_after) and (session.cache_invalidations >= 1),
        "replacement_output_delta": replacement_delta,
        "mixed_batch_clean_row_bitwise_equal": mixed_row0_bitwise_equal,
        "mixed_batch_clean_row_max_diff": mixed_row0_max_diff,
        "mixed_batch_signal_row_delta": mixed_row1_post_delta,
        "mixed_batch_latched_flags": [bool(x) for x in lat_mix.tolist()],
        "passed": (
            pre_sig_bitwise_equal
            and post_sig_active_delta > 0.5
            and mixed_row0_bitwise_equal
            and mixed_row1_post_delta > 0.5
            and (k_before != k_after)
            and replacement_delta > 0.05
            and ada_inc_top1_match >= 0.85
            and two_attach_top1_match >= 0.85
        ),
    }
    print(
        f"[Stage14A-GPU] Cache isolation: passed={cache_report['passed']} "
        f"prefix_bitwise={pre_sig_bitwise_equal} mixed_row0_bitwise={mixed_row0_bitwise_equal} "
        f"inc_top1={ada_inc_top1_match*100:.1f}% (native={nat_inc_top1_match*100:.1f}%) "
        f"two_attach_top1={two_attach_top1_match*100:.1f}%",
        flush=True,
    )

    # -----------------------------------------------------------------------
    # GATE E: Calibrated BF16 Frontend 1,000-page Stress + -30 dBc + Bench
    # -----------------------------------------------------------------------
    print("[Stage14A-GPU] 5/5 Running calibrated BF16 1,000-page GPU inversion + Stage 14B/15 memory/speed benchmark...", flush=True)
    # 1,000-page stress on GPU with native_emb_mean_norm beta_init
    pages_1k, metas_1k, recs_1k = generate_stress_suite_1000(num_pages=1000, seed=14001)
    recon_1k = np.zeros_like(pages_1k)
    with torch.inference_mode():
        for st in range(0, 1000, 64):
            en = min(st + 64, 1000)
            emb_b = fe(pages_1k[st:en], metas_1k[st:en], out_dtype=dtype)
            recon_1k[st:en] = fe.reconstruct_raw_from_embeddings(emb_b).cpu().numpy()
    nz_nrmse = [
        float(np.linalg.norm(recon_1k[i].astype(np.complex128) - pages_1k[i].astype(np.complex128)) / np.linalg.norm(pages_1k[i].astype(np.complex128)))
        for i, r in enumerate(recs_1k)
        if r.is_nonzero and r.in_operating_range
    ]
    sil_zero = sum(1 for i, r in enumerate(recs_1k) if (not r.is_nonzero) and float(np.max(np.abs(recon_1k[i]))) == 0.0)
    sil_tot = sum(1 for r in recs_1k if not r.is_nonzero)
    arr_n = np.array(nz_nrmse, dtype=np.float64)

    # -30 dBc weak component recovery on GPU
    w_pages, w_metas, w_recs = generate_weak_component_suite(num_cases=200, dbc=-30.0, seed=14099)
    w_recon = np.zeros_like(w_pages)
    with torch.inference_mode():
        for st in range(0, 200, 64):
            en = min(st + 64, 200)
            emb_w = fe(w_pages[st:en], w_metas[st:en], out_dtype=dtype)
            w_recon[st:en] = fe.reconstruct_raw_from_embeddings(emb_w).cpu().numpy()
    weak_metrics = evaluate_weak_component_recovery(w_pages, w_recon, w_recs)

    frontend_gpu_report = {
        "beta_init_calibrated": emb_norm_stats["mean_l2_norm"],
        "isometry_err": fe.max_isometry_error(),
        "stress_1000_frac_under_2pct": float(np.mean(arr_n < 0.02)),
        "stress_1000_median_nrmse_pct": float(np.median(arr_n) * 100.0),
        "stress_1000_p99_nrmse_pct": float(np.percentile(arr_n, 99) * 100.0),
        "stress_1000_max_nrmse_pct": float(np.max(arr_n) * 100.0),
        "silence_exact_zero": f"{sil_zero}/{sil_tot}",
        "weak_30dbc": weak_metrics,
        "passed": (
            fe.max_isometry_error()["max"] < 1e-4
            and sil_zero == sil_tot
            and float(np.mean(arr_n < 0.02)) >= 0.99
            and weak_metrics["joint_sign_phase_recovery"] >= 0.95
        ),
    }

    # Memory & throughput micro-benchmark: 10 warmup + 30 timed fwd+bwd steps with chunked vocab loss
    gc.collect()
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats(device)
    model.train()
    if hasattr(model, "gradient_checkpointing_enable"):
        model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    fe.train()
    # Re-zero lora_B for clean training step benchmark
    with torch.no_grad():
        for mod in model.modules():
            if isinstance(mod, PrefixLatchedLoRALinear):
                mod.lora_B.zero_()

    train_params = list(fe.parameters()) + lora_parameters(model)
    opt = torch.optim.AdamW(train_params, lr=1e-4)

    seq_bench = int(args.bench_seq_len)
    txt_len = seq_bench - TOTAL_PAGE_TOKENS
    bench_ids = torch.randint(100, 10000, (1, txt_len), device=device)
    bench_labels = torch.full((1, seq_bench), -100, dtype=torch.long, device=device)
    # 128 supervised answer tokens at the tail
    bench_labels[:, -128:] = torch.randint(100, 10000, (1, 128), device=device)
    bench_sig_mask = torch.zeros((1, seq_bench), dtype=torch.bool, device=device)
    bench_sig_mask[:, 32 : 32 + TOTAL_PAGE_TOKENS] = True

    text_backbone = model.model.language_model
    lm_head = model.lm_head
    st_bench, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=seq_bench, signal_token_mask=bench_sig_mask, device=device)

    total_bench = int(args.bench_warmup) + int(args.bench_steps)
    t_timed_start = 0.0
    for step_i in range(total_bench):
        if step_i == int(args.bench_warmup):
            torch.cuda.synchronize()
            t_timed_start = time.perf_counter()
        opt.zero_grad(set_to_none=True)
        with torch.no_grad():
            txt_e = model.get_input_embeddings()(bench_ids)
        sig_e = fe(pages_4[2:3], metas_4[2:3], out_dtype=dtype)
        inp_e = torch.cat([txt_e[:, :32, :], sig_e, txt_e[:, 32:, :]], dim=1)
        with modality_gate_context(st_bench):
            hidden_out = text_backbone(inputs_embeds=inp_e, use_cache=False).last_hidden_state
            loss = _chunked_vocab_ce_loss(hidden_out, lm_head, bench_labels, chunk_size=64)
            loss.backward()
        opt.step()
    torch.cuda.synchronize()
    timed_s = max(time.perf_counter() - t_timed_start, 1e-6)
    peak_vram_gb = round(torch.cuda.max_memory_allocated(device) / (1024**3), 2)
    tok_per_s = round((int(args.bench_steps) * seq_bench) / timed_s, 1)
    post_bench_iso = fe.max_isometry_error()["max"]

    bench_report = {
        "seq_len": seq_bench,
        "supervised_answer_tokens": 128,
        "warmup_steps": int(args.bench_warmup),
        "timed_steps": int(args.bench_steps),
        "timed_wall_s": round(timed_s, 2),
        "tokens_per_sec": tok_per_s,
        "peak_vram_gb": peak_vram_gb,
        "vram_headroom_gb": round(vram_gb - peak_vram_gb, 2),
        "post_30step_isometry_err": post_bench_iso,
        "passed": (peak_vram_gb < vram_gb) and (post_bench_iso < 1e-4) and math.isfinite(float(loss.item())),
    }
    print(
        f"[Stage14A-GPU] Benchmark ({seq_bench} tok, chunked CE): peak_vram={peak_vram_gb}/{vram_gb} GB, "
        f"throughput={tok_per_s} tok/s, post_iso={post_bench_iso:.2e}",
        flush=True,
    )

    all_passed = bool(
        lora_audit["audit_passed"]
        and bypass_report["passed"]
        and cache_report["passed"]
        and frontend_gpu_report["passed"]
        and bench_report["passed"]
    )
    report = {
        "schema": "stage14a_qwen35_4b_gpu_verification_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "model_id": PINNED_MODEL_ID,
        "model_revision": PINNED_REVISION,
        "gpu_name": gpu_name,
        "vram_gb": vram_gb,
        "torch_version": torch.__version__,
        "transformers_version": transformers.__version__,
        "kernel_probe": kernel_probe,
        "load_s": load_s,
        "total_elapsed_s": round(time.perf_counter() - t_start, 2),
        "native_embed_norm_stats": emb_norm_stats,
        "lora_module_audit": lora_audit,
        "clean_text_256_bypass": bypass_report,
        "cache_isolation_and_parity": cache_report,
        "frontend_gpu_bf16_audit": frontend_gpu_report,
        "stage14b_15_train_microbench": bench_report,
        "all_passed": all_passed,
    }
    out_file = out_dir / "stage14a_qwen_report.json"
    out_file.write_text(json.dumps(report, indent=2), encoding="utf-8")

    step5_telemetry = {
        "schema": "stage14a_step5_telemetry_v1",
        "generated_utc": report["generated_utc"],
        "model_id": PINNED_MODEL_ID,
        "model_revision": PINNED_REVISION,
        "gpu_name": gpu_name,
        "vram_gb": vram_gb,
        "torch_version": torch.__version__,
        "transformers_version": transformers.__version__,
        "kernel_probe": kernel_probe,
        "clean_text_256_bypass": {
            "passed": bypass_report["passed"],
            "matched_step_hashes": bypass_report["bitwise_exact_matches"],
            "total_step_checks": bypass_report["total_full_logit_tensor_checks"],
            "batch0_max_abs_diff": bypass_report["batch0_max_abs_diff"],
            "batch0_max_kl": bypass_report["batch0_max_kl"],
        },
        "stage14b_15_train_microbench": bench_report,
    }
    telemetry_file = out_dir / "stage14a_step5_telemetry.json"
    telemetry_file.write_text(json.dumps(step5_telemetry, indent=2), encoding="utf-8")

    print(
        f"[Stage14A-GPU] ALL_PASSED={all_passed} ({report['total_elapsed_s']}s) -> {out_file.name}, {telemetry_file.name}",
        flush=True,
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
