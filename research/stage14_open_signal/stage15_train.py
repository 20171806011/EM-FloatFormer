"""Stage 15 Backbone Adaptation, Q3 Teacher-KL + CE 4-Arm Trainer & Preregistered Pilot Runner.

CPU-import-safe: ``transformers`` is lazy-imported ONLY inside GPU execution functions so
``MilestoneResolver.require_module("stage15_train", "M3")`` and offline unit tests run on CPU
without GPU, network access, or ``transformers`` installed.
"""
from __future__ import annotations

import argparse
import datetime as dt
import gc
import gzip
import hashlib
import json
import math
import time
from pathlib import Path
from typing import Any, Literal, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .atomic_suite import (
    AtomicWaveformExample,
    DEFAULT_TRAIN_FAMILY_MIX,
    DevBalancedPair,
    M3B_TRAIN_FAMILY_MIX,
    PrimaryDevSuite,
    SPLIT_NAMESPACES,
    flatten_m3b_twin_pairs,
    generate_atomic_manifest,
    generate_continuous_angle_diag_suite,
    generate_m3b_anchor_candidates,
    generate_m3b_curve_panels,
    generate_m3b_qual_panels,
    generate_m3b_train_twins,
    generate_primary_dev_500_pairs,
    verify_multi_split_zero_leakage,
    verify_train_dev_zero_leakage,
)
from .colab_utils import sanitize_for_hygiene
from .gated_lora import (
    ConversationSignalSession,
    DeltaNetGateProbe,
    GateMode,
    ModalityGateState,
    PrefixLatchedLoRALinear,
    QWEN35_FULL_ATTN_LAYER_INDICES,
    QWEN35_NUM_TEXT_LAYERS,
    VALID_GATE_MODES,
    _locate_text_layers,
    audit_injected_modules,
    build_causal_gate_mask,
    build_neutral_gap_ids,
    deltanet_gate_probe_context,
    greedy_decode_from_session,
    inject_gated_lora_qwen35,
    inspect_deltanet_layers,
    lora_parameters,
    modality_gate_context,
    score_twin_candidate_ll_margin,
    verify_ebq_hybrid_cache_fork,
)
from .iq_frontend import (
    AcquisitionMetadata,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    RAW_GAIN_DIMS,
    RAW_TOKEN_IN_DIM,
    RAW_WAVE_DIMS,
    RAW_W_STATE_VALID,
    RAW_W_WAVE,
    ReversibleIQFrontend,
    SAMPLES_PER_RAW_TOKEN,
    TOTAL_PAGE_TOKENS,
    decode_c1_paired_scalar,
    invert_raw_block_features,
)
from .plotting import plot_stage15_pilot_summary
from .public_datasets import (
    ModelVisibleIQPage,
    PUBLIC_RF_ASSETS,
    assign_parent_group_split,
    decode_ci16_le_pages,
    fetch_public_asset,
    get_clean_camras_train_assets,
    load_cttc_tar_pages,
    verify_zero_group_overlap,
)
from .stage14b_align import (
    PINNED_MODEL_ID,
    PINNED_REVISION,
    _backbone_accepts_kwarg,
    _build_cosine_warmup_scheduler,
    _extract_cache,
    _extract_hidden_states,
    _score_paired_suite,
    _tokenize_ids,
    chunked_vocab_ce_sum,
    evaluate_frontend_stage14b,
    format_qwen35_signal_prompt,
    greedy_decode_examples_batched,
    prepare_conversation_tensors,
    run_post_train_reversibility_audit,
    select_eval_batch_strategy,
    sha256_file,
    verify_batched_left_pad_parity,
    verify_c5_checkpoint_collision_separation,
)
from .structured_eval import STAGE14B_PRIMARY_FAMILIES, score_structured_v1_example

DEFAULT_STAGE15_PILOT_CONFIG_PATH = Path(__file__).resolve().parent / "configs" / "stage15_pilot.json"
DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH = Path(__file__).resolve().parent / "configs" / "stage15_pilot_v2.json"


def load_stage15_config(path: Path | str | None = None) -> dict[str, Any]:
    """Load a frozen Stage 15 JSON configuration."""
    cfg_path = Path(path) if path is not None else DEFAULT_STAGE15_PILOT_CONFIG_PATH
    with cfg_path.open("r", encoding="utf-8") as f:
        return json.load(f)


def _assert_authoritative_b1_config(cfg: Mapping[str, Any]) -> None:
    """Enforce strict B=1 authority on EBQ and sealed qualification panels."""
    parity_cfg = cfg.get("b_gt_1_parity")
    if isinstance(parity_cfg, Mapping):
        ebq_b = int(parity_cfg.get("authoritative_ebq_batch_size", 1))
        qual_b = int(parity_cfg.get("authoritative_qualification_batch_size", 1))
        if ebq_b != 1:
            raise ValueError(f"authoritative_ebq_batch_size must be 1, got {ebq_b}")
        if qual_b != 1:
            raise ValueError(f"authoritative_qualification_batch_size must be 1, got {qual_b}")


def resolve_non_ebq_curve_eval_batch_strategy(cfg: Mapping[str, Any]) -> tuple[int, bool, str]:
    """Resolve Q7-admitted B>1 equal-length batching for non-EBQ curve/baseline/cont_diag decodes."""
    _assert_authoritative_b1_config(cfg)
    parity_cfg = cfg.get("b_gt_1_parity")
    if isinstance(parity_cfg, Mapping):
        workloads = parity_cfg.get("workloads", {})
        if isinstance(workloads, Mapping):
            w_intact = workloads.get("intact", {})
            w_swap = workloads.get("swap", {})
            if isinstance(w_intact, Mapping) and isinstance(w_swap, Mapping):
                b_i = int(w_intact.get("selected_batch_size", 1))
                b_s = int(w_swap.get("selected_batch_size", 1))
                eq_i = bool(w_intact.get("selected_equal_length_buckets", True))
                eq_s = bool(w_swap.get("selected_equal_length_buckets", True))
                st_i = str(w_intact.get("selected_strategy", ""))
                st_s = str(w_swap.get("selected_strategy", ""))
                if (
                    b_i > 1
                    and b_s > 1
                    and eq_i
                    and eq_s
                    and st_i == "equal_len_scored_exact"
                    and st_s == "equal_len_scored_exact"
                ):
                    return min(b_i, b_s), True, "equal_len_scored_exact"
    ev_cfg = cfg.get("eval", {})
    fallback_bsz = max(1, int(ev_cfg.get("curve_eval_batch_size", ev_cfg.get("eval_batch_size", 1))))
    return fallback_bsz, True, "b1_authoritative" if fallback_bsz == 1 else "config_equal_len"


def _collect_runtime_hardware_info(device: torch.device) -> dict[str, Any]:
    """Return honest runtime GPU/device descriptor without host paths or PII."""
    if device.type == "cuda" and torch.cuda.is_available():
        idx = int(device.index) if device.index is not None else int(torch.cuda.current_device())
        props = torch.cuda.get_device_properties(idx)
        return {
            "device_type": "cuda",
            "gpu_name": str(torch.cuda.get_device_name(idx)),
            "sm": f"{props.major}.{props.minor}",
            "vram_gb": round(float(props.total_memory) / float(1024**3), 2),
        }
    return {
        "device_type": str(device.type),
        "gpu_name": str(device.type),
        "sm": None,
        "vram_gb": None,
    }


def format_qwen35_clean_prompt(
    tokenizer: Any,
    prompt_text: str,
    *,
    enable_thinking: bool = False,
) -> str:
    """Render clean text-only Qwen3.5 prompt matching ``format_qwen35_signal_prompt`` boundaries."""
    if hasattr(tokenizer, "apply_chat_template"):
        msgs = [{"role": "user", "content": prompt_text}]
        try:
            return str(
                tokenizer.apply_chat_template(
                    msgs,
                    tokenize=False,
                    add_generation_prompt=True,
                    enable_thinking=bool(enable_thinking),
                )
            )
        except TypeError:
            try:
                return str(
                    tokenizer.apply_chat_template(
                        msgs,
                        tokenize=False,
                        add_generation_prompt=True,
                    )
                )
            except Exception:
                pass
        except Exception:
            pass
    think_block = "" if enable_thinking else "<think>\n\n</think>\n\n"
    return f"<|im_start|>user\n{prompt_text}<|im_end|>\n<|im_start|>assistant\n{think_block}"


def load_stage14b_frontend_checkpoint(
    ckpt_path: Path | str,
    *,
    expected_sha256: str | None = None,
    device: torch.device | str = "cpu",
    freeze_all: bool = True,
    seed: int = 14001,
) -> tuple[ReversibleIQFrontend, dict[str, Any]]:
    """Load SHA-256-verified Stage 14B ReversibleIQFrontend checkpoint and optionally freeze all params."""
    p = Path(ckpt_path)
    if not p.is_file():
        raise FileNotFoundError(f"Missing Stage 14B checkpoint: {p.name}")
    actual_sha = sha256_file(p)
    if expected_sha256 and actual_sha.lower() != str(expected_sha256).lower():
        raise RuntimeError(
            f"Stage 14B checkpoint SHA-256 mismatch: got {actual_sha}, expected {expected_sha256}"
        )

    payload = torch.load(p, map_location="cpu", weights_only=False)
    hidden_size = int(payload["hidden_size"])
    beta_init = float(payload["beta_init"])
    ablation_mode = str(payload["ablation_mode"])
    frontend = ReversibleIQFrontend(
        hidden_size=hidden_size,
        beta_init=beta_init,
        learn_beta=True,
        ablation_mode=ablation_mode,  # type: ignore[arg-type]
        seed=int(seed),
    )
    frontend.load_state_dict(payload["frontend_state_dict"], strict=True)
    frontend = frontend.to(device=torch.device(device))
    frontend.eval()
    if freeze_all:
        for param in frontend.parameters():
            param.requires_grad_(False)

    iso_err = frontend.max_isometry_error()
    if iso_err["max"] >= 1e-4:
        raise RuntimeError(f"Loaded Stage 14B frontend failed isometry check: {iso_err}")

    return frontend, {
        "schema": str(payload.get("schema", "")),
        "ablation_mode": ablation_mode,
        "hidden_size": hidden_size,
        "beta_init": beta_init,
        "sha256": actual_sha,
        "isometry_max_error": float(iso_err["max"]),
        "frozen": bool(freeze_all),
    }


def chunked_vocab_ce_and_kl_sum(
    student_hidden: torch.Tensor,
    teacher_hidden: torch.Tensor,
    lm_head: torch.nn.Module,
    student_labels: torch.Tensor,
    teacher_labels: torch.Tensor,
    *,
    chunk_size: int = 64,
    temperature: float = 1.0,
) -> tuple[torch.Tensor, torch.Tensor, int]:
    """Ordinal-aligned FP32 chunked CE + KL(p_teacher || p_student) on supervised tokens.

    Aligns student and teacher by supervised answer-token ordinal (including the first answer
    token predicted from the final assistant delimiter and terminal EOS) so differing prefix
    lengths (``P_stu != P_tea``) align bit-exactly without materializing ``[S, V]`` logits.
    """
    if float(temperature) <= 0.0:
        raise ValueError(f"temperature must be > 0, got {temperature}")
    shift_h_stu = student_hidden[:, :-1, :].reshape(-1, student_hidden.shape[-1])
    shift_y_stu = student_labels[:, 1:].reshape(-1)
    shift_h_tea = teacher_hidden[:, :-1, :].reshape(-1, teacher_hidden.shape[-1])
    shift_y_tea = teacher_labels[:, 1:].reshape(-1)

    idx_stu = torch.nonzero(shift_y_stu != -100, as_tuple=False).squeeze(-1)
    idx_tea = torch.nonzero(shift_y_tea != -100, as_tuple=False).squeeze(-1)
    n_stu = int(idx_stu.numel())
    n_tea = int(idx_tea.numel())
    if n_stu != n_tea:
        raise ValueError(f"Teacher/student supervised token count mismatch: student={n_stu}, teacher={n_tea}")
    if n_stu == 0:
        z = student_hidden.sum() * 0.0
        return z.float(), z.float(), 0

    y_stu_val = shift_y_stu.index_select(0, idx_stu)
    y_tea_val = shift_y_tea.index_select(0, idx_tea)
    if not bool(torch.equal(y_stu_val, y_tea_val)):
        raise ValueError("Ordinal-aligned teacher vs student target token IDs do not match")

    h_stu_val = shift_h_stu.index_select(0, idx_stu)
    h_tea_val = shift_h_tea.index_select(0, idx_tea)

    ce_acc = torch.zeros((), dtype=torch.float32, device=student_hidden.device)
    kl_acc = torch.zeros((), dtype=torch.float32, device=student_hidden.device)
    inv_t = 1.0 / float(temperature)
    c_sz = max(1, int(chunk_size))

    for st in range(0, n_stu, c_sz):
        en = min(st + c_sz, n_stu)
        logits_stu_c = lm_head(h_stu_val[st:en]).float()
        log_p_stu_t = F.log_softmax(logits_stu_c * inv_t, dim=-1)
        log_p_stu_ce = log_p_stu_t if inv_t == 1.0 else F.log_softmax(logits_stu_c, dim=-1)
        ce_acc = ce_acc + F.nll_loss(log_p_stu_ce, y_stu_val[st:en], reduction="sum")

        with torch.no_grad():
            logits_tea_c = lm_head(h_tea_val[st:en]).float()
            log_p_tea_t = F.log_softmax(logits_tea_c * inv_t, dim=-1)
        kl_c = F.kl_div(log_p_stu_t, log_p_tea_t, log_target=True, reduction="sum")
        if inv_t != 1.0:
            kl_c = kl_c * (float(temperature) ** 2)
        kl_acc = kl_acc + kl_c

    return ce_acc, kl_acc, n_stu


def verify_clean_bypass_parity(
    model: torch.nn.Module,
    tokenizer: Any,
    embed_layer: torch.nn.Module,
    *,
    device: torch.device,
    embed_dtype: torch.dtype,
    sample_prompt: str = "Check clean bypass parity.",
    gate_mode: GateMode = "prefix_latched",
    text_backbone: torch.nn.Module | None = None,
) -> dict[str, Any]:
    """Verify ``clean_bypass=True`` matches native ``model(...)`` logits bit-exactly."""
    tb = text_backbone if text_backbone is not None else model.model.language_model
    lm_head = model.lm_head
    prompt_str = format_qwen35_clean_prompt(tokenizer, sample_prompt, enable_thinking=False)
    ids = torch.tensor(_tokenize_ids(tokenizer, prompt_str), dtype=torch.long, device=device).unsqueeze(0)
    seq_len = int(ids.shape[1])
    attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
    pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)

    was_training = bool(model.training)
    model.eval()
    with torch.inference_mode():
        emb = embed_layer(ids).to(dtype=embed_dtype)
        nat_kw: dict[str, Any] = {"inputs_embeds": emb, "use_cache": False}
        if _backbone_accepts_kwarg(model, "attention_mask"):
            nat_kw["attention_mask"] = attn_mask
        if _backbone_accepts_kwarg(model, "position_ids"):
            nat_kw["position_ids"] = pos_ids
        with modality_gate_context(None):
            native_out = model(**nat_kw)
        native_logits = native_out["logits"] if isinstance(native_out, dict) else native_out.logits
        native_logits = native_logits[:, -1, :].float()

        st_bp = ModalityGateState(mode=gate_mode, gate_mask=None, clean_bypass=True)
        with modality_gate_context(st_bp):
            h_bp = _forward_text_backbone_train(tb, emb, attn_mask, pos_ids)
            bp_logits = lm_head(h_bp)[:, -1, :].float()

    if was_training:
        model.train()

    bypass_diff = float((bp_logits - native_logits).abs().max().item())
    return {
        "passed": bool(bypass_diff == 0.0),
        "clean_bypass_max_abs_diff": bypass_diff,
    }


def _infer_layer_layout(model: torch.nn.Module) -> tuple[frozenset[int], int]:
    _, layers = _locate_text_layers(model)
    n_layers = len(layers)
    if n_layers == QWEN35_NUM_TEXT_LAYERS:
        return QWEN35_FULL_ATTN_LAYER_INDICES, QWEN35_NUM_TEXT_LAYERS
    full_attn = frozenset(i for i, ly in enumerate(layers) if getattr(ly, "self_attn", None) is not None)
    return full_attn, n_layers


def verify_reloaded_checkpoint_invariants(
    *,
    model: torch.nn.Module,
    frontend: ReversibleIQFrontend,
    tokenizer: Any,
    c5_suite: PrimaryDevSuite,
    device: torch.device,
    embed_dtype: torch.dtype,
    text_backbone: torch.nn.Module | None = None,
    gate_mode: GateMode = "prefix_latched",
    num_stress_pages: int = 1000,
    num_weak_cases: int = 200,
    c5_batch_size: int = 16,
    raise_on_fail: bool = True,
) -> dict[str, Any]:
    """Execute full reload re-verification: clean bypass, Q1 EBQ fork, QR isometry, BF16 NRMSE, -30 dBc, C5."""
    embed_layer = model.get_input_embeddings()
    tb = text_backbone if text_backbone is not None else model.model.language_model
    lm_head = model.lm_head
    text_cfg = getattr(getattr(model, "config", None), "text_config", None)
    full_attn_layers, expected_num_layers = _infer_layer_layout(model)

    bypass_res = verify_clean_bypass_parity(
        model,
        tokenizer,
        embed_layer,
        device=device,
        embed_dtype=embed_dtype,
        sample_prompt="Reload invariant clean bypass verification.",
        gate_mode=gate_mode,
        text_backbone=tb,
    )

    was_training = bool(model.training)
    model.eval()
    frontend.eval()
    with torch.inference_mode():
        ebq_ids_root = torch.tensor(
            _tokenize_ids(tokenizer, "<|im_start|>user\n"), dtype=torch.long, device=device
        ).unsqueeze(0)
        ebq_sig = (
            torch.randn((1, TOTAL_PAGE_TOKENS, int(frontend.hidden_size)), dtype=torch.float32, device=device) * 0.05
        ).to(dtype=embed_dtype)
        ebq_root_emb = torch.cat([embed_layer(ebq_ids_root).to(dtype=embed_dtype), ebq_sig], dim=1)
        ebq_sig_mask = torch.zeros((1, int(ebq_root_emb.shape[1])), dtype=torch.bool, device=device)
        ebq_sig_mask[:, int(ebq_ids_root.shape[1]) :] = True
        qa_ids = torch.tensor(_tokenize_ids(tokenizer, "\nCompare RMS amplitude."), dtype=torch.long, device=device).unsqueeze(0)
        qb_ids = torch.tensor(_tokenize_ids(tokenizer, "\nEstimate frequency offset."), dtype=torch.long, device=device).unsqueeze(0)
        cont_a = embed_layer(qa_ids).to(dtype=embed_dtype)
        cont_b = embed_layer(qb_ids).to(dtype=embed_dtype)
        step_a = [
            embed_layer(torch.tensor([[10 + k]], dtype=torch.long, device=device)).to(dtype=embed_dtype)
            for k in range(3)
        ]
        step_b = [
            embed_layer(torch.tensor([[20 + k]], dtype=torch.long, device=device)).to(dtype=embed_dtype)
            for k in range(3)
        ]

    ebq_gate = verify_ebq_hybrid_cache_fork(
        tb,
        lm_head,
        root_embeds=ebq_root_emb,
        root_signal_mask=ebq_sig_mask,
        cont_a_embeds=cont_a,
        step_a_embeds=step_a,
        cont_b_embeds=cont_b,
        step_b_embeds=step_b,
        text_config=text_cfg,
        gate_mode=gate_mode if gate_mode in ("prefix_latched", "token_only", "ungated") else "prefix_latched",
        full_attn_layers=full_attn_layers,
        expected_num_layers=expected_num_layers,
    )

    if was_training:
        model.train()

    rev_audit = run_post_train_reversibility_audit(
        frontend,
        device=device,
        out_dtype=torch.bfloat16,
        num_stress_pages=int(num_stress_pages),
        num_weak_cases=int(num_weak_cases),
    )
    c5_res = verify_c5_checkpoint_collision_separation(
        frontend,
        c5_suite,
        batch_size=int(c5_batch_size),
    )

    iso_err = float(rev_audit["isometry_max_error"])
    bf16_frac = float(rev_audit["bf16_nrmse_lt_2pct_frac"])
    sil_abs = float(rev_audit["silence_max_abs"])
    weak_rec = float(rev_audit["weak_30dbc_recovery"])
    bypass_diff = float(bypass_res["clean_bypass_max_abs_diff"])

    failed_checks: list[str] = []
    if bypass_diff != 0.0:
        failed_checks.append(f"clean_bypass_max_abs_diff={bypass_diff}")
    if not bool(ebq_gate.get("passed", False)):
        failed_checks.append("ebq_fork_release_gate")
    if iso_err >= 1e-4:
        failed_checks.append(f"isometry_max_error={iso_err}")
    if bf16_frac < 0.99:
        failed_checks.append(f"bf16_nrmse_lt_2pct_frac={bf16_frac}")
    if sil_abs != 0.0:
        failed_checks.append(f"silence_max_abs={sil_abs}")
    if weak_rec < 0.95:
        failed_checks.append(f"weak_30dbc_recovery={weak_rec}")
    if not bool(c5_res.get("passed", False)):
        failed_checks.append("c5_collision_admission")

    passed = len(failed_checks) == 0
    if raise_on_fail and not passed:
        raise RuntimeError(f"Reload invariant verification failed: {failed_checks}")

    return {
        "passed": bool(passed),
        "failed_checks": failed_checks,
        "clean_bypass_max_abs_diff": bypass_diff,
        "isometry_max_error": iso_err,
        "bf16_nrmse_lt_2pct_frac": bf16_frac,
        "silence_max_abs": sil_abs,
        "weak_30dbc_recovery": weak_rec,
        "reversibility_audit": rev_audit,
        "ebq_fork_release_gate": ebq_gate,
        "c5_collision_admission": c5_res,
    }


def seed_lora_init_rng(seed: int) -> None:
    """Seed both CPU and CUDA PyTorch RNGs deterministically before LoRA injection."""
    s = int(seed)
    torch.manual_seed(s)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(s)


def compute_state_dict_sha256(state_dict: Mapping[str, torch.Tensor]) -> str:
    """Compute canonical CPU-FP32 SHA-256 digest over a tensor mapping."""
    h = hashlib.sha256()
    for key in sorted(state_dict.keys()):
        t = state_dict[key].detach().to(device="cpu", dtype=torch.float32).contiguous()
        h.update(key.encode("utf-8"))
        h.update(b"|")
        h.update(str(tuple(t.shape)).encode("ascii"))
        h.update(b"|")
        h.update(t.reshape(-1).view(torch.uint8).numpy().tobytes())
    return h.hexdigest()


def extract_lora_state_dict(model: torch.nn.Module) -> dict[str, torch.Tensor]:
    """Extract canonical CPU FP32 LoRA A/B state dict."""
    return {
        k: v.detach().to(device="cpu", dtype=torch.float32).clone()
        for k, v in model.state_dict().items()
        if k.endswith(".lora_A") or k.endswith(".lora_B")
    }


def save_shared_lora_init(
    model: torch.nn.Module,
    path: Path | str,
    *,
    seed: int = 15002,
    lora_cfg: Mapping[str, Any] | None = None,
    expected_wrapped_modules: int | None = 200,
    expected_trainable_params: int | None = 60_948_480,
) -> dict[str, Any]:
    """Serialize initial zero-B LoRA weights with file & canonical CPU-FP32 tensor SHA-256."""
    lora_sd = extract_lora_state_dict(model)
    n_mods = len(lora_sd) // 2
    n_params = sum(int(v.numel()) for v in lora_sd.values())
    if len(lora_sd) == 0 or (len(lora_sd) % 2) != 0:
        raise ValueError(f"Expected paired lora_A/lora_B tensors, got {len(lora_sd)} keys")
    if expected_wrapped_modules is not None and n_mods != int(expected_wrapped_modules):
        raise ValueError(f"Expected {expected_wrapped_modules} wrapped modules, got {n_mods}")
    if expected_trainable_params is not None and n_params != int(expected_trainable_params):
        raise ValueError(f"Expected {expected_trainable_params} LoRA params, got {n_params}")
    for k, v in lora_sd.items():
        if k.endswith(".lora_B") and int(torch.count_nonzero(v).item()) != 0:
            raise ValueError(f"Initial LoRA B factor {k} must be strictly zero-initialized")

    tensor_sha = compute_state_dict_sha256(lora_sd)
    out_p = Path(path).resolve()
    out_p.parent.mkdir(parents=True, exist_ok=True)
    torch.save(
        {
            "schema": "stage15_shared_lora_init_v1",
            "seed": int(seed),
            "lora_cfg": dict(lora_cfg or {}),
            "num_wrapped_modules": int(n_mods),
            "total_lora_params": int(n_params),
            "lora_state_sha256": tensor_sha,
            "lora_state_dict": lora_sd,
        },
        out_p,
    )
    return {
        "path": str(out_p),
        "filename": out_p.name,
        "seed": int(seed),
        "num_wrapped_modules": int(n_mods),
        "total_lora_params": int(n_params),
        "file_sha256": sha256_file(out_p),
        "lora_state_sha256": tensor_sha,
    }


def load_shared_lora_init(
    model: torch.nn.Module,
    path: Path | str,
    *,
    device: torch.device,
    expected_seed: int | None = 15002,
    expected_state_sha256: str | None = None,
    expected_file_sha256: str | None = None,
) -> dict[str, Any]:
    """Load and SHA-256-verify shared serialized initial LoRA weights into ``model``."""
    p = Path(path).resolve()
    if not p.is_file():
        raise FileNotFoundError(f"Missing shared LoRA init artifact: {p}")
    actual_file_sha = sha256_file(p)
    if expected_file_sha256 and actual_file_sha.lower() != str(expected_file_sha256).lower():
        raise RuntimeError(f"Shared LoRA init file SHA-256 mismatch: {actual_file_sha} vs {expected_file_sha256}")

    payload = torch.load(p, map_location="cpu", weights_only=True)
    if payload.get("schema") != "stage15_shared_lora_init_v1":
        raise ValueError(f"Unexpected shared LoRA init schema: {payload.get('schema')!r}")
    if expected_seed is not None and int(payload.get("seed", -1)) != int(expected_seed):
        raise ValueError(f"Shared LoRA init seed mismatch: {payload.get('seed')} != {expected_seed}")

    lora_sd = payload.get("lora_state_dict")
    if not isinstance(lora_sd, dict) or not lora_sd:
        raise ValueError("Shared LoRA init payload missing lora_state_dict")
    recomputed_sha = compute_state_dict_sha256(lora_sd)
    if recomputed_sha != str(payload.get("lora_state_sha256", "")):
        raise RuntimeError("Shared LoRA init payload failed internal lora_state_sha256 integrity check")
    if expected_state_sha256 and recomputed_sha.lower() != str(expected_state_sha256).lower():
        raise RuntimeError(
            f"Shared LoRA init state SHA-256 mismatch: {recomputed_sha} vs {expected_state_sha256}"
        )

    model_sd = model.state_dict()
    expected_keys = {k for k in model_sd if k.endswith(".lora_A") or k.endswith(".lora_B")}
    if set(lora_sd.keys()) != expected_keys:
        raise ValueError(f"Shared LoRA key mismatch: {len(lora_sd)} vs expected {len(expected_keys)}")
    for k, v in lora_sd.items():
        if k.endswith(".lora_B") and int(torch.count_nonzero(v).item()) != 0:
            raise ValueError(f"Shared LoRA init {k} is not zero-initialized")

    moved = {k: v.to(device=device, dtype=model_sd[k].dtype) for k, v in lora_sd.items()}
    model.load_state_dict(moved, strict=False)
    loaded_sha = compute_state_dict_sha256(extract_lora_state_dict(model))
    if loaded_sha != recomputed_sha:
        raise RuntimeError(f"Loaded LoRA state SHA-256 mismatch: {loaded_sha} vs {recomputed_sha}")

    return {
        "path": str(p),
        "filename": p.name,
        "seed": int(payload["seed"]),
        "num_wrapped_modules": int(payload["num_wrapped_modules"]),
        "total_lora_params": int(payload["total_lora_params"]),
        "file_sha256": actual_file_sha,
        "lora_state_sha256": loaded_sha,
    }


def configure_frontend_trainability(
    frontend: ReversibleIQFrontend,
    *,
    train_frontend: bool,
) -> list[torch.nn.Parameter]:
    """Freeze all frontend params (Arm A) OR unfreeze strictly the 3 QR raw_weight matrices (Arm B)."""
    for p in frontend.parameters():
        p.requires_grad_(False)
    if not train_frontend:
        frontend.eval()
        return []

    frontend.train()
    proj_params = [
        frontend.raw_proj.raw_weight,
        frontend.spec_proj.raw_weight,
        frontend.meta_proj.raw_weight,
    ]
    for p in proj_params:
        p.requires_grad_(True)

    for bname in ("raw_proj", "spec_proj", "meta_proj"):
        lb = getattr(frontend, bname).log_beta
        if lb.requires_grad:
            raise RuntimeError(f"Invariant violation: {bname}.log_beta must remain frozen")
    return proj_params


def snapshot_frontend_q_and_hashes(frontend: ReversibleIQFrontend) -> dict[str, Any]:
    """Snapshot frontend SHA-256, per-branch log_beta SHA-256 hashes, and effective Q matrices."""
    fe_sha = compute_state_dict_sha256(frontend.state_dict())
    beta_hashes = {
        f"{b}.log_beta": compute_state_dict_sha256({f"{b}.log_beta": getattr(frontend, b).log_beta})
        for b in ("raw_proj", "spec_proj", "meta_proj")
    }
    q_mats = {
        b: getattr(frontend, b).orthogonal_weight().detach().cpu().clone()
        for b in ("raw_proj", "spec_proj", "meta_proj")
    }
    return {
        "frontend_state_sha256": fe_sha,
        "log_beta_hashes": beta_hashes,
        "q_matrices": q_mats,
    }


def verify_zero_init_adapter_parity(
    model: torch.nn.Module,
    tokenizer: Any,
    embed_layer: torch.nn.Module,
    *,
    device: torch.device,
    embed_dtype: torch.dtype,
    sample_prompt: str = "Verify zero-init parity for Stage 15 gated LoRA.",
    text_backbone: torch.nn.Module | None = None,
) -> dict[str, Any]:
    """Verify both clean_bypass=True and zero-init active prefix_latched match native Qwen bit-exactly."""
    tb = text_backbone if text_backbone is not None else model.model.language_model
    lm_head = model.lm_head
    prompt_str = format_qwen35_clean_prompt(tokenizer, sample_prompt, enable_thinking=False)
    ids = torch.tensor(_tokenize_ids(tokenizer, prompt_str), dtype=torch.long, device=device).unsqueeze(0)
    seq_len = int(ids.shape[1])
    attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
    pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)

    was_training = bool(model.training)
    model.eval()
    with torch.inference_mode():
        emb = embed_layer(ids).to(dtype=embed_dtype)
        nat_kw: dict[str, Any] = {"inputs_embeds": emb, "use_cache": False}
        if _backbone_accepts_kwarg(model, "attention_mask"):
            nat_kw["attention_mask"] = attn_mask
        if _backbone_accepts_kwarg(model, "position_ids"):
            nat_kw["position_ids"] = pos_ids
        with modality_gate_context(None):
            native_out = model(**nat_kw)
        native_logits = native_out["logits"] if isinstance(native_out, dict) else native_out.logits
        native_logits = native_logits[:, -1, :].float()

        st_bypass = ModalityGateState(mode="prefix_latched", gate_mask=None, clean_bypass=True)
        with modality_gate_context(st_bypass):
            h_bp = _forward_text_backbone_train(tb, emb, attn_mask, pos_ids)
            bp_logits = lm_head(h_bp)[:, -1, :].float()

        sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=device)
        sig_mask[:, max(0, seq_len // 3) : max(1, (2 * seq_len) // 3)] = True
        st_active, _ = build_causal_gate_mask(
            "prefix_latched",
            batch_size=1,
            seq_len=seq_len,
            signal_token_mask=sig_mask,
            device=device,
        )
        with modality_gate_context(st_active):
            h_act = _forward_text_backbone_train(tb, emb, attn_mask, pos_ids)
            act_logits = lm_head(h_act)[:, -1, :].float()

    if was_training:
        model.train()

    bypass_diff = float((bp_logits - native_logits).abs().max().item())
    active_diff = float((act_logits - native_logits).abs().max().item())
    active_vs_bp_diff = float((act_logits - bp_logits).abs().max().item())
    passed = (bypass_diff == 0.0) and (active_diff == 0.0) and (active_vs_bp_diff == 0.0)
    return {
        "passed": bool(passed),
        "clean_bypass_max_abs_diff": bypass_diff,
        "zero_init_active_max_abs_diff": active_diff,
        "active_vs_bypass_max_abs_diff": active_vs_bp_diff,
    }


def _load_qwen35_with_gated_lora(
    model_id: str = PINNED_MODEL_ID,
    revision: str = PINNED_REVISION,
    *,
    device: torch.device,
    rank: int = 32,
    alpha: float = 32.0,
    dropout: float = 0.0,
    expected_wrapped_modules: int = 200,
    expected_trainable_params: int = 60_948_480,
    drop_visual_tower: bool = True,
    seed: int | None = None,
) -> tuple[Any, Any, dict[str, Any]]:
    """Lazy-import transformers, load BF16 Qwen3.5-4B, seed CPU+CUDA, inject rank-32 gated LoRA."""
    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration  # noqa: WPS433

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False

    tokenizer = AutoTokenizer.from_pretrained(model_id, revision=revision, trust_remote_code=False)
    tokenizer.padding_side = "left"
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0

    try:
        model = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id,
            revision=revision,
            dtype=torch.bfloat16,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    except TypeError:
        model = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id,
            revision=revision,
            torch_dtype=torch.bfloat16,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    model = model.to(device=device, dtype=torch.bfloat16)

    if seed is not None:
        seed_lora_init_rng(int(seed))

    audit = inject_gated_lora_qwen35(
        model,
        rank=int(rank),
        alpha=float(alpha),
        dropout=float(dropout),
        freeze_base=True,
    )
    if not audit["audit_passed"]:
        raise RuntimeError(f"Gated LoRA injection audit failed: {audit}")
    if int(audit["num_wrapped_modules"]) != int(expected_wrapped_modules):
        raise RuntimeError(
            f"Expected {expected_wrapped_modules} wrapped modules, got {audit['num_wrapped_modules']}"
        )
    if int(audit["total_lora_params"]) != int(expected_trainable_params):
        raise RuntimeError(
            f"Expected {expected_trainable_params} trainable LoRA params, got {audit['total_lora_params']}"
        )

    if drop_visual_tower:
        if hasattr(model, "model") and hasattr(model.model, "visual"):
            model.model.visual = None
        if hasattr(model, "visual"):
            model.visual = None

    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    return model, tokenizer, audit


def build_train_real_iq_pool(
    asset_ids: Sequence[str],
    *,
    local_real_dir: Path | str | None = None,
    cache_dir: Path | str | None = None,
    max_pages_per_asset: int = 128,
    min_pages: int = 128,
    allow_remote_fetch: bool = True,
) -> tuple[list[ModelVisibleIQPage], dict[str, Any]]:
    """Build strictly train-split irrelevant real I/Q pool (CTTC/CAMRAS only, zero Madrid ADS-B/CSI)."""
    if not asset_ids:
        raise ValueError("asset_ids must be non-empty")

    local_dir = Path(local_real_dir) if local_real_dir is not None else None
    pages_pool: list[ModelVisibleIQPage] = []
    used_records: list[dict[str, str]] = []
    asset_summaries: list[dict[str, Any]] = []
    fetch_warnings: list[str] = []

    for aid in asset_ids:
        if "madrid_adsb" in aid.lower():
            raise ValueError(f"Madrid ADS-B ({aid!r}) is reserved for Stage 16 and strictly forbidden in Stage 15 training")
        if aid not in PUBLIC_RF_ASSETS:
            raise KeyError(f"Unknown public asset_id={aid!r}")
        asset = PUBLIC_RF_ASSETS[aid]
        if asset.modality != "iq":
            raise ValueError(f"Stage 15 anchor pool requires I/Q modality, got {asset.modality!r} for {aid!r}")
        sp = assign_parent_group_split(asset.source_family, asset.parent_group_id)
        if sp != "train":
            raise ValueError(
                f"Asset {aid!r} ({asset.source_family}::{asset.parent_group_id}) hashes to split={sp!r}, expected 'train'"
            )

        local_candidate = (local_dir / asset.filename) if local_dir is not None else None
        asset_path: Path | None = None
        if local_candidate is not None and local_candidate.is_file() and local_candidate.stat().st_size > 0:
            asset_path = local_candidate
        elif allow_remote_fetch:
            try:
                max_b = 4_194_304 if asset.binary_format == "ci16_le" else None
                asset_path, _ = fetch_public_asset(
                    aid,
                    cache_dir=Path(cache_dir) if cache_dir is not None else None,
                    max_bytes=max_b,
                    timeout_s=45,
                )
            except Exception as exc:
                fetch_warnings.append(f"{aid}: {type(exc).__name__}")
                continue
        else:
            continue

        if asset_path is None or not asset_path.is_file():
            continue

        try:
            if asset.binary_format == "ci16_le":
                decoded = decode_ci16_le_pages(
                    asset_path,
                    sample_rate_hz=asset.sample_rate_hz,
                    center_freq_hz=asset.center_freq_hz,
                    max_pages=int(max_pages_per_asset),
                    overlap_samples=0,
                )
            elif asset.binary_format == "tar_gz":
                decoded = load_cttc_tar_pages(
                    asset_path,
                    skip_tx_silence=True,
                    overlap_samples=0,
                    max_pages=int(max_pages_per_asset),
                )
            else:
                continue
        except Exception as exc:
            fetch_warnings.append(f"{aid}:decode:{type(exc).__name__}")
            continue

        for pg in decoded:
            pg.assert_clean()
        if decoded:
            pages_pool.extend(decoded)
            used_records.append(
                {
                    "source_family": asset.source_family,
                    "parent_group_id": asset.parent_group_id,
                    "split": "train",
                }
            )
            asset_summaries.append(
                {
                    "asset_id": aid,
                    "source_family": asset.source_family,
                    "parent_group_id": asset.parent_group_id,
                    "pages_loaded": len(decoded),
                }
            )

    # Verify zero overlap against EVERY dev and test group in PUBLIC_RF_ASSETS
    audit_rows = list(used_records)
    for asset in PUBLIC_RF_ASSETS.values():
        sp_all = assign_parent_group_split(asset.source_family, asset.parent_group_id)
        if sp_all in ("dev", "test"):
            audit_rows.append(
                {
                    "source_family": asset.source_family,
                    "parent_group_id": asset.parent_group_id,
                    "split": sp_all,
                }
            )
    overlap_audit = verify_zero_group_overlap(audit_rows)
    if not overlap_audit["zero_overlap_passed"]:
        raise RuntimeError(f"Stage 15 real I/Q anchor pool failed zero-overlap audit: {overlap_audit}")
    if len(pages_pool) < int(min_pages):
        raise RuntimeError(
            f"Real I/Q train anchor pool has only {len(pages_pool)} pages (< min_pages={min_pages}); warnings={fetch_warnings}"
        )

    return pages_pool, {
        "zero_overlap_passed": True,
        "total_real_pages": len(pages_pool),
        "num_train_assets_loaded": len(asset_summaries),
        "assets": asset_summaries,
        "fetch_warnings": fetch_warnings,
    }


def generate_stage15_train_anchors(
    num_anchors: int,
    *,
    seed: int = 151500,
) -> list[dict[str, str]]:
    """Generate deterministic train-only short-answer anchors strictly disjoint from Q4 5k/IFEval."""
    rng = np.random.default_rng(int(seed))
    anchors: list[dict[str, str]] = []
    for idx in range(int(num_anchors)):
        kind = idx % 4
        if kind == 0:
            # Arithmetic & linear reasoning (distinct templates from Q4)
            a = int(rng.integers(12, 95))
            b = int(rng.integers(7, 64))
            c = int(rng.integers(3, 19))
            ans = (a + b) * c
            prompt = (
                f"Compute ({a} + {b}) * {c}. Reply with ONLY the integer value and nothing else."
            )
            answer = str(ans)
        elif kind == 1:
            # EM/DSP conceptual & unit-identity drill (purely text, no waveform numbers)
            sub_idx = (idx // 4) % 4
            if sub_idx == 0:
                khz = int(rng.integers(25, 950))
                prompt = f"Convert {khz} kHz to Hz. Reply with a single number followed by 'Hz'."
                answer = f"{khz * 1000} Hz"
            elif sub_idx == 1:
                ms_val = int(rng.integers(2, 50))
                fs_khz = int(rng.choice([100, 200, 500, 1000]))
                samples = ms_val * fs_khz
                prompt = (
                    f"At a sample rate of {fs_khz} kHz, how many samples span {ms_val} ms? "
                    f"Reply with ONLY the integer count."
                )
                answer = str(samples)
            elif sub_idx == 2:
                ratio = int(rng.choice([2, 4, 10, 100]))
                db_str = {2: "6.02", 4: "12.04", 10: "20.00", 100: "40.00"}[ratio]
                prompt = (
                    f"What is an amplitude ratio of {ratio}:1 expressed in dB (rounded to 2 decimal places)? "
                    f"Reply with '<value> dB'."
                )
                answer = f"{db_str} dB"
            else:
                prompt = (
                    "For an uncalibrated complex baseband receiver without gain calibration, "
                    "is absolute power in dBm identifiable from raw ADC units alone? Answer 'yes' or 'no'."
                )
                answer = "no"
        elif kind == 2:
            # Short JSON key-order & formatting anchor (matches strict JSON style)
            v1 = int(rng.integers(10, 99))
            v2 = int(rng.integers(10, 99))
            op = "sum" if (idx % 2 == 0) else "diff"
            res = (v1 + v2) if op == "sum" else (v1 - v2)
            prompt = (
                f"Return a single minified JSON object with keys \"op\" and \"value\" for the {op} of {v1} and {v2} "
                f"({v1} {'+' if op == 'sum' else '-'} {v2})."
            )
            answer = json.dumps({"op": op, "value": res}, separators=(",", ":"))
        else:
            # Short logical ordering / set cardinality
            nums = rng.choice(np.arange(10, 99), size=4, replace=False).tolist()
            pick_max = bool(idx % 2 == 0)
            prompt = (
                f"Given the integers {nums}, output ONLY the {'largest' if pick_max else 'smallest'} integer."
            )
            answer = str(max(nums) if pick_max else min(nums))

        anchors.append(
            {
                "anchor_id": f"s15_anc_{idx:06d}",
                "prompt_text": prompt,
                "gold_answer": answer,
            }
        )
    return anchors


def prepare_stage15_grounded_tensors(
    ex: AtomicWaveformExample,
    frontend: ReversibleIQFrontend,
    tokenizer: Any,
    embed_layer: torch.nn.Module,
    *,
    device: torch.device,
    embed_dtype: torch.dtype,
    max_seq_len: int = 1024,
    enable_thinking: bool = False,
    train_frontend: bool | None = None,
    pretokenized: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Prepare a Stage 15 grounded example; supports frozen (Arm A) or differentiable QR (Arm B)."""
    if pretokenized is not None:
        pre_ids_list = list(pretokenized["pre_ids"])
        post_ids_list = list(pretokenized["post_ids"])
        ans_ids_list = list(pretokenized["ans_ids"])
    else:
        pre_str, post_str = format_qwen35_signal_prompt(tokenizer, ex.prompt_text, enable_thinking=enable_thinking)
        pre_ids_list = _tokenize_ids(tokenizer, pre_str)
        post_ids_list = _tokenize_ids(tokenizer, post_str)
        eos_id = int(getattr(tokenizer, "eos_token_id", 0) or 0)
        ans_ids_list = _tokenize_ids(tokenizer, ex.gold_json) + [eos_id]

    sig_len = len(ex.pages) * TOTAL_PAGE_TOKENS
    total_len = len(pre_ids_list) + sig_len + len(post_ids_list) + len(ans_ids_list)
    if total_len > int(max_seq_len):
        raise ValueError(f"Conversation {ex.example_id} length {total_len} exceeds max_seq_len={max_seq_len}")

    pre_ids = torch.tensor(pre_ids_list, dtype=torch.long, device=device).unsqueeze(0)
    post_ids = torch.tensor(post_ids_list, dtype=torch.long, device=device).unsqueeze(0)
    ans_ids = torch.tensor(ans_ids_list, dtype=torch.long, device=device).unsqueeze(0)

    eff_train_fe = (
        any(p.requires_grad for p in frontend.parameters())
        if train_frontend is None
        else bool(train_frontend)
    )
    with torch.no_grad():
        pre_e = embed_layer(pre_ids).to(dtype=embed_dtype)
        post_e = embed_layer(post_ids).to(dtype=embed_dtype)
        ans_e = embed_layer(ans_ids).to(dtype=embed_dtype)
    iq_np = np.stack(ex.pages, axis=0)
    if eff_train_fe:
        with torch.amp.autocast(device_type=device.type, enabled=False):
            sig_e = frontend.forward_pages(iq_np, ex.metadata, out_dtype=embed_dtype)
        if not sig_e.requires_grad:
            raise RuntimeError("Arm B grounded student path requires sig_e.requires_grad == True")
    else:
        with torch.no_grad():
            sig_e = frontend.forward_pages(iq_np, ex.metadata, out_dtype=embed_dtype)

    inputs_embeds = torch.cat([pre_e, sig_e, post_e, ans_e], dim=1)
    if bool(inputs_embeds.requires_grad) != bool(eff_train_fe):
        raise RuntimeError(
            f"Grounded inputs_embeds.requires_grad={inputs_embeds.requires_grad} != expected {eff_train_fe}"
        )
    seq_len = int(inputs_embeds.shape[1])
    attention_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
    position_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)

    prompt_toks = len(pre_ids_list) + sig_len + len(post_ids_list)
    labels = torch.tensor([-100] * prompt_toks + ans_ids_list, dtype=torch.long, device=device).unsqueeze(0)

    sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=device)
    sig_mask[:, len(pre_ids_list) : len(pre_ids_list) + sig_len] = True

    return {
        "kind": "grounded",
        "inputs_embeds": inputs_embeds,
        "attention_mask": attention_mask,
        "position_ids": position_ids,
        "labels": labels,
        "signal_token_mask": sig_mask,
        "nonpad_tokens": seq_len,
        "sup_tokens": len(ans_ids_list),
        "teacher_nonpad_tokens": 0,
    }


def prepare_stage15_anchor_tensors(
    anchor: Mapping[str, str],
    arm: GateMode,
    real_page: ModelVisibleIQPage | None,
    frontend: ReversibleIQFrontend | None,
    tokenizer: Any,
    embed_layer: torch.nn.Module,
    *,
    device: torch.device,
    embed_dtype: torch.dtype,
    max_seq_len: int = 1024,
    enable_thinking: bool = False,
    train_frontend: bool | None = None,
    pretokenized: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Prepare Q3 anchor tensors: attached irrelevant real I/Q + clean teacher for gated arms, or clean CE for ungated."""
    prompt_text = str(anchor["prompt_text"])
    gold_answer = str(anchor["gold_answer"])
    if pretokenized is not None:
        ans_ids_list = list(pretokenized["ans_ids"])
        clean_prompt_ids = list(pretokenized["clean_prompt_ids"])
    else:
        eos_id = int(getattr(tokenizer, "eos_token_id", 0) or 0)
        ans_ids_list = _tokenize_ids(tokenizer, gold_answer) + [eos_id]
        clean_prompt_str = format_qwen35_clean_prompt(tokenizer, prompt_text, enable_thinking=enable_thinking)
        clean_prompt_ids = _tokenize_ids(tokenizer, clean_prompt_str)

    teacher_seq_len = len(clean_prompt_ids) + len(ans_ids_list)
    if teacher_seq_len > int(max_seq_len):
        raise ValueError(f"Anchor {anchor.get('anchor_id')} clean len {teacher_seq_len} > max_seq_len={max_seq_len}")

    teacher_ids = torch.tensor(clean_prompt_ids + ans_ids_list, dtype=torch.long, device=device).unsqueeze(0)
    teacher_labels = torch.tensor(
        [-100] * len(clean_prompt_ids) + ans_ids_list, dtype=torch.long, device=device
    ).unsqueeze(0)
    teacher_attn = torch.ones((1, teacher_seq_len), dtype=torch.long, device=device)
    teacher_pos = torch.arange(teacher_seq_len, dtype=torch.long, device=device).unsqueeze(0)

    if arm == "ungated":
        with torch.no_grad():
            stu_emb = embed_layer(teacher_ids).to(dtype=embed_dtype)
        return {
            "kind": "anchor_clean",
            "inputs_embeds": stu_emb,
            "attention_mask": teacher_attn,
            "position_ids": teacher_pos,
            "labels": teacher_labels,
            "signal_token_mask": None,
            "teacher_embeds": None,
            "teacher_attention_mask": None,
            "teacher_position_ids": None,
            "teacher_labels": None,
            "nonpad_tokens": teacher_seq_len,
            "sup_tokens": len(ans_ids_list),
            "teacher_nonpad_tokens": 0,
        }

    if real_page is None or frontend is None:
        raise ValueError(f"Arm {arm!r} requires real_page and frontend for attached Q3 anchors")

    if pretokenized is not None and "pre_ids" in pretokenized and "post_ids" in pretokenized:
        pre_ids_list = list(pretokenized["pre_ids"])
        post_ids_list = list(pretokenized["post_ids"])
    else:
        pre_str, post_str = format_qwen35_signal_prompt(tokenizer, prompt_text, enable_thinking=enable_thinking)
        pre_ids_list = _tokenize_ids(tokenizer, pre_str)
        post_ids_list = _tokenize_ids(tokenizer, post_str)

    sig_len = TOTAL_PAGE_TOKENS
    stu_seq_len = len(pre_ids_list) + sig_len + len(post_ids_list) + len(ans_ids_list)
    if stu_seq_len > int(max_seq_len):
        raise ValueError(f"Anchor {anchor.get('anchor_id')} attached len {stu_seq_len} > max_seq_len={max_seq_len}")

    pre_ids = torch.tensor(pre_ids_list, dtype=torch.long, device=device).unsqueeze(0)
    post_ids = torch.tensor(post_ids_list, dtype=torch.long, device=device).unsqueeze(0)
    ans_ids = torch.tensor(ans_ids_list, dtype=torch.long, device=device).unsqueeze(0)

    eff_train_fe = (
        any(p.requires_grad for p in frontend.parameters())
        if train_frontend is None
        else bool(train_frontend)
    )
    with torch.no_grad():
        pre_e = embed_layer(pre_ids).to(dtype=embed_dtype)
        post_e = embed_layer(post_ids).to(dtype=embed_dtype)
        ans_e = embed_layer(ans_ids).to(dtype=embed_dtype)
        tea_e = embed_layer(teacher_ids).to(dtype=embed_dtype)

    if eff_train_fe:
        with torch.amp.autocast(device_type=device.type, enabled=False):
            sig_e = frontend.forward_pages(
                real_page.iq[None, None, :],
                [[real_page.metadata]],
                out_dtype=embed_dtype,
            )
        if not sig_e.requires_grad:
            raise RuntimeError("Arm B attached-anchor student path requires sig_e.requires_grad == True")
    else:
        with torch.no_grad():
            sig_e = frontend.forward_pages(
                real_page.iq[None, None, :],
                [[real_page.metadata]],
                out_dtype=embed_dtype,
            )

    stu_emb = torch.cat([pre_e, sig_e, post_e, ans_e], dim=1)
    if bool(stu_emb.requires_grad) != bool(eff_train_fe):
        raise RuntimeError(
            f"Anchor stu_emb.requires_grad={stu_emb.requires_grad} != expected {eff_train_fe}"
        )
    stu_attn = torch.ones((1, stu_seq_len), dtype=torch.long, device=device)
    stu_pos = torch.arange(stu_seq_len, dtype=torch.long, device=device).unsqueeze(0)
    stu_labels = torch.tensor(
        [-100] * (len(pre_ids_list) + sig_len + len(post_ids_list)) + ans_ids_list,
        dtype=torch.long,
        device=device,
    ).unsqueeze(0)
    sig_mask = torch.zeros((1, stu_seq_len), dtype=torch.bool, device=device)
    sig_mask[:, len(pre_ids_list) : len(pre_ids_list) + sig_len] = True

    return {
        "kind": "anchor_kl",
        "inputs_embeds": stu_emb,
        "attention_mask": stu_attn,
        "position_ids": stu_pos,
        "labels": stu_labels,
        "signal_token_mask": sig_mask,
        "teacher_embeds": tea_e,
        "teacher_attention_mask": teacher_attn,
        "teacher_position_ids": teacher_pos,
        "teacher_labels": teacher_labels,
        "nonpad_tokens": stu_seq_len,
        "sup_tokens": len(ans_ids_list),
        "teacher_nonpad_tokens": teacher_seq_len,
    }


def _forward_text_backbone_train(
    text_backbone: torch.nn.Module,
    inputs_embeds: torch.Tensor,
    attention_mask: torch.Tensor,
    position_ids: torch.Tensor,
) -> torch.Tensor:
    kwargs: dict[str, Any] = {"inputs_embeds": inputs_embeds}
    if _backbone_accepts_kwarg(text_backbone, "attention_mask"):
        kwargs["attention_mask"] = attention_mask
    if _backbone_accepts_kwarg(text_backbone, "position_ids"):
        kwargs["position_ids"] = position_ids
    if _backbone_accepts_kwarg(text_backbone, "use_cache"):
        kwargs["use_cache"] = False
    out = text_backbone(**kwargs)
    return _extract_hidden_states(out)


def compute_and_backward_stage15_example(
    *,
    model: torch.nn.Module,
    text_backbone: torch.nn.Module,
    lm_head: torch.nn.Module,
    arm: GateMode,
    prep: Mapping[str, Any],
    n_sup_window: int,
    chunk_size: int = 64,
    anchor_ce_weight: float = 1.0,
    anchor_kl_weight: float = 1.0,
    anchor_kl_temperature: float = 1.0,
    do_backward: bool = True,
) -> dict[str, float]:
    """Run teacher (if Q3 anchor) + student forward AND backward strictly inside ``modality_gate_context``.

    Note: ``inputs_embeds.requires_grad`` is NOT asserted because the frontend is frozen in Stage 15;
    gradients flow directly into ``PrefixLatchedLoRALinear`` parameters inside ``text_backbone``.
    """
    if arm == "frozen":
        raise ValueError("arm='frozen' has no trainable parameters and cannot execute training steps")

    stu_emb = prep["inputs_embeds"]
    stu_attn = prep["attention_mask"]
    stu_pos = prep["position_ids"]
    stu_labels = prep["labels"]
    sig_mask = prep["signal_token_mask"]
    seq_len = int(stu_emb.shape[1])
    denom = float(max(1, int(n_sup_window)))

    teacher_hidden: torch.Tensor | None = None
    if prep["kind"] == "anchor_kl":
        was_training = bool(model.training)
        model.eval()
        st_tea = ModalityGateState(mode="prefix_latched", gate_mask=None, clean_bypass=True)
        with torch.no_grad(), modality_gate_context(st_tea):
            teacher_hidden = _forward_text_backbone_train(
                text_backbone,
                prep["teacher_embeds"],
                prep["teacher_attention_mask"],
                prep["teacher_position_ids"],
            ).detach()
        if was_training:
            model.train()

    st_stu, _ = build_causal_gate_mask(
        arm,
        batch_size=1,
        seq_len=seq_len,
        signal_token_mask=sig_mask,
        device=stu_emb.device,
    )
    with modality_gate_context(st_stu):
        stu_hidden = _forward_text_backbone_train(text_backbone, stu_emb, stu_attn, stu_pos)
        if prep["kind"] == "anchor_kl":
            assert teacher_hidden is not None
            ce_sum, kl_sum, n_sup = chunked_vocab_ce_and_kl_sum(
                stu_hidden,
                teacher_hidden,
                lm_head,
                stu_labels,
                prep["teacher_labels"],
                chunk_size=chunk_size,
                temperature=anchor_kl_temperature,
            )
            total_sum = float(anchor_ce_weight) * ce_sum + float(anchor_kl_weight) * kl_sum
            scaled = total_sum / denom
            if do_backward and scaled.requires_grad:
                scaled.backward()
            return {
                "loss_scaled": float(scaled.detach().item()),
                "ce_sum": float(ce_sum.detach().item()),
                "kl_sum": float(kl_sum.detach().item()),
                "n_sup": float(n_sup),
                "is_anchor": 1.0,
            }
        else:
            ce_sum, n_sup = chunked_vocab_ce_sum(
                stu_hidden,
                lm_head,
                stu_labels,
                chunk_size=chunk_size,
            )
            scaled = ce_sum / denom
            if do_backward and scaled.requires_grad:
                scaled.backward()
            return {
                "loss_scaled": float(scaled.detach().item()),
                "ce_sum": float(ce_sum.detach().item()),
                "kl_sum": 0.0,
                "n_sup": float(n_sup),
                "is_anchor": 1.0 if prep["kind"] == "anchor_clean" else 0.0,
            }


def _interleave_grounded_and_anchors(
    grounded_items: Sequence[tuple[int, int, int]],  # (idx, nonpad, sup)
    anchor_items: Sequence[tuple[int, int, int]],
    *,
    target_grounded_tokens: int,
    target_anchor_tokens: int,
    grad_accum_target_tokens: int,
) -> tuple[list[tuple[list[tuple[str, int]], int, int]], dict[str, int]]:
    """Build ~4,096-token accumulation windows interleaving 75% grounded + 25% anchor tokens."""
    g_sel: list[tuple[str, int, int, int]] = []
    g_tok = 0
    g_sup = 0
    for idx, nt, ns in grounded_items:
        g_sel.append(("grounded", idx, nt, ns))
        g_tok += nt
        g_sup += ns
        if g_tok >= int(target_grounded_tokens):
            break

    a_sel: list[tuple[str, int, int, int]] = []
    a_tok = 0
    a_sup = 0
    for idx, nt, ns in anchor_items:
        a_sel.append(("anchor", idx, nt, ns))
        a_tok += nt
        a_sup += ns
        if a_tok >= int(target_anchor_tokens):
            break

    # Deterministic 3:1 token-ratio interleaving
    ordered: list[tuple[str, int, int, int]] = []
    gi = ai = 0
    g_run = a_run = 0
    while gi < len(g_sel) or ai < len(a_sel):
        if gi < len(g_sel) and (ai >= len(a_sel) or (g_run <= 3 * max(1, a_run))):
            item = g_sel[gi]
            ordered.append(item)
            g_run += item[2]
            gi += 1
        elif ai < len(a_sel):
            item = a_sel[ai]
            ordered.append(item)
            a_run += item[2]
            ai += 1

    windows: list[tuple[list[tuple[str, int]], int, int]] = []
    cur_refs: list[tuple[str, int]] = []
    cur_toks = 0
    cur_sup = 0
    for kind, idx, nt, ns in ordered:
        cur_refs.append((kind, idx))
        cur_toks += nt
        cur_sup += ns
        if cur_toks >= int(grad_accum_target_tokens):
            windows.append((cur_refs, cur_toks, cur_sup))
            cur_refs = []
            cur_toks = 0
            cur_sup = 0
    if cur_refs:
        windows.append((cur_refs, cur_toks, cur_sup))

    counts = {
        "grounded_nonpad_tokens": g_tok,
        "anchor_nonpad_tokens": a_tok,
        "total_nonpad_tokens": g_tok + a_tok,
        "grounded_sup_tokens": g_sup,
        "anchor_sup_tokens": a_sup,
        "total_sup_tokens": g_sup + a_sup,
        "num_grounded_convs": len(g_sel),
        "num_anchor_convs": len(a_sel),
        "num_conversations": len(ordered),
    }
    return windows, counts


def train_stage15_arm(
    *,
    arm: GateMode,
    seed: int,
    model: Any,
    tokenizer: Any,
    frontend: ReversibleIQFrontend,
    grounded_manifest: Sequence[AtomicWaveformExample],
    anchors: Sequence[Mapping[str, str]],
    real_iq_pool: Sequence[ModelVisibleIQPage],
    cfg: Mapping[str, Any],
    checkpoint_dir: Path,
    device: torch.device,
    max_wall_s: float | None = None,
    t_pipeline_start: float | None = None,
) -> dict[str, Any]:
    """Train one Stage 15 arm (or skip cleanly for 'frozen') across 250k nonpadding student tokens."""
    if arm not in VALID_GATE_MODES:
        raise ValueError(f"Invalid arm={arm!r}")
    if arm == "frozen":
        return {
            "arm": "frozen",
            "seed": int(seed),
            "processed_student_tokens": 0,
            "train_wall_s": 0.0,
            "history": [],
        }

    tr_cfg = cfg["training"]
    max_seq_len = int(tr_cfg["max_seq_len"])
    enable_thinking = bool(tr_cfg.get("enable_thinking", False))
    eos_id = int(getattr(tokenizer, "eos_token_id", 0) or 0)

    # Ensure frontend is completely frozen
    frontend.eval()
    for p in frontend.parameters():
        p.requires_grad_(False)

    # Enable gradient checkpointing on student backbone
    model.train()
    if bool(tr_cfg.get("use_gradient_checkpointing", True)) and hasattr(model, "gradient_checkpointing_enable"):
        if getattr(model, "_require_grads_hook", None) is not None and hasattr(model, "disable_input_require_grads"):
            model.disable_input_require_grads()
        model.gradient_checkpointing_enable(
            gradient_checkpointing_kwargs={"use_reentrant": bool(tr_cfg.get("use_reentrant", False))}
        )
        # Frontend is frozen in train_stage15_arm: undo HF enable_input_require_grads() hook
        if hasattr(model, "disable_input_require_grads"):
            model.disable_input_require_grads()
    elif getattr(model, "_require_grads_hook", None) is not None and hasattr(model, "disable_input_require_grads"):
        model.disable_input_require_grads()
    text_backbone = model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()

    # Pre-filter grounded examples <= max_seq_len
    grounded_filtered: list[AtomicWaveformExample] = []
    grounded_meta: list[tuple[int, int, int]] = []
    for ex in grounded_manifest:
        pre_s, post_s = format_qwen35_signal_prompt(tokenizer, ex.prompt_text, enable_thinking=enable_thinking)
        nt = (
            len(_tokenize_ids(tokenizer, pre_s))
            + len(ex.pages) * TOTAL_PAGE_TOKENS
            + len(_tokenize_ids(tokenizer, post_s))
            + len(_tokenize_ids(tokenizer, ex.gold_json))
            + 1
        )
        ns = len(_tokenize_ids(tokenizer, ex.gold_json)) + 1
        if nt <= max_seq_len:
            idx_local = len(grounded_filtered)
            grounded_filtered.append(ex)
            grounded_meta.append((idx_local, nt, ns))

    # Pre-filter anchors <= max_seq_len
    anchors_filtered: list[Mapping[str, str]] = []
    anchors_meta: list[tuple[int, int, int]] = []
    for anc in anchors:
        ans_len = len(_tokenize_ids(tokenizer, anc["gold_answer"])) + 1
        if arm == "ungated":
            cs = format_qwen35_clean_prompt(tokenizer, anc["prompt_text"], enable_thinking=enable_thinking)
            nt = len(_tokenize_ids(tokenizer, cs)) + ans_len
        else:
            pre_s, post_s = format_qwen35_signal_prompt(tokenizer, anc["prompt_text"], enable_thinking=enable_thinking)
            nt = len(_tokenize_ids(tokenizer, pre_s)) + TOTAL_PAGE_TOKENS + len(_tokenize_ids(tokenizer, post_s)) + ans_len
        if nt <= max_seq_len:
            idx_local = len(anchors_filtered)
            anchors_filtered.append(anc)
            anchors_meta.append((idx_local, nt, ans_len))

    windows, tok_plan = _interleave_grounded_and_anchors(
        grounded_meta,
        anchors_meta,
        target_grounded_tokens=int(tr_cfg["grounded_student_tokens"]),
        target_anchor_tokens=int(tr_cfg["anchor_student_tokens"]),
        grad_accum_target_tokens=int(tr_cfg["grad_accum_target_tokens"]),
    )
    if tok_plan["grounded_nonpad_tokens"] < int(tr_cfg["grounded_student_tokens"]):
        raise RuntimeError(
            f"Insufficient grounded tokens: {tok_plan['grounded_nonpad_tokens']} < {tr_cfg['grounded_student_tokens']}"
        )
    if tok_plan["anchor_nonpad_tokens"] < int(tr_cfg["anchor_student_tokens"]):
        raise RuntimeError(
            f"Insufficient anchor tokens: {tok_plan['anchor_nonpad_tokens']} < {tr_cfg['anchor_student_tokens']}"
        )

    lora_params = lora_parameters(model)
    opt = torch.optim.AdamW(
        lora_params,
        lr=float(tr_cfg["lr"]),
        betas=(float(tr_cfg["betas"][0]), float(tr_cfg["betas"][1])),
        weight_decay=float(tr_cfg["weight_decay"]),
    )
    scheduler = _build_cosine_warmup_scheduler(
        opt,
        total_steps=len(windows),
        warmup_ratio=float(tr_cfg["warmup_ratio"]),
        min_lr_ratio=float(tr_cfg["min_lr_ratio"]),
    )

    rng_iq = np.random.default_rng(int(seed) + 777)
    chunk_size = int(tr_cfg["chunk_size"])
    grad_clip = float(tr_cfg["grad_clip_norm"])
    anc_ce_w = float(tr_cfg.get("anchor_ce_weight", 1.0))
    anc_kl_w = float(tr_cfg.get("anchor_kl_weight", 1.0))
    anc_kl_t = float(tr_cfg.get("anchor_kl_temperature", 1.0))

    checkpoint_dir.mkdir(parents=True, exist_ok=True)
    history: list[dict[str, Any]] = []
    processed_tokens = 0
    processed_sup = 0
    processed_convs = 0
    t_start = time.perf_counter()

    if torch.cuda.is_available():
        torch.cuda.reset_peak_memory_stats(device)

    for step_idx, (win_refs, win_toks, win_sup) in enumerate(windows):
        if max_wall_s is not None and t_pipeline_start is not None:
            if (time.perf_counter() - t_pipeline_start) > float(max_wall_s):
                raise TimeoutError(
                    f"Soft wall-clock cap {max_wall_s}s reached before Stage 15 update {step_idx + 1}"
                )

        opt.zero_grad(set_to_none=True)
        win_loss = 0.0
        g_ce_sum = 0.0
        g_sup_sum = 0
        a_ce_sum = 0.0
        a_kl_sum = 0.0
        a_sup_sum = 0

        for kind, idx_local in win_refs:
            if kind == "grounded":
                prep = prepare_stage15_grounded_tensors(
                    grounded_filtered[idx_local],
                    frontend,
                    tokenizer,
                    embed_layer,
                    device=device,
                    embed_dtype=torch.bfloat16,
                    max_seq_len=max_seq_len,
                    enable_thinking=enable_thinking,
                )
            else:
                pg = real_iq_pool[int(rng_iq.integers(0, len(real_iq_pool)))] if arm != "ungated" else None
                prep = prepare_stage15_anchor_tensors(
                    anchors_filtered[idx_local],
                    arm,
                    pg,
                    frontend,
                    tokenizer,
                    embed_layer,
                    device=device,
                    embed_dtype=torch.bfloat16,
                    max_seq_len=max_seq_len,
                    enable_thinking=enable_thinking,
                )

            stats = compute_and_backward_stage15_example(
                model=model,
                text_backbone=text_backbone,
                lm_head=lm_head,
                arm=arm,
                prep=prep,
                n_sup_window=win_sup,
                chunk_size=chunk_size,
                anchor_ce_weight=anc_ce_w,
                anchor_kl_weight=anc_kl_w,
                anchor_kl_temperature=anc_kl_t,
                do_backward=True,
            )
            win_loss += stats["loss_scaled"]
            if stats["is_anchor"] > 0.5:
                a_ce_sum += stats["ce_sum"]
                a_kl_sum += stats["kl_sum"]
                a_sup_sum += int(stats["n_sup"])
            else:
                g_ce_sum += stats["ce_sum"]
                g_sup_sum += int(stats["n_sup"])
            processed_convs += 1

        if step_idx == 0:
            # Verify frontend remained untouched & lora_B received finite non-zero grads
            for fname, fparam in frontend.named_parameters():
                if fparam.requires_grad or fparam.grad is not None:
                    raise RuntimeError(f"Frontend param {fname} was mutated during Stage 15!")
            nonzero_b = 0
            for p_idx in range(1, len(lora_params), 2):
                g_b = lora_params[p_idx].grad
                if g_b is not None:
                    if not bool(torch.isfinite(g_b).all().item()):
                        raise RuntimeError(f"Non-finite gradient on lora_B[{p_idx}]")
                    if float(g_b.abs().max().item()) > 0.0:
                        nonzero_b += 1
            if nonzero_b == 0:
                raise RuntimeError(f"Step 0 gradient check failed: all lora_B grads are zero for arm={arm!r}")

        grad_norm = float(torch.nn.utils.clip_grad_norm_(lora_params, max_norm=grad_clip).item())
        opt.step()
        scheduler.step()

        processed_tokens += int(win_toks)
        processed_sup += int(win_sup)
        rec = {
            "update": step_idx + 1,
            "tokens": processed_tokens,
            "sup_tokens": processed_sup,
            "conversations": processed_convs,
            "loss": round(win_loss, 5),
            "grounded_ce": round(g_ce_sum / float(max(1, g_sup_sum)), 5),
            "anchor_ce": round(a_ce_sum / float(max(1, a_sup_sum)), 5),
            "anchor_kl": round(a_kl_sum / float(max(1, a_sup_sum)), 5),
            "grad_norm": round(grad_norm, 5),
            "lr": float(opt.param_groups[0]["lr"]),
        }
        history.append(rec)

        if (step_idx + 1) % 5 == 0 or (step_idx + 1) == len(windows):
            elapsed = max(time.perf_counter() - t_start, 1e-6)
            print(
                f"[Stage15:{arm}:s{seed}] update {step_idx + 1}/{len(windows)} "
                f"tok={processed_tokens:,} loss={win_loss:.4f} "
                f"gCE={rec['grounded_ce']:.3f} aCE={rec['anchor_ce']:.3f} aKL={rec['anchor_kl']:.3f} "
                f"gnorm={grad_norm:.3f} ({processed_tokens / elapsed:.1f} tok/s)",
                flush=True,
            )

    if torch.cuda.is_available():
        torch.cuda.synchronize()
    wall_s = round(time.perf_counter() - t_start, 2)
    peak_vram = round(torch.cuda.max_memory_allocated(device) / (1024**3), 2) if torch.cuda.is_available() else 0.0

    # Post-train invariant verification: isometry & clean_bypass with trained non-zero LoRA weights
    iso_post = frontend.max_isometry_error()
    if iso_post["max"] >= 1e-4:
        raise RuntimeError(f"Post-train frontend isometry violated: {iso_post}")

    # Verify clean_bypass == 0.0 with trained adapters
    model.eval()
    prompt_chk = format_qwen35_clean_prompt(tokenizer, "Check trained clean bypass parity.", enable_thinking=False)
    ids_chk = torch.tensor(_tokenize_ids(tokenizer, prompt_chk), dtype=torch.long, device=device).unsqueeze(0)
    attn_chk = torch.ones_like(ids_chk)
    pos_chk = torch.arange(ids_chk.shape[1], dtype=torch.long, device=device).unsqueeze(0)
    with torch.inference_mode():
        emb_chk = embed_layer(ids_chk).to(dtype=torch.bfloat16)
        with modality_gate_context(None):
            try:
                nat_chk = model(
                    inputs_embeds=emb_chk, attention_mask=attn_chk, position_ids=pos_chk, use_cache=False
                ).logits[:, -1, :].float()
            except TypeError:
                nat_chk = model(inputs_embeds=emb_chk, attention_mask=attn_chk, use_cache=False).logits[:, -1, :].float()
        st_bp = ModalityGateState(mode="prefix_latched", gate_mask=None, clean_bypass=True)
        with modality_gate_context(st_bp):
            h_bp = _forward_text_backbone_train(text_backbone, emb_chk, attn_chk, pos_chk)
            bp_chk = lm_head(h_bp)[:, -1, :].float()
    post_bypass_diff = float((bp_chk - nat_chk).abs().max().item())
    if post_bypass_diff != 0.0:
        raise RuntimeError(f"Post-train clean_bypass max_abs_diff={post_bypass_diff} != 0.0")

    # Save LoRA adapter weights ONLY (small ~244 MB FP32 vs 8.4 GB base)
    lora_sd = {k: v.detach().cpu() for k, v in model.state_dict().items() if k.endswith(".lora_A") or k.endswith(".lora_B")}
    ckpt_name = f"stage15_pilot_{arm}_s{seed}_final.pt"
    ckpt_path = checkpoint_dir / ckpt_name
    torch.save(
        {
            "schema": "stage15_lora_checkpoint_v1",
            "arm": arm,
            "seed": int(seed),
            "model_id": str(cfg["model_id"]),
            "model_revision": str(cfg["model_revision"]),
            "lora_cfg": dict(cfg["lora"]),
            "lora_state_dict": lora_sd,
            "token_accounting": tok_plan,
            "history": history,
        },
        ckpt_path,
    )
    ckpt_sha = sha256_file(ckpt_path)

    return {
        "arm": arm,
        "seed": int(seed),
        "processed_student_tokens": processed_tokens,
        "processed_supervised_tokens": processed_sup,
        "processed_conversations": processed_convs,
        "mean_tokens_per_conv": round(float(processed_tokens) / float(max(1, processed_convs)), 2),
        "token_accounting": tok_plan,
        "num_updates": len(windows),
        "train_wall_s": wall_s,
        "tokens_per_sec": round(float(processed_tokens) / max(wall_s, 1e-6), 1),
        "peak_vram_gb": peak_vram,
        "final_loss": history[-1]["loss"],
        "final_grounded_ce": history[-1]["grounded_ce"],
        "final_anchor_ce": history[-1]["anchor_ce"],
        "final_anchor_kl": history[-1]["anchor_kl"],
        "post_train_clean_bypass_max_abs_diff": post_bypass_diff,
        "post_train_isometry_max_error": float(iso_post["max"]),
        "checkpoint_filename": ckpt_name,
        "checkpoint_sha256": ckpt_sha,
        "history": history,
    }


def _select_ebq_subset(
    primary_suites: Mapping[str, PrimaryDevSuite],
    num_pairs: int = 50,
) -> list[DevBalancedPair]:
    """Deterministically select balanced EBQ readout subset (18/16/16 for N=50)."""
    fams = list(STAGE14B_PRIMARY_FAMILIES)
    base_q = int(num_pairs) // len(fams)
    rem = int(num_pairs) - base_q * len(fams)
    quotas = [base_q + (1 if i < rem else 0) for i in range(len(fams))]
    selected: list[DevBalancedPair] = []
    for fam, q in zip(fams, quotas):
        pairs = list(primary_suites[fam].pairs)
        step = max(1, len(pairs) // max(1, q))
        picked = [pairs[i * step] for i in range(q) if i * step < len(pairs)]
        while len(picked) < q and len(picked) < len(pairs):
            cand = pairs[len(picked)]
            if cand not in picked:
                picked.append(cand)
        selected.extend(picked[:q])
    return selected


def run_ebq_cache_clone_readout_check(
    *,
    frontend: ReversibleIQFrontend,
    model: Any,
    tokenizer: Any,
    primary_suites: Mapping[str, PrimaryDevSuite],
    frozen_primary_pairs_map: Mapping[str, Mapping[str, bool]],
    device: torch.device,
    num_pairs: int = 50,
    max_new_tokens: int = 96,
    enable_thinking: bool = False,
) -> dict[str, Any]:
    """50-pair inference-only EBQ cache-clone readout vs write decomposition check."""
    t0 = time.perf_counter()
    subset = _select_ebq_subset(primary_suites, num_pairs=num_pairs)
    text_backbone = model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()
    text_cfg = getattr(getattr(model, "config", None), "text_config", None)
    model.eval()
    frontend.eval()

    nat_write_nat_read_both = 0
    adp_write_nat_read_both = 0
    adp_write_adp_read_both = 0
    nat_write_nat_read_marg = 0
    adp_write_nat_read_marg = 0
    adp_write_adp_read_marg = 0
    by_family: dict[str, dict[str, int]] = {}
    first_pair_disjoint_ok = False

    for p_idx, pair in enumerate(subset):
        fam_s = by_family.setdefault(
            pair.family,
            {"pairs": 0, "nat_nat": 0, "adp_nat": 0, "adp_adp": 0},
        )
        fam_s["pairs"] += 1
        pair_ok_nat_read = True
        pair_ok_adp_read = True

        for mem in (pair.member_0, pair.member_1):
            pre_s, post_s = format_qwen35_signal_prompt(tokenizer, mem.prompt_text, enable_thinking=enable_thinking)
            pre_ids = torch.tensor(_tokenize_ids(tokenizer, pre_s), dtype=torch.long, device=device).unsqueeze(0)
            post_ids = torch.tensor(_tokenize_ids(tokenizer, post_s), dtype=torch.long, device=device).unsqueeze(0)

            with torch.inference_mode():
                pre_e = embed_layer(pre_ids).to(dtype=torch.bfloat16)
                post_e = embed_layer(post_ids).to(dtype=torch.bfloat16)
                iq_np = np.stack(mem.pages, axis=0)
                sig_e = frontend.forward_pages(iq_np, mem.metadata, out_dtype=torch.bfloat16)
                root_emb = torch.cat([pre_e, sig_e], dim=1)
                sig_mask = torch.zeros((1, int(root_emb.shape[1])), dtype=torch.bool, device=device)
                sig_mask[:, int(pre_e.shape[1]) :] = True

            root_sess = ConversationSignalSession(
                model_revision=PINNED_REVISION,
                adapter_revision="pilot_s15001",
                gate_mode="prefix_latched",
                text_config=text_cfg,
            )
            root_sess.prefill_root(
                text_backbone,
                root_emb,
                signal_token_mask=sig_mask,
                text_config=text_cfg,
            )
            fork_nat = root_sess.fork(text_config=text_cfg)
            fork_adp = root_sess.fork(text_config=text_cfg)
            if p_idx == 0 and not first_pair_disjoint_ok:
                from .gated_lora import _collect_cache_ptrs

                ptrs = (
                    _collect_cache_ptrs(root_sess.past_key_values)
                    + _collect_cache_ptrs(fork_nat.past_key_values)
                    + _collect_cache_ptrs(fork_adp.past_key_values)
                )
                if len(ptrs) != len(set(ptrs)):
                    raise RuntimeError("Pointer aliasing detected in 50-pair EBQ readout fork!")
                first_pair_disjoint_ok = True

            txt_nat, _ = greedy_decode_from_session(
                fork_nat,
                text_backbone,
                lm_head,
                embed_layer,
                tokenizer,
                post_e,
                max_new_tokens=max_new_tokens,
                gate_mode_override="frozen",
            )
            txt_adp, _ = greedy_decode_from_session(
                fork_adp,
                text_backbone,
                lm_head,
                embed_layer,
                tokenizer,
                post_e,
                max_new_tokens=max_new_tokens,
                gate_mode_override="prefix_latched",
            )
            sc_nat = score_structured_v1_example(
                txt_nat,
                targets=mem.targets,
                fs_hz=mem.metadata[0].sample_rate_hz,
                window_total_samples=mem.window_total_samples,
            )
            sc_adp = score_structured_v1_example(
                txt_adp,
                targets=mem.targets,
                fs_hz=mem.metadata[0].sample_rate_hz,
                window_total_samples=mem.window_total_samples,
            )
            adp_write_nat_read_marg += int(sc_nat["correct"])
            adp_write_adp_read_marg += int(sc_adp["correct"])
            pair_ok_nat_read = pair_ok_nat_read and bool(sc_nat["correct"])
            pair_ok_adp_read = pair_ok_adp_read and bool(sc_adp["correct"])

        frz_pair_ok = bool(frozen_primary_pairs_map.get(pair.family, {}).get(pair.pair_id, False))
        if frz_pair_ok:
            nat_write_nat_read_both += 1
            fam_s["nat_nat"] += 1
        if pair_ok_nat_read:
            adp_write_nat_read_both += 1
            fam_s["adp_nat"] += 1
        if pair_ok_adp_read:
            adp_write_adp_read_both += 1
            fam_s["adp_adp"] += 1

    n_p = max(1, len(subset))
    nn_acc = float(nat_write_nat_read_both) / float(n_p)
    an_acc = float(adp_write_nat_read_both) / float(n_p)
    aa_acc = float(adp_write_adp_read_both) / float(n_p)
    return {
        "num_pairs": len(subset),
        "disjoint_pointer_check_passed": bool(first_pair_disjoint_ok),
        "wall_s": round(time.perf_counter() - t0, 2),
        "native_write_native_read_both_acc": nn_acc,
        "adapted_write_native_read_both_acc": an_acc,
        "adapted_write_adapted_read_both_acc": aa_acc,
        "adapted_write_native_read_marginal_acc": float(adp_write_nat_read_marg) / float(2 * n_p),
        "adapted_write_adapted_read_marginal_acc": float(adp_write_adp_read_marg) / float(2 * n_p),
        "write_gain": an_acc - nn_acc,
        "readout_gain": aa_acc - an_acc,
        "total_gain": aa_acc - nn_acc,
        "by_family": {
            f: {
                "pairs": v["pairs"],
                "native_write_native_read": float(v["nat_nat"]) / float(max(1, v["pairs"])),
                "adapted_write_native_read": float(v["adp_nat"]) / float(max(1, v["pairs"])),
                "adapted_write_adapted_read": float(v["adp_adp"]) / float(max(1, v["pairs"])),
            }
            for f, v in by_family.items()
        },
    }


def _paired_bootstrap_ci(
    vals_a: Sequence[int | float],
    vals_b: Sequence[int | float] | None = None,
    *,
    num_boot: int = 2000,
    seed: int = 15999,
) -> dict[str, float]:
    arr_a = np.asarray(vals_a, dtype=np.float64)
    n = len(arr_a)
    if n == 0:
        return {"mean": 0.0, "ci95_low": 0.0, "ci95_high": 0.0}
    diff = arr_a if vals_b is None else (arr_a - np.asarray(vals_b, dtype=np.float64))
    rng = np.random.default_rng(int(seed))
    idx = rng.integers(0, n, size=(int(num_boot), n))
    means = diff[idx].mean(axis=1)
    return {
        "mean": float(diff.mean()),
        "ci95_low": float(np.percentile(means, 2.5)),
        "ci95_high": float(np.percentile(means, 97.5)),
    }


def evaluate_pilot_gates(report: Mapping[str, Any], cfg: Mapping[str, Any]) -> dict[str, Any]:
    """Evaluate frozen Stage 15 Pilot Go/No-Go pass rule."""
    gates = cfg["pilot_gates"]
    prim = report.get("primary_families", {})
    frz = report.get("frozen_control_primary_families", {})

    both_min = float(gates["both_correct_min"])
    swap_lead_min = float(gates["swap_lead_min"])
    frz_lead_min = float(gates["frozen_lead_min"])

    failed: list[str] = []
    per_family: dict[str, Any] = {}
    for fam in STAGE14B_PRIMARY_FAMILIES:
        p_m = prim.get(fam, {})
        f_m = frz.get(fam, {})
        bc = float(p_m.get("both_correct_acc", 0.0))
        sw_lead = bc - float(p_m.get("evidence_swap_acc", 0.0))
        frz_bc = float(f_m.get("both_correct_acc", 0.0))
        frz_lead = bc - frz_bc
        fam_ok = (bc >= both_min) and (sw_lead >= swap_lead_min - 1e-12) and (frz_lead >= frz_lead_min - 1e-12)
        if not fam_ok:
            failed.append(f"family_{fam}")
        per_family[fam] = {
            "both_correct_acc": bc,
            "evidence_swap_acc": float(p_m.get("evidence_swap_acc", 0.0)),
            "swap_lead": sw_lead,
            "frozen_both_correct_acc": frz_bc,
            "frozen_lead": frz_lead,
            "passed": fam_ok,
        }

    tr_sum = report.get("train_summary", {})
    bypass_ok = float(tr_sum.get("post_train_clean_bypass_max_abs_diff", 1.0)) <= float(
        gates.get("clean_bypass_max_abs_diff", 0.0)
    )
    iso_ok = float(tr_sum.get("post_train_isometry_max_error", 1.0)) < float(gates.get("isometry_max", 1e-4))
    ebq_ok = bool(report.get("ebq_fork_release_gate", {}).get("passed", False))
    c5_ok = bool(report.get("c5_collision_admission", {}).get("passed", False))
    if not bypass_ok:
        failed.append("clean_bypass_parity")
    if not iso_ok:
        failed.append("frontend_isometry")
    if gates.get("ebq_fork_parity_required", True) and not ebq_ok:
        failed.append("ebq_fork_release_gate")
    if not c5_ok:
        failed.append("c5_collision_admission")

    passed = len(failed) == 0
    return {
        "passed": passed,
        "pilot_status": "PILOT_PASSED" if passed else "PILOT_FAILED",
        "failed_gates": failed,
        "per_family": per_family,
    }


def render_stage15_pilot_markdown(report: Mapping[str, Any]) -> str:
    """Render concise Markdown report for the Stage 15 Adapter Pilot."""
    gate = report.get("pilot_gate_evaluation", {})
    prim = report.get("primary_families", {})
    frz = report.get("frozen_control_primary_families", {})
    ebq = report.get("ebq_readout_check", {})
    proj = report.get("throughput_and_phase_b_projection", {})
    tr = report.get("train_summary", {})
    lines = [
        "# Stage 15 — Preregistered Adapter Pilot Report",
        "",
        f"- **Generated UTC**: `{report.get('generated_utc', '')}`",
        f"- **Base Model**: `{report.get('model_id', PINNED_MODEL_ID)}` @ `{str(report.get('model_revision', PINNED_REVISION))[:10]}`",
        f"- **GPU**: `{report.get('gpu_name', 'unknown')}` (`{report.get('vram_gb', 0.0)}` GB)",
        f"- **Pilot Verdict**: **`{gate.get('pilot_status', 'UNKNOWN')}`**",
        "",
        "## 1. Training & Release Gates",
        f"- Arm: `prefix_latched`, Seed: `{tr.get('seed')}`, Student Tokens: `{tr.get('processed_student_tokens')}` "
        f"(grounded=`{tr.get('token_accounting', {}).get('grounded_nonpad_tokens')}`, "
        f"anchor=`{tr.get('token_accounting', {}).get('anchor_nonpad_tokens')}`)",
        f"- Train Speed: `{tr.get('tokens_per_sec')} tok/s` (`{tr.get('train_wall_s')} s`, peak VRAM `{tr.get('peak_vram_gb')} GB`)",
        f"- Q1 EBQ Fork Gate Passed: `{report.get('ebq_fork_release_gate', {}).get('passed')}` "
        f"(distinct pointers=`{report.get('ebq_fork_release_gate', {}).get('total_distinct_pointers')}`)",
        f"- 2560-D C5 Collision Admission Passed: `{report.get('c5_collision_admission', {}).get('passed')}`",
        "",
        "## 2. Primary 500-Pair Diagnostic Evaluation",
        "| Family | `prefix_latched` | Swap | Swap Lead | `frozen` Control | Frozen Lead | Gate |",
        "|---|---:|---:|---:|---:|---:|---|",
    ]
    for fam in STAGE14B_PRIMARY_FAMILIES:
        pm = prim.get(fam, {})
        fm = frz.get(fam, {})
        gf = gate.get("per_family", {}).get(fam, {})
        lines.append(
            f"| `{fam}` | {pm.get('both_correct_acc', 0.0)*100:.2f}% | "
            f"{pm.get('evidence_swap_acc', 0.0)*100:.2f}% | "
            f"{gf.get('swap_lead', 0.0)*100:+.2f} pp | "
            f"{fm.get('both_correct_acc', 0.0)*100:.2f}% | "
            f"{gf.get('frozen_lead', 0.0)*100:+.2f} pp | "
            f"{'PASS' if gf.get('passed') else 'FAIL'} |"
        )
    lines.extend(
        [
            "",
            "## 3. 50-Pair EBQ Cache-Clone Readout vs Write Decomposition",
            f"- NativeWrite + NativeRead: `{ebq.get('native_write_native_read_both_acc', 0.0)*100:.2f}%`",
            f"- AdaptedWrite + NativeRead: `{ebq.get('adapted_write_native_read_both_acc', 0.0)*100:.2f}%` "
            f"(write gain `{ebq.get('write_gain', 0.0)*100:+.2f} pp`)",
            f"- AdaptedWrite + AdaptedRead: `{ebq.get('adapted_write_adapted_read_both_acc', 0.0)*100:.2f}%` "
            f"(readout gain `{ebq.get('readout_gain', 0.0)*100:+.2f} pp`)",
            "",
            "## 4. Throughput & Phase B Projection (2.25M Student Tokens)",
            f"- Pilot Total Wall Time: `{proj.get('pilot_total_wall_s', 0.0)} s` (`{proj.get('pilot_total_gpu_hr', 0.0):.3f} GPU-hr`)",
            f"- Projected Phase B Train (9x250k): `{proj.get('projected_phase_b_train_hr', 0.0):.2f} GPU-hr`",
            f"- Projected Phase B Eval + 5k Retention: `{proj.get('projected_phase_b_eval_and_retention_hr', 0.0):.2f} GPU-hr`",
            f"- Projected Phase B Total: **`{proj.get('projected_phase_b_total_hr', 0.0):.2f} GPU-hr`** "
            f"(fits 15h cap on this GPU: `{proj.get('fits_15h_stage15_cap')}`)",
            "",
        ]
    )
    if gate.get("failed_gates"):
        lines.append(f"- Failed Gates: `{gate['failed_gates']}`")
    return "\n".join(lines)


def load_stage15_lora_checkpoint(
    model: Any,
    checkpoint_path: Path | str,
    *,
    expected_arm: GateMode,
    expected_seed: int,
    device: torch.device,
) -> dict[str, Any]:
    """Load and validate a saved Stage 15 LoRA checkpoint into an already-injected model."""
    ckpt_p = Path(checkpoint_path).resolve()
    if not ckpt_p.is_file():
        raise FileNotFoundError(f"Missing Stage 15 LoRA checkpoint: {ckpt_p}")
    payload = torch.load(ckpt_p, map_location="cpu", weights_only=True)
    if payload.get("schema") != "stage15_lora_checkpoint_v1":
        raise ValueError(f"Unexpected LoRA checkpoint schema: {payload.get('schema')!r}")
    if str(payload.get("arm")) != str(expected_arm) or int(payload.get("seed", -1)) != int(expected_seed):
        raise ValueError(
            f"Checkpoint mismatch: expected arm={expected_arm!r}, seed={expected_seed}, "
            f"got arm={payload.get('arm')!r}, seed={payload.get('seed')}"
        )
    lora_sd = payload.get("lora_state_dict")
    if not isinstance(lora_sd, dict) or not lora_sd:
        raise ValueError("Checkpoint missing non-empty lora_state_dict")

    model_sd = model.state_dict()
    expected_keys = {k for k in model_sd if k.endswith(".lora_A") or k.endswith(".lora_B")}
    if set(lora_sd.keys()) != expected_keys:
        raise ValueError(
            f"LoRA key mismatch: got {len(lora_sd)} keys vs expected {len(expected_keys)} keys"
        )
    moved_sd = {k: v.to(device=device, dtype=model_sd[k].dtype) for k, v in lora_sd.items()}
    model.load_state_dict(moved_sd, strict=False)
    return {
        "checkpoint_path": str(ckpt_p),
        "checkpoint_filename": ckpt_p.name,
        "checkpoint_sha256": sha256_file(ckpt_p),
        "token_accounting": payload.get("token_accounting", {}),
        "history": payload.get("history", []),
    }


def run_stage15_pilot_pipeline(
    *,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    output_dir: Path | str,
    checkpoint_dir: Path | str,
    real_iq_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    max_wall_s: float | None = 10000.0,
    resume_lora_checkpoint: Path | str | None = None,
) -> dict[str, Any]:
    """Execute complete M3A Stage 15 Pilot on BF16 GPU."""
    if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
        raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 15 Pilot")

    t_pipeline = time.perf_counter()
    cfg = load_stage15_config(config_path)
    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_dir = Path(checkpoint_dir).resolve()
    ckpt_dir.mkdir(parents=True, exist_ok=True)

    device = torch.device("cuda")
    gpu_name = torch.cuda.get_device_name(0)
    vram_gb = round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2)
    print(f"[Stage15Pilot] Device={gpu_name} ({vram_gb} GB)", flush=True)

    # 1. Load & freeze verified Stage 14B full checkpoint
    s14b_cfg = cfg["stage14b_checkpoint"]
    frontend, fe_info = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=device,
        freeze_all=True,
    )

    # 2. Load Qwen3.5-4B BF16 + inject rank-32 gated LoRA + drop visual
    t_load = time.perf_counter()
    lora_cfg = cfg["lora"]
    model, tokenizer, lora_audit = _load_qwen35_with_gated_lora(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=device,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
        drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
    )
    embed_layer = model.get_input_embeddings()
    load_wall_s = round(time.perf_counter() - t_load, 2)

    # 3. Verify zero-init adapter parity (clean_bypass + active prefix_latched)
    zero_init_parity = verify_zero_init_adapter_parity(
        model,
        tokenizer,
        embed_layer,
        device=device,
        embed_dtype=torch.bfloat16,
    )
    if not zero_init_parity["passed"]:
        raise RuntimeError(f"Zero-init adapter parity check failed: {zero_init_parity}")
    print(f"[Stage15Pilot] Zero-init parity verified: {zero_init_parity}", flush=True)

    # 4. Q1 EBQ Hybrid Cache Fork Release Gate on real Qwen/Qwen3.5-4B BEFORE training
    model.eval()
    with torch.inference_mode():
        ebq_ids_root = torch.tensor(
            _tokenize_ids(tokenizer, "<|im_start|>user\n"), dtype=torch.long, device=device
        ).unsqueeze(0)
        ebq_sig = torch.randn((1, TOTAL_PAGE_TOKENS, int(fe_info["hidden_size"])), dtype=torch.bfloat16, device=device) * 0.05
        ebq_root_emb = torch.cat([embed_layer(ebq_ids_root).to(dtype=torch.bfloat16), ebq_sig], dim=1)
        ebq_sig_mask = torch.zeros((1, int(ebq_root_emb.shape[1])), dtype=torch.bool, device=device)
        ebq_sig_mask[:, int(ebq_ids_root.shape[1]) :] = True
        qa_ids = torch.tensor(_tokenize_ids(tokenizer, "\nCompare RMS amplitude."), dtype=torch.long, device=device).unsqueeze(0)
        qb_ids = torch.tensor(_tokenize_ids(tokenizer, "\nEstimate frequency offset."), dtype=torch.long, device=device).unsqueeze(0)
        cont_a = embed_layer(qa_ids).to(dtype=torch.bfloat16)
        cont_b = embed_layer(qb_ids).to(dtype=torch.bfloat16)
        step_a = [
            embed_layer(torch.tensor([[10 + k]], dtype=torch.long, device=device)).to(dtype=torch.bfloat16)
            for k in range(3)
        ]
        step_b = [
            embed_layer(torch.tensor([[20 + k]], dtype=torch.long, device=device)).to(dtype=torch.bfloat16)
            for k in range(3)
        ]
    ebq_gate = verify_ebq_hybrid_cache_fork(
        model.model.language_model,
        model.lm_head,
        root_embeds=ebq_root_emb,
        root_signal_mask=ebq_sig_mask,
        cont_a_embeds=cont_a,
        step_a_embeds=step_a,
        cont_b_embeds=cont_b,
        step_b_embeds=step_b,
        text_config=model.config.text_config,
        gate_mode="prefix_latched",
        full_attn_layers=QWEN35_FULL_ATTN_LAYER_INDICES,
        expected_num_layers=QWEN35_NUM_TEXT_LAYERS,
    )
    print(
        f"[Stage15Pilot] Q1 EBQ Fork Release Gate PASSED: {ebq_gate['total_distinct_pointers']} distinct ptrs, "
        f"A_diff={ebq_gate['order_A_then_B']['fork_a_vs_fresh_max_abs']}, "
        f"B_diff={ebq_gate['order_B_then_A']['fork_b_vs_fresh_max_abs']}",
        flush=True,
    )

    # 5. Prepare 75% grounded manifest + 25% train-split real I/Q anchor pool
    t_data = time.perf_counter()
    tr_cfg = cfg["training"]
    grounded_manifest = generate_atomic_manifest(
        split="train",
        total_examples=1400,
        family_weights=tr_cfg.get("family_mix", DEFAULT_TRAIN_FAMILY_MIX),
        seed=int(tr_cfg["train_seed"]),
    )
    real_iq_pool, real_pool_audit = build_train_real_iq_pool(
        tr_cfg["real_iq_train_assets"],
        local_real_dir=real_iq_dir,
        cache_dir=public_cache_dir,
        max_pages_per_asset=int(tr_cfg.get("max_real_pages_per_asset", 128)),
        min_pages=128,
        allow_remote_fetch=True,
    )
    anchors = generate_stage15_train_anchors(800, seed=int(tr_cfg["anchor_seed"]))
    data_prep_wall_s = round(time.perf_counter() - t_data, 2)
    print(
        f"[Stage15Pilot] Anchor real-I/Q pool ready: {real_pool_audit['total_real_pages']} pages from "
        f"{real_pool_audit['num_train_assets_loaded']} train assets (zero_overlap=True)",
        flush=True,
    )

    # 6. Build fresh diagnostic 500-pair primary suites with loaded 2,560-D power_only clone (Fixes 1 & 2)
    ev_cfg = cfg["eval"]
    fe_pow_2560 = ReversibleIQFrontend(
        hidden_size=int(fe_info["hidden_size"]),
        beta_init=1.0,
        learn_beta=True,
        ablation_mode="power_only",
        seed=14001,
    ).to(device=device)
    fe_pow_2560.load_state_dict(frontend.state_dict(), strict=True)
    fe_pow_2560.eval()

    dev_seed_base = int(ev_cfg["dev_seed_base"])
    n_pairs = int(ev_cfg["dev_pairs_per_primary_family"])
    primary_suites: dict[str, PrimaryDevSuite] = {
        fam: generate_primary_dev_500_pairs(
            fam,
            num_pairs=n_pairs,
            seed=dev_seed_base + idx * 100,
            c5_power_check_frontend=fe_pow_2560 if fam == "c5_relative_phase" else None,
        )
        for idx, fam in enumerate(STAGE14B_PRIMARY_FAMILIES)
    }
    dev_flat: list[AtomicWaveformExample] = []
    for s in primary_suites.values():
        for p in s.pairs:
            dev_flat.extend([p.member_0, p.member_1])
    leak_audit = verify_train_dev_zero_leakage(grounded_manifest, dev_flat)
    if not leak_audit["passed"]:
        raise RuntimeError(f"Train/Dev zero-leakage check failed: {leak_audit}")

    # 7. Train 1 prefix_latched pilot seed (250k tokens) OR resume from saved checkpoint
    pilot_cfg = cfg["pilot"]
    pilot_arm: GateMode = str(pilot_cfg["arm"])  # type: ignore[assignment]
    pilot_seed = int(pilot_cfg["seed"])
    reload_invariants: dict[str, Any] | None = None
    if resume_lora_checkpoint:
        train_summary, reload_invariants = resume_and_reverify_stage15_checkpoint(
            model=model,
            frontend=frontend,
            tokenizer=tokenizer,
            checkpoint_path=resume_lora_checkpoint,
            c5_suite=primary_suites["c5_relative_phase"],
            expected_arm=pilot_arm,
            expected_seed=pilot_seed,
            device=device,
            embed_dtype=torch.bfloat16,
            num_stress_pages=1000,
            num_weak_cases=200,
            c5_batch_size=int(ev_cfg.get("eval_batch_size", 16)),
        )
        ebq_gate = reload_invariants["ebq_fork_release_gate"]
        print(
            f"[Stage15Pilot] Resumed checkpoint {train_summary['checkpoint_filename']} "
            f"(sha256={train_summary['checkpoint_sha256'][:12]}..., updates={train_summary['num_updates']}, "
            f"bypass_diff={train_summary['post_train_clean_bypass_max_abs_diff']}, "
            f"iso_max={train_summary['post_train_isometry_max_error']:.2e})",
            flush=True,
        )
    else:
        train_summary = train_stage15_arm(
            arm=pilot_arm,
            seed=pilot_seed,
            model=model,
            tokenizer=tokenizer,
            frontend=frontend,
            grounded_manifest=grounded_manifest,
            anchors=anchors,
            real_iq_pool=real_iq_pool,
            cfg=cfg,
            checkpoint_dir=ckpt_dir,
            device=device,
            max_wall_s=max_wall_s,
            t_pipeline_start=t_pipeline,
        )
        reload_invariants = verify_reloaded_checkpoint_invariants(
            model=model,
            frontend=frontend,
            tokenizer=tokenizer,
            c5_suite=primary_suites["c5_relative_phase"],
            device=device,
            embed_dtype=torch.bfloat16,
            gate_mode=pilot_arm,
            num_stress_pages=1000,
            num_weak_cases=200,
            c5_batch_size=int(ev_cfg.get("eval_batch_size", 16)),
            raise_on_fail=True,
        )
        ebq_gate = reload_invariants["ebq_fork_release_gate"]

    # 8. Evaluate prefix_latched (intact + swap) and frozen control (intact) with Fixes 1-3
    eval_cfg_compat = {
        "training": {
            "max_seq_len": int(tr_cfg["max_seq_len"]),
            "enable_thinking": bool(tr_cfg.get("enable_thinking", False)),
        },
        "eval": {
            "eval_batch_size": int(ev_cfg["eval_batch_size"]),
            "max_new_tokens": int(ev_cfg["max_new_tokens"]),
            "reversibility_stress_pages": 0,
            "reversibility_weak_cases": 0,
        },
    }
    diag_gz_path = ckpt_dir / "per_member_diagnostics.jsonl.gz"

    t_eval_adp = time.perf_counter()
    adp_eval = evaluate_frontend_stage14b(
        frontend=frontend,
        ablation_mode="full",
        model=model,
        tokenizer=tokenizer,
        cfg=eval_cfg_compat,
        primary_suites=primary_suites,
        secondary_batches={},
        device=device,
        include_secondary=False,
        gate_mode=pilot_arm,
        diagnostics_out_path=diag_gz_path,
        include_reversibility=False,
    )
    eval_adp_wall_s = round(time.perf_counter() - t_eval_adp, 2)

    t_eval_frz = time.perf_counter()
    # Score frozen control (bypassed adapter) on identical intact 500 pairs (and optionally swaps)
    from .stage14b_align import (
        _score_paired_suite,
        greedy_decode_examples_batched,
        select_eval_batch_strategy,
        verify_batched_left_pad_parity,
    )

    model.eval()
    frontend.eval()
    text_backbone = model.model.language_model
    lm_head = model.lm_head
    max_new_tokens = int(ev_cfg["max_new_tokens"])
    max_seq_len = int(tr_cfg["max_seq_len"])
    enable_thinking = bool(tr_cfg.get("enable_thinking", False))

    probe_frz: list[AtomicWaveformExample] = []
    for fam in STAGE14B_PRIMARY_FAMILIES:
        p_list = primary_suites[fam].pairs
        if fam == "signed_frequency_offset":
            picked_4k = [p for p in p_list if p.member_0.window_total_samples == 4096][:2]
            picked_8k = [p for p in p_list if p.member_0.window_total_samples == 8192][:2]
            picked = picked_4k + picked_8k
            if len(picked) < 3:
                picked = list(p_list[:3])
        else:
            picked = list(p_list[:3])
        for p in picked:
            probe_frz.extend([p.member_0, p.member_1])
    frz_parity = verify_batched_left_pad_parity(
        frontend,
        text_backbone,
        lm_head,
        embed_layer,
        tokenizer,
        probe_frz,
        device=device,
        embed_dtype=torch.bfloat16,
        batch_size=int(ev_cfg["eval_batch_size"]),
        max_new_tokens=max_new_tokens,
        enable_thinking=enable_thinking,
        gate_mode="frozen",
    )
    frz_bsz, frz_eq_buckets, frz_strategy = select_eval_batch_strategy(frz_parity, int(ev_cfg["eval_batch_size"]))
    frz_parity["selected_strategy"] = frz_strategy
    print(
        f"[Stage15Pilot:frozen] Batched parity ({frz_parity['num_probed']} exs, gate=frozen): "
        f"eq_len={frz_parity['equal_len_parity_rate']:.2f}, left_pad={frz_parity['left_pad_parity_rate']:.2f}, "
        f"eq_score={frz_parity['equal_len_score_rate']:.2f}, eq_term={frz_parity['equal_len_termination_rate']:.2f}, "
        f"eq_prefill_diff={frz_parity['equal_len_prefill_logit_max_abs_diff']:.4f}, "
        f"strategy={frz_strategy}, eff_bsz={frz_bsz}, equal_buckets={frz_eq_buckets}",
        flush=True,
    )

    frozen_primary: dict[str, Any] = {}
    frozen_pairs_ok_map: dict[str, dict[str, bool]] = {}
    frozen_diag_recs: list[dict[str, Any]] = []
    eval_frozen_swaps = bool(pilot_cfg.get("eval_frozen_swaps", False))

    for fam in STAGE14B_PRIMARY_FAMILIES:
        suite = primary_suites[fam]
        t_fam = time.perf_counter()
        flat_exs: list[AtomicWaveformExample] = []
        for p in suite.pairs:
            flat_exs.extend([p.member_0, p.member_1])

        preds, pred_details = greedy_decode_examples_batched(
            frontend,
            text_backbone,
            lm_head,
            embed_layer,
            tokenizer,
            flat_exs,
            device=device,
            embed_dtype=torch.bfloat16,
            batch_size=frz_bsz,
            max_new_tokens=max_new_tokens,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            equal_length_buckets=frz_eq_buckets,
            log_label=f"frozen:{fam}:dev",
            gate_mode="frozen",
            return_details=True,
        )
        if eval_frozen_swaps:
            flat_sw = [m for sw in suite.swapped_pairs for m in (sw.member_0, sw.member_1)]
            sw_preds, sw_details = greedy_decode_examples_batched(
                frontend,
                text_backbone,
                lm_head,
                embed_layer,
                tokenizer,
                flat_sw,
                device=device,
                embed_dtype=torch.bfloat16,
                batch_size=frz_bsz,
                max_new_tokens=max_new_tokens,
                max_seq_len=max_seq_len,
                enable_thinking=enable_thinking,
                equal_length_buckets=frz_eq_buckets,
                log_label=f"frozen:{fam}:swap",
                gate_mode="frozen",
                return_details=True,
            )
            f_metrics = _score_paired_suite(
                suite,
                preds,
                sw_preds,
                pred_details=pred_details,
                swap_pred_details=sw_details,
                diagnostics_records=frozen_diag_recs,
                arm_label="frozen",
            )
        else:
            both_ok = 0
            marg_ok = 0
            parse_ok = 0
            fam_ok_map: dict[str, bool] = {}
            for p_idx, pair in enumerate(suite.pairs):
                r0 = score_structured_v1_example(
                    preds[2 * p_idx],
                    targets=pair.member_0.targets,
                    fs_hz=pair.member_0.metadata[0].sample_rate_hz,
                    window_total_samples=pair.member_0.window_total_samples,
                )
                r1 = score_structured_v1_example(
                    preds[2 * p_idx + 1],
                    targets=pair.member_1.targets,
                    fs_hz=pair.member_1.metadata[0].sample_rate_hz,
                    window_total_samples=pair.member_1.window_total_samples,
                )
                parse_ok += int(r0["parsed_ok"]) + int(r1["parsed_ok"])
                marg_ok += int(r0["correct"]) + int(r1["correct"])
                p_ok = bool(r0["correct"] and r1["correct"])
                both_ok += int(p_ok)
                fam_ok_map[pair.pair_id] = p_ok
            frozen_pairs_ok_map[fam] = fam_ok_map
            f_metrics = {
                "num_pairs": len(suite.pairs),
                "both_correct_acc": float(both_ok) / float(len(suite.pairs)),
                "evidence_swap_acc": None,
                "marginal_acc": float(marg_ok) / float(2 * len(suite.pairs)),
                "json_parse_rate": float(parse_ok) / float(2 * len(suite.pairs)),
            }

        if eval_frozen_swaps:
            # Populate frozen_pairs_ok_map from scored intact preds
            fam_ok_map = {}
            for p_idx, pair in enumerate(suite.pairs):
                r0 = score_structured_v1_example(
                    preds[2 * p_idx],
                    targets=pair.member_0.targets,
                    fs_hz=pair.member_0.metadata[0].sample_rate_hz,
                    window_total_samples=pair.member_0.window_total_samples,
                )
                r1 = score_structured_v1_example(
                    preds[2 * p_idx + 1],
                    targets=pair.member_1.targets,
                    fs_hz=pair.member_1.metadata[0].sample_rate_hz,
                    window_total_samples=pair.member_1.window_total_samples,
                )
                fam_ok_map[pair.pair_id] = bool(r0["correct"] and r1["correct"])
            frozen_pairs_ok_map[fam] = fam_ok_map

        f_metrics["eval_wall_s"] = round(time.perf_counter() - t_fam, 2)
        frozen_primary[fam] = f_metrics
        print(
            f"[Stage15Pilot:frozen] Primary {fam}: both_correct={f_metrics['both_correct_acc']*100:.2f}% "
            f"parse={f_metrics['json_parse_rate']*100:.1f}% ({f_metrics['eval_wall_s']}s)",
            flush=True,
        )
    eval_frz_wall_s = round(time.perf_counter() - t_eval_frz, 2)

    # Append frozen diagnostics if swap was evaluated, or compute paired bootstrap CIs from diag_gz_path
    adp_pair_outcomes: dict[str, dict[str, int]] = {f: {} for f in STAGE14B_PRIMARY_FAMILIES}
    swap_pair_outcomes: dict[str, dict[str, int]] = {f: {} for f in STAGE14B_PRIMARY_FAMILIES}
    if diag_gz_path.is_file():
        by_key: dict[tuple[str, str, bool], list[bool]] = {}
        with gzip.open(diag_gz_path, "rt", encoding="utf-8") as gf:
            for line in gf:
                rec = json.loads(line)
                k_p = (str(rec["family"]), str(rec["pair_id"]), bool(rec["is_swap"]))
                by_key.setdefault(k_p, []).append(bool(rec["correct"]))
        for (fam, pid, is_sw), flags in by_key.items():
            both_v = int(len(flags) == 2 and all(flags))
            if is_sw:
                base_pid = pid[:-5] if pid.endswith("_swap") else pid
                swap_pair_outcomes.setdefault(fam, {})[base_pid] = both_v
            else:
                adp_pair_outcomes.setdefault(fam, {})[pid] = both_v

    paired_bootstrap_cis: dict[str, Any] = {}
    for fam in STAGE14B_PRIMARY_FAMILIES:
        pids = [p.pair_id for p in primary_suites[fam].pairs]
        v_adp = [adp_pair_outcomes[fam].get(pid, 0) for pid in pids]
        v_swp = [swap_pair_outcomes[fam].get(pid, 0) for pid in pids]
        v_frz = [int(frozen_pairs_ok_map[fam].get(pid, False)) for pid in pids]
        paired_bootstrap_cis[fam] = {
            "both_correct": _paired_bootstrap_ci(v_adp, seed=15700),
            "swap_lead": _paired_bootstrap_ci(v_adp, v_swp, seed=15701),
            "frozen_lead": _paired_bootstrap_ci(v_adp, v_frz, seed=15702),
        }

    # 9. 50-pair Inference-Only EBQ Cache-Clone Readout Check
    ebq_readout = run_ebq_cache_clone_readout_check(
        frontend=frontend,
        model=model,
        tokenizer=tokenizer,
        primary_suites=primary_suites,
        frozen_primary_pairs_map=frozen_pairs_ok_map,
        device=device,
        num_pairs=int(ev_cfg.get("ebq_readout_pairs", 50)),
        max_new_tokens=max_new_tokens,
        enable_thinking=enable_thinking,
    )
    print(
        f"[Stage15Pilot] 50-pair EBQ readout check: nat_nat={ebq_readout['native_write_native_read_both_acc']*100:.1f}%, "
        f"adp_nat={ebq_readout['adapted_write_native_read_both_acc']*100:.1f}%, "
        f"adp_adp={ebq_readout['adapted_write_adapted_read_both_acc']*100:.1f}%",
        flush=True,
    )

    # 10. Throughput & Phase B Projection (2.25M student tokens + 10 arm-seed evals + 2x5,000 retention)
    total_wall_s = round(time.perf_counter() - t_pipeline, 2)
    train_tok_s = float(train_summary["tokens_per_sec"])
    eval_decodes = 6000
    eval_decodes_per_s = float(eval_decodes) / max(eval_adp_wall_s, 1e-6)
    proj_train_hr = 2_250_000.0 / (max(train_tok_s, 1e-6) * 3600.0)
    # 10 arm-seed evals (approx 6,000 decodes each) + 2*10,000 retention items (~20,000 short decodes/arm)
    # Conservatively count 10 * 6,000 primary/battery decodes + 4 * 20,000 retention decodes = ~140,000 decodes
    proj_eval_hr = (10.0 * 6000.0 + 4.0 * 20000.0) / (max(eval_decodes_per_s, 1e-6) * 3600.0)
    proj_total_hr = proj_train_hr + proj_eval_hr

    throughput_proj = {
        "gpu_name": gpu_name,
        "vram_gb": vram_gb,
        "model_load_wall_s": load_wall_s,
        "anchor_data_prep_wall_s": data_prep_wall_s,
        "train_75_25_kl_wall_s": float(train_summary["train_wall_s"]),
        "train_tokens_per_sec": train_tok_s,
        "eval_prefix_intact_plus_swap_wall_s": eval_adp_wall_s,
        "eval_decodes_per_sec": round(eval_decodes_per_s, 3),
        "eval_frozen_intact_wall_s": eval_frz_wall_s,
        "ebq_readout_check_wall_s": float(ebq_readout["wall_s"]),
        "pilot_total_wall_s": total_wall_s,
        "pilot_total_gpu_hr": round(total_wall_s / 3600.0, 4),
        "projected_phase_b_train_hr": round(proj_train_hr, 3),
        "projected_phase_b_eval_and_retention_hr": round(proj_eval_hr, 3),
        "projected_phase_b_total_hr": round(proj_total_hr, 3),
        "fits_15h_stage15_cap": bool(proj_total_hr <= 15.0),
    }

    diag_summary = {
        fam: adp_eval["primary_families"][fam].get("diagnostics_summary", {})
        for fam in STAGE14B_PRIMARY_FAMILIES
    }
    diag_sha = sha256_file(diag_gz_path) if diag_gz_path.is_file() else ""

    report: dict[str, Any] = {
        "schema": "stage15_pilot_report_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "model_id": str(cfg["model_id"]),
        "model_revision": str(cfg["model_revision"]),
        "gpu_name": gpu_name,
        "vram_gb": vram_gb,
        "starting_checkpoint": fe_info,
        "lora_config": {
            "rank": int(lora_cfg["rank"]),
            "alpha": float(lora_cfg["alpha"]),
            "dropout": float(lora_cfg["dropout"]),
            "num_wrapped_modules": int(lora_audit["num_wrapped_modules"]),
            "total_lora_params": int(lora_audit["total_lora_params"]),
        },
        "zero_init_parity": zero_init_parity,
        "ebq_fork_release_gate": ebq_gate,
        "reload_reverification": reload_invariants,
        "anchor_data_audit": real_pool_audit,
        "train_dev_zero_leakage": leak_audit,
        "c5_collision_admission": (
            reload_invariants["c5_collision_admission"]
            if reload_invariants is not None
            else adp_eval["c5_collision_verification"]
        ),
        "decode_parity_check": {
            "prefix_latched": adp_eval["batched_left_pad_parity"],
            "frozen": frz_parity,
        },
        "train_summary": {k: v for k, v in train_summary.items() if k != "history"},
        "train_history": train_summary["history"],
        "primary_families": adp_eval["primary_families"],
        "frozen_control_primary_families": frozen_primary,
        "paired_bootstrap_95ci": paired_bootstrap_cis,
        "ebq_readout_check": ebq_readout,
        "diagnostics_summary": diag_summary,
        "external_diagnostics": {
            "filename": diag_gz_path.name,
            "sha256": diag_sha,
            "size_bytes": int(diag_gz_path.stat().st_size) if diag_gz_path.is_file() else 0,
        },
        "throughput_and_phase_b_projection": throughput_proj,
        "pilot_checkpoint": {
            "filename": train_summary["checkpoint_filename"],
            "sha256": train_summary["checkpoint_sha256"],
        },
    }
    report["pilot_gate_evaluation"] = evaluate_pilot_gates(report, cfg)

    # Hygiene sanitization guard before serialization
    report_clean = json.loads(sanitize_for_hygiene(json.dumps(report)))
    (out_dir / "stage15_pilot_report.json").write_text(json.dumps(report_clean, indent=2), encoding="utf-8")
    (out_dir / "STAGE15_PILOT_REPORT.md").write_text(
        sanitize_for_hygiene(render_stage15_pilot_markdown(report_clean)),
        encoding="utf-8",
    )
    plot_stage15_pilot_summary(
        report_clean,
        out_dir / "stage15_pilot_summary.png",
        train_history=report_clean.get("train_history"),
    )

    print(
        f"[Stage15Pilot] Completed in {total_wall_s}s ({throughput_proj['pilot_total_gpu_hr']:.3f} GPU-hr) | "
        f"verdict={report_clean['pilot_gate_evaluation']['pilot_status']} | "
        f"failed={report_clean['pilot_gate_evaluation']['failed_gates']}",
        flush=True,
    )
    return report_clean


# ===========================================================================
# M3B.1c: Joint-QR Training, 1.5M Pretokenized Stream, Full Resume, 4-Cell
# EBQ + 0/32/96 Gap Probe, Curve/Auto-Extend/Qual/Bridge & Strict Scorer
# ===========================================================================

def resume_and_reverify_stage15_checkpoint(
    *,
    model: torch.nn.Module,
    frontend: ReversibleIQFrontend,
    tokenizer: Any,
    checkpoint_path: Path | str,
    c5_suite: PrimaryDevSuite,
    expected_arm: GateMode,
    expected_seed: int,
    device: torch.device,
    embed_dtype: torch.dtype = torch.bfloat16,
    text_backbone: torch.nn.Module | None = None,
    num_stress_pages: int = 1000,
    num_weak_cases: int = 200,
    c5_batch_size: int = 16,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Reload v1 or v2 Stage 15 checkpoint and run full post-reload invariant re-verification."""
    ckpt_p = Path(checkpoint_path).resolve()
    if not ckpt_p.is_file():
        raise FileNotFoundError(f"Missing Stage 15 checkpoint: {ckpt_p}")

    probe_payload = torch.load(ckpt_p, map_location="cpu", weights_only=False)
    schema = str(probe_payload.get("schema", ""))
    if schema == "stage15_lora_checkpoint_v1":
        resumed = load_stage15_lora_checkpoint(
            model,
            ckpt_p,
            expected_arm=expected_arm,
            expected_seed=expected_seed,
            device=device,
        )
        hist = list(resumed["history"])
        tok_plan = dict(resumed["token_accounting"])
        ckpt_sha = str(resumed["checkpoint_sha256"])
        ckpt_name = str(resumed["checkpoint_filename"])
        last_rec = hist[-1] if hist else {}
        proc_tok = int(last_rec.get("tokens", tok_plan.get("total_nonpad_tokens", 0)))
        proc_sup = int(last_rec.get("sup_tokens", tok_plan.get("total_supervised_tokens", 0)))
        proc_conv = int(last_rec.get("conversations", 0))
    elif schema == "stage15_m3b_full_checkpoint_v1":
        if str(probe_payload.get("arm")) != str(expected_arm) or int(probe_payload.get("seed", -1)) != int(expected_seed):
            raise ValueError(
                f"Checkpoint mismatch: expected arm={expected_arm!r}, seed={expected_seed}, "
                f"got arm={probe_payload.get('arm')!r}, seed={probe_payload.get('seed')}"
            )
        fe_sd = probe_payload.get("frontend_state_dict")
        if isinstance(fe_sd, Mapping) and fe_sd:
            moved_fe = {k: v.to(device=device, dtype=frontend.state_dict()[k].dtype) for k, v in fe_sd.items()}
            frontend.load_state_dict(moved_fe, strict=True)
        lora_sd = probe_payload.get("lora_state_dict")
        if not isinstance(lora_sd, Mapping) or not lora_sd:
            raise ValueError("v2 full checkpoint missing lora_state_dict")
        model_sd = model.state_dict()
        expected_keys = {k for k in model_sd if k.endswith(".lora_A") or k.endswith(".lora_B")}
        if set(lora_sd.keys()) != expected_keys:
            raise ValueError(f"LoRA key mismatch: {len(lora_sd)} vs {len(expected_keys)}")
        moved_lora = {k: v.to(device=device, dtype=model_sd[k].dtype) for k, v in lora_sd.items()}
        model.load_state_dict(moved_lora, strict=False)
        hist = list(probe_payload.get("history", []))
        tok_plan = dict(probe_payload.get("accounting", {}))
        ckpt_sha = sha256_file(ckpt_p)
        ckpt_name = ckpt_p.name
        last_rec = hist[-1] if hist else {}
        proc_tok = int(probe_payload.get("processed_student_tokens", last_rec.get("tokens", 0)))
        proc_sup = int(probe_payload.get("processed_supervised_tokens", last_rec.get("sup_tokens", 0)))
        proc_conv = int(probe_payload.get("processed_conversations", last_rec.get("conversations", 0)))
    else:
        raise ValueError(f"Unsupported Stage 15 checkpoint schema: {schema!r}")

    inv = verify_reloaded_checkpoint_invariants(
        model=model,
        frontend=frontend,
        tokenizer=tokenizer,
        c5_suite=c5_suite,
        device=device,
        embed_dtype=embed_dtype,
        text_backbone=text_backbone,
        gate_mode=expected_arm,
        num_stress_pages=int(num_stress_pages),
        num_weak_cases=int(num_weak_cases),
        c5_batch_size=int(c5_batch_size),
        raise_on_fail=True,
    )

    train_summary = {
        "arm": expected_arm,
        "seed": int(expected_seed),
        "processed_student_tokens": proc_tok,
        "processed_supervised_tokens": proc_sup,
        "processed_conversations": proc_conv,
        "mean_tokens_per_conv": round(float(proc_tok) / float(max(1, proc_conv)), 2),
        "token_accounting": tok_plan,
        "num_updates": len(hist),
        "train_wall_s": 0.0,
        "tokens_per_sec": 0.0,
        "peak_vram_gb": 0.0,
        "final_loss": float(last_rec.get("loss", 0.0)),
        "final_grounded_ce": float(last_rec.get("grounded_ce", 0.0)),
        "final_anchor_ce": float(last_rec.get("anchor_ce", 0.0)),
        "final_anchor_kl": float(last_rec.get("anchor_kl", 0.0)),
        "post_train_clean_bypass_max_abs_diff": float(inv["clean_bypass_max_abs_diff"]),
        "post_train_isometry_max_error": float(inv["isometry_max_error"]),
        "checkpoint_filename": ckpt_name,
        "checkpoint_sha256": ckpt_sha,
        "resumed_from_checkpoint": True,
        "history": hist,
    }
    return train_summary, inv


def count_physical_value_tokens(ex: AtomicWaveformExample, tokenizer: Any) -> int:
    """Count tokenized physical payload value/unit/event tokens inside ``ex.gold_json``."""
    try:
        obj = json.loads(ex.gold_json)
    except Exception:
        return len(_tokenize_ids(tokenizer, ex.gold_json))
    total = 0
    for item in obj.get("items", []):
        if not isinstance(item, Mapping):
            continue
        if "value" in item and item["value"] is not None:
            total += len(_tokenize_ids(tokenizer, str(item["value"])))
        if "unit" in item and item["unit"]:
            total += len(_tokenize_ids(tokenizer, str(item["unit"])))
        if "reason" in item and item["reason"]:
            total += len(_tokenize_ids(tokenizer, str(item["reason"])))
        if "events" in item and isinstance(item["events"], list):
            for ev in item["events"]:
                if isinstance(ev, Mapping):
                    for k in ("on_sample", "off_sample", "offset_hz"):
                        if k in ev and ev[k] is not None:
                            total += len(_tokenize_ids(tokenizer, str(ev[k])))
    return max(1, int(total)) if ex.gold_json else 0


def _real_page_sha256(pg: ModelVisibleIQPage) -> str:
    from .gated_lora import CacheIdentityKey, EBQSnapshotKey

    iq_h = CacheIdentityKey.hash_attachment_bytes(np.ascontiguousarray(pg.iq).tobytes())
    meta_h = EBQSnapshotKey.hash_metadata(pg.metadata)
    return f"{iq_h}:{meta_h}"


def _canonical_manifest_sha256(manifest: Mapping[str, Any]) -> str:
    payload = {
        "schema": manifest["schema"],
        "arm": manifest["arm"],
        "max_seq_len": manifest["max_seq_len"],
        "enable_thinking": manifest["enable_thinking"],
        "target_grounded_tokens": manifest["target_grounded_tokens"],
        "target_anchor_tokens": manifest["target_anchor_tokens"],
        "grad_accum_target_tokens": manifest["grad_accum_target_tokens"],
        "anchor_attach_seed": manifest["anchor_attach_seed"],
        "grounded_items": [
            {
                "example_id": g["example_id"],
                "pair_id": g["pair_id"],
                "pre_ids": g["pre_ids"],
                "post_ids": g["post_ids"],
                "ans_ids": g["ans_ids"],
                "nonpad_tokens": g["nonpad_tokens"],
                "sup_tokens": g["sup_tokens"],
                "physical_value_tokens": g["physical_value_tokens"],
            }
            for g in manifest["grounded_items"]
        ],
        "anchor_items": [
            {
                "anchor_id": a["anchor_id"],
                "pre_ids": a["pre_ids"],
                "post_ids": a["post_ids"],
                "ans_ids": a["ans_ids"],
                "clean_prompt_ids": a["clean_prompt_ids"],
                "nonpad_tokens": a["nonpad_tokens"],
                "sup_tokens": a["sup_tokens"],
                "teacher_nonpad_tokens": a["teacher_nonpad_tokens"],
            }
            for a in manifest["anchor_items"]
        ],
        "windows": manifest["windows"],
        "window_cum_tokens": manifest["window_cum_tokens"],
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


def build_or_load_m3b_pretokenized_stream(
    *,
    grounded_examples: Sequence[AtomicWaveformExample],
    anchors: Sequence[Mapping[str, Any]],
    real_iq_pool: Sequence[ModelVisibleIQPage],
    tokenizer: Any,
    arm: GateMode = "prefix_latched",
    target_grounded_tokens: int = 1_125_000,
    target_anchor_tokens: int = 375_000,
    grad_accum_target_tokens: int = 2048,
    max_seq_len: int = 1024,
    enable_thinking: bool = False,
    anchor_attach_seed: int = 15002,
    manifest_path: Path | str | None = None,
    expected_manifest_sha256: str | None = None,
    load_if_exists: bool = True,
) -> dict[str, Any]:
    """Build or load a deterministic pretokenized 75/25 stream manifest with pre-drawn real_page_idx."""
    m_path = Path(manifest_path).resolve() if manifest_path is not None else None
    if load_if_exists and m_path is not None and m_path.is_file():
        loaded = torch.load(m_path, map_location="cpu", weights_only=False)
        if loaded.get("schema") != "stage15_m3b_stream_manifest_v1":
            raise ValueError(f"Unexpected stream manifest schema: {loaded.get('schema')!r}")
        recomputed_sha = _canonical_manifest_sha256(loaded)
        if recomputed_sha != str(loaded.get("manifest_sha256", "")):
            raise RuntimeError("Pretokenized stream manifest failed internal SHA-256 verification")
        if expected_manifest_sha256 and recomputed_sha.lower() != str(expected_manifest_sha256).lower():
            raise RuntimeError(
                f"Stream manifest SHA-256 mismatch: {recomputed_sha} vs {expected_manifest_sha256}"
            )
        if str(loaded["arm"]) != str(arm):
            raise ValueError(f"Stream manifest arm mismatch: {loaded['arm']!r} != {arm!r}")
        # Verify real_page_sha256 against current real_iq_pool
        if arm != "ungated":
            for win in loaded["windows"]:
                for ref in win["items"]:
                    if ref["kind"] == "anchor":
                        p_idx = int(ref["real_page_idx"])
                        if p_idx < 0 or p_idx >= len(real_iq_pool):
                            raise IndexError(f"Manifest real_page_idx={p_idx} out of range for pool len={len(real_iq_pool)}")
                        act_sha = _real_page_sha256(real_iq_pool[p_idx])
                        if act_sha != str(ref["real_page_sha256"]):
                            raise RuntimeError(
                                f"Real I/Q page SHA-256 mismatch at idx={p_idx}: {act_sha} != {ref['real_page_sha256']}"
                            )
        return loaded

    eos_id = int(getattr(tokenizer, "eos_token_id", 0) or 0)

    grounded_items: list[dict[str, Any]] = []
    grounded_meta: list[tuple[int, int, int]] = []
    for ex in grounded_examples:
        pre_s, post_s = format_qwen35_signal_prompt(tokenizer, ex.prompt_text, enable_thinking=enable_thinking)
        pre_ids = _tokenize_ids(tokenizer, pre_s)
        post_ids = _tokenize_ids(tokenizer, post_s)
        ans_ids = _tokenize_ids(tokenizer, ex.gold_json) + [eos_id]
        nt = len(pre_ids) + len(ex.pages) * TOTAL_PAGE_TOKENS + len(post_ids) + len(ans_ids)
        ns = len(ans_ids)
        if nt <= int(max_seq_len):
            idx_local = len(grounded_items)
            grounded_items.append(
                {
                    "example_id": str(ex.example_id),
                    "pair_id": str(ex.pair_id or ""),
                    "family": str(ex.family),
                    "stratum_id": str(ex.stratum_id),
                    "target_units": list(ex.target_units),
                    "pre_ids": pre_ids,
                    "post_ids": post_ids,
                    "ans_ids": ans_ids,
                    "nonpad_tokens": int(nt),
                    "sup_tokens": int(ns),
                    "physical_value_tokens": count_physical_value_tokens(ex, tokenizer),
                }
            )
            grounded_meta.append((idx_local, int(nt), int(ns)))

    anchor_items: list[dict[str, Any]] = []
    anchor_meta: list[tuple[int, int, int]] = []
    for anc in anchors:
        prompt_text = str(anc["prompt_text"])
        gold_answer = str(anc["gold_answer"])
        ans_ids = _tokenize_ids(tokenizer, gold_answer) + [eos_id]
        clean_s = format_qwen35_clean_prompt(tokenizer, prompt_text, enable_thinking=enable_thinking)
        clean_prompt_ids = _tokenize_ids(tokenizer, clean_s)
        teacher_len = len(clean_prompt_ids) + len(ans_ids)
        if arm == "ungated":
            pre_ids: list[int] = []
            post_ids: list[int] = []
            stu_len = teacher_len
        else:
            pre_s, post_s = format_qwen35_signal_prompt(tokenizer, prompt_text, enable_thinking=enable_thinking)
            pre_ids = _tokenize_ids(tokenizer, pre_s)
            post_ids = _tokenize_ids(tokenizer, post_s)
            stu_len = len(pre_ids) + TOTAL_PAGE_TOKENS + len(post_ids) + len(ans_ids)
        if stu_len <= int(max_seq_len) and teacher_len <= int(max_seq_len):
            idx_local = len(anchor_items)
            anchor_items.append(
                {
                    "anchor_id": str(anc.get("anchor_id", f"anc_{idx_local:06d}")),
                    "domain": str(anc.get("domain", "unknown")),
                    "stratum_id": str(anc.get("stratum_id", "unknown")),
                    "pre_ids": pre_ids,
                    "post_ids": post_ids,
                    "ans_ids": ans_ids,
                    "clean_prompt_ids": clean_prompt_ids,
                    "nonpad_tokens": int(stu_len),
                    "sup_tokens": int(len(ans_ids)),
                    "teacher_nonpad_tokens": int(teacher_len) if arm != "ungated" else 0,
                }
            )
            anchor_meta.append((idx_local, int(stu_len), int(len(ans_ids))))

    raw_windows, tok_plan = _interleave_grounded_and_anchors(
        grounded_meta,
        anchor_meta,
        target_grounded_tokens=int(target_grounded_tokens),
        target_anchor_tokens=int(target_anchor_tokens),
        grad_accum_target_tokens=int(grad_accum_target_tokens),
    )
    if tok_plan["grounded_nonpad_tokens"] < int(target_grounded_tokens):
        raise RuntimeError(
            f"Insufficient grounded tokens in pretokenized stream: {tok_plan['grounded_nonpad_tokens']} < {target_grounded_tokens}"
        )
    if tok_plan["anchor_nonpad_tokens"] < int(target_anchor_tokens):
        raise RuntimeError(
            f"Insufficient anchor tokens in pretokenized stream: {tok_plan['anchor_nonpad_tokens']} < {target_anchor_tokens}"
        )
    if arm != "ungated" and len(real_iq_pool) == 0:
        raise ValueError("real_iq_pool must be non-empty for attached-I/Q arms")

    rng_iq = np.random.default_rng(int(anchor_attach_seed))
    windows_out: list[dict[str, Any]] = []
    window_cum_tokens: list[int] = []
    cum_tok = 0
    total_teacher_toks = 0
    total_phys_val_toks = 0
    seen_pairs: set[str] = set()

    for win_idx, (win_refs, win_toks, win_sup) in enumerate(raw_windows):
        items_out: list[dict[str, Any]] = []
        win_g_toks = 0
        win_a_toks = 0
        for kind, idx_local in win_refs:
            if kind == "grounded":
                g_rec = grounded_items[idx_local]
                win_g_toks += int(g_rec["nonpad_tokens"])
                total_phys_val_toks += int(g_rec["physical_value_tokens"])
                if g_rec["pair_id"]:
                    seen_pairs.add(g_rec["pair_id"])
                items_out.append({"kind": "grounded", "idx": int(idx_local)})
            else:
                a_rec = anchor_items[idx_local]
                win_a_toks += int(a_rec["nonpad_tokens"])
                total_teacher_toks += int(a_rec["teacher_nonpad_tokens"])
                if arm == "ungated":
                    rp_idx = None
                    rp_sha = None
                else:
                    rp_idx = int(rng_iq.integers(0, len(real_iq_pool)))
                    rp_sha = _real_page_sha256(real_iq_pool[rp_idx])
                items_out.append(
                    {
                        "kind": "anchor",
                        "idx": int(idx_local),
                        "real_page_idx": rp_idx,
                        "real_page_sha256": rp_sha,
                    }
                )
        cum_tok += int(win_toks)
        window_cum_tokens.append(cum_tok)
        windows_out.append(
            {
                "window_idx": int(win_idx),
                "win_tokens": int(win_toks),
                "win_sup_tokens": int(win_sup),
                "win_grounded_tokens": int(win_g_toks),
                "win_anchor_tokens": int(win_a_toks),
                "cum_student_tokens": int(cum_tok),
                "items": items_out,
            }
        )

    tok_plan_ext = dict(tok_plan)
    tok_plan_ext["teacher_reprocessed_tokens"] = int(total_teacher_toks)
    tok_plan_ext["physical_value_tokens"] = int(total_phys_val_toks)
    tok_plan_ext["unique_twin_pairs_count"] = len(seen_pairs)
    tok_plan_ext["grounded_overshoot_tokens"] = int(tok_plan["grounded_nonpad_tokens"]) - int(target_grounded_tokens)
    tok_plan_ext["anchor_overshoot_tokens"] = int(tok_plan["anchor_nonpad_tokens"]) - int(target_anchor_tokens)

    manifest: dict[str, Any] = {
        "schema": "stage15_m3b_stream_manifest_v1",
        "arm": str(arm),
        "max_seq_len": int(max_seq_len),
        "enable_thinking": bool(enable_thinking),
        "target_grounded_tokens": int(target_grounded_tokens),
        "target_anchor_tokens": int(target_anchor_tokens),
        "grad_accum_target_tokens": int(grad_accum_target_tokens),
        "anchor_attach_seed": int(anchor_attach_seed),
        "grounded_items": grounded_items,
        "anchor_items": anchor_items,
        "windows": windows_out,
        "window_cum_tokens": window_cum_tokens,
        "accounting": tok_plan_ext,
    }
    manifest["manifest_sha256"] = _canonical_manifest_sha256(manifest)
    if expected_manifest_sha256 and manifest["manifest_sha256"].lower() != str(expected_manifest_sha256).lower():
        raise RuntimeError(
            f"Built stream manifest SHA-256 mismatch: {manifest['manifest_sha256']} vs {expected_manifest_sha256}"
        )
    if m_path is not None:
        m_path.parent.mkdir(parents=True, exist_ok=True)
        torch.save(manifest, m_path)
    return manifest


def build_token_indexed_cosine_scheduler(
    optimizer: torch.optim.Optimizer,
    window_cum_tokens: Sequence[int],
    *,
    warmup_tokens: int = 22_500,
    schedule_total_tokens: int = 1_500_000,
    min_lr_ratio: float = 0.1,
) -> torch.optim.lr_scheduler.LambdaLR:
    """Single token-indexed linear-warmup + cosine-decay scheduler shared across doses and arms."""
    cum_toks = [int(x) for x in window_cum_tokens]
    if not cum_toks:
        raise ValueError("window_cum_tokens must be non-empty")
    warm = float(max(0, int(warmup_tokens)))
    tot = float(max(int(schedule_total_tokens), int(warmup_tokens) + 1))
    min_r = float(min_lr_ratio)

    def _lr_lambda(step_idx: int) -> float:
        idx = min(max(0, int(step_idx)), len(cum_toks) - 1)
        tok = float(cum_toks[idx])
        if warm > 0.0 and tok <= warm:
            return max(1e-8, tok / warm)
        progress = min(1.0, max(0.0, (tok - warm) / (tot - warm)))
        return min_r + 0.5 * (1.0 - min_r) * (1.0 + math.cos(math.pi * progress))

    return torch.optim.lr_scheduler.LambdaLR(optimizer, lr_lambda=_lr_lambda)


def _save_m3b_full_checkpoint(
    ckpt_path: Path,
    *,
    arm: GateMode,
    arm_tag: str,
    seed: int,
    train_frontend: bool,
    dose_target_tokens: int,
    stream_cursor_window_idx: int,
    manifest_sha256: str,
    model: torch.nn.Module,
    frontend: ReversibleIQFrontend,
    optimizer: torch.optim.Optimizer,
    scheduler: torch.optim.lr_scheduler.LRScheduler,
    accounting: Mapping[str, Any],
    history: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    ckpt_path.parent.mkdir(parents=True, exist_ok=True)
    fe_sd = {k: v.detach().cpu().clone() for k, v in frontend.state_dict().items()}
    lora_sd = extract_lora_state_dict(model)
    payload = {
        "schema": "stage15_m3b_full_checkpoint_v1",
        "arm": str(arm),
        "arm_tag": str(arm_tag),
        "seed": int(seed),
        "train_frontend": bool(train_frontend),
        "dose_target_tokens": int(dose_target_tokens),
        "stream_cursor_window_idx": int(stream_cursor_window_idx),
        "manifest_sha256": str(manifest_sha256),
        "frontend_state_dict": fe_sd,
        "lora_state_dict": lora_sd,
        "optimizer_state_dict": optimizer.state_dict(),
        "scheduler_state_dict": scheduler.state_dict(),
        "torch_cpu_rng_state": torch.get_rng_state(),
        "torch_cuda_rng_state_all": torch.cuda.get_rng_state_all() if torch.cuda.is_available() else None,
        "numpy_rng_state": np.random.get_state(),
        "accounting": dict(accounting),
        "history": [dict(h) for h in history],
        "processed_student_tokens": int(accounting["processed_student_tokens"]),
        "processed_supervised_tokens": int(accounting["processed_supervised_tokens"]),
        "processed_conversations": int(accounting["processed_conversations"]),
    }
    torch.save(payload, ckpt_path)
    return {
        "dose_tokens": int(dose_target_tokens),
        "path": str(ckpt_path),
        "filename": ckpt_path.name,
        "sha256": sha256_file(ckpt_path),
        "cursor_window_idx": int(stream_cursor_window_idx),
        "processed_student_tokens": int(accounting["processed_student_tokens"]),
    }


def train_stage15_m3b_arm(
    *,
    arm: GateMode,
    arm_tag: str,
    seed: int,
    train_frontend: bool,
    model: torch.nn.Module,
    tokenizer: Any,
    frontend: ReversibleIQFrontend,
    stream_manifest: Mapping[str, Any],
    grounded_examples_by_id: Mapping[str, AtomicWaveformExample],
    anchors_by_id: Mapping[str, Mapping[str, Any]],
    real_iq_pool: Sequence[ModelVisibleIQPage],
    cfg: Mapping[str, Any],
    checkpoint_dir: Path | str,
    device: torch.device,
    embed_dtype: torch.dtype = torch.bfloat16,
    text_backbone: torch.nn.Module | None = None,
    stop_at_tokens: int | None = None,
    checkpoints_at_tokens: Sequence[int] | None = None,
    resume_checkpoint_path: Path | str | None = None,
    max_wall_s: float | None = None,
    t_pipeline_start: float | None = None,
    save_every_updates: int | None = None,
    allow_in_proj_ab_lora: bool = False,
    train_raw_mixer_only: bool = False,
) -> dict[str, Any]:
    """Train Arm A (frozen frontend), Arm B (joint QR), or M3B bridge/M3C arm on pretokenized stream."""
    if arm not in VALID_GATE_MODES:
        raise ValueError(f"Invalid arm={arm!r}")
    if arm == "frozen":
        return {
            "arm": "frozen",
            "arm_tag": arm_tag,
            "seed": int(seed),
            "processed_student_tokens": 0,
            "train_wall_s": 0.0,
            "history": [],
            "checkpoints_saved": [],
        }

    # Verify in_proj_a / in_proj_b are frozen in BOTH Arm A and Arm B
    for pname, p in model.named_parameters():
        if ("in_proj_a" in pname or "in_proj_b" in pname) and p.requires_grad:
            if allow_in_proj_ab_lora and (pname.endswith(".lora_A") or pname.endswith(".lora_B")):
                continue
            raise RuntimeError(f"DeltaNet parameter {pname} must remain frozen in {arm_tag}")

    tr_cfg = cfg["training"]
    max_seq_len = int(tr_cfg["max_seq_len"])
    enable_thinking = bool(tr_cfg.get("enable_thinking", False))
    chunk_size = int(tr_cfg["chunk_size"])
    grad_clip = float(tr_cfg["grad_clip_norm"])
    anc_ce_w = float(tr_cfg.get("anchor_ce_weight", 1.0))
    anc_kl_w = float(tr_cfg.get("anchor_kl_weight", 1.0))
    anc_kl_t = float(tr_cfg.get("anchor_kl_temperature", 1.0))
    lora_lr = float(tr_cfg.get("lora_lr", tr_cfg["lr"]))
    fe_lr = float(tr_cfg.get("arm_b_frontend_lr", tr_cfg.get("frontend_proj_lr", 3e-5)))
    wd = float(tr_cfg["weight_decay"])
    betas = (float(tr_cfg["betas"][0]), float(tr_cfg["betas"][1]))
    warmup_tokens = int(tr_cfg.get("warmup_tokens", 22500))
    schedule_total_tokens = int(tr_cfg.get("schedule_total_tokens", 1_500_000))
    min_lr_ratio = float(tr_cfg.get("min_lr_ratio", 0.1))
    ckpt_doses = sorted(
        int(x)
        for x in (
            checkpoints_at_tokens
            if checkpoints_at_tokens is not None
            else tr_cfg.get("checkpoints_at_tokens", [250_000, 500_000, 750_000, 1_000_000, 1_250_000, 1_500_000])
        )
    )

    model.train()
    frontend_proj_params = configure_frontend_trainability(frontend, train_frontend=bool(train_frontend))
    raw_mixer_mod = getattr(frontend, "raw_mixer", None)
    mixer_params: list[torch.nn.Parameter] = []
    if train_raw_mixer_only and raw_mixer_mod is not None:
        frontend.train()
        for mp in raw_mixer_mod.parameters():
            mp.requires_grad_(True)
            mixer_params.append(mp)

    need_input_grads = bool(train_frontend or mixer_params)
    if bool(tr_cfg.get("use_gradient_checkpointing", True)) and hasattr(model, "gradient_checkpointing_enable"):
        if getattr(model, "_require_grads_hook", None) is not None and hasattr(model, "disable_input_require_grads"):
            model.disable_input_require_grads()
        model.gradient_checkpointing_enable(
            gradient_checkpointing_kwargs={"use_reentrant": bool(tr_cfg.get("use_reentrant", False))}
        )
        # Arm A (train_frontend=False) requires inputs_embeds.requires_grad == False;
        # HF gradient_checkpointing_enable() registers enable_input_require_grads() hook.
        if not need_input_grads and hasattr(model, "disable_input_require_grads"):
            model.disable_input_require_grads()
    elif not need_input_grads and getattr(model, "_require_grads_hook", None) is not None and hasattr(model, "disable_input_require_grads"):
        model.disable_input_require_grads()
    tb = text_backbone if text_backbone is not None else model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()

    lora_params = lora_parameters(model)
    param_groups: list[dict[str, Any]] = [
        {"params": lora_params, "lr": lora_lr, "weight_decay": wd, "name": "lora"},
    ]
    if train_frontend:
        param_groups.append(
            {
                "params": frontend_proj_params,
                "lr": fe_lr,
                "weight_decay": float(tr_cfg.get("frontend_weight_decay", wd)),
                "name": "frontend_proj",
            }
        )
    if mixer_params:
        param_groups.append(
            {
                "params": mixer_params,
                "lr": fe_lr,
                "weight_decay": 0.0,
                "name": "raw_mixer",
            }
        )
    opt = torch.optim.AdamW(param_groups, betas=betas)
    scheduler = build_token_indexed_cosine_scheduler(
        opt,
        stream_manifest["window_cum_tokens"],
        warmup_tokens=warmup_tokens,
        schedule_total_tokens=schedule_total_tokens,
        min_lr_ratio=min_lr_ratio,
    )

    manifest_sha = str(stream_manifest["manifest_sha256"])
    start_step_idx = 0
    history: list[dict[str, Any]] = []
    checkpoints_saved: list[dict[str, Any]] = []
    accounting: dict[str, Any] = {
        "processed_student_tokens": 0,
        "processed_grounded_tokens": 0,
        "processed_anchor_tokens": 0,
        "processed_supervised_tokens": 0,
        "processed_grounded_sup_tokens": 0,
        "processed_anchor_sup_tokens": 0,
        "processed_physical_value_tokens": 0,
        "processed_teacher_reprocessed_tokens": 0,
        "processed_conversations": 0,
        "num_updates": 0,
        "clipped_updates": 0,
        "seen_pair_members": {},
        "by_unit": {},
        "by_stratum": {},
        "by_family": {},
    }

    if resume_checkpoint_path is not None:
        rp = Path(resume_checkpoint_path).resolve()
        if not rp.is_file():
            raise FileNotFoundError(f"Missing M3B resume checkpoint: {rp}")
        ckpt_pay = torch.load(rp, map_location="cpu", weights_only=False)
        if ckpt_pay.get("schema") != "stage15_m3b_full_checkpoint_v1":
            raise ValueError(f"Unexpected M3B checkpoint schema: {ckpt_pay.get('schema')!r}")
        if str(ckpt_pay.get("manifest_sha256")) != manifest_sha:
            raise RuntimeError(
                f"Resume manifest SHA mismatch: ckpt={ckpt_pay.get('manifest_sha256')} vs current={manifest_sha}"
            )
        if str(ckpt_pay.get("arm")) != str(arm) or int(ckpt_pay.get("seed", -1)) != int(seed):
            raise ValueError("Resume arm/seed mismatch")
        if bool(ckpt_pay.get("train_frontend")) != bool(train_frontend):
            raise ValueError("Resume train_frontend mismatch")

        fe_sd = ckpt_pay["frontend_state_dict"]
        moved_fe = {k: v.to(device=device, dtype=frontend.state_dict()[k].dtype) for k, v in fe_sd.items()}
        frontend.load_state_dict(moved_fe, strict=True)
        frontend_proj_params = configure_frontend_trainability(frontend, train_frontend=bool(train_frontend))
        if train_raw_mixer_only and raw_mixer_mod is not None:
            frontend.train()
            mixer_params = []
            for mp in raw_mixer_mod.parameters():
                mp.requires_grad_(True)
                mixer_params.append(mp)

        lora_sd = ckpt_pay["lora_state_dict"]
        model_sd = model.state_dict()
        moved_lora = {k: v.to(device=device, dtype=model_sd[k].dtype) for k, v in lora_sd.items()}
        model.load_state_dict(moved_lora, strict=False)

        opt.load_state_dict(ckpt_pay["optimizer_state_dict"])
        scheduler.load_state_dict(ckpt_pay["scheduler_state_dict"])

        if ckpt_pay.get("torch_cpu_rng_state") is not None:
            torch.set_rng_state(ckpt_pay["torch_cpu_rng_state"])
        if torch.cuda.is_available() and ckpt_pay.get("torch_cuda_rng_state_all") is not None:
            torch.cuda.set_rng_state_all(ckpt_pay["torch_cuda_rng_state_all"])
        if ckpt_pay.get("numpy_rng_state") is not None:
            np.random.set_state(ckpt_pay["numpy_rng_state"])

        start_step_idx = int(ckpt_pay["stream_cursor_window_idx"])
        accounting = dict(ckpt_pay["accounting"])
        history = list(ckpt_pay.get("history", []))

    pre_snap = snapshot_frontend_q_and_hashes(frontend)
    ckpt_dir = Path(checkpoint_dir).resolve()
    ckpt_dir.mkdir(parents=True, exist_ok=True)
    windows = stream_manifest["windows"]
    grounded_items = stream_manifest["grounded_items"]
    anchor_items = stream_manifest["anchor_items"]
    clip_params = list(lora_params) + list(frontend_proj_params) + list(mixer_params)

    t_start = time.perf_counter()
    if torch.cuda.is_available():
        torch.cuda.reset_peak_memory_stats(device)

    saved_doses = {int(c["dose_tokens"]) for c in checkpoints_saved}
    for step_idx in range(start_step_idx, len(windows)):
        if stop_at_tokens is not None and int(accounting["processed_student_tokens"]) >= int(stop_at_tokens):
            break
        if max_wall_s is not None and t_pipeline_start is not None:
            if (time.perf_counter() - t_pipeline_start) > float(max_wall_s):
                cur_toks_timeout = int(accounting["processed_student_tokens"])
                timeout_ckpt_p = ckpt_dir / f"stage15_m3b_{arm_tag}_s{seed}_resume_tok{cur_toks_timeout}.pt"
                _save_m3b_full_checkpoint(
                    timeout_ckpt_p,
                    arm=arm,
                    arm_tag=arm_tag,
                    seed=seed,
                    train_frontend=train_frontend,
                    dose_target_tokens=cur_toks_timeout,
                    stream_cursor_window_idx=step_idx,
                    manifest_sha256=manifest_sha,
                    model=model,
                    frontend=frontend,
                    optimizer=opt,
                    scheduler=scheduler,
                    accounting=accounting,
                    history=history,
                )
                raise TimeoutError(
                    f"Soft wall-clock cap {max_wall_s}s reached before M3B update {step_idx + 1} "
                    f"(saved resume checkpoint {timeout_ckpt_p.name})"
                )

        win = windows[step_idx]
        win_sup = int(win["win_sup_tokens"])
        opt.zero_grad(set_to_none=True)
        win_loss = 0.0
        g_ce_sum = 0.0
        g_sup_sum = 0
        a_ce_sum = 0.0
        a_kl_sum = 0.0
        a_sup_sum = 0

        for ref in win["items"]:
            if ref["kind"] == "grounded":
                g_meta = grounded_items[int(ref["idx"])]
                ex = grounded_examples_by_id[str(g_meta["example_id"])]
                prep = prepare_stage15_grounded_tensors(
                    ex,
                    frontend,
                    tokenizer,
                    embed_layer,
                    device=device,
                    embed_dtype=embed_dtype,
                    max_seq_len=max_seq_len,
                    enable_thinking=enable_thinking,
                    train_frontend=need_input_grads,
                    pretokenized=g_meta,
                )
                accounting["processed_grounded_tokens"] += int(prep["nonpad_tokens"])
                accounting["processed_grounded_sup_tokens"] += int(prep["sup_tokens"])
                accounting["processed_physical_value_tokens"] += int(g_meta["physical_value_tokens"])
                pid = str(g_meta.get("pair_id", ""))
                if pid:
                    m_set = set(accounting["seen_pair_members"].get(pid, []))
                    m_set.add(int(ex.member_index if ex.member_index is not None else 0))
                    accounting["seen_pair_members"][pid] = sorted(m_set)
                for u in g_meta.get("target_units", []):
                    accounting["by_unit"][u] = int(accounting["by_unit"].get(u, 0)) + 1
                st_id = str(g_meta.get("stratum_id", "unknown"))
                accounting["by_stratum"][st_id] = int(accounting["by_stratum"].get(st_id, 0)) + 1
                fam_id = str(g_meta.get("family", "unknown"))
                accounting["by_family"][fam_id] = int(accounting["by_family"].get(fam_id, 0)) + 1
            else:
                a_meta = anchor_items[int(ref["idx"])]
                anc = anchors_by_id[str(a_meta["anchor_id"])]
                pg = None if arm == "ungated" else real_iq_pool[int(ref["real_page_idx"])]
                prep = prepare_stage15_anchor_tensors(
                    anc,
                    arm,
                    pg,
                    frontend,
                    tokenizer,
                    embed_layer,
                    device=device,
                    embed_dtype=embed_dtype,
                    max_seq_len=max_seq_len,
                    enable_thinking=enable_thinking,
                    train_frontend=need_input_grads,
                    pretokenized=a_meta,
                )
                accounting["processed_anchor_tokens"] += int(prep["nonpad_tokens"])
                accounting["processed_anchor_sup_tokens"] += int(prep["sup_tokens"])
                accounting["processed_teacher_reprocessed_tokens"] += int(prep.get("teacher_nonpad_tokens", 0))

            stats = compute_and_backward_stage15_example(
                model=model,
                text_backbone=tb,
                lm_head=lm_head,
                arm=arm,
                prep=prep,
                n_sup_window=win_sup,
                chunk_size=chunk_size,
                anchor_ce_weight=anc_ce_w,
                anchor_kl_weight=anc_kl_w,
                anchor_kl_temperature=anc_kl_t,
                do_backward=True,
            )
            win_loss += stats["loss_scaled"]
            if stats["is_anchor"] > 0.5:
                a_ce_sum += stats["ce_sum"]
                a_kl_sum += stats["kl_sum"]
                a_sup_sum += int(stats["n_sup"])
            else:
                g_ce_sum += stats["ce_sum"]
                g_sup_sum += int(stats["n_sup"])
            accounting["processed_conversations"] += 1

        if step_idx == 0:
            # Verify log_beta frozen in BOTH arms
            for bname in ("raw_proj", "spec_proj", "meta_proj"):
                lb = getattr(frontend, bname).log_beta
                if lb.requires_grad or lb.grad is not None:
                    raise RuntimeError(f"Step 0 violation: {bname}.log_beta must stay frozen with grad=None")
            if train_frontend:
                for bname in ("raw_proj", "spec_proj", "meta_proj"):
                    rw = getattr(frontend, bname).raw_weight
                    if rw.grad is None or not bool(torch.isfinite(rw.grad).all().item()):
                        raise RuntimeError(f"Step 0 Arm B violation: {bname}.raw_weight missing/non-finite grad")
                    if float(rw.grad.abs().max().item()) <= 0.0:
                        raise RuntimeError(f"Step 0 Arm B violation: {bname}.raw_weight grad is zero")
            else:
                for fname, fparam in frontend.named_parameters():
                    if mixer_params and fname.startswith("raw_mixer."):
                        continue
                    if fparam.requires_grad or fparam.grad is not None:
                        raise RuntimeError(f"Step 0 Arm A violation: frontend param {fname} mutated")

            nonzero_b = sum(
                1
                for p_idx in range(1, len(lora_params), 2)
                if lora_params[p_idx].grad is not None and float(lora_params[p_idx].grad.abs().max().item()) > 0.0
            )
            if nonzero_b == 0:
                raise RuntimeError(f"Step 0 gradient check failed: all lora_B grads are zero for {arm_tag}")

        raw_grad_norm = float(torch.nn.utils.clip_grad_norm_(clip_params, max_norm=grad_clip).item())
        was_clipped = raw_grad_norm > grad_clip
        if was_clipped:
            accounting["clipped_updates"] += 1
        opt.step()
        scheduler.step()

        prev_toks = int(accounting["processed_student_tokens"])
        accounting["processed_student_tokens"] = prev_toks + int(win["win_tokens"])
        accounting["processed_supervised_tokens"] += int(win_sup)
        accounting["num_updates"] += 1

        if step_idx == 0:
            post_step0 = snapshot_frontend_q_and_hashes(frontend)
            if post_step0["log_beta_hashes"] != pre_snap["log_beta_hashes"]:
                raise RuntimeError("Step 0 violation: log_beta hashes changed!")
            if train_frontend:
                q_deltas = {
                    b: float((post_step0["q_matrices"][b] - pre_snap["q_matrices"][b]).abs().max().item())
                    for b in ("raw_proj", "spec_proj", "meta_proj")
                }
                if max(q_deltas.values()) <= 0.0:
                    raise RuntimeError(f"Step 0 Arm B violation: effective Q matrices did not change: {q_deltas}")
            elif not mixer_params:
                if post_step0["frontend_state_sha256"] != pre_snap["frontend_state_sha256"]:
                    raise RuntimeError("Step 0 Arm A violation: frontend SHA-256 changed!")

        lr_lora = float(opt.param_groups[0]["lr"])
        lr_fe = float(opt.param_groups[1]["lr"]) if train_frontend and len(opt.param_groups) > 1 else 0.0
        rec = {
            "update": int(accounting["num_updates"]),
            "window_idx": int(step_idx),
            "tokens": int(accounting["processed_student_tokens"]),
            "sup_tokens": int(accounting["processed_supervised_tokens"]),
            "physical_value_tokens": int(accounting["processed_physical_value_tokens"]),
            "teacher_reprocessed_tokens": int(accounting["processed_teacher_reprocessed_tokens"]),
            "conversations": int(accounting["processed_conversations"]),
            "loss": round(win_loss, 5),
            "grounded_ce": round(g_ce_sum / float(max(1, g_sup_sum)), 5),
            "anchor_ce": round(a_ce_sum / float(max(1, a_sup_sum)), 5),
            "anchor_kl": round(a_kl_sum / float(max(1, a_sup_sum)), 5),
            "grad_norm": round(raw_grad_norm, 5),
            "clipped": bool(was_clipped),
            "lr_lora": lr_lora,
            "lr_frontend": lr_fe,
        }
        history.append(rec)

        cur_toks = int(accounting["processed_student_tokens"])
        saved_on_step = False
        for dose in ckpt_doses:
            if prev_toks < dose <= cur_toks and dose not in saved_doses:
                ckpt_p = ckpt_dir / f"stage15_m3b_{arm_tag}_s{seed}_tok{dose}.pt"
                c_meta = _save_m3b_full_checkpoint(
                    ckpt_p,
                    arm=arm,
                    arm_tag=arm_tag,
                    seed=seed,
                    train_frontend=train_frontend,
                    dose_target_tokens=dose,
                    stream_cursor_window_idx=step_idx + 1,
                    manifest_sha256=manifest_sha,
                    model=model,
                    frontend=frontend,
                    optimizer=opt,
                    scheduler=scheduler,
                    accounting=accounting,
                    history=history,
                )
                checkpoints_saved.append(c_meta)
                saved_doses.add(dose)
                saved_on_step = True

        if stop_at_tokens is not None and cur_toks >= int(stop_at_tokens):
            if not saved_on_step:
                ckpt_p = ckpt_dir / f"stage15_m3b_{arm_tag}_s{seed}_tok{int(stop_at_tokens)}.pt"
                c_meta = _save_m3b_full_checkpoint(
                    ckpt_p,
                    arm=arm,
                    arm_tag=arm_tag,
                    seed=seed,
                    train_frontend=train_frontend,
                    dose_target_tokens=int(stop_at_tokens),
                    stream_cursor_window_idx=step_idx + 1,
                    manifest_sha256=manifest_sha,
                    model=model,
                    frontend=frontend,
                    optimizer=opt,
                    scheduler=scheduler,
                    accounting=accounting,
                    history=history,
                )
                checkpoints_saved.append(c_meta)
            break

        if (
            save_every_updates is not None
            and int(save_every_updates) > 0
            and (int(accounting["num_updates"]) % int(save_every_updates) == 0)
            and not saved_on_step
        ):
            roll_p = ckpt_dir / f"stage15_m3b_{arm_tag}_s{seed}_rolling_resume.pt"
            _save_m3b_full_checkpoint(
                roll_p,
                arm=arm,
                arm_tag=arm_tag,
                seed=seed,
                train_frontend=train_frontend,
                dose_target_tokens=cur_toks,
                stream_cursor_window_idx=step_idx + 1,
                manifest_sha256=manifest_sha,
                model=model,
                frontend=frontend,
                optimizer=opt,
                scheduler=scheduler,
                accounting=accounting,
                history=history,
            )

    if torch.cuda.is_available():
        torch.cuda.synchronize()
    wall_s = round(time.perf_counter() - t_start, 4)
    peak_vram = round(torch.cuda.max_memory_allocated(device) / (1024**3), 2) if torch.cuda.is_available() else 0.0

    post_snap = snapshot_frontend_q_and_hashes(frontend)
    if post_snap["log_beta_hashes"] != pre_snap["log_beta_hashes"]:
        raise RuntimeError("Post-train violation: log_beta hashes changed!")
    if not train_frontend and not mixer_params and post_snap["frontend_state_sha256"] != pre_snap["frontend_state_sha256"]:
        raise RuntimeError("Post-train Arm A violation: frontend state SHA-256 changed!")
    iso_post = frontend.max_isometry_error()
    if iso_post["max"] >= 1e-4:
        raise RuntimeError(f"Post-train frontend isometry violated: {iso_post}")

    q_deltas_final = {
        b: float((post_snap["q_matrices"][b] - pre_snap["q_matrices"][b]).abs().max().item())
        for b in ("raw_proj", "spec_proj", "meta_proj")
    }
    if train_frontend and start_step_idx == 0 and len(history) > 0 and max(q_deltas_final.values()) <= 0.0:
        raise RuntimeError(f"Post-train Arm B violation: zero Q change: {q_deltas_final}")

    seen_map = accounting["seen_pair_members"]
    complete_twins = sum(1 for ms in seen_map.values() if len(ms) >= 2)
    n_upd = int(accounting["num_updates"])
    n_clip = int(accounting["clipped_updates"])

    model.zero_grad(set_to_none=True)
    frontend.zero_grad(set_to_none=True)
    del opt, scheduler, clip_params, lora_params, frontend_proj_params

    return {
        "arm": arm,
        "arm_tag": arm_tag,
        "seed": int(seed),
        "train_frontend": bool(train_frontend),
        "manifest_sha256": manifest_sha,
        "start_step_idx": int(start_step_idx),
        "processed_student_tokens": int(accounting["processed_student_tokens"]),
        "processed_grounded_tokens": int(accounting["processed_grounded_tokens"]),
        "processed_anchor_tokens": int(accounting["processed_anchor_tokens"]),
        "processed_supervised_tokens": int(accounting["processed_supervised_tokens"]),
        "processed_grounded_sup_tokens": int(accounting["processed_grounded_sup_tokens"]),
        "processed_anchor_sup_tokens": int(accounting["processed_anchor_sup_tokens"]),
        "processed_physical_value_tokens": int(accounting["processed_physical_value_tokens"]),
        "processed_teacher_reprocessed_tokens": int(accounting["processed_teacher_reprocessed_tokens"]),
        "processed_conversations": int(accounting["processed_conversations"]),
        "independent_twins": len(seen_map),
        "complete_twin_pairs": int(complete_twins),
        "by_unit": dict(accounting["by_unit"]),
        "by_stratum": dict(accounting["by_stratum"]),
        "by_family": dict(accounting["by_family"]),
        "num_updates": n_upd,
        "clipped_updates": n_clip,
        "clipped_grad_frequency": float(n_clip) / float(max(1, n_upd)),
        "train_wall_s": wall_s,
        "tokens_per_sec": round(float(accounting["processed_student_tokens"]) / max(wall_s, 1e-6), 2),
        "peak_vram_gb": peak_vram,
        "pre_frontend_state_sha256": pre_snap["frontend_state_sha256"],
        "post_frontend_state_sha256": post_snap["frontend_state_sha256"],
        "log_beta_unchanged": True,
        "q_max_delta_by_branch": q_deltas_final,
        "max_q_delta": max(q_deltas_final.values()),
        "post_train_isometry_max_error": float(iso_post["max"]),
        "checkpoints_saved": checkpoints_saved,
        "history": history,
    }


def select_ebq_per_family_subset(
    primary_suites: Mapping[str, PrimaryDevSuite],
    pairs_per_family: int = 40,
) -> list[DevBalancedPair]:
    """Select exactly ``pairs_per_family`` stratum-balanced pairs from each primary family."""
    selected: list[DevBalancedPair] = []
    q = int(pairs_per_family)
    if q <= 0:
        raise ValueError(f"pairs_per_family must be > 0, got {pairs_per_family}")
    for fam in STAGE14B_PRIMARY_FAMILIES:
        pairs = list(primary_suites[fam].pairs)
        if len(pairs) < q:
            raise ValueError(f"Family {fam!r} has only {len(pairs)} pairs (< {q})")
        step = max(1, len(pairs) // q)
        picked = [pairs[i * step] for i in range(q) if i * step < len(pairs)]
        used_ids = {p.pair_id for p in picked}
        for cand in pairs:
            if len(picked) >= q:
                break
            if cand.pair_id not in used_ids:
                picked.append(cand)
                used_ids.add(cand.pair_id)
        selected.extend(picked[:q])
    return selected


def classify_ebq_evidence_bucket(pair: DevBalancedPair) -> dict[str, Any]:
    """Classify a twin pair by evidence timing position inside the 8,192-sample window."""
    fam = str(pair.family)
    m0 = pair.member_0
    w_len = int(m0.window_total_samples)
    if fam == "signed_frequency_offset":
        bucket = "early_4096" if w_len <= 4096 else "late_8192"
        return {
            "evidence_bucket": bucket,
            "earliest_sample": 0,
            "latest_sample": w_len,
        }
    if fam == "amplitude_ordering":
        bucket = "early_stronger" if int(pair.polarity_0) > 0 else "late_stronger"
        return {
            "evidence_bucket": bucket,
            "earliest_sample": 512,
            "latest_sample": 6656,
        }
    return {
        "evidence_bucket": "early_plus_late",
        "earliest_sample": 1024,
        "latest_sample": 6144,
    }


def run_ebq_4cell_and_gap_probe(
    *,
    frontend: ReversibleIQFrontend,
    model: torch.nn.Module,
    tokenizer: Any,
    primary_suites: Mapping[str, PrimaryDevSuite],
    device: torch.device,
    embed_dtype: torch.dtype = torch.bfloat16,
    text_backbone: torch.nn.Module | None = None,
    adp_mode: GateMode = "prefix_latched",
    pairs_per_family: int = 40,
    gap_tokens: Sequence[int] = (0, 32, 96),
    max_new_tokens: int = 96,
    max_seq_len: int = 1024,
    enable_thinking: bool = False,
    chunk_size: int = 32,
) -> dict[str, Any]:
    """Run all 4 B=1 EBQ cells + candidate-answer LL margin + 0/32/96 gap probe + DeltaNet g,beta."""
    t0 = time.perf_counter()
    subset = select_ebq_per_family_subset(primary_suites, pairs_per_family=pairs_per_family)
    tb = text_backbone if text_backbone is not None else model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()
    text_cfg = getattr(getattr(model, "config", None), "text_config", None)
    full_attn_layers, expected_num_layers = _infer_layer_layout(model)
    model.eval()
    frontend.eval()

    cells = (
        ("native_write_native_read", "frozen", "frozen"),
        ("native_write_adapted_read", "frozen", adp_mode),
        ("adapted_write_native_read", adp_mode, "frozen"),
        ("adapted_write_adapted_read", adp_mode, adp_mode),
    )
    cell_both: dict[str, int] = {c[0]: 0 for c in cells}
    cell_marg: dict[str, int] = {c[0]: 0 for c in cells}
    by_family: dict[str, dict[str, Any]] = {}
    first_pair_disjoint_ok = False

    gap_list = sorted(set(int(g) for g in gap_tokens))
    if 0 not in gap_list:
        gap_list = [0] + gap_list

    gap_probe_records: dict[int, dict[str, list[dict[str, Any]]]] = {
        g: {c[0]: [] for c in cells} for g in gap_list
    }
    gap_deltanet_summaries: dict[int, dict[str, Any]] = {}

    # Pre-compute shared neutral gap embeddings & persistent per-cell DeltaNet probes
    # so pair-streaming preserves 0-ULP FP32 summation order while capping live roots at 1 pair (4 roots).
    gap_embeds: dict[int, torch.Tensor | None] = {}
    for g_len in gap_list:
        if g_len > 0:
            gap_ids = build_neutral_gap_ids(tokenizer, g_len)
            gap_t = torch.tensor(gap_ids, dtype=torch.long, device=device).unsqueeze(0)
            with torch.inference_mode():
                gap_embeds[g_len] = embed_layer(gap_t).to(dtype=embed_dtype)
            del gap_t
        else:
            gap_embeds[g_len] = None

    dn_layers, dn_uses_real = inspect_deltanet_layers(model)
    signal_probe = DeltaNetGateProbe(dn_layers, dn_uses_real)
    cell_probes: dict[int, dict[str, DeltaNetGateProbe]] = {
        g_len: {c_name: DeltaNetGateProbe(dn_layers, dn_uses_real) for c_name, _, _ in cells}
        for g_len in gap_list
    }

    # Stream ONE pair at a time: prefill 4 roots -> gap=0 greedy decode -> 0/32/96 LL margin probe -> release caches.
    for p_idx, pair in enumerate(subset):
        fam_s = by_family.setdefault(
            pair.family,
            {"pairs": 0, **{c[0]: 0 for c in cells}},
        )
        fam_s["pairs"] += 1
        ev_info = classify_ebq_evidence_bucket(pair)
        mem_entries: list[dict[str, Any]] = []
        try:
            # 1. Encode & prefill this pair's roots (shared across gap=0 greedy decode and 0/32/96 probes)
            with deltanet_gate_probe_context(model, probe=signal_probe):
                for mem, opp_mem in ((pair.member_0, pair.member_1), (pair.member_1, pair.member_0)):
                    pre_s, post_s = format_qwen35_signal_prompt(
                        tokenizer, mem.prompt_text, enable_thinking=enable_thinking
                    )
                    pre_ids = torch.tensor(_tokenize_ids(tokenizer, pre_s), dtype=torch.long, device=device).unsqueeze(0)
                    post_ids = torch.tensor(_tokenize_ids(tokenizer, post_s), dtype=torch.long, device=device).unsqueeze(0)
                    max_gap = max(gap_list) if gap_list else 0
                    if int(pre_ids.shape[1]) + len(mem.pages) * TOTAL_PAGE_TOKENS + max_gap + int(post_ids.shape[1]) + 16 > int(max_seq_len):
                        raise ValueError(f"EBQ gap sequence exceeds max_seq_len={max_seq_len} at gap={max_gap}")

                    with torch.inference_mode():
                        pre_e = embed_layer(pre_ids).to(dtype=embed_dtype)
                        post_e = embed_layer(post_ids).to(dtype=embed_dtype)
                        iq_np = np.stack(mem.pages, axis=0)
                        sig_e = frontend.forward_pages(iq_np, mem.metadata, out_dtype=embed_dtype)
                        root_emb = torch.cat([pre_e, sig_e], dim=1)
                        sig_mask = torch.zeros((1, int(root_emb.shape[1])), dtype=torch.bool, device=device)
                        sig_mask[:, int(pre_e.shape[1]) :] = True

                    root_nat = ConversationSignalSession(
                        model_revision=PINNED_REVISION,
                        adapter_revision="ebq_nat",
                        gate_mode="frozen",
                        text_config=text_cfg,
                        full_attn_layers=full_attn_layers,
                        expected_num_layers=expected_num_layers,
                    )
                    root_adp = ConversationSignalSession(
                        model_revision=PINNED_REVISION,
                        adapter_revision="ebq_adp",
                        gate_mode=adp_mode,
                        text_config=text_cfg,
                        full_attn_layers=full_attn_layers,
                        expected_num_layers=expected_num_layers,
                    )
                    signal_probe.set_token_stages([("pre", int(pre_e.shape[1])), ("signal", int(sig_e.shape[1]))])
                    root_nat.prefill_root(
                        tb,
                        root_emb,
                        signal_token_mask=sig_mask,
                        text_config=text_cfg,
                        gate_mode_override="frozen",
                        full_attn_layers=full_attn_layers,
                        expected_num_layers=expected_num_layers,
                    )
                    signal_probe.set_token_stages([("pre", int(pre_e.shape[1])), ("signal", int(sig_e.shape[1]))])
                    root_adp.prefill_root(
                        tb,
                        root_emb,
                        signal_token_mask=sig_mask,
                        text_config=text_cfg,
                        gate_mode_override=adp_mode,
                        full_attn_layers=full_attn_layers,
                        expected_num_layers=expected_num_layers,
                    )
                    signal_probe.set_token_stages(None)

                    if p_idx == 0 and not first_pair_disjoint_ok:
                        from .gated_lora import _collect_cache_ptrs

                        f_nat1 = root_nat.fork(text_config=text_cfg, full_attn_layers=full_attn_layers, expected_num_layers=expected_num_layers)
                        f_nat2 = root_nat.fork(text_config=text_cfg, full_attn_layers=full_attn_layers, expected_num_layers=expected_num_layers)
                        f_adp1 = root_adp.fork(text_config=text_cfg, full_attn_layers=full_attn_layers, expected_num_layers=expected_num_layers)
                        f_adp2 = root_adp.fork(text_config=text_cfg, full_attn_layers=full_attn_layers, expected_num_layers=expected_num_layers)
                        ptrs = (
                            _collect_cache_ptrs(root_nat.past_key_values, full_attn_layers=full_attn_layers)
                            + _collect_cache_ptrs(f_nat1.past_key_values, full_attn_layers=full_attn_layers)
                            + _collect_cache_ptrs(f_nat2.past_key_values, full_attn_layers=full_attn_layers)
                            + _collect_cache_ptrs(root_adp.past_key_values, full_attn_layers=full_attn_layers)
                            + _collect_cache_ptrs(f_adp1.past_key_values, full_attn_layers=full_attn_layers)
                            + _collect_cache_ptrs(f_adp2.past_key_values, full_attn_layers=full_attn_layers)
                        )
                        if len(ptrs) != len(set(ptrs)):
                            raise RuntimeError("Pointer aliasing detected in 4-cell B=1 EBQ readout fork!")
                        first_pair_disjoint_ok = True
                        del f_nat1, f_nat2, f_adp1, f_adp2

                    del pre_ids, post_ids, pre_e, sig_e, root_emb, sig_mask, iq_np
                    mem_entries.append(
                        {
                            "mem": mem,
                            "opp_mem": opp_mem,
                            "post_e": post_e,
                            "roots": {"frozen": root_nat, adp_mode: root_adp},
                        }
                    )
                    del root_nat, root_adp

            # 2a. Greedy decode at gap=0 OUTSIDE deltanet_gate_probe_context so decode tokens never pollute gap/suffix probes
            if 0 in gap_list:
                cell_pair_ok = {c[0]: True for c in cells}
                for m_entry in mem_entries:
                    mem = m_entry["mem"]
                    post_e = m_entry["post_e"]
                    roots = m_entry["roots"]
                    for c_name, w_mode, r_mode in cells:
                        r_sess = roots[w_mode]
                        fk = r_sess.fork(
                            text_config=text_cfg,
                            full_attn_layers=full_attn_layers,
                            expected_num_layers=expected_num_layers,
                        )
                        txt, _ = greedy_decode_from_session(
                            fk,
                            tb,
                            lm_head,
                            embed_layer,
                            tokenizer,
                            post_e,
                            max_new_tokens=max_new_tokens,
                            gate_mode_override=r_mode,
                        )
                        del fk
                        sc = score_structured_v1_example(
                            txt,
                            targets=mem.targets,
                            fs_hz=mem.metadata[0].sample_rate_hz,
                            window_total_samples=mem.window_total_samples,
                        )
                        cell_marg[c_name] += int(sc["correct"])
                        cell_pair_ok[c_name] = cell_pair_ok[c_name] and bool(sc["correct"])
                for c_name, _, _ in cells:
                    if cell_pair_ok[c_name]:
                        cell_both[c_name] += 1
                        fam_s[c_name] += 1

            # 2b. Fork from identical pair roots across gap_tokens=[0, 32, 96] with persistent per-cell probes
            for g_len in gap_list:
                gap_e = gap_embeds[g_len]
                for c_name, w_mode, r_mode in cells:
                    with deltanet_gate_probe_context(model, probe=cell_probes[g_len][c_name]) as cell_probe:
                        mem_margins: list[float] = []
                        mem_fd_margins: list[float] = []

                        for m_entry in mem_entries:
                            mem = m_entry["mem"]
                            opp_mem = m_entry["opp_mem"]
                            post_e = m_entry["post_e"]
                            roots = m_entry["roots"]
                            cont_e = torch.cat([gap_e, post_e], dim=1) if gap_e is not None else post_e
                            cont_stages = ([("gap", g_len)] if g_len > 0 else []) + [("post_prompt", int(post_e.shape[1]))]
                            ll_res = score_twin_candidate_ll_margin(
                                roots[w_mode],
                                tb,
                                lm_head,
                                embed_layer,
                                tokenizer,
                                cont_e,
                                mem.gold_json,
                                opp_mem.gold_json,
                                gate_mode_override=r_mode,
                                chunk_size=chunk_size,
                                probe=cell_probe,
                                continuation_stages=cont_stages,
                                full_attn_layers=full_attn_layers,
                                expected_num_layers=expected_num_layers,
                            )
                            del cont_e
                            mem_margins.append(ll_res["ll_margin"])
                            mem_fd_margins.append(ll_res["first_diff_margin"])

                        gap_probe_records[g_len][c_name].append(
                            {
                                "pair_id": pair.pair_id,
                                "family": pair.family,
                                "evidence_bucket": ev_info["evidence_bucket"],
                                "pair_mean_margin": 0.5 * (mem_margins[0] + mem_margins[1]),
                                "pair_mean_first_diff_margin": 0.5 * (mem_fd_margins[0] + mem_fd_margins[1]),
                                "pair_both_margin_pos": bool(mem_margins[0] > 0.0 and mem_margins[1] > 0.0),
                            }
                        )
        finally:
            r_sess = None
            for m_entry in mem_entries:
                roots_map = m_entry.get("roots")
                if isinstance(roots_map, dict):
                    for r_sess in roots_map.values():
                        if hasattr(r_sess, "reset_cache"):
                            r_sess.reset_cache()
                    roots_map.clear()
                m_entry.pop("post_e", None)
            r_sess = None
            mem_entries.clear()
            del mem_entries
            if device.type == "cuda" and torch.cuda.is_available():
                torch.cuda.empty_cache()

    gap_embeds.clear()
    del gap_embeds
    if device.type == "cuda" and torch.cuda.is_available():
        torch.cuda.empty_cache()

    signal_summary = signal_probe.summary()
    for g_len in gap_list:
        deltanet_by_cell: dict[str, Any] = {}
        pooled_probe = DeltaNetGateProbe(dn_layers, dn_uses_real)
        nat_read_probe = DeltaNetGateProbe(dn_layers, dn_uses_real)
        adp_read_probe = DeltaNetGateProbe(dn_layers, dn_uses_real)
        for c_name, _, r_mode in cells:
            cell_probe = cell_probes[g_len][c_name]
            cell_dn_sum = cell_probe.summary()
            if "signal" in signal_summary.get("stages", {}):
                cell_dn_sum["stages"]["signal"] = signal_summary["stages"]["signal"]
            deltanet_by_cell[c_name] = cell_dn_sum
            pooled_probe.merge(cell_probe)
            if r_mode == "frozen":
                nat_read_probe.merge(cell_probe)
            else:
                adp_read_probe.merge(cell_probe)

        dn_sum = pooled_probe.summary()
        nat_sum = nat_read_probe.summary()
        adp_sum = adp_read_probe.summary()
        if "signal" in signal_summary.get("stages", {}):
            dn_sum["stages"]["signal"] = signal_summary["stages"]["signal"]
            nat_sum["stages"]["signal"] = signal_summary["stages"]["signal"]
            adp_sum["stages"]["signal"] = signal_summary["stages"]["signal"]
        gap_deltanet_summaries[g_len] = {
            "pooled": dn_sum,
            "by_cell": deltanet_by_cell,
            "by_read_mode": {"native_read": nat_sum, "adapted_read": adp_sum},
        }

    n_p = max(1, len(subset))
    cell_both_acc = {k: float(v) / float(n_p) for k, v in cell_both.items()}
    cell_marg_acc = {k: float(v) / float(2 * n_p) for k, v in cell_marg.items()}

    # Aggregate gap probe metrics + delta vs gap=0
    gap_summary: dict[str, Any] = {}
    base_margin_by_cell: dict[str, float] = {}
    for g_len in gap_list:
        dn_bundle = gap_deltanet_summaries[g_len]
        g_entry: dict[str, Any] = {
            "gap_tokens": g_len,
            "cells": {},
            "deltanet": dn_bundle["pooled"],
            "deltanet_by_cell": dn_bundle["by_cell"],
            "deltanet_by_read_mode": dn_bundle["by_read_mode"],
        }
        for c_name, _, _ in cells:
            recs = gap_probe_records[g_len][c_name]
            mean_m = float(np.mean([r["pair_mean_margin"] for r in recs])) if recs else 0.0
            mean_fd = float(np.mean([r["pair_mean_first_diff_margin"] for r in recs])) if recs else 0.0
            both_pos = float(np.mean([1.0 if r["pair_both_margin_pos"] else 0.0 for r in recs])) if recs else 0.0
            if g_len == 0:
                base_margin_by_cell[c_name] = mean_m
            by_fam: dict[str, Any] = {}
            for fam in STAGE14B_PRIMARY_FAMILIES:
                f_recs = [r for r in recs if r["family"] == fam]
                by_fam[fam] = {
                    "pairs": len(f_recs),
                    "mean_ll_margin": float(np.mean([r["pair_mean_margin"] for r in f_recs])) if f_recs else 0.0,
                    "both_margin_pos_rate": float(np.mean([1.0 if r["pair_both_margin_pos"] else 0.0 for r in f_recs])) if f_recs else 0.0,
                }
            by_bucket: dict[str, Any] = {}
            for b_name in sorted({r["evidence_bucket"] for r in recs}):
                b_recs = [r for r in recs if r["evidence_bucket"] == b_name]
                by_bucket[b_name] = {
                    "pairs": len(b_recs),
                    "mean_ll_margin": float(np.mean([r["pair_mean_margin"] for r in b_recs])) if b_recs else 0.0,
                    "both_margin_pos_rate": float(np.mean([1.0 if r["pair_both_margin_pos"] else 0.0 for r in b_recs])) if b_recs else 0.0,
                }
            g_entry["cells"][c_name] = {
                "mean_ll_margin": mean_m,
                "margin_delta_vs_gap0": mean_m - base_margin_by_cell.get(c_name, mean_m),
                "mean_first_diff_margin": mean_fd,
                "both_margin_pos_rate": both_pos,
                "by_family": by_fam,
                "by_evidence_bucket": by_bucket,
            }
        gap_summary[str(g_len)] = g_entry

    return {
        "num_pairs": len(subset),
        "pairs_per_family": int(pairs_per_family),
        "disjoint_pointer_check_passed": bool(first_pair_disjoint_ok),
        "wall_s": round(time.perf_counter() - t0, 3),
        "native_write_native_read_both_acc": cell_both_acc["native_write_native_read"],
        "native_write_adapted_read_both_acc": cell_both_acc["native_write_adapted_read"],
        "adapted_write_native_read_both_acc": cell_both_acc["adapted_write_native_read"],
        "adapted_write_adapted_read_both_acc": cell_both_acc["adapted_write_adapted_read"],
        "cell_both_acc": cell_both_acc,
        "cell_marginal_acc": cell_marg_acc,
        "write_gain_given_nat_read": cell_both_acc["adapted_write_native_read"] - cell_both_acc["native_write_native_read"],
        "write_gain_given_adp_read": cell_both_acc["adapted_write_adapted_read"] - cell_both_acc["native_write_adapted_read"],
        "read_gain_given_nat_write": cell_both_acc["native_write_adapted_read"] - cell_both_acc["native_write_native_read"],
        "read_gain_given_adp_write": cell_both_acc["adapted_write_adapted_read"] - cell_both_acc["adapted_write_native_read"],
        "total_gain": cell_both_acc["adapted_write_adapted_read"] - cell_both_acc["native_write_native_read"],
        "by_family": {
            f: {
                "pairs": v["pairs"],
                **{c[0]: float(v[c[0]]) / float(max(1, v["pairs"])) for c in cells},
            }
            for f, v in by_family.items()
        },
        "gap_probe": gap_summary,
    }


def _validate_scored_row_ledger(
    rows: Sequence[Mapping[str, Any]] | None,
    pairs: Sequence[DevBalancedPair],
    *,
    label: str,
    expected_is_swap: bool,
) -> dict[tuple[str, int], Mapping[str, Any]]:
    if rows is None or len(rows) == 0:
        raise ValueError(f"Missing or empty {label} baseline/prediction rows")
    expected_n = 2 * len(pairs)
    if len(rows) != expected_n:
        raise ValueError(f"{label} row count {len(rows)} != expected {expected_n}")

    by_pair_member: dict[tuple[str, int], Mapping[str, Any]] = {}
    seen_ex_swap: set[tuple[str, bool]] = set()
    for idx, r in enumerate(rows):
        for req_k in ("pair_id", "example_id", "family", "member_index", "correct"):
            if req_k not in r:
                raise ValueError(f"{label}[{idx}] missing required key {req_k!r}")
        for k_num, v_num in r.items():
            if isinstance(v_num, (float, np.floating)) and not math.isfinite(float(v_num)):
                raise ValueError(f"{label}[{idx}] has non-finite numeric field {k_num}={v_num}")
        pid = str(r["pair_id"])
        ex_id = str(r["example_id"])
        m_idx = int(r["member_index"])
        is_sw = bool(r.get("is_swap", expected_is_swap))
        if is_sw != bool(expected_is_swap):
            raise ValueError(f"{label}[{idx}] is_swap={is_sw} != expected {expected_is_swap}")
        ex_key = (ex_id, is_sw)
        if ex_key in seen_ex_swap:
            raise ValueError(f"{label} contains duplicate (example_id, is_swap)={ex_key}")
        seen_ex_swap.add(ex_key)
        pm_key = (pid, m_idx)
        if pm_key in by_pair_member:
            raise ValueError(f"{label} contains duplicate (pair_id, member_index)={pm_key}")
        by_pair_member[pm_key] = r

    for pair in pairs:
        for m_idx, mem in ((0, pair.member_0), (1, pair.member_1)):
            pm_key = (pair.pair_id, m_idx)
            if pm_key not in by_pair_member:
                raise ValueError(f"{label} missing row for {pm_key}")
            row = by_pair_member[pm_key]
            if str(row["family"]) != str(pair.family):
                raise ValueError(f"{label} family mismatch for {pm_key}: {row['family']} != {pair.family}")
            if str(row["example_id"]) != str(mem.example_id):
                raise ValueError(
                    f"{label} example_id mismatch for {pm_key}: {row['example_id']} != {mem.example_id}"
                )
            if expected_is_swap:
                if "donor_example_id" not in row or row["donor_example_id"] is None:
                    raise ValueError(f"{label} missing required key 'donor_example_id' for {pm_key}")
                if str(row["donor_example_id"]) != str(mem.donor_example_id):
                    raise ValueError(
                        f"{label} donor_example_id mismatch for {pm_key}: {row['donor_example_id']} != {mem.donor_example_id}"
                    )
                if "donor_pair_id" not in row or row["donor_pair_id"] is None:
                    raise ValueError(f"{label} missing required key 'donor_pair_id' for {pm_key}")
                if str(row["donor_pair_id"]) != str(pair.donor_pair_id):
                    raise ValueError(
                        f"{label} donor_pair_id mismatch for {pm_key}: {row['donor_pair_id']} != {pair.donor_pair_id}"
                    )
    return by_pair_member


def strict_score_paired_suite(
    suite: PrimaryDevSuite,
    *,
    intact_rows: Sequence[Mapping[str, Any]],
    swap_rows: Sequence[Mapping[str, Any]],
    frozen_14b_rows: Sequence[Mapping[str, Any]],
    frozen_b_current_rows: Sequence[Mapping[str, Any]] | None = None,
    require_frozen_b_current: bool = False,
) -> dict[str, Any]:
    """Fail-loud release scorer validating baselines, IDs, duplicates, and donor-truth on swaps."""
    intact_map = _validate_scored_row_ledger(intact_rows, suite.pairs, label="intact", expected_is_swap=False)
    swap_map = _validate_scored_row_ledger(swap_rows, suite.swapped_pairs, label="swap", expected_is_swap=True)
    frz14b_map = _validate_scored_row_ledger(frozen_14b_rows, suite.pairs, label="frozen_14b", expected_is_swap=False)
    frzb_map = (
        _validate_scored_row_ledger(frozen_b_current_rows, suite.pairs, label="frozen_b_current", expected_is_swap=False)
        if (frozen_b_current_rows is not None or require_frozen_b_current)
        else None
    )

    n_pairs = len(suite.pairs)
    intact_pair_ok: list[int] = []
    swap_pair_ok: list[int] = []
    frz14b_pair_ok: list[int] = []
    frzb_pair_ok: list[int] = []
    donor_truth_both_ok = 0
    donor_truth_marg_ok = 0
    donor_repro_cnt = 0
    donor_repro_den = 0

    intact_by_ex: dict[str, Mapping[str, Any]] = {
        str(r["example_id"]): r for r in intact_rows
    }

    for p_idx, (pair, sw_pair) in enumerate(zip(suite.pairs, suite.swapped_pairs)):
        i0 = intact_map[(pair.pair_id, 0)]
        i1 = intact_map[(pair.pair_id, 1)]
        s0 = swap_map[(sw_pair.pair_id, 0)]
        s1 = swap_map[(sw_pair.pair_id, 1)]
        f0 = frz14b_map[(pair.pair_id, 0)]
        f1 = frz14b_map[(pair.pair_id, 1)]

        intact_pair_ok.append(int(bool(i0["correct"]) and bool(i1["correct"])))
        swap_pair_ok.append(int(bool(s0["correct"]) and bool(s1["correct"])))
        frz14b_pair_ok.append(int(bool(f0["correct"]) and bool(f1["correct"])))
        if frzb_map is not None:
            fb0 = frzb_map[(pair.pair_id, 0)]
            fb1 = frzb_map[(pair.pair_id, 1)]
            frzb_pair_ok.append(int(bool(fb0["correct"]) and bool(fb1["correct"])))

        # Donor-truth score on swaps
        d_tgts = suite.donor_targets_by_pair.get(sw_pair.pair_id, (sw_pair.donor_targets_0, sw_pair.donor_targets_1))
        d0_ok = False
        d1_ok = False
        for m_i, (s_row, sw_mem, d_tgt) in enumerate(((s0, sw_pair.member_0, d_tgts[0]), (s1, sw_pair.member_1, d_tgts[1]))):
            if "raw_output" in s_row and d_tgt:
                sc_d = score_structured_v1_example(
                    str(s_row["raw_output"]),
                    targets=d_tgt,
                    fs_hz=sw_mem.metadata[0].sample_rate_hz,
                    window_total_samples=sw_mem.window_total_samples,
                )
                ok_d = bool(sc_d["correct"])
            elif "donor_correct" in s_row:
                ok_d = bool(s_row["donor_correct"])
            else:
                ok_d = False
            if m_i == 0:
                d0_ok = ok_d
            else:
                d1_ok = ok_d
            donor_truth_marg_ok += int(ok_d)

            if sw_mem.donor_example_id and str(sw_mem.donor_example_id) in intact_by_ex:
                d_row = intact_by_ex[str(sw_mem.donor_example_id)]
                if "raw_output" in s_row and "raw_output" in d_row:
                    donor_repro_den += 1
                    donor_repro_cnt += int(str(s_row["raw_output"]).strip() == str(d_row["raw_output"]).strip())
        donor_truth_both_ok += int(d0_ok and d1_ok)

    intact_cnt = int(sum(intact_pair_ok))
    swap_cnt = int(sum(swap_pair_ok))
    frz14b_cnt = int(sum(frz14b_pair_ok))
    frzb_cnt = int(sum(frzb_pair_ok)) if frzb_map is not None else None
    baseline_cnt = max(frz14b_cnt, frzb_cnt) if frzb_cnt is not None else frz14b_cnt
    baseline_pair_ok = (
        frzb_pair_ok if (frzb_cnt is not None and frzb_cnt >= frz14b_cnt) else frz14b_pair_ok
    )

    return {
        "family": suite.family,
        "num_pairs": n_pairs,
        "both_correct_count": intact_cnt,
        "both_correct_acc": float(intact_cnt) / float(n_pairs),
        "swap_both_correct_count": swap_cnt,
        "evidence_swap_acc": float(swap_cnt) / float(n_pairs),
        "frozen_14b_both_correct_count": frz14b_cnt,
        "frozen_14b_both_correct_acc": float(frz14b_cnt) / float(n_pairs),
        "frozen_b_current_both_correct_count": frzb_cnt,
        "frozen_b_current_both_correct_acc": (float(frzb_cnt) / float(n_pairs)) if frzb_cnt is not None else None,
        "baseline_both_correct_count": baseline_cnt,
        "baseline_both_correct_acc": float(baseline_cnt) / float(n_pairs),
        "swap_lead_count": intact_cnt - swap_cnt,
        "swap_lead": float(intact_cnt - swap_cnt) / float(n_pairs),
        "baseline_lead_count": intact_cnt - baseline_cnt,
        "baseline_lead": float(intact_cnt - baseline_cnt) / float(n_pairs),
        "swap_donor_correct_both_acc": float(donor_truth_both_ok) / float(n_pairs),
        "swap_donor_correct_marginal_acc": float(donor_truth_marg_ok) / float(2 * n_pairs),
        "donor_prediction_reproduction_rate": (
            float(donor_repro_cnt) / float(donor_repro_den) if donor_repro_den > 0 else None
        ),
        "pair_ids": [p.pair_id for p in suite.pairs],
        "stratum_ids": [p.stratum_id for p in suite.pairs],
        "intact_pair_ok": intact_pair_ok,
        "swap_pair_ok": swap_pair_ok,
        "frozen_14b_pair_ok": frz14b_pair_ok,
        "frozen_b_current_pair_ok": frzb_pair_ok if frzb_map is not None else None,
        "baseline_pair_ok": baseline_pair_ok,
    }


def compute_curve_gate_margin(
    family_scores: Mapping[str, Mapping[str, Any]],
    *,
    arm_type: Literal["arm_a", "arm_b"],
) -> dict[str, Any]:
    """Compute m(a, t) = min_f min(p - 0.70, p - s - 0.15, p - b - 0.15)."""
    per_family: dict[str, Any] = {}
    margins: list[float] = []
    for fam in STAGE14B_PRIMARY_FAMILIES:
        sc = family_scores[fam]
        p = float(sc["both_correct_acc"])
        s = float(sc["evidence_swap_acc"])
        b14 = float(sc["frozen_14b_both_correct_acc"])
        if arm_type == "arm_b":
            if sc.get("frozen_b_current_both_correct_acc") is None:
                raise ValueError(f"Arm B curve margin requires frozen_b_current_both_correct_acc for {fam!r}")
            b = max(b14, float(sc["frozen_b_current_both_correct_acc"]))
        else:
            b = b14
        m_f = min(p - 0.70, p - s - 0.15, p - b - 0.15)
        per_family[fam] = {
            "p": p,
            "s": s,
            "b": b,
            "margin": float(m_f),
            "passed": bool(m_f >= -1e-12),
        }
        margins.append(float(m_f))
    worst_m = min(margins)
    return {
        "arm_type": arm_type,
        "worst_margin": float(worst_m),
        "passed": bool(worst_m >= -1e-12),
        "per_family": per_family,
    }


def select_earliest_curve_pass(
    curve_margins_by_dose: Mapping[int, Mapping[str, Mapping[str, Any]]],
    *,
    doses: Sequence[int] = (250_000, 500_000, 750_000),
) -> dict[str, Any]:
    """Select earliest dose t where Arm A or Arm B has m(a,t) >= -1e-12, preferring Arm A on ties."""
    for dose in sorted(int(d) for d in doses):
        if dose not in curve_margins_by_dose:
            continue
        at_d = curve_margins_by_dose[dose]
        pass_a = "arm_a" in at_d and bool(at_d["arm_a"].get("passed", False))
        pass_b = "arm_b" in at_d and bool(at_d["arm_b"].get("passed", False))
        if pass_a:
            return {
                "found_pass": True,
                "selected_arm": "arm_a",
                "selected_dose_tokens": dose,
                "worst_margin": float(at_d["arm_a"]["worst_margin"]),
            }
        if pass_b:
            return {
                "found_pass": True,
                "selected_arm": "arm_b",
                "selected_dose_tokens": dose,
                "worst_margin": float(at_d["arm_b"]["worst_margin"]),
            }
    return {
        "found_pass": False,
        "selected_arm": None,
        "selected_dose_tokens": None,
        "worst_margin": None,
    }


def evaluate_auto_extend_500k_to_750k(
    *,
    arm_scores_500k: Mapping[str, Mapping[str, Mapping[str, Any]]],
    arm_scores_750k: Mapping[str, Mapping[str, Mapping[str, Any]]],
    min_delta_pp: float = 0.05,
    n_boot: int = 20_000,
    alpha: float = 0.10,
    seed: int = 15800,
) -> dict[str, Any]:
    """Evaluate 500k->750k auto-extension: >= +5 pp worst margin gain AND 90% stratified bootstrap LCB > 0."""
    rng = np.random.default_rng(int(seed))
    arm_results: dict[str, Any] = {}
    should_extend = False

    for arm_name in ("arm_a", "arm_b"):
        if arm_name not in arm_scores_500k or arm_name not in arm_scores_750k:
            continue
        s500 = arm_scores_500k[arm_name]
        s750 = arm_scores_750k[arm_name]
        m500 = compute_curve_gate_margin(s500, arm_type=arm_name)  # type: ignore[arg-type]
        m750 = compute_curve_gate_margin(s750, arm_type=arm_name)  # type: ignore[arg-type]
        point_delta = float(m750["worst_margin"]) - float(m500["worst_margin"])

        # Prepare per-family, per-stratum index arrays and matched outcome vectors
        fam_data: dict[str, dict[str, Any]] = {}
        for fam in STAGE14B_PRIMARY_FAMILIES:
            sc5 = s500[fam]
            sc7 = s750[fam]
            if sc5["pair_ids"] != sc7["pair_ids"]:
                raise ValueError(f"Mismatched pair_ids between 500k and 750k for {arm_name}/{fam}")
            strata = sc5["stratum_ids"]
            stratum_indices: dict[str, np.ndarray] = {}
            for st_id in sorted(set(strata)):
                stratum_indices[st_id] = np.array([i for i, x in enumerate(strata) if x == st_id], dtype=np.int64)
            fam_data[fam] = {
                "n": len(sc5["pair_ids"]),
                "strata": list(stratum_indices.values()),
                "i5": np.asarray(sc5["intact_pair_ok"], dtype=np.float64),
                "s5": np.asarray(sc5["swap_pair_ok"], dtype=np.float64),
                "f14": np.asarray(sc5["frozen_14b_pair_ok"], dtype=np.float64),
                "fb5": np.asarray(sc5["frozen_b_current_pair_ok"], dtype=np.float64)
                if arm_name == "arm_b"
                else None,
                "i7": np.asarray(sc7["intact_pair_ok"], dtype=np.float64),
                "s7": np.asarray(sc7["swap_pair_ok"], dtype=np.float64),
                "fb7": np.asarray(sc7["frozen_b_current_pair_ok"], dtype=np.float64)
                if arm_name == "arm_b"
                else None,
            }

        boot_deltas = np.empty(int(n_boot), dtype=np.float64)
        for r in range(int(n_boot)):
            m5_fams: list[float] = []
            m7_fams: list[float] = []
            for fam in STAGE14B_PRIMARY_FAMILIES:
                fd = fam_data[fam]
                drawn_parts = [
                    st_idx[rng.integers(0, len(st_idx), size=len(st_idx))]
                    for st_idx in fd["strata"]
                ]
                idx = np.concatenate(drawn_parts)
                p5 = float(fd["i5"][idx].mean())
                sw5 = float(fd["s5"][idx].mean())
                b14_r = float(fd["f14"][idx].mean())
                b5 = max(b14_r, float(fd["fb5"][idx].mean())) if fd["fb5"] is not None else b14_r
                m5_fams.append(min(p5 - 0.70, p5 - sw5 - 0.15, p5 - b5 - 0.15))

                p7 = float(fd["i7"][idx].mean())
                sw7 = float(fd["s7"][idx].mean())
                b7 = max(b14_r, float(fd["fb7"][idx].mean())) if fd["fb7"] is not None else b14_r
                m7_fams.append(min(p7 - 0.70, p7 - sw7 - 0.15, p7 - b7 - 0.15))
            boot_deltas[r] = min(m7_fams) - min(m5_fams)

        lcb90 = float(np.percentile(boot_deltas, 100.0 * float(alpha)))
        ci90_low = float(np.percentile(boot_deltas, 5.0))
        ci90_high = float(np.percentile(boot_deltas, 95.0))
        qualifies = (point_delta >= float(min_delta_pp) - 1e-12) and (lcb90 > 0.0)
        if qualifies:
            should_extend = True
        arm_results[arm_name] = {
            "worst_margin_500k": float(m500["worst_margin"]),
            "worst_margin_750k": float(m750["worst_margin"]),
            "delta_margin_500k_to_750k": point_delta,
            "bootstrap_lcb90": lcb90,
            "bootstrap_ci90": [ci90_low, ci90_high],
            "n_boot": int(n_boot),
            "alpha": float(alpha),
            "qualifies_for_extension": bool(qualifies),
        }

    return {
        "should_extend_to_1_5m": bool(should_extend),
        "arms": arm_results,
    }


def evaluate_one_shot_qualification(
    qual_suites: Mapping[str, PrimaryDevSuite],
    *,
    intact_rows_by_family: Mapping[str, Sequence[Mapping[str, Any]]],
    swap_rows_by_family: Mapping[str, Sequence[Mapping[str, Any]]],
    frozen_14b_rows_by_family: Mapping[str, Sequence[Mapping[str, Any]]],
    frozen_b_current_rows_by_family: Mapping[str, Sequence[Mapping[str, Any]]] | None = None,
    require_frozen_b_current: bool = False,
    both_correct_min_count: int = 350,
    lead_min_count: int = 75,
    panel_id: str = "qual",
    opened_panels_guard: set[str] | None = None,
) -> dict[str, Any]:
    """One-shot 500-pair qualification scorer (>=350/500 and >=+75/500 over swap & baseline in all 3 families)."""
    if opened_panels_guard is not None:
        if panel_id in opened_panels_guard:
            raise RuntimeError(
                f"One-shot qualification violation: panel {panel_id!r} was already opened once!"
            )
        opened_panels_guard.add(panel_id)

    per_family: dict[str, Any] = {}
    failed: list[str] = []
    for fam in STAGE14B_PRIMARY_FAMILIES:
        suite = qual_suites[fam]
        sc = strict_score_paired_suite(
            suite,
            intact_rows=intact_rows_by_family[fam],
            swap_rows=swap_rows_by_family[fam],
            frozen_14b_rows=frozen_14b_rows_by_family[fam],
            frozen_b_current_rows=(
                frozen_b_current_rows_by_family[fam] if frozen_b_current_rows_by_family is not None else None
            ),
            require_frozen_b_current=require_frozen_b_current,
        )
        ok_cnt = int(sc["both_correct_count"])
        sw_lead_cnt = int(sc["swap_lead_count"])
        bs_lead_cnt = int(sc["baseline_lead_count"])
        fam_ok = (
            ok_cnt >= int(both_correct_min_count)
            and sw_lead_cnt >= int(lead_min_count)
            and bs_lead_cnt >= int(lead_min_count)
        )
        if not fam_ok:
            failed.append(fam)
        per_family[fam] = {
            **sc,
            "paired_95ci": {
                "both_correct": _paired_bootstrap_ci(sc["intact_pair_ok"], seed=15910),
                "swap_lead": _paired_bootstrap_ci(sc["intact_pair_ok"], sc["swap_pair_ok"], seed=15911),
                "baseline_lead": _paired_bootstrap_ci(sc["intact_pair_ok"], sc["baseline_pair_ok"], seed=15912),
            },
            "passed": bool(fam_ok),
        }

    return {
        "panel_id": panel_id,
        "passed": len(failed) == 0,
        "failed_families": failed,
        "both_correct_min_count": int(both_correct_min_count),
        "lead_min_count": int(lead_min_count),
        "per_family": per_family,
    }


def run_arm_b_transfer_bridge(
    *,
    learned_frontend_b: ReversibleIQFrontend,
    fresh_model_factory: Any,
    tokenizer: Any,
    real_iq_pool: Sequence[ModelVisibleIQPage],
    cfg: Mapping[str, Any],
    checkpoint_dir: Path | str,
    device: torch.device,
    t_star_tokens: int,
    eval_suite_fn: Any,
    frozen_14b_qual_bridge_rows: Mapping[str, Sequence[Mapping[str, Any]]],
    embed_dtype: torch.dtype = torch.bfloat16,
    text_backbone_getter: Any | None = None,
    opened_panels_guard: set[str] | None = None,
    qual_bridge_suites: Mapping[str, PrimaryDevSuite] | None = None,
    bridge_manifest_path: Path | str | None = None,
    resume_checkpoint_path: Path | str | None = None,
    max_wall_s: float | None = None,
    t_pipeline_start: float | None = None,
    save_every_updates: int | None = None,
) -> dict[str, Any]:
    """Arm B transfer bridge: freeze B's frontend, discard adapter, train fresh LoRA on train_bridge, qualify once."""
    tr_cfg = cfg["training"]
    ev_cfg = cfg["eval"]
    seed = int(cfg["pilot"]["seed"])
    configure_frontend_trainability(learned_frontend_b, train_frontend=False)
    iso_err = learned_frontend_b.max_isometry_error()
    if iso_err["max"] >= 1e-4:
        raise RuntimeError(f"Arm B learned frontend failed isometry before bridge: {iso_err}")

    # Fresh model & fresh LoRA (discarding B's joint adapter)
    model_bridge = fresh_model_factory()
    tb_bridge = text_backbone_getter(model_bridge) if text_backbone_getter is not None else model_bridge.model.language_model

    # Independent presealed train_bridge twins & anchors (M3B.1b SHA-256 namespace isolation)
    fe_pow = ReversibleIQFrontend(
        hidden_size=int(learned_frontend_b.hidden_size),
        beta_init=1.0,
        learn_beta=True,
        ablation_mode="power_only",
        seed=14001,
    ).to(device=device)
    fe_pow.load_state_dict(learned_frontend_b.state_dict(), strict=True)
    fe_pow.eval()

    bridge_pairs = generate_m3b_train_twins(
        num_pairs=int(tr_cfg.get("train_twin_pairs", 4500)),
        family_weights=tr_cfg.get("family_mix", M3B_TRAIN_FAMILY_MIX),
        seed=int(tr_cfg.get("train_seed", seed)),
        split="train",
        group_tag=str(tr_cfg.get("bridge_group_tag", "m3b_bridge")),
        c5_power_check_frontend=fe_pow,
    )
    bridge_exs = flatten_m3b_twin_pairs(bridge_pairs, shuffle_pairs=True, seed=seed + 901)
    bridge_anchors = generate_m3b_anchor_candidates(
        num_candidates=int(tr_cfg.get("anchor_candidates_num", 4500)),
        seed=int(tr_cfg.get("anchor_seed", seed)),
        split="train_bridge",
        group_tag="m3b_bridge_anchor",
    )

    ckpt_dir = Path(checkpoint_dir).resolve()
    br_cfg = cfg.get("pretrain_artifacts", {}).get("bridge_stream_manifest", {})
    br_filename = str(br_cfg.get("filename", "m3b_bridge_pretokenized_stream.pt"))
    br_manifest_p = (
        Path(bridge_manifest_path).resolve()
        if bridge_manifest_path is not None and str(bridge_manifest_path).strip()
        else (ckpt_dir / br_filename)
    )
    target_g_toks = int(tr_cfg.get("max_grounded_student_tokens", 1_125_000))
    exp_br_sha = (
        str(br_cfg["manifest_sha256"])
        if (br_manifest_p.is_file() and target_g_toks == 1_125_000 and seed == 15002 and br_cfg.get("manifest_sha256"))
        else None
    )
    bridge_manifest = build_or_load_m3b_pretokenized_stream(
        grounded_examples=bridge_exs,
        anchors=bridge_anchors,
        real_iq_pool=real_iq_pool,
        tokenizer=tokenizer,
        arm="prefix_latched",
        target_grounded_tokens=target_g_toks,
        target_anchor_tokens=int(tr_cfg.get("max_anchor_student_tokens", 375_000)),
        grad_accum_target_tokens=int(tr_cfg["grad_accum_target_tokens"]),
        max_seq_len=int(tr_cfg["max_seq_len"]),
        enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        anchor_attach_seed=seed + 902,
        manifest_path=br_manifest_p,
        expected_manifest_sha256=exp_br_sha,
        load_if_exists=True,
    )

    bridge_train_summary = train_stage15_m3b_arm(
        arm="prefix_latched",
        arm_tag="bridge",
        seed=seed,
        train_frontend=False,
        model=model_bridge,
        tokenizer=tokenizer,
        frontend=learned_frontend_b,
        stream_manifest=bridge_manifest,
        grounded_examples_by_id={ex.example_id: ex for ex in bridge_exs},
        anchors_by_id={str(a["anchor_id"]): a for a in bridge_anchors},
        real_iq_pool=real_iq_pool,
        cfg=cfg,
        checkpoint_dir=ckpt_dir,
        device=device,
        embed_dtype=embed_dtype,
        text_backbone=tb_bridge,
        stop_at_tokens=int(t_star_tokens),
        checkpoints_at_tokens=[int(t_star_tokens)],
        resume_checkpoint_path=resume_checkpoint_path,
        max_wall_s=max_wall_s,
        t_pipeline_start=t_pipeline_start,
        save_every_updates=save_every_updates,
    )

    if qual_bridge_suites is None:
        qb_suites = generate_m3b_qual_panels(
            bridge=True,
            pairs_per_family=int(ev_cfg.get("qual_pairs_per_family", 500)),
            seed=int(ev_cfg.get("qual_bridge_seed", 152300)),
            c5_power_check_frontend=fe_pow,
        )
    else:
        missing_fams = [fam for fam in STAGE14B_PRIMARY_FAMILIES if fam not in qual_bridge_suites]
        if missing_fams:
            raise ValueError(f"qual_bridge_suites missing families: {missing_fams}")
        for fam in STAGE14B_PRIMARY_FAMILIES:
            if str(qual_bridge_suites[fam].split) != "qual_bridge":
                raise ValueError(
                    f"qual_bridge_suites[{fam!r}] split={qual_bridge_suites[fam].split!r} != 'qual_bridge'"
                )
        qb_suites = qual_bridge_suites

    eval_out = eval_suite_fn(model_bridge, learned_frontend_b, qb_suites)
    qual_res = evaluate_one_shot_qualification(
        qb_suites,
        intact_rows_by_family=eval_out["intact_rows_by_family"],
        swap_rows_by_family=eval_out["swap_rows_by_family"],
        frozen_14b_rows_by_family=frozen_14b_qual_bridge_rows,
        frozen_b_current_rows_by_family=eval_out["frozen_b_learned_rows_by_family"],
        require_frozen_b_current=True,
        both_correct_min_count=int(cfg["pilot_gates"].get("qual_both_correct_min_count", 350)),
        lead_min_count=int(cfg["pilot_gates"].get("qual_lead_min_count", 75)),
        panel_id="qual_bridge",
        opened_panels_guard=opened_panels_guard,
    )
    learned_fe_sha = compute_state_dict_sha256(learned_frontend_b.state_dict())
    bridge_summary_out = {k: v for k, v in bridge_train_summary.items() if k != "history"}
    del model_bridge, tb_bridge, fe_pow
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    return {
        "passed": bool(qual_res["passed"]),
        "t_star_tokens": int(t_star_tokens),
        "learned_frontend_sha256": learned_fe_sha,
        "bridge_train_summary": bridge_summary_out,
        "qual_bridge_result": qual_res,
    }


def build_sealed_engineering_panel(
    suites: Mapping[str, PrimaryDevSuite],
    anchors: Sequence[Mapping[str, Any]],
    real_page: ModelVisibleIQPage,
    *,
    examples_per_bucket: int = 4,
    retention_examples: int | None = None,
) -> dict[str, Any]:
    """Build sealed engineering panel covering intact (3 families & length buckets), swap, and retention."""
    intact_exs: list[AtomicWaveformExample] = []
    swap_exs: list[AtomicWaveformExample] = []
    for fam in STAGE14B_PRIMARY_FAMILIES:
        suite = suites[fam]
        if fam == "signed_frequency_offset":
            p_4k = [p for p in suite.pairs if p.member_0.window_total_samples <= 4096][:examples_per_bucket]
            p_8k = [p for p in suite.pairs if p.member_0.window_total_samples > 4096][:examples_per_bucket]
            picked_p = p_4k + p_8k
            sw_4k = [sw for sw in suite.swapped_pairs if sw.member_0.window_total_samples <= 4096][:examples_per_bucket]
            sw_8k = [sw for sw in suite.swapped_pairs if sw.member_0.window_total_samples > 4096][:examples_per_bucket]
            picked_sw = sw_4k + sw_8k
        else:
            picked_p = list(suite.pairs[:examples_per_bucket])
            picked_sw = list(suite.swapped_pairs[:examples_per_bucket])
        for p in picked_p:
            intact_exs.extend([p.member_0, p.member_1])
        for sw in picked_sw:
            swap_exs.extend([sw.member_0, sw.member_1])

    from .iq_frontend import AcquisitionMetadata
    from .atomic_suite import AtomicSlotTarget

    ret_n = int(examples_per_bucket) if retention_examples is None else int(retention_examples)
    ret_clean: list[AtomicWaveformExample] = []
    ret_attached: list[AtomicWaveformExample] = []
    for idx, anc in enumerate(list(anchors[:ret_n])):
        ex_c = AtomicWaveformExample(
            example_id=f"eng_ret_clean_{idx}",
            split="curve",
            family="retention_clean",
            subfamily="clean",
            parent_group_id=f"eng_ret_{idx}",
            stratum_id="retention_clean",
            pages=(),
            metadata=(),
            prompt_text=str(anc["prompt_text"]),
            required_slots=(),
            targets=(),
            gold_evidence=(),
            gold_json=str(anc["gold_answer"]),
            window_total_samples=0,
            answerable=True,
            param_signature=("eng_ret_clean", idx),
        )
        ex_a = AtomicWaveformExample(
            example_id=f"eng_ret_att_{idx}",
            split="curve",
            family="retention_attached",
            subfamily="attached",
            parent_group_id=f"eng_ret_{idx}",
            stratum_id="retention_attached",
            pages=(real_page.iq,),
            metadata=(real_page.metadata,),
            prompt_text=str(anc["prompt_text"]),
            required_slots=(),
            targets=(),
            gold_evidence=(),
            gold_json=str(anc["gold_answer"]),
            window_total_samples=PAGE_SAMPLES,
            answerable=True,
            param_signature=("eng_ret_att", idx),
        )
        ret_clean.append(ex_c)
        ret_attached.append(ex_a)

    return {
        "intact": intact_exs,
        "swap": swap_exs,
        "retention_clean": ret_clean,
        "retention_attached": ret_attached,
    }


def _decode_clean_examples_batched(
    text_backbone: torch.nn.Module,
    lm_head: torch.nn.Module,
    embed_layer: torch.nn.Module,
    tokenizer: Any,
    examples: Sequence[AtomicWaveformExample],
    *,
    device: torch.device,
    embed_dtype: torch.dtype,
    batch_size: int,
    max_new_tokens: int,
    enable_thinking: bool,
    equal_length_buckets: bool,
    gate_mode: GateMode,
) -> tuple[list[str], list[dict[str, Any]]]:
    """Decode text-only retention examples cleanly at batch_size=1 or B>1."""
    if not examples:
        return [], []
    prep_embeds: list[torch.Tensor] = []
    lengths: list[int] = []
    with torch.inference_mode():
        for ex in examples:
            cs = format_qwen35_clean_prompt(tokenizer, ex.prompt_text, enable_thinking=enable_thinking)
            ids = torch.tensor(_tokenize_ids(tokenizer, cs), dtype=torch.long, device=device).unsqueeze(0)
            emb = embed_layer(ids).to(dtype=embed_dtype)
            prep_embeds.append(emb)
            lengths.append(int(emb.shape[1]))

    bsz_cap = max(1, int(batch_size))
    batches_idx: list[list[int]] = []
    if equal_length_buckets:
        by_len: dict[int, list[int]] = {}
        for i, l in enumerate(lengths):
            by_len.setdefault(l, []).append(i)
        for l in sorted(by_len.keys()):
            b = by_len[l]
            for st in range(0, len(b), bsz_cap):
                batches_idx.append(b[st : st + bsz_cap])
    else:
        order = sorted(range(len(examples)), key=lambda i: lengths[i])
        for st in range(0, len(order), bsz_cap):
            batches_idx.append(order[st : st + bsz_cap])

    results = [""] * len(examples)
    details: list[dict[str, Any]] = [{} for _ in range(len(examples))]
    use_cache_arg = _backbone_accepts_kwarg(text_backbone, "cache")
    use_attn = _backbone_accepts_kwarg(text_backbone, "attention_mask")
    use_pos = _backbone_accepts_kwarg(text_backbone, "position_ids")
    eos_id = getattr(tokenizer, "eos_token_id", None)

    for b_indices in batches_idx:
        bsz = len(b_indices)
        l_max = max(lengths[i] for i in b_indices)
        h_dim = int(prep_embeds[0].shape[-1])
        padded = torch.zeros((bsz, l_max, h_dim), dtype=embed_dtype, device=device)
        attn = torch.zeros((bsz, l_max), dtype=torch.long, device=device)
        for r_i, o_i in enumerate(b_indices):
            l_i = lengths[o_i]
            padded[r_i, l_max - l_i :, :] = prep_embeds[o_i][0]
            attn[r_i, l_max - l_i :] = 1
        pos = (attn.cumsum(dim=-1) - 1).clamp(min=0)
        finished = torch.zeros((bsz,), dtype=torch.bool, device=device)
        gen_cols: list[torch.Tensor] = []
        with torch.inference_mode():
            st_pre, lat = build_causal_gate_mask(
                gate_mode, batch_size=bsz, seq_len=l_max, signal_token_mask=None, device=device
            )
            kw: dict[str, Any] = {"inputs_embeds": padded, "use_cache": True}
            if use_attn:
                kw["attention_mask"] = attn
            if use_pos:
                kw["position_ids"] = pos
            with modality_gate_context(st_pre):
                out = text_backbone(**kw)
            h = _extract_hidden_states(out)
            cache = _extract_cache(out)
            logits = lm_head(h[:, -1:, :])[:, 0, :]
            prefill_cpu = logits.detach().float().cpu()
            next_tok = logits.argmax(dim=-1, keepdim=True)
            gen_cols.append(next_tok)
            if eos_id is not None:
                finished = finished | (next_tok.squeeze(-1) == int(eos_id))
            cur_mask = attn
            cur_pos = pos[:, -1:] + 1
            for _ in range(int(max_new_tokens) - 1):
                if bool(finished.all().item()):
                    break
                cur_mask = torch.cat([cur_mask, torch.ones((bsz, 1), dtype=torch.long, device=device)], dim=1)
                step_e = embed_layer(next_tok).to(dtype=embed_dtype)
                skw: dict[str, Any] = {"inputs_embeds": step_e, "use_cache": True}
                if use_attn:
                    skw["attention_mask"] = cur_mask
                if use_pos:
                    skw["position_ids"] = cur_pos
                if use_cache_arg:
                    skw["cache"] = cache
                else:
                    skw["past_key_values"] = cache
                st_step, lat = build_causal_gate_mask(
                    gate_mode, batch_size=bsz, seq_len=1, signal_token_mask=None, prev_latched=lat, device=device
                )
                with modality_gate_context(st_step):
                    out = text_backbone(**skw)
                h = _extract_hidden_states(out)
                cache = _extract_cache(out)
                next_tok = lm_head(h)[:, 0, :].argmax(dim=-1, keepdim=True)
                gen_cols.append(next_tok)
                if eos_id is not None:
                    finished = finished | (next_tok.squeeze(-1) == int(eos_id))
                cur_pos = cur_pos + 1

        gen_cpu = torch.cat(gen_cols, dim=1).detach().cpu()
        for r_i, o_i in enumerate(b_indices):
            tok_raw = gen_cpu[r_i].tolist()
            if eos_id is not None and int(eos_id) in tok_raw:
                e_pos = tok_raw.index(int(eos_id))
                tok_seq = tok_raw[:e_pos]
                term_r = "eos"
            else:
                tok_seq = tok_raw
                term_r = "max_new_tokens"
            txt = str(tokenizer.decode(tok_seq, skip_special_tokens=True)).strip()
            results[o_i] = txt
            details[o_i] = {
                "text": txt,
                "termination_reason": term_r,
                "prefill_logits": prefill_cpu[r_i],
            }
    return results, details


def verify_engineering_panel_batch_parity(
    *,
    frontend: ReversibleIQFrontend,
    text_backbone: torch.nn.Module,
    lm_head: torch.nn.Module,
    embed_layer: torch.nn.Module,
    tokenizer: Any,
    panel: Mapping[str, Sequence[AtomicWaveformExample]],
    device: torch.device,
    embed_dtype: torch.dtype = torch.bfloat16,
    candidate_batch_size: int = 8,
    max_new_tokens: int = 96,
    enable_thinking: bool = False,
    gate_mode: GateMode = "prefix_latched",
) -> dict[str, Any]:
    """Verify exact B>1 vs B=1 scored-decision parity per workload; fall back to B=1 on any mismatch."""
    workloads_out: dict[str, Any] = {}
    for w_name, exs in panel.items():
        ex_list = list(exs)
        if not ex_list:
            continue
        is_clean = w_name == "retention_clean"

        def _run(bsz: int, eq_b: bool) -> list[dict[str, Any]]:
            if is_clean:
                _, det = _decode_clean_examples_batched(
                    text_backbone,
                    lm_head,
                    embed_layer,
                    tokenizer,
                    ex_list,
                    device=device,
                    embed_dtype=embed_dtype,
                    batch_size=bsz,
                    max_new_tokens=max_new_tokens,
                    enable_thinking=enable_thinking,
                    equal_length_buckets=eq_b,
                    gate_mode=gate_mode,
                )
                return det
            _, det = greedy_decode_examples_batched(
                frontend,
                text_backbone,
                lm_head,
                embed_layer,
                tokenizer,
                ex_list,
                device=device,
                embed_dtype=embed_dtype,
                batch_size=bsz,
                max_new_tokens=max_new_tokens,
                enable_thinking=enable_thinking,
                equal_length_buckets=eq_b,
                gate_mode=gate_mode,
                return_details=True,
                return_prefill_logits=True,
            )
            return det

        b1_det: list[dict[str, Any]] = []
        for ex_single in ex_list:
            if is_clean:
                _, d1 = _decode_clean_examples_batched(
                    text_backbone,
                    lm_head,
                    embed_layer,
                    tokenizer,
                    [ex_single],
                    device=device,
                    embed_dtype=embed_dtype,
                    batch_size=1,
                    max_new_tokens=max_new_tokens,
                    enable_thinking=enable_thinking,
                    equal_length_buckets=True,
                    gate_mode=gate_mode,
                )
            else:
                _, d1 = greedy_decode_examples_batched(
                    frontend,
                    text_backbone,
                    lm_head,
                    embed_layer,
                    tokenizer,
                    [ex_single],
                    device=device,
                    embed_dtype=embed_dtype,
                    batch_size=1,
                    max_new_tokens=max_new_tokens,
                    enable_thinking=enable_thinking,
                    equal_length_buckets=True,
                    gate_mode=gate_mode,
                    return_details=True,
                    return_prefill_logits=True,
                )
            b1_det.append(d1[0])

        eq_det = _run(int(candidate_batch_size), True)
        lp_det = _run(int(candidate_batch_size), False)

        def _score_agreement(d_ref: Sequence[Mapping[str, Any]], d_cand: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
            score_eq = 0
            parse_eq = 0
            text_eq = 0
            for ex, a, b in zip(ex_list, d_ref, d_cand):
                text_eq += int(a["text"] == b["text"] and a["termination_reason"] == b["termination_reason"])
                if ex.targets:
                    fs_hz = ex.metadata[0].sample_rate_hz if ex.metadata else 1_000_000.0
                    sa = score_structured_v1_example(
                        a["text"], targets=ex.targets, fs_hz=fs_hz, window_total_samples=ex.window_total_samples
                    )
                    sb = score_structured_v1_example(
                        b["text"], targets=ex.targets, fs_hz=fs_hz, window_total_samples=ex.window_total_samples
                    )
                    parse_eq += int(bool(sa["parsed_ok"]) == bool(sb["parsed_ok"]))
                    score_eq += int(bool(sa["correct"]) == bool(sb["correct"]))
                else:
                    # Retention exact-answer match
                    ca = a["text"].strip() == ex.gold_json.strip()
                    cb = b["text"].strip() == ex.gold_json.strip()
                    parse_eq += int((a["termination_reason"] == b["termination_reason"]))
                    score_eq += int(ca == cb)
            n = len(ex_list)
            score_rate = float(score_eq) / float(max(1, n))
            parse_rate = float(parse_eq) / float(max(1, n))
            return {
                "num_examples": n,
                "score_agreement_rate": score_rate,
                "parse_agreement_rate": parse_rate,
                "exact_text_rate": float(text_eq) / float(max(1, n)),
                "admitted": bool(score_eq == n and parse_eq == n),
            }

        eq_cmp = _score_agreement(b1_det, eq_det)
        lp_cmp = _score_agreement(b1_det, lp_det)
        if eq_cmp["admitted"]:
            sel_bsz, sel_eq, sel_strat = int(candidate_batch_size), True, "equal_len_scored_exact"
        elif lp_cmp["admitted"]:
            sel_bsz, sel_eq, sel_strat = int(candidate_batch_size), False, "left_pad_scored_exact"
        else:
            sel_bsz, sel_eq, sel_strat = 1, True, "b1_fallback"

        workloads_out[w_name] = {
            "equal_len": eq_cmp,
            "left_pad": lp_cmp,
            "selected_batch_size": sel_bsz,
            "selected_equal_length_buckets": sel_eq,
            "selected_strategy": sel_strat,
        }

    return {
        "gate_mode": gate_mode,
        "candidate_batch_size": int(candidate_batch_size),
        "ebq_batch_size": 1,
        "qualification_batch_size": 1,
        "workloads": workloads_out,
    }


def generate_and_save_shared_lora_init(
    *,
    config_path: Path | str | None = None,
    output_path: Path | str,
    device: torch.device | str | None = None,
) -> dict[str, Any]:
    """M3B.1d entrypoint: load pinned Qwen3.5-4B, seed CPU+CUDA, inject rank-32 LoRA, serialize init."""
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    dev = torch.device(device if device is not None else ("cuda" if torch.cuda.is_available() else "cpu"))
    lora_cfg = cfg["lora"]
    seed = int(cfg["pilot"]["seed"])
    model, _, audit = _load_qwen35_with_gated_lora(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=dev,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
        drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
        seed=seed,
    )
    info = save_shared_lora_init(
        model,
        output_path,
        seed=seed,
        lora_cfg=lora_cfg,
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
    )
    info["audit"] = audit
    return info


def generate_m3b_stream_manifest_cli(
    *,
    config_path: Path | str | None = None,
    manifest_path: Path | str,
    real_iq_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    use_max_tokens: bool = True,
    arm: GateMode = "prefix_latched",
) -> dict[str, Any]:
    """M3B.1d entrypoint: generate & persist the 1.5M pretokenized stream manifest + SHA-256."""
    from transformers import AutoTokenizer  # noqa: WPS433

    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    tr_cfg = cfg["training"]
    tokenizer = AutoTokenizer.from_pretrained(
        str(cfg["model_id"]), revision=str(cfg["model_revision"]), trust_remote_code=False
    )
    tokenizer.padding_side = "left"
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0

    seed = int(cfg["pilot"]["seed"])
    pairs = generate_m3b_train_twins(
        num_pairs=int(tr_cfg.get("train_twin_pairs", 4500)),
        family_weights=tr_cfg.get("family_mix", M3B_TRAIN_FAMILY_MIX),
        seed=int(tr_cfg.get("train_seed", seed)),
        split="train",
        group_tag=str(tr_cfg.get("train_group_tag", "m3b_pilot")),
    )
    grounded_exs = flatten_m3b_twin_pairs(pairs, shuffle_pairs=True, seed=seed)
    anchors = generate_m3b_anchor_candidates(
        num_candidates=int(tr_cfg.get("anchor_candidates_num", 4500)),
        seed=int(tr_cfg.get("anchor_seed", seed)),
        split="train",
        group_tag="m3b_anchor",
    )
    real_iq_pool, real_pool_audit = build_train_real_iq_pool(
        tr_cfg["real_iq_train_assets"],
        local_real_dir=real_iq_dir,
        cache_dir=public_cache_dir,
        max_pages_per_asset=int(tr_cfg.get("max_real_pages_per_asset", 128)),
        min_pages=128,
        allow_remote_fetch=True,
    )
    t_g = int(
        tr_cfg.get("max_grounded_student_tokens", 1_125_000)
        if use_max_tokens
        else tr_cfg["grounded_student_tokens"]
    )
    t_a = int(
        tr_cfg.get("max_anchor_student_tokens", 375_000)
        if use_max_tokens
        else tr_cfg["anchor_student_tokens"]
    )
    manifest = build_or_load_m3b_pretokenized_stream(
        grounded_examples=grounded_exs,
        anchors=anchors,
        real_iq_pool=real_iq_pool,
        tokenizer=tokenizer,
        arm=arm,
        target_grounded_tokens=t_g,
        target_anchor_tokens=t_a,
        grad_accum_target_tokens=int(tr_cfg["grad_accum_target_tokens"]),
        max_seq_len=int(tr_cfg["max_seq_len"]),
        enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        anchor_attach_seed=seed,
        manifest_path=manifest_path,
        load_if_exists=False,
    )
    return {
        "manifest_path": str(Path(manifest_path).resolve()),
        "manifest_sha256": manifest["manifest_sha256"],
        "accounting": manifest["accounting"],
        "num_windows": len(manifest["windows"]),
        "real_pool_audit": real_pool_audit,
    }


def benchmark_q7_workloads(
    *,
    model: torch.nn.Module,
    frontend: ReversibleIQFrontend,
    tokenizer: Any,
    stream_manifest: Mapping[str, Any],
    grounded_examples_by_id: Mapping[str, AtomicWaveformExample],
    anchors_by_id: Mapping[str, Mapping[str, Any]],
    real_iq_pool: Sequence[ModelVisibleIQPage],
    cfg: Mapping[str, Any],
    device: torch.device,
    embed_dtype: torch.dtype = torch.bfloat16,
    text_backbone: torch.nn.Module | None = None,
    num_train_windows: int = 3,
    train_frontend: bool = False,
    primary_suites: Mapping[str, PrimaryDevSuite] | None = None,
    num_primary_gen_pairs: int = 2,
    num_ebq_pairs_per_family: int = 1,
    ebq_gap_tokens: Sequence[int] = (0, 32, 96),
    num_retention_examples: int = 4,
    include_eval_workloads: bool = True,
) -> dict[str, Any]:
    """Q7 workload benchmark hook: separately measure 75/25 training (+joint-QR backward), primary gen, & B=1 EBQ."""
    tr_cfg = cfg["training"]
    ev_cfg = cfg.get("eval", {})
    tb = text_backbone if text_backbone is not None else model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()
    configure_frontend_trainability(frontend, train_frontend=train_frontend)
    lora_params = lora_parameters(model)

    model.train()
    windows = stream_manifest["windows"][: max(1, int(num_train_windows))]
    grounded_items = stream_manifest["grounded_items"]
    anchor_items = stream_manifest["anchor_items"]

    if torch.cuda.is_available():
        torch.cuda.synchronize()
    t0 = time.perf_counter()
    toks_done = 0
    for win in windows:
        model.zero_grad(set_to_none=True)
        frontend.zero_grad(set_to_none=True)
        for ref in win["items"]:
            if ref["kind"] == "grounded":
                g_meta = grounded_items[int(ref["idx"])]
                prep = prepare_stage15_grounded_tensors(
                    grounded_examples_by_id[str(g_meta["example_id"])],
                    frontend,
                    tokenizer,
                    embed_layer,
                    device=device,
                    embed_dtype=embed_dtype,
                    max_seq_len=int(tr_cfg["max_seq_len"]),
                    enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
                    train_frontend=train_frontend,
                    pretokenized=g_meta,
                )
            else:
                a_meta = anchor_items[int(ref["idx"])]
                prep = prepare_stage15_anchor_tensors(
                    anchors_by_id[str(a_meta["anchor_id"])],
                    "prefix_latched",
                    real_iq_pool[int(ref["real_page_idx"])],
                    frontend,
                    tokenizer,
                    embed_layer,
                    device=device,
                    embed_dtype=embed_dtype,
                    max_seq_len=int(tr_cfg["max_seq_len"]),
                    enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
                    train_frontend=train_frontend,
                    pretokenized=a_meta,
                )
            compute_and_backward_stage15_example(
                model=model,
                text_backbone=tb,
                lm_head=lm_head,
                arm="prefix_latched",
                prep=prep,
                n_sup_window=int(win["win_sup_tokens"]),
                chunk_size=int(tr_cfg["chunk_size"]),
                do_backward=True,
            )
            toks_done += int(prep["nonpad_tokens"])
    if torch.cuda.is_available():
        torch.cuda.synchronize()
    train_wall = max(time.perf_counter() - t0, 1e-6)
    model.zero_grad(set_to_none=True)
    frontend.zero_grad(set_to_none=True)

    out: dict[str, Any] = {
        "train_frontend": bool(train_frontend),
        "windows_timed": len(windows),
        "tokens_timed": toks_done,
        "train_wall_s": round(train_wall, 4),
        "train_tokens_per_sec": round(float(toks_done) / train_wall, 2),
        "num_lora_params": sum(int(p.numel()) for p in lora_params),
    }
    if not include_eval_workloads:
        return out

    model.eval()
    frontend.eval()
    configure_frontend_trainability(frontend, train_frontend=False)
    max_new_tok = int(ev_cfg.get("max_new_tokens", 96))
    max_seq_len = int(tr_cfg["max_seq_len"])
    enable_thinking = bool(tr_cfg.get("enable_thinking", False))

    if primary_suites is None:
        p_gen = max(20, ((int(num_primary_gen_pairs) + 19) // 20) * 20)
        ev_suites = generate_m3b_curve_panels(
            pairs_per_family=p_gen,
            seed=int(ev_cfg.get("curve_seed", 152100)),
        )
    else:
        ev_suites = primary_suites

    min_avail_pairs = min(len(ev_suites[f].pairs) for f in STAGE14B_PRIMARY_FAMILIES)
    n_pg_pairs = max(1, min(int(num_primary_gen_pairs), min_avail_pairs))
    n_ebq_pairs = max(1, min(int(num_ebq_pairs_per_family), min_avail_pairs))

    with torch.inference_mode():
        gen_pairs = select_ebq_per_family_subset(ev_suites, pairs_per_family=n_pg_pairs)
        gen_exs = [m for p in gen_pairs for m in (p.member_0, p.member_1)]
        if torch.cuda.is_available():
            torch.cuda.synchronize()
        t_pg = time.perf_counter()
        greedy_decode_examples_batched(
            frontend,
            tb,
            lm_head,
            embed_layer,
            tokenizer,
            gen_exs,
            device=device,
            embed_dtype=embed_dtype,
            batch_size=1,
            max_new_tokens=max_new_tok,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            equal_length_buckets=True,
            gate_mode="prefix_latched",
        )
        if torch.cuda.is_available():
            torch.cuda.synchronize()
        pg_wall = max(time.perf_counter() - t_pg, 1e-6)

        if torch.cuda.is_available():
            torch.cuda.synchronize()
        t_ebq = time.perf_counter()
        ebq_res = run_ebq_4cell_and_gap_probe(
            frontend=frontend,
            model=model,
            tokenizer=tokenizer,
            primary_suites=ev_suites,
            device=device,
            embed_dtype=embed_dtype,
            text_backbone=tb,
            pairs_per_family=n_ebq_pairs,
            gap_tokens=ebq_gap_tokens,
            max_new_tokens=max_new_tok,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
        )
        if torch.cuda.is_available():
            torch.cuda.synchronize()
        ebq_wall = max(time.perf_counter() - t_ebq, 1e-6)

        anc_sample = list(anchors_by_id.values())[: max(1, int(num_retention_examples))]
        ret_panel = build_sealed_engineering_panel(
            ev_suites,
            anc_sample,
            real_iq_pool[0],
            examples_per_bucket=1,
            retention_examples=len(anc_sample),
        )
        if torch.cuda.is_available():
            torch.cuda.synchronize()
        t_rc = time.perf_counter()
        _decode_clean_examples_batched(
            tb,
            lm_head,
            embed_layer,
            tokenizer,
            ret_panel["retention_clean"],
            device=device,
            embed_dtype=embed_dtype,
            batch_size=1,
            max_new_tokens=max_new_tok,
            enable_thinking=enable_thinking,
            equal_length_buckets=True,
            gate_mode="prefix_latched",
        )
        if torch.cuda.is_available():
            torch.cuda.synchronize()
        ret_clean_wall = max(time.perf_counter() - t_rc, 1e-6)

        if torch.cuda.is_available():
            torch.cuda.synchronize()
        t_ra = time.perf_counter()
        greedy_decode_examples_batched(
            frontend,
            tb,
            lm_head,
            embed_layer,
            tokenizer,
            ret_panel["retention_attached"],
            device=device,
            embed_dtype=embed_dtype,
            batch_size=1,
            max_new_tokens=max_new_tok,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            equal_length_buckets=True,
            gate_mode="prefix_latched",
        )
        if torch.cuda.is_available():
            torch.cuda.synchronize()
        ret_att_wall = max(time.perf_counter() - t_ra, 1e-6)

    configure_frontend_trainability(frontend, train_frontend=train_frontend)
    out.update(
        {
            "primary_gen_examples": len(gen_exs),
            "primary_gen_wall_s": round(pg_wall, 4),
            "primary_gen_examples_per_sec": round(float(len(gen_exs)) / pg_wall, 2),
            "ebq_b1_num_pairs": int(ebq_res["num_pairs"]),
            "ebq_b1_wall_s": round(ebq_wall, 4),
            "retention_clean_examples": len(ret_panel["retention_clean"]),
            "retention_clean_wall_s": round(ret_clean_wall, 4),
            "retention_attached_examples": len(ret_panel["retention_attached"]),
            "retention_attached_wall_s": round(ret_att_wall, 4),
        }
    )
    return out


def run_eval_b_gt_1_parity_cli(
    *,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    real_iq_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    candidate_batch_size: int = 8,
    gate_mode: GateMode = "frozen",
    output_json: Path | str | None = None,
) -> dict[str, Any]:
    """M3B.1d CLI entrypoint: run B>1 vs B=1 engineering-panel parity check on GPU."""
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    embed_dtype = torch.bfloat16 if dev.type == "cuda" else torch.float32
    frontend, _ = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(cfg["stage14b_checkpoint"]["expected_sha256"]),
        device=dev,
        freeze_all=True,
    )
    lora_cfg = cfg["lora"]
    model, tokenizer, _ = _load_qwen35_with_gated_lora(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=dev,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
        drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
        seed=int(cfg["pilot"]["seed"]),
    )
    tr_cfg = cfg["training"]
    ev_cfg = cfg["eval"]
    bsz_cand = max(1, int(candidate_batch_size))
    ret_n = max(8, bsz_cand)
    pairs_per_fam = max(40, ((bsz_cand + 3) // 4) * 10)
    suites = generate_m3b_curve_panels(pairs_per_family=pairs_per_fam, seed=int(ev_cfg.get("curve_seed", 152100)))
    anchors = generate_m3b_anchor_candidates(
        num_candidates=max(32, 2 * ret_n),
        seed=int(tr_cfg.get("anchor_seed", 15002)),
    )
    real_pool, _ = build_train_real_iq_pool(
        tr_cfg["real_iq_train_assets"],
        local_real_dir=real_iq_dir,
        cache_dir=public_cache_dir,
        max_pages_per_asset=8,
        min_pages=4,
        allow_remote_fetch=True,
    )
    panel = build_sealed_engineering_panel(
        suites,
        anchors,
        real_pool[0],
        examples_per_bucket=max(2, (bsz_cand + 1) // 2),
        retention_examples=ret_n,
    )
    res = verify_engineering_panel_batch_parity(
        frontend=frontend,
        text_backbone=model.model.language_model,
        lm_head=model.lm_head,
        embed_layer=model.get_input_embeddings(),
        tokenizer=tokenizer,
        panel=panel,
        device=dev,
        embed_dtype=embed_dtype,
        candidate_batch_size=int(candidate_batch_size),
        max_new_tokens=int(ev_cfg.get("max_new_tokens", 96)),
        enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        gate_mode=gate_mode,
    )
    if output_json is not None:
        p_out = Path(output_json).resolve()
        p_out.parent.mkdir(parents=True, exist_ok=True)
        p_out.write_text(sanitize_for_hygiene(json.dumps(res, indent=2)), encoding="utf-8")
    return res


def evaluate_paired_suites_b1_rows(
    *,
    frontend: ReversibleIQFrontend,
    model: torch.nn.Module,
    tokenizer: Any,
    suites: Mapping[str, PrimaryDevSuite],
    gate_mode: GateMode,
    device: torch.device,
    embed_dtype: torch.dtype = torch.bfloat16,
    text_backbone: torch.nn.Module | None = None,
    batch_size: int = 1,
    equal_length_buckets: bool = True,
    max_new_tokens: int = 96,
    max_seq_len: int = 1024,
    enable_thinking: bool = False,
    include_swaps: bool = True,
) -> dict[str, dict[str, list[dict[str, Any]]]]:
    """Evaluate PrimaryDevSuite(s) with exact-length bucketing (default B=1 authoritative)."""
    tb = text_backbone if text_backbone is not None else model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()
    eff_bsz = max(1, int(batch_size))
    eff_eq = bool(equal_length_buckets)
    model.eval()
    frontend.eval()

    intact_rows_by_family: dict[str, list[dict[str, Any]]] = {}
    swap_rows_by_family: dict[str, list[dict[str, Any]]] = {}

    for fam, suite in suites.items():
        flat_intact = [m for p in suite.pairs for m in (p.member_0, p.member_1)]
        preds_i, dets_i = greedy_decode_examples_batched(
            frontend,
            tb,
            lm_head,
            embed_layer,
            tokenizer,
            flat_intact,
            device=device,
            embed_dtype=embed_dtype,
            batch_size=eff_bsz,
            max_new_tokens=max_new_tokens,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            equal_length_buckets=eff_eq,
            gate_mode=gate_mode,
            return_details=True,
        )
        i_rows: list[dict[str, Any]] = []
        for p_idx, pair in enumerate(suite.pairs):
            for m_idx, mem in ((0, pair.member_0), (1, pair.member_1)):
                k = 2 * p_idx + m_idx
                sc = score_structured_v1_example(
                    preds_i[k],
                    targets=mem.targets,
                    fs_hz=mem.metadata[0].sample_rate_hz,
                    window_total_samples=mem.window_total_samples,
                )
                i_rows.append(
                    {
                        "pair_id": pair.pair_id,
                        "example_id": mem.example_id,
                        "family": fam,
                        "member_index": m_idx,
                        "is_swap": False,
                        "raw_output": preds_i[k],
                        "termination_reason": dets_i[k].get("termination_reason", "unknown"),
                        "parsed_ok": bool(sc["parsed_ok"]),
                        "correct": bool(sc["correct"]),
                    }
                )
        intact_rows_by_family[fam] = i_rows

        if include_swaps:
            flat_sw = [m for sw in suite.swapped_pairs for m in (sw.member_0, sw.member_1)]
            preds_s, dets_s = greedy_decode_examples_batched(
                frontend,
                tb,
                lm_head,
                embed_layer,
                tokenizer,
                flat_sw,
                device=device,
                embed_dtype=embed_dtype,
                batch_size=eff_bsz,
                max_new_tokens=max_new_tokens,
                max_seq_len=max_seq_len,
                enable_thinking=enable_thinking,
                equal_length_buckets=eff_eq,
                gate_mode=gate_mode,
                return_details=True,
            )
            s_rows: list[dict[str, Any]] = []
            for p_idx, sw_pair in enumerate(suite.swapped_pairs):
                for m_idx, mem in ((0, sw_pair.member_0), (1, sw_pair.member_1)):
                    k = 2 * p_idx + m_idx
                    sc = score_structured_v1_example(
                        preds_s[k],
                        targets=mem.targets,
                        fs_hz=mem.metadata[0].sample_rate_hz,
                        window_total_samples=mem.window_total_samples,
                    )
                    s_rows.append(
                        {
                            "pair_id": sw_pair.pair_id,
                            "example_id": mem.example_id,
                            "family": fam,
                            "member_index": m_idx,
                            "is_swap": True,
                            "donor_example_id": mem.donor_example_id,
                            "donor_pair_id": sw_pair.donor_pair_id,
                            "raw_output": preds_s[k],
                            "termination_reason": dets_s[k].get("termination_reason", "unknown"),
                            "parsed_ok": bool(sc["parsed_ok"]),
                            "correct": bool(sc["correct"]),
                        }
                    )
            swap_rows_by_family[fam] = s_rows

    return {
        "intact_rows_by_family": intact_rows_by_family,
        "swap_rows_by_family": swap_rows_by_family,
    }


def _write_sanitized_json(path: Path | str, payload: Any) -> Path:
    out_p = Path(path)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    clean_text = sanitize_for_hygiene(json.dumps(payload, indent=2, allow_nan=False))
    json.loads(clean_text)
    out_p.write_text(clean_text + "\n", encoding="utf-8")
    return out_p


def _resolve_and_load_or_create_shared_lora_init(
    *,
    model: torch.nn.Module,
    ckpt_dir: Path,
    cfg: Mapping[str, Any],
    device: torch.device,
    shared_lora_init_path: Path | str | None = None,
) -> tuple[Path, dict[str, Any]]:
    lora_cfg = cfg["lora"]
    seed = int(cfg["pilot"]["seed"])
    pre_init_cfg = cfg.get("pretrain_artifacts", {}).get("shared_lora_init", {})
    default_fname = str(pre_init_cfg.get("filename", "stage15_pilot_v2_shared_init.pt"))
    if shared_lora_init_path is not None and str(shared_lora_init_path).strip():
        resolved_path = Path(shared_lora_init_path).resolve()
    else:
        primary_p = ckpt_dir / default_fname
        alt_p = ckpt_dir / f"stage15_shared_lora_init_s{seed}.pt"
        resolved_path = primary_p if primary_p.is_file() else (alt_p if alt_p.is_file() else primary_p)

    if resolved_path.is_file():
        full_scale_hashes = (
            int(lora_cfg.get("expected_trainable_params", 0)) == 60_948_480
            and seed == 15002
            and int(pre_init_cfg.get("seed", -1)) == 15002
        )
        exp_file_sha = (
            str(pre_init_cfg["file_sha256"])
            if (full_scale_hashes and pre_init_cfg.get("file_sha256") and resolved_path.name == default_fname)
            else None
        )
        exp_state_sha = (
            str(pre_init_cfg["lora_state_sha256"])
            if (full_scale_hashes and pre_init_cfg.get("lora_state_sha256"))
            else None
        )
        loaded_info = load_shared_lora_init(
            model,
            resolved_path,
            device=device,
            expected_seed=seed,
            expected_file_sha256=exp_file_sha,
            expected_state_sha256=exp_state_sha,
        )
        if not isinstance(loaded_info, Mapping):
            loaded_info = {
                "path": str(resolved_path),
                "filename": resolved_path.name,
                "seed": seed,
                "lora_state_sha256": exp_state_sha or "",
            }
        return resolved_path, dict(loaded_info)

    saved_info = save_shared_lora_init(
        model,
        resolved_path,
        seed=seed,
        lora_cfg=lora_cfg,
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
    )
    return resolved_path, saved_info


def _resolve_pilot_stream_manifest_path(
    *,
    ckpt_dir: Path,
    cfg: Mapping[str, Any],
    stream_manifest_path: Path | str | None = None,
) -> tuple[Path, str | None]:
    tr_cfg = cfg["training"]
    seed = int(cfg["pilot"]["seed"])
    pilot_m_cfg = cfg.get("pretrain_artifacts", {}).get("pilot_stream_manifest", {})
    default_fname = str(pilot_m_cfg.get("filename", "m3b_pretokenized_stream_manifest.pt"))
    resolved_p = (
        Path(stream_manifest_path).resolve()
        if (stream_manifest_path is not None and str(stream_manifest_path).strip())
        else (ckpt_dir / default_fname)
    )
    target_g = int(tr_cfg.get("max_grounded_student_tokens", 1_125_000))
    exp_sha = (
        str(pilot_m_cfg["manifest_sha256"])
        if (resolved_p.is_file() and target_g == 1_125_000 and seed == 15002 and pilot_m_cfg.get("manifest_sha256"))
        else None
    )
    return resolved_p, exp_sha


def run_stage15_pilot_v2_pipeline(
    *,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    output_dir: Path | str,
    checkpoint_dir: Path | str,
    real_iq_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    max_wall_s: float | None = None,
    device: torch.device | str | None = None,
    shared_lora_init_path: Path | str | None = None,
    stream_manifest_path: Path | str | None = None,
    bridge_manifest_path: Path | str | None = None,
    save_every_updates: int | None = None,
) -> dict[str, Any]:
    """Execute full M3B Pilot v2 (Arm A vs Arm B, 750k->1.5M curve, 4-cell EBQ + 0/32/96 gap, qual, bridge)."""
    if device is None:
        if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
            raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 15 Pilot v2")
        resolved_device = torch.device("cuda")
        embed_dtype = torch.bfloat16
    else:
        resolved_device = torch.device(device)
        if resolved_device.type == "cuda":
            if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
                raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 15 Pilot v2")
            embed_dtype = torch.bfloat16
        else:
            embed_dtype = torch.float32

    t_pipeline = time.perf_counter()
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    if cfg.get("schema") != "stage15_pilot_config_v2":
        raise ValueError(f"Expected stage15_pilot_config_v2, got {cfg.get('schema')!r}")

    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_dir = Path(checkpoint_dir).resolve()
    ckpt_dir.mkdir(parents=True, exist_ok=True)

    device = resolved_device
    s14b_cfg = cfg["stage14b_checkpoint"]
    lora_cfg = cfg["lora"]
    tr_cfg = cfg["training"]
    ev_cfg = cfg["eval"]
    pilot_cfg = cfg["pilot"]
    gates_cfg = cfg["pilot_gates"]
    seed = int(pilot_cfg["seed"])

    # 1. Shared model load + seeded shared LoRA init resolution (load+verify if present, else serialize)
    model, tokenizer, lora_audit = _load_qwen35_with_gated_lora(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=device,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
        drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
        seed=seed,
    )
    shared_init_path, shared_init_info = _resolve_and_load_or_create_shared_lora_init(
        model=model,
        ckpt_dir=ckpt_dir,
        cfg=cfg,
        device=device,
        shared_lora_init_path=shared_lora_init_path,
    )

    frontend, fe_info = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=device,
        freeze_all=True,
    )
    fe_pow = ReversibleIQFrontend(
        hidden_size=int(fe_info["hidden_size"]),
        beta_init=1.0,
        learn_beta=True,
        ablation_mode="power_only",
        seed=14001,
    ).to(device=device)
    fe_pow.load_state_dict(frontend.state_dict(), strict=True)
    fe_pow.eval()

    # 2. Build disjoint train, curve, qual, and continuous-angle suites + pretokenized 1.5M stream
    train_pairs = generate_m3b_train_twins(
        num_pairs=int(tr_cfg.get("train_twin_pairs", 4500)),
        family_weights=tr_cfg.get("family_mix", M3B_TRAIN_FAMILY_MIX),
        seed=int(tr_cfg.get("train_seed", seed)),
        split="train",
        group_tag=str(tr_cfg.get("train_group_tag", "m3b_pilot")),
        c5_power_check_frontend=fe_pow,
    )
    grounded_exs = flatten_m3b_twin_pairs(train_pairs, shuffle_pairs=True, seed=seed)
    anchors = generate_m3b_anchor_candidates(
        num_candidates=int(tr_cfg.get("anchor_candidates_num", 4500)),
        seed=int(tr_cfg.get("anchor_seed", seed)),
        split="train",
        group_tag="m3b_anchor",
    )
    real_iq_pool, real_pool_audit = build_train_real_iq_pool(
        tr_cfg["real_iq_train_assets"],
        local_real_dir=real_iq_dir,
        cache_dir=public_cache_dir,
        max_pages_per_asset=int(tr_cfg.get("max_real_pages_per_asset", 128)),
        min_pages=128,
        allow_remote_fetch=True,
    )
    resolved_stream_p, exp_stream_sha = _resolve_pilot_stream_manifest_path(
        ckpt_dir=ckpt_dir,
        cfg=cfg,
        stream_manifest_path=stream_manifest_path,
    )
    stream_manifest = build_or_load_m3b_pretokenized_stream(
        grounded_examples=grounded_exs,
        anchors=anchors,
        real_iq_pool=real_iq_pool,
        tokenizer=tokenizer,
        arm="prefix_latched",
        target_grounded_tokens=int(tr_cfg.get("max_grounded_student_tokens", 1_125_000)),
        target_anchor_tokens=int(tr_cfg.get("max_anchor_student_tokens", 375_000)),
        grad_accum_target_tokens=int(tr_cfg["grad_accum_target_tokens"]),
        max_seq_len=int(tr_cfg["max_seq_len"]),
        enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        anchor_attach_seed=seed,
        manifest_path=resolved_stream_p,
        expected_manifest_sha256=exp_stream_sha,
        load_if_exists=True,
    )

    curve_suites = generate_m3b_curve_panels(
        pairs_per_family=int(ev_cfg.get("curve_pairs_per_family", 200)),
        seed=int(ev_cfg.get("curve_seed", 152100)),
        c5_power_check_frontend=fe_pow,
    )
    qual_suites = generate_m3b_qual_panels(
        bridge=False,
        pairs_per_family=int(ev_cfg.get("qual_pairs_per_family", 500)),
        seed=int(ev_cfg.get("qual_seed", 152200)),
        c5_power_check_frontend=fe_pow,
    )
    cont_diag_suite = generate_continuous_angle_diag_suite(
        num_pairs=int(ev_cfg.get("continuous_angle_diag_pairs", 200)),
        seed=int(ev_cfg.get("cont_angle_seed", 152400)),
        c5_power_check_frontend=fe_pow,
    )
    leak_audit = verify_multi_split_zero_leakage(
        {
            "train": grounded_exs,
            "curve": [m for s in curve_suites.values() for p in s.pairs for m in (p.member_0, p.member_1)],
            "qual": [m for s in qual_suites.values() for p in s.pairs for m in (p.member_0, p.member_1)],
            "continuous_angle_diag": [m for p in cont_diag_suite.pairs for m in (p.member_0, p.member_1)],
        }
    )
    if not leak_audit["passed"]:
        raise RuntimeError(f"M3B multi-split zero-leakage check failed: {leak_audit}")

    # 3. Frozen 14B baseline on curve & continuous-angle diagnostic
    curve_bsz, curve_eq, _ = resolve_non_ebq_curve_eval_batch_strategy(cfg)
    frz14b_curve = evaluate_paired_suites_b1_rows(
        frontend=frontend,
        model=model,
        tokenizer=tokenizer,
        suites=curve_suites,
        gate_mode="frozen",
        device=device,
        embed_dtype=embed_dtype,
        batch_size=curve_bsz,
        equal_length_buckets=curve_eq,
        max_new_tokens=int(ev_cfg.get("max_new_tokens", 96)),
        max_seq_len=int(tr_cfg["max_seq_len"]),
        enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        include_swaps=False,
    )["intact_rows_by_family"]
    frz14b_cont_diag = evaluate_paired_suites_b1_rows(
        frontend=frontend,
        model=model,
        tokenizer=tokenizer,
        suites={"c5_relative_phase": cont_diag_suite},
        gate_mode="frozen",
        device=device,
        embed_dtype=embed_dtype,
        batch_size=curve_bsz,
        equal_length_buckets=curve_eq,
        max_new_tokens=int(ev_cfg.get("max_new_tokens", 96)),
        max_seq_len=int(tr_cfg["max_seq_len"]),
        enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        include_swaps=False,
    )["intact_rows_by_family"]["c5_relative_phase"]

    grounded_by_id = {ex.example_id: ex for ex in grounded_exs}
    anchors_by_id = {str(a["anchor_id"]): a for a in anchors}
    phase1_doses = [d for d in tr_cfg["checkpoints_at_tokens"] if int(d) <= int(tr_cfg["target_student_tokens"])]
    phase2_doses = [d for d in tr_cfg["checkpoints_at_tokens"] if int(d) > int(tr_cfg["target_student_tokens"])]

    def _run_and_eval_arm(
        arm_tag: str,
        train_fe: bool,
        stop_tok: int,
        resume_ckpt: Path | str | None = None,
    ) -> tuple[dict[str, Any], dict[int, dict[str, Any]], dict[int, dict[str, Any]]]:
        fe_arm, _ = load_stage14b_frontend_checkpoint(
            stage14b_checkpoint,
            expected_sha256=str(s14b_cfg["expected_sha256"]),
            device=device,
            freeze_all=not train_fe,
        )
        load_shared_lora_init(
            model,
            shared_init_path,
            device=device,
            expected_seed=seed,
            expected_state_sha256=shared_init_info["lora_state_sha256"],
        )
        tr_sum = train_stage15_m3b_arm(
            arm="prefix_latched",
            arm_tag=arm_tag,
            seed=seed,
            train_frontend=train_fe,
            model=model,
            tokenizer=tokenizer,
            frontend=fe_arm,
            stream_manifest=stream_manifest,
            grounded_examples_by_id=grounded_by_id,
            anchors_by_id=anchors_by_id,
            real_iq_pool=real_iq_pool,
            cfg=cfg,
            checkpoint_dir=ckpt_dir,
            device=device,
            embed_dtype=embed_dtype,
            stop_at_tokens=stop_tok,
            checkpoints_at_tokens=tr_cfg["checkpoints_at_tokens"],
            resume_checkpoint_path=resume_ckpt,
            max_wall_s=max_wall_s,
            t_pipeline_start=t_pipeline,
            save_every_updates=save_every_updates,
        )
        scores_by_dose: dict[int, dict[str, Any]] = {}
        ebq_by_dose: dict[int, dict[str, Any]] = {}
        for c_meta in tr_sum["checkpoints_saved"]:
            d_tok = int(c_meta["dose_tokens"])
            c_path = Path(c_meta["path"])
            pay = torch.load(c_path, map_location="cpu", weights_only=False)
            fe_arm.load_state_dict({k: v.to(device=device, dtype=fe_arm.state_dict()[k].dtype) for k, v in pay["frontend_state_dict"].items()})
            model.load_state_dict({k: v.to(device=device, dtype=model.state_dict()[k].dtype) for k, v in pay["lora_state_dict"].items()}, strict=False)
            ev_rows = evaluate_paired_suites_b1_rows(
                frontend=fe_arm,
                model=model,
                tokenizer=tokenizer,
                suites=curve_suites,
                gate_mode="prefix_latched",
                device=device,
                embed_dtype=embed_dtype,
                batch_size=curve_bsz,
                equal_length_buckets=curve_eq,
                max_new_tokens=int(ev_cfg.get("max_new_tokens", 96)),
                max_seq_len=int(tr_cfg["max_seq_len"]),
                enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
                include_swaps=True,
            )
            frz_cur = (
                evaluate_paired_suites_b1_rows(
                    frontend=fe_arm,
                    model=model,
                    tokenizer=tokenizer,
                    suites=curve_suites,
                    gate_mode="frozen",
                    device=device,
                    embed_dtype=embed_dtype,
                    batch_size=curve_bsz,
                    equal_length_buckets=curve_eq,
                    max_new_tokens=int(ev_cfg.get("max_new_tokens", 96)),
                    max_seq_len=int(tr_cfg["max_seq_len"]),
                    enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
                    include_swaps=False,
                )["intact_rows_by_family"]
                if train_fe
                else None
            )
            fam_sc = {
                fam: strict_score_paired_suite(
                    curve_suites[fam],
                    intact_rows=ev_rows["intact_rows_by_family"][fam],
                    swap_rows=ev_rows["swap_rows_by_family"][fam],
                    frozen_14b_rows=frz14b_curve[fam],
                    frozen_b_current_rows=frz_cur[fam] if frz_cur is not None else None,
                    require_frozen_b_current=train_fe,
                )
                for fam in STAGE14B_PRIMARY_FAMILIES
            }
            scores_by_dose[d_tok] = fam_sc
            ebq_by_dose[d_tok] = run_ebq_4cell_and_gap_probe(
                frontend=fe_arm,
                model=model,
                tokenizer=tokenizer,
                primary_suites=curve_suites,
                device=device,
                embed_dtype=embed_dtype,
                pairs_per_family=int(ev_cfg.get("ebq_pairs_per_family", 40)),
                gap_tokens=ev_cfg.get("ebq_gap_tokens", [0, 32, 96]),
                max_new_tokens=int(ev_cfg.get("max_new_tokens", 96)),
                max_seq_len=int(tr_cfg["max_seq_len"]),
                enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
            )
        del fe_arm
        return tr_sum, scores_by_dose, ebq_by_dose

    tr_a_1, sc_a_1, ebq_a_1 = _run_and_eval_arm("arm_a", False, int(tr_cfg["target_student_tokens"]))
    tr_b_1, sc_b_1, ebq_b_1 = _run_and_eval_arm("arm_b", True, int(tr_cfg["target_student_tokens"]))

    margins_by_dose: dict[int, dict[str, Any]] = {}
    for d in phase1_doses:
        margins_by_dose[int(d)] = {
            "arm_a": compute_curve_gate_margin(sc_a_1[int(d)], arm_type="arm_a"),
            "arm_b": compute_curve_gate_margin(sc_b_1[int(d)], arm_type="arm_b"),
        }
    sel = select_earliest_curve_pass(margins_by_dose, doses=phase1_doses)
    auto_ext: dict[str, Any] | None = None
    train_summaries: dict[str, Any] = {
        "arm_a": {"phase1": tr_a_1},
        "arm_b": {"phase1": tr_b_1},
    }
    all_scores = {"arm_a": dict(sc_a_1), "arm_b": dict(sc_b_1)}
    all_ebq = {"arm_a": dict(ebq_a_1), "arm_b": dict(ebq_b_1)}

    if not sel["found_pass"] and phase2_doses and 500_000 in sc_a_1 and 750_000 in sc_a_1:
        auto_ext = evaluate_auto_extend_500k_to_750k(
            arm_scores_500k={"arm_a": sc_a_1[500_000], "arm_b": sc_b_1[500_000]},
            arm_scores_750k={"arm_a": sc_a_1[750_000], "arm_b": sc_b_1[750_000]},
            min_delta_pp=float(gates_cfg.get("auto_extend_min_delta_pp", 0.05)),
            n_boot=int(gates_cfg.get("auto_extend_bootstrap_draws", 20000)),
            alpha=float(gates_cfg.get("auto_extend_bootstrap_alpha", 0.10)),
        )
        if auto_ext["should_extend_to_1_5m"]:
            ckpt_a_750 = tr_a_1["checkpoints_saved"][-1]["path"]
            ckpt_b_750 = tr_b_1["checkpoints_saved"][-1]["path"]
            tr_a_2, sc_a_2, ebq_a_2 = _run_and_eval_arm("arm_a", False, int(tr_cfg["max_target_student_tokens"]), ckpt_a_750)
            tr_b_2, sc_b_2, ebq_b_2 = _run_and_eval_arm("arm_b", True, int(tr_cfg["max_target_student_tokens"]), ckpt_b_750)
            train_summaries["arm_a"]["phase2"] = tr_a_2
            train_summaries["arm_b"]["phase2"] = tr_b_2
            all_scores["arm_a"].update(sc_a_2)
            all_scores["arm_b"].update(sc_b_2)
            all_ebq["arm_a"].update(ebq_a_2)
            all_ebq["arm_b"].update(ebq_b_2)
            for d in phase2_doses:
                margins_by_dose[int(d)] = {
                    "arm_a": compute_curve_gate_margin(all_scores["arm_a"][int(d)], arm_type="arm_a"),
                    "arm_b": compute_curve_gate_margin(all_scores["arm_b"][int(d)], arm_type="arm_b"),
                }
            sel = select_earliest_curve_pass(margins_by_dose, doses=phase1_doses + phase2_doses)

    opened_panels: set[str] = set()
    qual_result: dict[str, Any] | None = None
    bridge_result: dict[str, Any] | None = None
    reload_inv: dict[str, Any]
    cont_diag_result: dict[str, Any] | None = None

    def _eval_cont_diag(
        fe_eval: ReversibleIQFrontend, arm_name: str, eval_model: torch.nn.Module
    ) -> dict[str, Any]:
        cd_rows = evaluate_paired_suites_b1_rows(
            frontend=fe_eval,
            model=eval_model,
            tokenizer=tokenizer,
            suites={"c5_relative_phase": cont_diag_suite},
            gate_mode="prefix_latched",
            device=device,
            embed_dtype=embed_dtype,
            batch_size=curve_bsz,
            equal_length_buckets=curve_eq,
            max_new_tokens=int(ev_cfg.get("max_new_tokens", 96)),
            max_seq_len=int(tr_cfg["max_seq_len"]),
            enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
            include_swaps=True,
        )
        frz_cur_cd = (
            evaluate_paired_suites_b1_rows(
                frontend=fe_eval,
                model=eval_model,
                tokenizer=tokenizer,
                suites={"c5_relative_phase": cont_diag_suite},
                gate_mode="frozen",
                device=device,
                embed_dtype=embed_dtype,
                batch_size=curve_bsz,
                equal_length_buckets=curve_eq,
                max_new_tokens=int(ev_cfg.get("max_new_tokens", 96)),
                max_seq_len=int(tr_cfg["max_seq_len"]),
                enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
                include_swaps=False,
            )["intact_rows_by_family"]["c5_relative_phase"]
            if arm_name == "arm_b"
            else None
        )
        sc_cd = strict_score_paired_suite(
            cont_diag_suite,
            intact_rows=cd_rows["intact_rows_by_family"]["c5_relative_phase"],
            swap_rows=cd_rows["swap_rows_by_family"]["c5_relative_phase"],
            frozen_14b_rows=frz14b_cont_diag,
            frozen_b_current_rows=frz_cur_cd,
            require_frozen_b_current=(arm_name == "arm_b"),
        )
        c5_cd = verify_c5_checkpoint_collision_separation(
            fe_eval,
            cont_diag_suite,
            batch_size=int(ev_cfg.get("c5_batch_size", 16)),
        )
        return {
            "arm": arm_name,
            "split": cont_diag_suite.split,
            "num_pairs": len(cont_diag_suite.pairs),
            "scores": sc_cd,
            "c5_collision_separation": c5_cd,
        }

    if sel["found_pass"]:
        win_arm = str(sel["selected_arm"])
        t_star = int(sel["selected_dose_tokens"])
        win_ckpt = ckpt_dir / f"stage15_m3b_{win_arm}_s{seed}_tok{t_star}.pt"
        fe_win, _ = load_stage14b_frontend_checkpoint(
            stage14b_checkpoint,
            expected_sha256=str(s14b_cfg["expected_sha256"]),
            device=device,
            freeze_all=(win_arm == "arm_a"),
        )
        _, reload_inv_raw = resume_and_reverify_stage15_checkpoint(
            model=model,
            frontend=fe_win,
            tokenizer=tokenizer,
            checkpoint_path=win_ckpt,
            c5_suite=qual_suites["c5_relative_phase"],
            expected_arm="prefix_latched",
            expected_seed=seed,
            device=device,
            embed_dtype=embed_dtype,
            num_stress_pages=int(ev_cfg.get("reversibility_stress_pages", 1000)),
            num_weak_cases=int(ev_cfg.get("reversibility_weak_cases", 200)),
            c5_batch_size=int(ev_cfg.get("c5_batch_size", 16)),
        )
        reload_inv = {
            **reload_inv_raw,
            "selection_status": "selected_checkpoint_verified",
            "verified_arm": win_arm,
            "verified_dose_tokens": t_star,
        }
        cont_diag_result = _eval_cont_diag(fe_win, win_arm, model)
        ev_max_new = int(ev_cfg.get("max_new_tokens", 96))
        ev_max_seq = int(tr_cfg["max_seq_len"])
        ev_think = bool(tr_cfg.get("enable_thinking", False))
        frz14b_qual = evaluate_paired_suites_b1_rows(
            frontend=frontend,
            model=model,
            tokenizer=tokenizer,
            suites=qual_suites,
            gate_mode="frozen",
            device=device,
            embed_dtype=embed_dtype,
            batch_size=1,
            equal_length_buckets=True,
            max_new_tokens=ev_max_new,
            max_seq_len=ev_max_seq,
            enable_thinking=ev_think,
            include_swaps=False,
        )["intact_rows_by_family"]
        win_qual_rows = evaluate_paired_suites_b1_rows(
            frontend=fe_win,
            model=model,
            tokenizer=tokenizer,
            suites=qual_suites,
            gate_mode="prefix_latched",
            device=device,
            embed_dtype=embed_dtype,
            batch_size=1,
            equal_length_buckets=True,
            max_new_tokens=ev_max_new,
            max_seq_len=ev_max_seq,
            enable_thinking=ev_think,
            include_swaps=True,
        )
        frz_cur_qual = (
            evaluate_paired_suites_b1_rows(
                frontend=fe_win,
                model=model,
                tokenizer=tokenizer,
                suites=qual_suites,
                gate_mode="frozen",
                device=device,
                embed_dtype=embed_dtype,
                batch_size=1,
                equal_length_buckets=True,
                max_new_tokens=ev_max_new,
                max_seq_len=ev_max_seq,
                enable_thinking=ev_think,
                include_swaps=False,
            )["intact_rows_by_family"]
            if win_arm == "arm_b"
            else None
        )
        qual_result = evaluate_one_shot_qualification(
            qual_suites,
            intact_rows_by_family=win_qual_rows["intact_rows_by_family"],
            swap_rows_by_family=win_qual_rows["swap_rows_by_family"],
            frozen_14b_rows_by_family=frz14b_qual,
            frozen_b_current_rows_by_family=frz_cur_qual,
            require_frozen_b_current=(win_arm == "arm_b"),
            both_correct_min_count=int(gates_cfg.get("qual_both_correct_min_count", 350)),
            lead_min_count=int(gates_cfg.get("qual_lead_min_count", 75)),
            panel_id="qual",
            opened_panels_guard=opened_panels,
        )
        if qual_result["passed"] and win_arm == "arm_b":
            qual_bridge_suites = generate_m3b_qual_panels(
                bridge=True,
                pairs_per_family=int(ev_cfg.get("qual_pairs_per_family", 500)),
                seed=int(ev_cfg.get("qual_bridge_seed", 152300)),
                c5_power_check_frontend=fe_pow,
            )
            frz14b_qb = evaluate_paired_suites_b1_rows(
                frontend=frontend,
                model=model,
                tokenizer=tokenizer,
                suites=qual_bridge_suites,
                gate_mode="frozen",
                device=device,
                embed_dtype=embed_dtype,
                batch_size=1,
                equal_length_buckets=True,
                max_new_tokens=ev_max_new,
                max_seq_len=ev_max_seq,
                enable_thinking=ev_think,
                include_swaps=False,
            )["intact_rows_by_family"]

            def _fresh_model():
                m_f, _, _ = _load_qwen35_with_gated_lora(
                    str(cfg["model_id"]),
                    str(cfg["model_revision"]),
                    device=device,
                    rank=int(lora_cfg["rank"]),
                    alpha=float(lora_cfg["alpha"]),
                    dropout=float(lora_cfg["dropout"]),
                    expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
                    expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
                    drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
                    seed=seed + 500,
                )
                return m_f

            def _eval_bridge_fn(m_br: torch.nn.Module, fe_br: ReversibleIQFrontend, suites_br: Mapping[str, PrimaryDevSuite]):
                adp_r = evaluate_paired_suites_b1_rows(
                    frontend=fe_br, model=m_br, tokenizer=tokenizer, suites=suites_br,
                    gate_mode="prefix_latched", device=device, embed_dtype=embed_dtype,
                    batch_size=1, equal_length_buckets=True,
                    max_new_tokens=ev_max_new, max_seq_len=ev_max_seq, enable_thinking=ev_think,
                    include_swaps=True,
                )
                frz_r = evaluate_paired_suites_b1_rows(
                    frontend=fe_br, model=m_br, tokenizer=tokenizer, suites=suites_br,
                    gate_mode="frozen", device=device, embed_dtype=embed_dtype,
                    batch_size=1, equal_length_buckets=True,
                    max_new_tokens=ev_max_new, max_seq_len=ev_max_seq, enable_thinking=ev_think,
                    include_swaps=False,
                )
                return {**adp_r, "frozen_b_learned_rows_by_family": frz_r["intact_rows_by_family"]}

            # Release outer 4B model, frontend clones, and arm closure before loading bridge model on L4 VRAM
            del model, frontend, fe_pow, _run_and_eval_arm, _eval_cont_diag
            gc.collect()
            if torch.cuda.is_available():
                torch.cuda.empty_cache()

            bridge_result = run_arm_b_transfer_bridge(
                learned_frontend_b=fe_win,
                fresh_model_factory=_fresh_model,
                tokenizer=tokenizer,
                real_iq_pool=real_iq_pool,
                cfg=cfg,
                checkpoint_dir=ckpt_dir,
                device=device,
                t_star_tokens=t_star,
                eval_suite_fn=_eval_bridge_fn,
                frozen_14b_qual_bridge_rows=frz14b_qb,
                embed_dtype=embed_dtype,
                opened_panels_guard=opened_panels,
                qual_bridge_suites=qual_bridge_suites,
                bridge_manifest_path=(
                    bridge_manifest_path
                    if bridge_manifest_path is not None and str(bridge_manifest_path).strip()
                    else None
                ),
                max_wall_s=max_wall_s,
                t_pipeline_start=t_pipeline,
                save_every_updates=save_every_updates,
            )
    else:
        best_cand: tuple[float, int, int, str] | None = None
        for d_k, arm_map in margins_by_dose.items():
            for a_k in ("arm_a", "arm_b"):
                if a_k in arm_map and "worst_margin" in arm_map[a_k]:
                    wm = float(arm_map[a_k]["worst_margin"])
                    cand = (wm, int(d_k), 1 if a_k == "arm_a" else 0, a_k)
                    if best_cand is None or cand[:3] > best_cand[:3]:
                        best_cand = cand
        if best_cand is not None:
            best_arm = best_cand[3]
            best_dose = best_cand[1]
            best_ckpt = ckpt_dir / f"stage15_m3b_{best_arm}_s{seed}_tok{best_dose}.pt"
            if best_ckpt.is_file():
                fe_best, _ = load_stage14b_frontend_checkpoint(
                    stage14b_checkpoint,
                    expected_sha256=str(s14b_cfg["expected_sha256"]),
                    device=device,
                    freeze_all=(best_arm == "arm_a"),
                )
                _, reload_inv_raw = resume_and_reverify_stage15_checkpoint(
                    model=model,
                    frontend=fe_best,
                    tokenizer=tokenizer,
                    checkpoint_path=best_ckpt,
                    c5_suite=curve_suites["c5_relative_phase"],
                    expected_arm="prefix_latched",
                    expected_seed=seed,
                    device=device,
                    embed_dtype=embed_dtype,
                    num_stress_pages=int(ev_cfg.get("reversibility_stress_pages", 1000)),
                    num_weak_cases=int(ev_cfg.get("reversibility_weak_cases", 200)),
                    c5_batch_size=int(ev_cfg.get("c5_batch_size", 16)),
                )
                reload_inv = {
                    **reload_inv_raw,
                    "selection_status": "no_curve_pass_verified_best_checkpoint",
                    "verified_arm": best_arm,
                    "verified_dose_tokens": best_dose,
                }
                cont_diag_result = _eval_cont_diag(fe_best, best_arm, model)
                del fe_best
            else:
                reload_inv = {
                    "passed": False,
                    "selection_status": "no_curve_pass_checkpoint_not_found",
                    "verified_arm": best_arm,
                    "verified_dose_tokens": best_dose,
                    "checkpoint_filename": best_ckpt.name,
                }
                cont_diag_result = {
                    "arm": best_arm,
                    "split": cont_diag_suite.split,
                    "num_pairs": len(cont_diag_suite.pairs),
                    "status": "checkpoint_not_found",
                }
        else:
            reload_inv = {
                "passed": False,
                "selection_status": "no_curve_margins_evaluated",
                "verified_arm": None,
                "verified_dose_tokens": None,
            }

    report: dict[str, Any] = {
        "schema": "stage15_pilot_v2_report_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "shared_lora_init": shared_init_info,
        "stream_manifest_sha256": stream_manifest["manifest_sha256"],
        "stream_accounting": stream_manifest["accounting"],
        "real_pool_audit": real_pool_audit,
        "multi_split_zero_leakage": leak_audit,
        "train_summaries": train_summaries,
        "curve_scores_by_arm_and_dose": all_scores,
        "curve_margins_by_dose": margins_by_dose,
        "ebq_by_arm_and_dose": all_ebq,
        "continuous_angle_diag": cont_diag_result,
        "curve_selection": sel,
        "auto_extend_500k_to_750k": auto_ext,
        "reload_reverification": reload_inv,
        "qualification_result": qual_result,
        "arm_b_transfer_bridge": bridge_result,
        "wall_s": round(time.perf_counter() - t_pipeline, 2),
    }
    report_clean = json.loads(sanitize_for_hygiene(json.dumps(report)))
    (out_dir / "stage15_pilot_v2_report.json").write_text(json.dumps(report_clean, indent=2), encoding="utf-8")
    return report_clean


def _resolve_m3b_device_and_dtype(device: torch.device | str | None) -> tuple[torch.device, torch.dtype]:
    if device is None:
        if not torch.cuda.is_available():
            raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 15 Pilot v2")
        bf16_ok = (
            bool(torch.cuda.is_bf16_supported(including_emulation=False))
            if "including_emulation" in getattr(torch.cuda.is_bf16_supported, "__code__", type("", (), {"co_varnames": ()})).co_varnames
            else bool(torch.cuda.is_bf16_supported())
        )
        dev_name = torch.cuda.get_device_name(0).upper()
        props = torch.cuda.get_device_properties(0)
        if not bf16_ok or props.major < 8 or "T4" in dev_name:
            raise RuntimeError(f"Qualifying native BF16 GPU (SM>=8.0, non-T4) required; got {dev_name}")
        return torch.device("cuda"), torch.bfloat16
    resolved = torch.device(device)
    if resolved.type == "cuda":
        if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
            raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 15 Pilot v2")
        return resolved, torch.bfloat16
    return resolved, torch.float32


def _parse_cli_max_wall_s(raw: str | float | None) -> float | None:
    if raw is None:
        return None
    s = str(raw).strip().lower()
    if s in ("", "none", "null", "inf", "unlimited"):
        return None
    val = float(s)
    if not math.isfinite(val) or val <= 0.0:
        return None
    return val


def _parse_doses_csv(raw: str | Sequence[int]) -> list[int]:
    if isinstance(raw, str):
        parts = [p.strip() for p in raw.split(",") if p.strip()]
        doses = sorted({int(p) for p in parts})
    else:
        doses = sorted({int(d) for d in raw})
    if not doses:
        raise ValueError("Expected at least one dose token target")
    return doses


def _diagnose_curve_failure_from_gap_probe(
    ebq_by_arm_and_dose: Mapping[str, Mapping[int, Mapping[str, Any]]],
    margins_by_dose: Mapping[int, Mapping[str, Mapping[str, Any]]],
) -> dict[str, Any]:
    """Deterministically classify failed curve into 'delay_dependent' vs 'zero_gap_failure'."""
    best_arm: str | None = None
    best_dose: int | None = None
    best_margin: float | None = None
    for d_k, arm_map in sorted(margins_by_dose.items()):
        for a_k in ("arm_a", "arm_b"):
            if a_k in arm_map and "worst_margin" in arm_map[a_k]:
                wm = float(arm_map[a_k]["worst_margin"])
                if best_margin is None or wm > best_margin:
                    best_margin = wm
                    best_arm = a_k
                    best_dose = int(d_k)

    probe_evidence: list[dict[str, Any]] = []
    delay_votes = 0
    for a_k, dose_map in ebq_by_arm_and_dose.items():
        if not dose_map:
            continue
        max_d = max(int(d) for d in dose_map.keys())
        ebq = dose_map[max_d]
        gp = ebq.get("gap_probe", {})
        g0 = gp.get("0", {}).get("cells", {}).get("adapted_write_adapted_read", {})
        g32 = gp.get("32", {}).get("cells", {}).get("adapted_write_adapted_read", {})
        g96 = gp.get("96", {}).get("cells", {}).get("adapted_write_adapted_read", {})
        m0 = float(g0.get("mean_ll_margin", 0.0))
        pos0 = float(g0.get("both_margin_pos_rate", 0.0))
        acc0 = float(ebq.get("adapted_write_adapted_read_both_acc", 0.0))
        d32 = float(g32.get("margin_delta_vs_gap0", 0.0)) if g32 else 0.0
        d96 = float(g96.get("margin_delta_vs_gap0", 0.0)) if g96 else 0.0
        pos96 = float(g96.get("both_margin_pos_rate", pos0)) if g96 else pos0
        useful_zero_gap = (m0 > 0.1) or (pos0 >= 0.60) or (acc0 >= 0.60)
        decayed_with_delay = (min(d32, d96) <= -0.05) or (pos96 <= pos0 - 0.15)
        is_delay_dep = bool(useful_zero_gap and decayed_with_delay)
        if is_delay_dep:
            delay_votes += 1
        probe_evidence.append(
            {
                "arm": a_k,
                "dose_tokens": max_d,
                "gap0_mean_ll_margin": m0,
                "gap0_both_margin_pos_rate": pos0,
                "gap0_ebq_both_acc": acc0,
                "gap32_margin_delta_vs_gap0": d32,
                "gap96_margin_delta_vs_gap0": d96,
                "gap96_both_margin_pos_rate": pos96,
                "useful_zero_gap": useful_zero_gap,
                "decayed_with_delay": decayed_with_delay,
                "indicated_diagnostic": "delay_dependent" if is_delay_dep else "zero_gap_failure",
            }
        )

    diagnosis = "delay_dependent" if delay_votes > 0 else "zero_gap_failure"
    return {
        "diagnosis": diagnosis,
        "best_arm": best_arm,
        "best_dose_tokens": best_dose,
        "best_worst_margin": best_margin,
        "probe_evidence": probe_evidence,
    }


def _eval_cont_diag_for_frontend(
    *,
    fe_eval: Any,
    arm_name: str,
    eval_model: torch.nn.Module,
    tokenizer: Any,
    cont_diag_suite: PrimaryDevSuite,
    frz14b_cont_diag: Sequence[Mapping[str, Any]],
    cfg: Mapping[str, Any],
    device: torch.device,
    embed_dtype: torch.dtype,
    require_frozen_b_current: bool | None = None,
    eval_batch_size: int | None = None,
    equal_length_buckets: bool | None = None,
) -> dict[str, Any]:
    tr_cfg = cfg["training"]
    ev_cfg = cfg["eval"]
    max_new_tokens = int(ev_cfg.get("max_new_tokens", 96))
    max_seq_len = int(tr_cfg["max_seq_len"])
    enable_thinking = bool(tr_cfg.get("enable_thinking", False))
    req_b = (arm_name == "arm_b") if require_frozen_b_current is None else bool(require_frozen_b_current)
    if eval_batch_size is None or equal_length_buckets is None:
        res_bsz, res_eq, _ = resolve_non_ebq_curve_eval_batch_strategy(cfg)
        cd_bsz = res_bsz if eval_batch_size is None else max(1, int(eval_batch_size))
        cd_eq = res_eq if equal_length_buckets is None else bool(equal_length_buckets)
    else:
        cd_bsz = max(1, int(eval_batch_size))
        cd_eq = bool(equal_length_buckets)

    cd_rows = evaluate_paired_suites_b1_rows(
        frontend=fe_eval,
        model=eval_model,
        tokenizer=tokenizer,
        suites={"c5_relative_phase": cont_diag_suite},
        gate_mode="prefix_latched",
        device=device,
        embed_dtype=embed_dtype,
        batch_size=cd_bsz,
        equal_length_buckets=cd_eq,
        max_new_tokens=max_new_tokens,
        max_seq_len=max_seq_len,
        enable_thinking=enable_thinking,
        include_swaps=True,
    )
    frz_cur_cd = (
        evaluate_paired_suites_b1_rows(
            frontend=fe_eval,
            model=eval_model,
            tokenizer=tokenizer,
            suites={"c5_relative_phase": cont_diag_suite},
            gate_mode="frozen",
            device=device,
            embed_dtype=embed_dtype,
            batch_size=cd_bsz,
            equal_length_buckets=cd_eq,
            max_new_tokens=max_new_tokens,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            include_swaps=False,
        )["intact_rows_by_family"]["c5_relative_phase"]
        if req_b
        else None
    )
    sc_cd = strict_score_paired_suite(
        cont_diag_suite,
        intact_rows=cd_rows["intact_rows_by_family"]["c5_relative_phase"],
        swap_rows=cd_rows["swap_rows_by_family"]["c5_relative_phase"],
        frozen_14b_rows=frz14b_cont_diag,
        frozen_b_current_rows=frz_cur_cd,
        require_frozen_b_current=req_b,
    )
    c5_cd = verify_c5_checkpoint_collision_separation(
        fe_eval,
        cont_diag_suite,
        batch_size=int(ev_cfg.get("c5_batch_size", 16)),
    )
    return {
        "arm": arm_name,
        "split": cont_diag_suite.split,
        "num_pairs": len(cont_diag_suite.pairs),
        "scores": sc_cd,
        "c5_collision_separation": c5_cd,
    }


def run_m3b_frozen_baseline(
    *,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    output_dir: Path | str,
    output_json: Path | str | None = None,
    device: torch.device | str | None = None,
) -> dict[str, Any]:
    """M3B sub-action: evaluate frozen Stage 14B baseline on 200-pair curve + cont_diag at B=1."""
    resolved_device, embed_dtype = _resolve_m3b_device_and_dtype(device)
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    s14b_cfg = cfg["stage14b_checkpoint"]
    lora_cfg = cfg["lora"]
    tr_cfg = cfg["training"]
    ev_cfg = cfg["eval"]
    seed = int(cfg["pilot"]["seed"])

    frontend, fe_info = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=resolved_device,
        freeze_all=True,
    )
    fe_pow = ReversibleIQFrontend(
        hidden_size=int(fe_info["hidden_size"]),
        beta_init=1.0,
        learn_beta=True,
        ablation_mode="power_only",
        seed=14001,
    ).to(device=resolved_device)
    fe_pow.load_state_dict(frontend.state_dict(), strict=True)
    fe_pow.eval()

    model, tokenizer, _ = _load_qwen35_with_gated_lora(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=resolved_device,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
        drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
        seed=seed,
    )

    curve_suites = generate_m3b_curve_panels(
        pairs_per_family=int(ev_cfg.get("curve_pairs_per_family", 200)),
        seed=int(ev_cfg.get("curve_seed", 152100)),
        c5_power_check_frontend=fe_pow,
    )
    cont_diag_suite = generate_continuous_angle_diag_suite(
        num_pairs=int(ev_cfg.get("continuous_angle_diag_pairs", 200)),
        seed=int(ev_cfg.get("cont_angle_seed", 152400)),
        c5_power_check_frontend=fe_pow,
    )

    max_new_tokens = int(ev_cfg.get("max_new_tokens", 96))
    max_seq_len = int(tr_cfg["max_seq_len"])
    enable_thinking = bool(tr_cfg.get("enable_thinking", False))
    curve_bsz, curve_eq, curve_strat = resolve_non_ebq_curve_eval_batch_strategy(cfg)
    hw_info = _collect_runtime_hardware_info(resolved_device)

    frz14b_curve = evaluate_paired_suites_b1_rows(
        frontend=frontend,
        model=model,
        tokenizer=tokenizer,
        suites=curve_suites,
        gate_mode="frozen",
        device=resolved_device,
        embed_dtype=embed_dtype,
        batch_size=curve_bsz,
        equal_length_buckets=curve_eq,
        max_new_tokens=max_new_tokens,
        max_seq_len=max_seq_len,
        enable_thinking=enable_thinking,
        include_swaps=False,
    )["intact_rows_by_family"]
    frz14b_cont_diag = evaluate_paired_suites_b1_rows(
        frontend=frontend,
        model=model,
        tokenizer=tokenizer,
        suites={"c5_relative_phase": cont_diag_suite},
        gate_mode="frozen",
        device=resolved_device,
        embed_dtype=embed_dtype,
        batch_size=curve_bsz,
        equal_length_buckets=curve_eq,
        max_new_tokens=max_new_tokens,
        max_seq_len=max_seq_len,
        enable_thinking=enable_thinking,
        include_swaps=False,
    )["intact_rows_by_family"]["c5_relative_phase"]

    payload = {
        "schema": "stage15_m3b_frozen_baseline_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "stage14b_sha256": fe_info.get("sha256"),
        "curve_seed": int(ev_cfg.get("curve_seed", 152100)),
        "cont_angle_seed": int(ev_cfg.get("cont_angle_seed", 152400)),
        "hardware": hw_info,
        "eval_batch_size": curve_bsz,
        "eval_equal_length_buckets": curve_eq,
        "eval_batch_strategy": curve_strat,
        "frz14b_curve": frz14b_curve,
        "frz14b_cont_diag": frz14b_cont_diag,
    }
    target_json = Path(output_json).resolve() if output_json else (out_dir / "m3b_frozen_baseline.json")
    _write_sanitized_json(target_json, payload)
    return json.loads(target_json.read_text(encoding="utf-8"))


def run_m3b_train_arm(
    *,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    output_dir: Path | str,
    checkpoint_dir: Path | str,
    arm: Literal["arm_a", "arm_b"],
    target_tokens: int | None = None,
    resume_checkpoint: Path | str | None = None,
    shared_lora_init_path: Path | str | None = None,
    stream_manifest_path: Path | str | None = None,
    real_iq_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    max_wall_s: float | None = None,
    save_every_updates: int | None = None,
    output_json: Path | str | None = None,
    device: torch.device | str | None = None,
) -> dict[str, Any]:
    """M3B sub-action: train or resume Arm A (frozen frontend) or Arm B (joint QR) up to target_tokens."""
    if arm not in ("arm_a", "arm_b"):
        raise ValueError(f"Expected arm in ('arm_a', 'arm_b'), got {arm!r}")
    resolved_device, embed_dtype = _resolve_m3b_device_and_dtype(device)
    t_pipeline = time.perf_counter()
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_dir = Path(checkpoint_dir).resolve()
    ckpt_dir.mkdir(parents=True, exist_ok=True)

    s14b_cfg = cfg["stage14b_checkpoint"]
    lora_cfg = cfg["lora"]
    tr_cfg = cfg["training"]
    seed = int(cfg["pilot"]["seed"])
    train_fe = arm == "arm_b"
    stop_tok = int(target_tokens if target_tokens is not None else tr_cfg.get("target_student_tokens", 750_000))

    model, tokenizer, _ = _load_qwen35_with_gated_lora(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=resolved_device,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
        drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
        seed=seed,
    )
    _, shared_init_info = _resolve_and_load_or_create_shared_lora_init(
        model=model,
        ckpt_dir=ckpt_dir,
        cfg=cfg,
        device=resolved_device,
        shared_lora_init_path=shared_lora_init_path,
    )
    frontend, fe_info = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=resolved_device,
        freeze_all=not train_fe,
    )
    fe_pow = ReversibleIQFrontend(
        hidden_size=int(fe_info["hidden_size"]),
        beta_init=1.0,
        learn_beta=True,
        ablation_mode="power_only",
        seed=14001,
    ).to(device=resolved_device)
    fe_pow.load_state_dict(frontend.state_dict(), strict=True)
    fe_pow.eval()

    train_pairs = generate_m3b_train_twins(
        num_pairs=int(tr_cfg.get("train_twin_pairs", 4500)),
        family_weights=tr_cfg.get("family_mix", M3B_TRAIN_FAMILY_MIX),
        seed=int(tr_cfg.get("train_seed", seed)),
        split="train",
        group_tag=str(tr_cfg.get("train_group_tag", "m3b_pilot")),
        c5_power_check_frontend=fe_pow,
    )
    grounded_exs = flatten_m3b_twin_pairs(train_pairs, shuffle_pairs=True, seed=seed)
    anchors = generate_m3b_anchor_candidates(
        num_candidates=int(tr_cfg.get("anchor_candidates_num", 4500)),
        seed=int(tr_cfg.get("anchor_seed", seed)),
        split="train",
        group_tag="m3b_anchor",
    )
    real_iq_pool, real_pool_audit = build_train_real_iq_pool(
        tr_cfg["real_iq_train_assets"],
        local_real_dir=real_iq_dir,
        cache_dir=public_cache_dir,
        max_pages_per_asset=int(tr_cfg.get("max_real_pages_per_asset", 128)),
        min_pages=128,
        allow_remote_fetch=True,
    )
    resolved_stream_p, exp_stream_sha = _resolve_pilot_stream_manifest_path(
        ckpt_dir=ckpt_dir,
        cfg=cfg,
        stream_manifest_path=stream_manifest_path,
    )
    stream_manifest = build_or_load_m3b_pretokenized_stream(
        grounded_examples=grounded_exs,
        anchors=anchors,
        real_iq_pool=real_iq_pool,
        tokenizer=tokenizer,
        arm="prefix_latched",
        target_grounded_tokens=int(tr_cfg.get("max_grounded_student_tokens", 1_125_000)),
        target_anchor_tokens=int(tr_cfg.get("max_anchor_student_tokens", 375_000)),
        grad_accum_target_tokens=int(tr_cfg["grad_accum_target_tokens"]),
        max_seq_len=int(tr_cfg["max_seq_len"]),
        enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        anchor_attach_seed=seed,
        manifest_path=resolved_stream_p,
        expected_manifest_sha256=exp_stream_sha,
        load_if_exists=True,
    )

    tr_sum = train_stage15_m3b_arm(
        arm="prefix_latched",
        arm_tag=arm,
        seed=seed,
        train_frontend=train_fe,
        model=model,
        tokenizer=tokenizer,
        frontend=frontend,
        stream_manifest=stream_manifest,
        grounded_examples_by_id={ex.example_id: ex for ex in grounded_exs},
        anchors_by_id={str(a["anchor_id"]): a for a in anchors},
        real_iq_pool=real_iq_pool,
        cfg=cfg,
        checkpoint_dir=ckpt_dir,
        device=resolved_device,
        embed_dtype=embed_dtype,
        stop_at_tokens=stop_tok,
        checkpoints_at_tokens=tr_cfg["checkpoints_at_tokens"],
        resume_checkpoint_path=resume_checkpoint,
        max_wall_s=max_wall_s,
        t_pipeline_start=t_pipeline,
        save_every_updates=save_every_updates,
    )

    payload = {
        "schema": "stage15_m3b_train_arm_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "arm": arm,
        "target_tokens": stop_tok,
        "hardware": _collect_runtime_hardware_info(resolved_device),
        "shared_lora_init": shared_init_info,
        "stream_manifest_sha256": stream_manifest["manifest_sha256"],
        "real_pool_audit": real_pool_audit,
        "train_summary": tr_sum,
    }
    target_json = Path(output_json).resolve() if output_json else (out_dir / f"m3b_train_{arm}_tok{stop_tok}.json")
    _write_sanitized_json(target_json, payload)
    return json.loads(target_json.read_text(encoding="utf-8"))


def run_m3b_eval_curve(
    *,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    output_dir: Path | str,
    checkpoint_dir: Path | str,
    arm: Literal["arm_a", "arm_b"],
    doses: Sequence[int] | str = (250_000, 500_000, 750_000),
    frozen_baseline_json: Path | str | None = None,
    device: torch.device | str | None = None,
) -> dict[str, Any]:
    """M3B sub-action: reload & evaluate arm checkpoints across doses on 200-pair curve + 4-cell B=1 EBQ."""
    if arm not in ("arm_a", "arm_b"):
        raise ValueError(f"Expected arm in ('arm_a', 'arm_b'), got {arm!r}")
    resolved_device, embed_dtype = _resolve_m3b_device_and_dtype(device)
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_dir = Path(checkpoint_dir).resolve()
    s14b_cfg = cfg["stage14b_checkpoint"]
    lora_cfg = cfg["lora"]
    tr_cfg = cfg["training"]
    ev_cfg = cfg["eval"]
    seed = int(cfg["pilot"]["seed"])
    dose_list = _parse_doses_csv(doses)

    fe_14b, fe_info = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=resolved_device,
        freeze_all=True,
    )
    fe_pow = ReversibleIQFrontend(
        hidden_size=int(fe_info["hidden_size"]),
        beta_init=1.0,
        learn_beta=True,
        ablation_mode="power_only",
        seed=14001,
    ).to(device=resolved_device)
    fe_pow.load_state_dict(fe_14b.state_dict(), strict=True)
    fe_pow.eval()

    model, tokenizer, _ = _load_qwen35_with_gated_lora(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=resolved_device,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
        drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
        seed=seed,
    )

    curve_suites = generate_m3b_curve_panels(
        pairs_per_family=int(ev_cfg.get("curve_pairs_per_family", 200)),
        seed=int(ev_cfg.get("curve_seed", 152100)),
        c5_power_check_frontend=fe_pow,
    )
    cont_diag_suite = generate_continuous_angle_diag_suite(
        num_pairs=int(ev_cfg.get("continuous_angle_diag_pairs", 200)),
        seed=int(ev_cfg.get("cont_angle_seed", 152400)),
        c5_power_check_frontend=fe_pow,
    )

    max_new_tokens = int(ev_cfg.get("max_new_tokens", 96))
    max_seq_len = int(tr_cfg["max_seq_len"])
    enable_thinking = bool(tr_cfg.get("enable_thinking", False))
    curve_bsz, curve_eq, curve_strat = resolve_non_ebq_curve_eval_batch_strategy(cfg)
    hw_info = _collect_runtime_hardware_info(resolved_device)

    frz_p = Path(frozen_baseline_json).resolve() if frozen_baseline_json else (out_dir / "m3b_frozen_baseline.json")
    if frz_p.is_file():
        frz_data = json.loads(frz_p.read_text(encoding="utf-8"))
        frz14b_curve = frz_data["frz14b_curve"]
        frz14b_cont_diag = frz_data["frz14b_cont_diag"]
        frz_source = {
            "source_type": "file",
            "filename": frz_p.name,
            "generated_utc": frz_data.get("generated_utc"),
            "hardware": frz_data.get("hardware"),
            "eval_batch_size": int(frz_data.get("eval_batch_size", 1)),
            "eval_equal_length_buckets": bool(frz_data.get("eval_equal_length_buckets", True)),
            "eval_batch_strategy": frz_data.get("eval_batch_strategy", "b1_authoritative"),
        }
    else:
        frz14b_curve = evaluate_paired_suites_b1_rows(
            frontend=fe_14b,
            model=model,
            tokenizer=tokenizer,
            suites=curve_suites,
            gate_mode="frozen",
            device=resolved_device,
            embed_dtype=embed_dtype,
            batch_size=curve_bsz,
            equal_length_buckets=curve_eq,
            max_new_tokens=max_new_tokens,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            include_swaps=False,
        )["intact_rows_by_family"]
        frz14b_cont_diag = evaluate_paired_suites_b1_rows(
            frontend=fe_14b,
            model=model,
            tokenizer=tokenizer,
            suites={"c5_relative_phase": cont_diag_suite},
            gate_mode="frozen",
            device=resolved_device,
            embed_dtype=embed_dtype,
            batch_size=curve_bsz,
            equal_length_buckets=curve_eq,
            max_new_tokens=max_new_tokens,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            include_swaps=False,
        )["intact_rows_by_family"]["c5_relative_phase"]
        frz_source = {
            "source_type": "computed_inline",
            "filename": None,
            "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "hardware": hw_info,
            "eval_batch_size": curve_bsz,
            "eval_equal_length_buckets": curve_eq,
            "eval_batch_strategy": curve_strat,
        }

    results_by_dose: dict[int, dict[str, Any]] = {}
    for dose in dose_list:
        ckpt_p = ckpt_dir / f"stage15_m3b_{arm}_s{seed}_tok{dose}.pt"
        fe_arm, _ = load_stage14b_frontend_checkpoint(
            stage14b_checkpoint,
            expected_sha256=str(s14b_cfg["expected_sha256"]),
            device=resolved_device,
            freeze_all=(arm == "arm_a"),
        )
        tr_reload, inv_reload = resume_and_reverify_stage15_checkpoint(
            model=model,
            frontend=fe_arm,
            tokenizer=tokenizer,
            checkpoint_path=ckpt_p,
            c5_suite=curve_suites["c5_relative_phase"],
            expected_arm="prefix_latched",
            expected_seed=seed,
            device=resolved_device,
            embed_dtype=embed_dtype,
            num_stress_pages=int(ev_cfg.get("reversibility_stress_pages", 1000)),
            num_weak_cases=int(ev_cfg.get("reversibility_weak_cases", 200)),
            c5_batch_size=int(ev_cfg.get("c5_batch_size", 16)),
        )
        ev_rows = evaluate_paired_suites_b1_rows(
            frontend=fe_arm,
            model=model,
            tokenizer=tokenizer,
            suites=curve_suites,
            gate_mode="prefix_latched",
            device=resolved_device,
            embed_dtype=embed_dtype,
            batch_size=curve_bsz,
            equal_length_buckets=curve_eq,
            max_new_tokens=max_new_tokens,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            include_swaps=True,
        )
        frz_cur = (
            evaluate_paired_suites_b1_rows(
                frontend=fe_arm,
                model=model,
                tokenizer=tokenizer,
                suites=curve_suites,
                gate_mode="frozen",
                device=resolved_device,
                embed_dtype=embed_dtype,
                batch_size=curve_bsz,
                equal_length_buckets=curve_eq,
                max_new_tokens=max_new_tokens,
                max_seq_len=max_seq_len,
                enable_thinking=enable_thinking,
                include_swaps=False,
            )["intact_rows_by_family"]
            if arm == "arm_b"
            else None
        )
        fam_sc = {
            fam: strict_score_paired_suite(
                curve_suites[fam],
                intact_rows=ev_rows["intact_rows_by_family"][fam],
                swap_rows=ev_rows["swap_rows_by_family"][fam],
                frozen_14b_rows=frz14b_curve[fam],
                frozen_b_current_rows=frz_cur[fam] if frz_cur is not None else None,
                require_frozen_b_current=(arm == "arm_b"),
            )
            for fam in STAGE14B_PRIMARY_FAMILIES
        }
        margin_res = compute_curve_gate_margin(fam_sc, arm_type=arm)
        ebq_res = run_ebq_4cell_and_gap_probe(
            frontend=fe_arm,
            model=model,
            tokenizer=tokenizer,
            primary_suites=curve_suites,
            device=resolved_device,
            embed_dtype=embed_dtype,
            pairs_per_family=int(ev_cfg.get("ebq_pairs_per_family", 40)),
            gap_tokens=ev_cfg.get("ebq_gap_tokens", [0, 32, 96]),
            max_new_tokens=max_new_tokens,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
        )
        cont_diag = _eval_cont_diag_for_frontend(
            fe_eval=fe_arm,
            arm_name=arm,
            eval_model=model,
            tokenizer=tokenizer,
            cont_diag_suite=cont_diag_suite,
            frz14b_cont_diag=frz14b_cont_diag,
            cfg=cfg,
            device=resolved_device,
            embed_dtype=embed_dtype,
            eval_batch_size=curve_bsz,
            equal_length_buckets=curve_eq,
        )
        dose_payload = {
            "schema": "stage15_m3b_curve_dose_v1",
            "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "arm": arm,
            "dose_tokens": dose,
            "hardware": hw_info,
            "frozen_baseline_source": frz_source,
            "eval_batch_size": curve_bsz,
            "eval_equal_length_buckets": curve_eq,
            "eval_batch_strategy": curve_strat,
            "ebq_batch_size": 1,
            "checkpoint_filename": tr_reload["checkpoint_filename"],
            "checkpoint_sha256": tr_reload["checkpoint_sha256"],
            "reload_reverification": inv_reload,
            "family_scores": fam_sc,
            "curve_margin": margin_res,
            "ebq_and_gap_probe": ebq_res,
            "continuous_angle_diag": cont_diag,
        }
        out_dose_p = out_dir / f"m3b_curve_{arm}_tok{dose}.json"
        _write_sanitized_json(out_dose_p, dose_payload)
        results_by_dose[dose] = json.loads(out_dose_p.read_text(encoding="utf-8"))
        del fe_arm

    return {"arm": arm, "doses": dose_list, "results_by_dose": results_by_dose}


def _extract_frozen_baseline_hw(data: Mapping[str, Any], json_path: Path) -> dict[str, Any]:
    hw = data.get("hardware")
    if isinstance(hw, Mapping) and hw.get("gpu_name"):
        return dict(hw)
    name_low = json_path.name.lower()
    cand_names: list[str] = []
    if "a100" in name_low:
        cand_names.append("wheel_install_modal_frozen_baseline_a100.json")
    elif "l4" in name_low:
        cand_names.append("wheel_install_modal_frozen_baseline_l4.json")
    for cname in cand_names:
        wheel_p = json_path.parent / cname
        if wheel_p.is_file():
            try:
                wd = json.loads(wheel_p.read_text(encoding="utf-8"))
                return {
                    "device_type": "cuda",
                    "gpu_name": wd.get("gpu_name"),
                    "sm": wd.get("sm"),
                    "vram_gb": wd.get("vram_gb"),
                    "provenance_file": wheel_p.name,
                }
            except Exception:
                pass
    return {"device_type": "unknown", "gpu_name": "unknown", "sm": None, "vram_gb": None}


def _compare_frozen_row_lists(
    rows_a: Sequence[Mapping[str, Any]],
    rows_b: Sequence[Mapping[str, Any]],
    *,
    section_name: str,
) -> dict[str, Any]:
    map_a = {(str(r["pair_id"]), str(r["example_id"])): r for r in rows_a}
    map_b = {(str(r["pair_id"]), str(r["example_id"])): r for r in rows_b}
    if len(map_a) != len(rows_a) or len(map_b) != len(rows_b):
        raise ValueError(f"Duplicate (pair_id, example_id) keys in {section_name}")
    if set(map_a.keys()) != set(map_b.keys()):
        raise ValueError(f"Mismatched (pair_id, example_id) keys in {section_name}")

    keys_sorted = sorted(map_a.keys())
    n_rows = len(keys_sorted)
    correct_agree = 0
    parsed_agree = 0
    raw_agree = 0
    a_mem_ok = 0
    b_mem_ok = 0
    pairs_a: dict[str, list[bool]] = {}
    pairs_b: dict[str, list[bool]] = {}

    for k in keys_sorted:
        ra = map_a[k]
        rb = map_b[k]
        ca = bool(ra["correct"])
        cb = bool(rb["correct"])
        pa = bool(ra["parsed_ok"])
        pb = bool(rb["parsed_ok"])
        if ca == cb:
            correct_agree += 1
        if pa == pb:
            parsed_agree += 1
        if str(ra.get("raw_output", "")) == str(rb.get("raw_output", "")):
            raw_agree += 1
        a_mem_ok += int(ca)
        b_mem_ok += int(cb)
        pid = str(ra["pair_id"])
        pairs_a.setdefault(pid, []).append(ca)
        pairs_b.setdefault(pid, []).append(cb)

    n_pairs = len(pairs_a)
    pair_agree = 0
    a_both = 0
    b_both = 0
    for pid in sorted(pairs_a.keys()):
        ba = all(pairs_a[pid])
        bb = all(pairs_b[pid])
        if ba == bb:
            pair_agree += 1
        a_both += int(ba)
        b_both += int(bb)

    denom_r = float(max(1, n_rows))
    denom_p = float(max(1, n_pairs))
    return {
        "num_rows": n_rows,
        "num_pairs": n_pairs,
        "correct_agreement_count": correct_agree,
        "correct_agreement_rate": float(correct_agree) / denom_r,
        "parsed_agreement_count": parsed_agree,
        "parsed_agreement_rate": float(parsed_agree) / denom_r,
        "raw_output_exact_agreement_count": raw_agree,
        "raw_output_exact_agreement_rate": float(raw_agree) / denom_r,
        "pair_both_correct_agreement_count": pair_agree,
        "pair_both_correct_agreement_rate": float(pair_agree) / denom_p,
        "a_both_correct_count": a_both,
        "b_both_correct_count": b_both,
        "a_both_correct_acc": float(a_both) / denom_p,
        "b_both_correct_acc": float(b_both) / denom_p,
        "a_member_acc": float(a_mem_ok) / denom_r,
        "b_member_acc": float(b_mem_ok) / denom_r,
    }


def compare_frozen_baseline_parity(
    baseline_a_json: Path | str,
    baseline_b_json: Path | str,
    *,
    output_json: Path | str | None = None,
) -> dict[str, Any]:
    """Compare two frozen baseline row ledgers (e.g. A100 B=1 vs L4 B=8 equal-len) without PII."""
    pa = Path(baseline_a_json).resolve()
    pb = Path(baseline_b_json).resolve()
    da = json.loads(pa.read_text(encoding="utf-8"))
    db = json.loads(pb.read_text(encoding="utf-8"))

    by_family: dict[str, Any] = {}
    for fam in STAGE14B_PRIMARY_FAMILIES:
        by_family[fam] = _compare_frozen_row_lists(
            da["frz14b_curve"][fam],
            db["frz14b_curve"][fam],
            section_name=f"frz14b_curve/{fam}",
        )
    cont_diag_cmp = _compare_frozen_row_lists(
        da["frz14b_cont_diag"],
        db["frz14b_cont_diag"],
        section_name="frz14b_cont_diag",
    )

    all_sections = [*by_family.values(), cont_diag_cmp]
    tot_rows = sum(int(s["num_rows"]) for s in all_sections)
    tot_pairs = sum(int(s["num_pairs"]) for s in all_sections)
    tot_corr = sum(int(s["correct_agreement_count"]) for s in all_sections)
    tot_parsed = sum(int(s["parsed_agreement_count"]) for s in all_sections)
    tot_raw = sum(int(s["raw_output_exact_agreement_count"]) for s in all_sections)
    tot_pair_agree = sum(int(s["pair_both_correct_agreement_count"]) for s in all_sections)

    payload = {
        "schema": "stage15_m3b_frozen_baseline_cross_device_parity_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "baseline_a": {
            "filename": pa.name,
            "generated_utc": da.get("generated_utc"),
            "stage14b_sha256": da.get("stage14b_sha256"),
            "eval_batch_size": int(da.get("eval_batch_size", 1)),
            "eval_equal_length_buckets": bool(da.get("eval_equal_length_buckets", True)),
            "eval_batch_strategy": da.get("eval_batch_strategy", "b1_authoritative"),
            "hardware": _extract_frozen_baseline_hw(da, pa),
        },
        "baseline_b": {
            "filename": pb.name,
            "generated_utc": db.get("generated_utc"),
            "stage14b_sha256": db.get("stage14b_sha256"),
            "eval_batch_size": int(db.get("eval_batch_size", 1)),
            "eval_equal_length_buckets": bool(db.get("eval_equal_length_buckets", True)),
            "eval_batch_strategy": db.get("eval_batch_strategy", "b1_authoritative"),
            "hardware": _extract_frozen_baseline_hw(db, pb),
        },
        "by_family": by_family,
        "cont_diag": cont_diag_cmp,
        "summary": {
            "total_rows": tot_rows,
            "total_pairs": tot_pairs,
            "overall_correct_agreement_rate": float(tot_corr) / float(max(1, tot_rows)),
            "overall_parsed_agreement_rate": float(tot_parsed) / float(max(1, tot_rows)),
            "overall_raw_output_exact_agreement_rate": float(tot_raw) / float(max(1, tot_rows)),
            "overall_pair_both_correct_agreement_rate": float(tot_pair_agree) / float(max(1, tot_pairs)),
        },
    }
    if output_json is not None:
        out_p = Path(output_json).resolve()
        _write_sanitized_json(out_p, payload)
        return json.loads(out_p.read_text(encoding="utf-8"))
    return payload


def _collect_m3b_hardware_provenance(
    out_dir: Path,
    curve_recs_by_arm_dose: Mapping[str, Mapping[int, Mapping[str, Any]]],
) -> dict[str, Any]:
    def _read_arm_train_hw(arm_name: str) -> dict[str, Any] | None:
        wheel_files = sorted(out_dir.glob(f"wheel_install_modal_train_arm_{arm_name}_tok*.json"))
        if wheel_files:
            wp = wheel_files[-1]
            try:
                wd = json.loads(wp.read_text(encoding="utf-8"))
                return {
                    "gpu_name": wd.get("gpu_name"),
                    "sm": wd.get("sm"),
                    "vram_gb": wd.get("vram_gb"),
                    "source_file": wp.name,
                }
            except Exception:
                pass
        train_files = sorted(out_dir.glob(f"m3b_train_{arm_name}_tok*.json"))
        if train_files:
            tp = train_files[-1]
            try:
                td = json.loads(tp.read_text(encoding="utf-8"))
                hw = td.get("hardware")
                if isinstance(hw, Mapping):
                    return {**dict(hw), "source_file": tp.name}
            except Exception:
                pass
        return None

    def _read_frz_hw(fname: str) -> dict[str, Any] | None:
        fp = out_dir / fname
        if not fp.is_file():
            return None
        try:
            fd = json.loads(fp.read_text(encoding="utf-8"))
            hw = _extract_frozen_baseline_hw(fd, fp)
            return {
                **hw,
                "eval_batch_size": int(fd.get("eval_batch_size", 1)),
                "eval_equal_length_buckets": bool(fd.get("eval_equal_length_buckets", True)),
                "eval_batch_strategy": fd.get("eval_batch_strategy", "b1_authoritative"),
                "generated_utc": fd.get("generated_utc"),
                "source_file": fp.name,
            }
        except Exception:
            return None

    eval_curve_map: dict[str, Any] = {}
    curve_gpus: set[str] = set()
    for a_name in ("arm_a", "arm_b"):
        for d, rec in sorted(curve_recs_by_arm_dose.get(a_name, {}).items()):
            hw = rec.get("hardware")
            if isinstance(hw, Mapping) and hw.get("gpu_name"):
                curve_gpus.add(str(hw["gpu_name"]))
            eval_curve_map[f"{a_name}_tok{d}"] = {
                "hardware": hw,
                "frozen_baseline_source": rec.get("frozen_baseline_source"),
                "eval_batch_size": rec.get("eval_batch_size"),
                "eval_equal_length_buckets": rec.get("eval_equal_length_buckets"),
                "eval_batch_strategy": rec.get("eval_batch_strategy"),
                "ebq_batch_size": rec.get("ebq_batch_size"),
            }

    return {
        "arm_a_train": _read_arm_train_hw("arm_a"),
        "arm_b_train": _read_arm_train_hw("arm_b"),
        "frozen_baseline_active": _read_frz_hw("m3b_frozen_baseline.json"),
        "frozen_baseline_archived_a100": _read_frz_hw("m3b_frozen_baseline_a100.json"),
        "eval_curve_gpus": sorted(curve_gpus),
        "eval_curve_by_arm_dose": eval_curve_map,
        "sku_transparency_note": (
            "Record exact provisioned GPU SKUs for train vs eval (e.g. A100-SXM4-40GB vs "
            "A100-SXM4-80GB vs L4); do not attribute cross-SKU throughput differences to QR alone."
        ),
    }


def run_m3b_select_curve(
    *,
    config_path: Path | str | None = None,
    output_dir: Path | str,
    doses: Sequence[int] | str | None = None,
    output_json: Path | str | None = None,
) -> dict[str, Any]:
    """CPU-only M3B sub-action: select earliest curve pass or diagnose CURVE_FAILED_BOTH."""
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    tr_cfg = cfg["training"]
    gates_cfg = cfg["pilot_gates"]
    cand_doses = _parse_doses_csv(doses) if doses is not None else sorted(int(d) for d in tr_cfg["checkpoints_at_tokens"])

    scores_by_arm_dose: dict[str, dict[int, dict[str, Any]]] = {"arm_a": {}, "arm_b": {}}
    ebq_by_arm_dose: dict[str, dict[int, dict[str, Any]]] = {"arm_a": {}, "arm_b": {}}
    curve_recs_by_arm_dose: dict[str, dict[int, dict[str, Any]]] = {"arm_a": {}, "arm_b": {}}
    margins_by_dose: dict[int, dict[str, Any]] = {}

    for d in cand_doses:
        d_map: dict[str, Any] = {}
        for a_name in ("arm_a", "arm_b"):
            p = out_dir / f"m3b_curve_{a_name}_tok{d}.json"
            if p.is_file():
                rec = json.loads(p.read_text(encoding="utf-8"))
                curve_recs_by_arm_dose[a_name][d] = rec
                scores_by_arm_dose[a_name][d] = rec["family_scores"]
                ebq_by_arm_dose[a_name][d] = rec["ebq_and_gap_probe"]
                d_map[a_name] = compute_curve_gate_margin(rec["family_scores"], arm_type=a_name)
        if d_map:
            margins_by_dose[d] = d_map

    if not margins_by_dose:
        raise FileNotFoundError(f"No m3b_curve_arm_{{a,b}}_tok*.json files found in {out_dir}")

    phase1_doses = [d for d in sorted(margins_by_dose.keys()) if d <= int(tr_cfg["target_student_tokens"])]
    all_doses = sorted(margins_by_dose.keys())
    sel = select_earliest_curve_pass(margins_by_dose, doses=phase1_doses or all_doses)
    auto_ext: dict[str, Any] | None = None
    if (
        not sel["found_pass"]
        and 500_000 in scores_by_arm_dose["arm_a"]
        and 750_000 in scores_by_arm_dose["arm_a"]
        and 500_000 in scores_by_arm_dose["arm_b"]
        and 750_000 in scores_by_arm_dose["arm_b"]
    ):
        auto_ext = evaluate_auto_extend_500k_to_750k(
            arm_scores_500k={"arm_a": scores_by_arm_dose["arm_a"][500_000], "arm_b": scores_by_arm_dose["arm_b"][500_000]},
            arm_scores_750k={"arm_a": scores_by_arm_dose["arm_a"][750_000], "arm_b": scores_by_arm_dose["arm_b"][750_000]},
            min_delta_pp=float(gates_cfg.get("auto_extend_min_delta_pp", 0.05)),
            n_boot=int(gates_cfg.get("auto_extend_bootstrap_draws", 20000)),
            alpha=float(gates_cfg.get("auto_extend_bootstrap_alpha", 0.10)),
        )
        if bool(auto_ext.get("should_extend_to_1_5m", False)) and any(
            d > int(tr_cfg["target_student_tokens"]) for d in all_doses
        ):
            sel = select_earliest_curve_pass(margins_by_dose, doses=all_doses)

    cross_parity_meta: dict[str, Any] | None = None
    frz_a100_p = out_dir / "m3b_frozen_baseline_a100.json"
    frz_act_p = out_dir / "m3b_frozen_baseline.json"
    if frz_a100_p.is_file() and frz_act_p.is_file():
        parity_p = out_dir / "m3b_frozen_baseline_cross_device_parity.json"
        parity_res = compare_frozen_baseline_parity(frz_a100_p, frz_act_p, output_json=parity_p)
        cross_parity_meta = {
            "artifact": parity_p.name,
            "summary": parity_res["summary"],
        }

    status = "CURVE_SELECTED" if sel["found_pass"] else "CURVE_FAILED_BOTH"
    diagnosis = None if sel["found_pass"] else _diagnose_curve_failure_from_gap_probe(ebq_by_arm_dose, margins_by_dose)
    payload = {
        "schema": "stage15_m3b_curve_selection_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "status": status,
        "curve_selection": sel,
        "auto_extend_500k_to_750k": auto_ext,
        "curve_margins_by_dose": {str(k): v for k, v in margins_by_dose.items()},
        "failure_diagnosis": diagnosis,
        "hardware_provenance": _collect_m3b_hardware_provenance(out_dir, curve_recs_by_arm_dose),
        "cross_device_frozen_baseline_parity": cross_parity_meta,
    }
    target_json = Path(output_json).resolve() if output_json else (out_dir / "pilot_v2_curve_selection.json")
    _write_sanitized_json(target_json, payload)
    return json.loads(target_json.read_text(encoding="utf-8"))


def _summarize_frozen_baseline_ledger(path: Path) -> dict[str, Any]:
    """Pure-CPU summary of a saved m3b_frozen_baseline*.json row ledger."""
    data = json.loads(path.read_text(encoding="utf-8"))
    hw = _extract_frozen_baseline_hw(data, path)

    def _agg_rows(rows: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
        pair_groups: dict[str, list[Mapping[str, Any]]] = {}
        marg_ok = 0
        parsed_ok = 0
        for row in rows:
            pid = str(row["pair_id"])
            pair_groups.setdefault(pid, []).append(row)
            marg_ok += int(bool(row.get("correct", False)))
            parsed_ok += int(bool(row.get("parsed_ok", False)))
        n_pairs = len(pair_groups)
        both_ok = sum(
            1
            for grp in pair_groups.values()
            if len(grp) >= 2 and all(bool(r.get("correct", False)) for r in grp)
        )
        n_rows = len(rows)
        return {
            "num_pairs": n_pairs,
            "num_rows": n_rows,
            "both_correct_count": both_ok,
            "both_correct_acc": float(both_ok) / float(max(1, n_pairs)),
            "marginal_correct_count": marg_ok,
            "marginal_acc": float(marg_ok) / float(max(1, n_rows)),
            "parsed_ok_count": parsed_ok,
            "json_parse_rate": float(parsed_ok) / float(max(1, n_rows)),
        }

    by_family = {
        fam: _agg_rows(data["frz14b_curve"][fam])
        for fam in STAGE14B_PRIMARY_FAMILIES
        if fam in data.get("frz14b_curve", {})
    }
    cont_rows = data.get("frz14b_cont_diag", [])
    return {
        "filename": path.name,
        "generated_utc": data.get("generated_utc"),
        "stage14b_sha256": data.get("stage14b_sha256"),
        "curve_seed": data.get("curve_seed"),
        "cont_angle_seed": data.get("cont_angle_seed"),
        "hardware": hw,
        "eval_batch_size": int(data.get("eval_batch_size", 1)),
        "eval_equal_length_buckets": bool(data.get("eval_equal_length_buckets", True)),
        "eval_batch_strategy": data.get("eval_batch_strategy", "b1_authoritative"),
        "by_family": by_family,
        "cont_diag": _agg_rows(cont_rows) if isinstance(cont_rows, Sequence) else None,
    }


def _summarize_deltanet_gap_entry(dn_data: Mapping[str, Any]) -> dict[str, Any]:
    """Extract compact 24-layer DeltaNet g/retention/beta summary without bloating JSON with per-head arrays."""
    stages_in = dn_data.get("stages", {})
    stages_out: dict[str, Any] = {}
    for stage_name in ("all", "signal", "gap", "post_prompt", "answer_prefix", "answer_suffix"):
        st = stages_in.get(stage_name)
        if not isinstance(st, Mapping):
            continue
        per_layer = st.get("per_layer", {})
        layer_keys = sorted(per_layer.keys(), key=lambda x: int(x) if str(x).isdigit() else str(x)) if isinstance(per_layer, Mapping) else []
        stages_out[stage_name] = {
            "stage": st.get("stage", stage_name),
            "num_deltanet_layers_observed": int(st.get("num_deltanet_layers_observed", len(layer_keys))),
            "observed_layer_indices": layer_keys,
            "all_real_qwen_params": bool(st.get("all_real_qwen_params", False)),
            "mean_cum_log_decay": st.get("mean_cum_log_decay"),
            "min_cum_log_decay": st.get("min_cum_log_decay"),
            "max_cum_log_decay": st.get("max_cum_log_decay"),
            "mean_step_log_decay": st.get("mean_step_log_decay"),
            "mean_retention_exp_cum_g": st.get("mean_retention_exp_cum_g"),
            "mean_beta": st.get("mean_beta"),
        }
    return {
        "stages": stages_out,
        "all": stages_out.get("all"),
    }


def _compact_cont_diag_scores(scores: Mapping[str, Any]) -> dict[str, Any]:
    """Keep scalar/summary metrics from continuous_angle_diag.scores cleanly."""
    drop_keys = {
        "pair_ids",
        "stratum_ids",
        "intact_pair_ok",
        "swap_pair_ok",
        "frozen_14b_pair_ok",
        "frozen_b_current_pair_ok",
        "baseline_pair_ok",
    }
    return {k: v for k, v in scores.items() if k not in drop_keys}


def run_cpu_physical_reference_check_on_curve_panel(
    *,
    stage14b_checkpoint: Path | str,
    arm_b_checkpoint: Path | str | None = None,
    curve_pairs_per_family: int = 200,
    curve_seed: int = 152100,
    max_pairs_per_family: int = 50,
) -> dict[str, Any]:
    """Pure-CPU execution of ``score_independent_physical_reference`` on curve panel (no CUDA, $0.00 GPU)."""
    t0 = time.perf_counter()
    cpu_dev = torch.device("cpu")
    s14b_p = Path(stage14b_checkpoint).resolve()
    fe_a, fe_info = load_stage14b_frontend_checkpoint(
        s14b_p,
        expected_sha256=None,
        device=cpu_dev,
        freeze_all=True,
    )
    snap_a = snapshot_frontend_q_and_hashes(fe_a)
    suites = generate_m3b_curve_panels(pairs_per_family=int(curve_pairs_per_family), seed=int(curve_seed))

    t_a = time.perf_counter()
    res_a = score_independent_physical_reference(
        suites,
        fe_a,
        out_dtype=torch.bfloat16,
        max_pairs_per_family=int(max_pairs_per_family),
    )
    wall_a = round(time.perf_counter() - t_a, 3)

    out: dict[str, Any] = {
        "status": "COMPLETED_CPU_ONLY",
        "execution_mode": "CPU_ONLY_score_independent_physical_reference",
        "not_a_run_m3b_diagnostic_gpu_run": True,
        "gpu_spend_usd": 0.0,
        "device": "cpu",
        "out_dtype": "torch.bfloat16",
        "panel_generator": f"generate_m3b_curve_panels(pairs_per_family={int(curve_pairs_per_family)}, seed={int(curve_seed)})",
        "max_pairs_per_family": int(max_pairs_per_family),
        "phase1_512pair_p0_p1_table_status": "PENDING_PHASE1",
        "arm_a_frozen_stage14b": {
            "checkpoint_filename": s14b_p.name,
            "checkpoint_sha256": sha256_file(s14b_p),
            "frontend_state_sha256": snap_a["frontend_state_sha256"],
            "wall_s": wall_a,
            "result": res_a,
        },
    }

    if arm_b_checkpoint is not None and str(arm_b_checkpoint).strip():
        ab_p = Path(arm_b_checkpoint).resolve()
        b_payload = torch.load(ab_p, map_location="cpu", weights_only=False)
        fe_b = ReversibleIQFrontend(
            hidden_size=int(fe_info["hidden_size"]),
            beta_init=1.0,
            learn_beta=True,
            ablation_mode="full",
            seed=14001,
        ).to(device=cpu_dev)
        fe_b.load_state_dict(b_payload["frontend_state_dict"], strict=True)
        fe_b.eval()
        snap_b = snapshot_frontend_q_and_hashes(fe_b)
        t_b = time.perf_counter()
        res_b = score_independent_physical_reference(
            suites,
            fe_b,
            out_dtype=torch.bfloat16,
            max_pairs_per_family=int(max_pairs_per_family),
        )
        wall_b = round(time.perf_counter() - t_b, 3)
        out["arm_b_tok750000"] = {
            "checkpoint_filename": ab_p.name,
            "checkpoint_sha256": sha256_file(ab_p),
            "frontend_state_sha256": snap_b["frontend_state_sha256"],
            "wall_s": wall_b,
            "result": res_b,
        }

    out["total_wall_s"] = round(time.perf_counter() - t0, 3)
    return out


def build_m3b_phase0_negative_closure_ledger(
    *,
    output_dir: Path | str,
    doses: Sequence[int] | str | None = None,
    cpu_physical_reference_check: Mapping[str, Any] | None = None,
    generated_utc: str | None = None,
    output_json: Path | str | None = None,
    output_md: Path | str | None = None,
) -> dict[str, Any]:
    """Pure-CPU deterministic aggregator building the M3B.2c Path B Phase 0 negative closure ledger."""
    out_dir = Path(output_dir).resolve()
    sel_p = out_dir / "pilot_v2_curve_selection.json"
    if not sel_p.is_file():
        raise FileNotFoundError(f"Missing pilot_v2_curve_selection.json in {out_dir}")
    sel_data = json.loads(sel_p.read_text(encoding="utf-8"))
    if str(sel_data.get("status")) != "CURVE_FAILED_BOTH":
        raise ValueError(f"Path B closure requires status == 'CURVE_FAILED_BOTH', got {sel_data.get('status')!r}")

    auto_ext = sel_data.get("auto_extend_500k_to_750k") or {}
    if bool(auto_ext.get("should_extend_to_1_5m", False)):
        raise ValueError("Path B closure requires auto_extend_500k_to_750k.should_extend_to_1_5m == False")

    # Verify zero qual / qual_bridge / ad-hoc diagnostic artifacts exist
    qual_artifacts = sorted(
        p.name
        for p in out_dir.iterdir()
        if p.is_file() and ("qual" in p.name.lower() or "bridge" in p.name.lower())
    )
    diag_artifacts = sorted(
        p.name
        for p in out_dir.iterdir()
        if p.is_file() and p.name.startswith("pilot_v2_diagnostic_")
    )
    if qual_artifacts:
        raise RuntimeError(f"Path B violation: qual/bridge artifacts present in {out_dir}: {qual_artifacts}")
    if diag_artifacts:
        raise RuntimeError(f"Path B violation: ad-hoc diagnostic artifacts present in {out_dir}: {diag_artifacts}")

    opened_ledger = _load_opened_panels_ledger(out_dir)
    if opened_ledger.get("panels"):
        raise RuntimeError(f"Path B violation: opened panels non-empty: {opened_ledger['panels']}")

    # Discover doses
    if doses is not None:
        dose_list = _parse_doses_csv(doses)
    else:
        dose_list = sorted(int(k) for k in sel_data.get("curve_margins_by_dose", {}).keys())
        if not dose_list:
            dose_list = [250_000, 500_000, 750_000]

    # Load curve dose JSONs
    curve_recs: dict[str, dict[int, dict[str, Any]]] = {"arm_a": {}, "arm_b": {}}
    ebq_by_arm_dose: dict[str, dict[int, dict[str, Any]]] = {"arm_a": {}, "arm_b": {}}
    margins_by_dose: dict[int, dict[str, Any]] = {}
    aggregated_files: set[Path] = {sel_p}

    for dose in dose_list:
        d_map: dict[str, Any] = {}
        for arm_name in ("arm_a", "arm_b"):
            cp = out_dir / f"m3b_curve_{arm_name}_tok{dose}.json"
            if not cp.is_file():
                raise FileNotFoundError(f"Missing curve dose artifact: {cp}")
            rec = json.loads(cp.read_text(encoding="utf-8"))
            curve_recs[arm_name][dose] = rec
            ebq_by_arm_dose[arm_name][dose] = rec["ebq_and_gap_probe"]
            d_map[arm_name] = rec["curve_margin"]
            aggregated_files.add(cp)
        margins_by_dose[dose] = d_map

    # Frozen baselines & cross-device parity
    frz_l4_p = out_dir / "m3b_frozen_baseline.json"
    frz_a100_p = out_dir / "m3b_frozen_baseline_a100.json"
    parity_p = out_dir / "m3b_frozen_baseline_cross_device_parity.json"
    frozen_baselines: dict[str, Any] = {
        "active_l4": _summarize_frozen_baseline_ledger(frz_l4_p) if frz_l4_p.is_file() else None,
        "archived_a100": _summarize_frozen_baseline_ledger(frz_a100_p) if frz_a100_p.is_file() else None,
        "cross_device_parity": json.loads(parity_p.read_text(encoding="utf-8")) if parity_p.is_file() else None,
    }
    for p_opt in (frz_l4_p, frz_a100_p, parity_p):
        if p_opt.is_file():
            aggregated_files.add(p_opt)

    # Training telemetry
    max_dose = max(dose_list)
    training_telemetry: dict[str, Any] = {}
    for arm_name in ("arm_a", "arm_b"):
        tr_p = out_dir / f"m3b_train_{arm_name}_tok{max_dose}.json"
        if not tr_p.is_file():
            cand_tr = sorted(out_dir.glob(f"m3b_train_{arm_name}_tok*.json"))
            tr_p = cand_tr[-1] if cand_tr else tr_p
        if not tr_p.is_file():
            training_telemetry[arm_name] = None
            continue
        aggregated_files.add(tr_p)
        td = json.loads(tr_p.read_text(encoding="utf-8"))
        ts = td["train_summary"]
        wh_p = out_dir / f"wheel_install_modal_train_arm_{arm_name}_tok{int(td['target_tokens'])}.json"
        lm_p = out_dir / f"launcher_meta_modal_train_arm_{arm_name}_tok{int(td['target_tokens'])}.json"
        prov_hw: dict[str, Any] = {}
        if wh_p.is_file():
            aggregated_files.add(wh_p)
            wd = json.loads(wh_p.read_text(encoding="utf-8"))
            prov_hw = {
                "gpu_name": wd.get("gpu_name"),
                "sm": wd.get("sm"),
                "vram_gb": wd.get("vram_gb"),
                "source_file": wh_p.name,
            }
        if lm_p.is_file():
            aggregated_files.add(lm_p)
            lmd = json.loads(lm_p.read_text(encoding="utf-8"))
            prov_hw["gpu_requested"] = lmd.get("gpu_requested", lmd.get("gpu"))
        elif isinstance(td.get("hardware"), Mapping):
            prov_hw = {**dict(td["hardware"]), "source_file": tr_p.name}

        s_init = td.get("shared_lora_init") or {}
        hist = ts.get("history") or []
        ckpts_san = [
            {
                "dose_tokens": c.get("dose_tokens"),
                "filename": c.get("filename"),
                "sha256": c.get("sha256"),
                "cursor_window_idx": c.get("cursor_window_idx"),
                "processed_student_tokens": c.get("processed_student_tokens"),
            }
            for c in (ts.get("checkpoints_saved") or [])
        ]
        training_telemetry[arm_name] = {
            "source_file": tr_p.name,
            "generated_utc": td.get("generated_utc"),
            "arm": td.get("arm"),
            "target_tokens": td.get("target_tokens"),
            "provisioned_hardware": prov_hw,
            "seed": ts.get("seed"),
            "train_frontend": ts.get("train_frontend"),
            "stream_manifest_sha256": td.get("stream_manifest_sha256"),
            "shared_lora_init": {
                "filename": s_init.get("filename"),
                "seed": s_init.get("seed"),
                "num_wrapped_modules": s_init.get("num_wrapped_modules"),
                "total_lora_params": s_init.get("total_lora_params"),
                "file_sha256": s_init.get("file_sha256"),
                "lora_state_sha256": s_init.get("lora_state_sha256"),
            },
            "num_updates": ts.get("num_updates"),
            "clipped_updates": ts.get("clipped_updates"),
            "clipped_grad_frequency": ts.get("clipped_grad_frequency"),
            "processed_student_tokens": ts.get("processed_student_tokens"),
            "processed_grounded_tokens": ts.get("processed_grounded_tokens"),
            "processed_anchor_tokens": ts.get("processed_anchor_tokens"),
            "processed_supervised_tokens": ts.get("processed_supervised_tokens"),
            "processed_grounded_sup_tokens": ts.get("processed_grounded_sup_tokens"),
            "processed_anchor_sup_tokens": ts.get("processed_anchor_sup_tokens"),
            "processed_physical_value_tokens": ts.get("processed_physical_value_tokens"),
            "processed_teacher_reprocessed_tokens": ts.get("processed_teacher_reprocessed_tokens"),
            "processed_conversations": ts.get("processed_conversations"),
            "independent_twins": ts.get("independent_twins"),
            "complete_twin_pairs": ts.get("complete_twin_pairs"),
            "by_family": ts.get("by_family"),
            "by_unit": ts.get("by_unit"),
            "train_wall_s": ts.get("train_wall_s"),
            "tokens_per_sec": ts.get("tokens_per_sec"),
            "peak_vram_gb": ts.get("peak_vram_gb"),
            "pre_frontend_state_sha256": ts.get("pre_frontend_state_sha256"),
            "post_frontend_state_sha256": ts.get("post_frontend_state_sha256"),
            "frontend_state_unchanged": (ts.get("pre_frontend_state_sha256") == ts.get("post_frontend_state_sha256")),
            "q_max_delta_by_branch": ts.get("q_max_delta_by_branch"),
            "max_q_delta": ts.get("max_q_delta"),
            "log_beta_unchanged": ts.get("log_beta_unchanged"),
            "post_train_isometry_max_error": ts.get("post_train_isometry_max_error"),
            "history_summary": {
                "num_windows": len(hist),
                "first_window": hist[0] if hist else None,
                "last_window": hist[-1] if hist else None,
            },
            "checkpoints_saved": ckpts_san,
        }

    # Curve & donor tracking + EBQ 4-cell & 0/32/96 trajectories + Reload reverification
    curve_and_donor_by_dose: dict[str, Any] = {}
    ebq_4cell_and_0_32_96_trajectories: dict[str, Any] = {}
    reload_reverification_by_dose: dict[str, Any] = {}

    for dose in dose_list:
        d_str = str(dose)
        curve_and_donor_by_dose[d_str] = {}
        ebq_4cell_and_0_32_96_trajectories[d_str] = {}
        reload_reverification_by_dose[d_str] = {}
        for arm_name in ("arm_a", "arm_b"):
            rec = curve_recs[arm_name][dose]
            cm = rec["curve_margin"]
            fs = rec["family_scores"]
            cd = rec["continuous_angle_diag"]

            per_fam_out: dict[str, Any] = {}
            for fam in STAGE14B_PRIMARY_FAMILIES:
                f_sc = fs[fam]
                f_cm = cm["per_family"][fam]
                per_fam_out[fam] = {
                    "num_pairs": f_sc.get("num_pairs"),
                    "p": f_cm.get("p"),
                    "s": f_cm.get("s"),
                    "b": f_cm.get("b"),
                    "b_14b": f_sc.get("frozen_14b_both_correct_acc"),
                    "b_cur": f_sc.get("frozen_b_current_both_correct_acc"),
                    "margin": f_cm.get("margin"),
                    "passed": f_cm.get("passed"),
                    "both_correct_count": f_sc.get("both_correct_count"),
                    "swap_both_correct_count": f_sc.get("swap_both_correct_count"),
                    "frozen_14b_both_correct_count": f_sc.get("frozen_14b_both_correct_count"),
                    "frozen_b_current_both_correct_count": f_sc.get("frozen_b_current_both_correct_count"),
                    "baseline_both_correct_count": f_sc.get("baseline_both_correct_count"),
                    "swap_lead_count": f_sc.get("swap_lead_count"),
                    "swap_lead": f_sc.get("swap_lead"),
                    "baseline_lead_count": f_sc.get("baseline_lead_count"),
                    "baseline_lead": f_sc.get("baseline_lead"),
                    "swap_donor_correct_both_acc": f_sc.get("swap_donor_correct_both_acc"),
                    "swap_donor_correct_marginal_acc": f_sc.get("swap_donor_correct_marginal_acc"),
                    "donor_prediction_reproduction_rate": f_sc.get("donor_prediction_reproduction_rate"),
                }

            curve_and_donor_by_dose[d_str][arm_name] = {
                "arm": arm_name,
                "dose_tokens": dose,
                "checkpoint_filename": rec.get("checkpoint_filename"),
                "checkpoint_sha256": rec.get("checkpoint_sha256"),
                "generated_utc": rec.get("generated_utc"),
                "hardware": rec.get("hardware"),
                "eval_batch_size": rec.get("eval_batch_size"),
                "eval_equal_length_buckets": rec.get("eval_equal_length_buckets"),
                "eval_batch_strategy": rec.get("eval_batch_strategy"),
                "ebq_batch_size": rec.get("ebq_batch_size"),
                "worst_margin": cm.get("worst_margin"),
                "passed": cm.get("passed"),
                "per_family": per_fam_out,
                "continuous_angle_diag": {
                    "split": cd.get("split"),
                    "num_pairs": cd.get("num_pairs"),
                    "scores": _compact_cont_diag_scores(cd.get("scores", {})),
                    "c5_collision_separation": cd.get("c5_collision_separation"),
                },
            }

            ebq = rec["ebq_and_gap_probe"]
            gp_out: dict[str, Any] = {}
            for g_key, g_val in sorted(ebq.get("gap_probe", {}).items(), key=lambda kv: int(kv[0])):
                cells_out: dict[str, Any] = {}
                for c_name, c_val in g_val.get("cells", {}).items():
                    cells_out[c_name] = {
                        "mean_ll_margin": c_val.get("mean_ll_margin"),
                        "margin_delta_vs_gap0": c_val.get("margin_delta_vs_gap0"),
                        "mean_first_diff_margin": c_val.get("mean_first_diff_margin"),
                        "both_margin_pos_rate": c_val.get("both_margin_pos_rate"),
                        "by_family": c_val.get("by_family"),
                        "by_evidence_bucket": c_val.get("by_evidence_bucket"),
                    }
                gp_out[str(g_key)] = {
                    "gap_tokens": g_val.get("gap_tokens"),
                    "cells": cells_out,
                    "deltanet": _summarize_deltanet_gap_entry(g_val.get("deltanet", {})),
                }

            ebq_4cell_and_0_32_96_trajectories[d_str][arm_name] = {
                "num_pairs": ebq.get("num_pairs"),
                "pairs_per_family": ebq.get("pairs_per_family"),
                "disjoint_pointer_check_passed": ebq.get("disjoint_pointer_check_passed"),
                "wall_s": ebq.get("wall_s"),
                "cell_both_acc": ebq.get("cell_both_acc"),
                "cell_marginal_acc": ebq.get("cell_marginal_acc"),
                "write_gain_given_nat_read": ebq.get("write_gain_given_nat_read"),
                "write_gain_given_adp_read": ebq.get("write_gain_given_adp_read"),
                "read_gain_given_nat_write": ebq.get("read_gain_given_nat_write"),
                "read_gain_given_adp_write": ebq.get("read_gain_given_adp_write"),
                "total_gain": ebq.get("total_gain"),
                "by_family": ebq.get("by_family"),
                "gap_probe": gp_out,
            }

            reload_reverification_by_dose[d_str][arm_name] = rec.get("reload_reverification")

    # Probe evidence across all doses (in addition to exact 750k curve_selection failure_diagnosis)
    probe_evidence_all_doses: list[dict[str, Any]] = []
    for arm_name in ("arm_a", "arm_b"):
        for dose in dose_list:
            sub_diag = _diagnose_curve_failure_from_gap_probe(
                {arm_name: {dose: ebq_by_arm_dose[arm_name][dose]}},
                {dose: {arm_name: margins_by_dose[dose][arm_name]}},
            )
            probe_evidence_all_doses.extend(sub_diag.get("probe_evidence", []))

    # Hardware, Modal runs, billing snapshot, and external checkpoints (no drive paths!)
    modal_runs: list[dict[str, Any]] = []
    for lm_p in sorted(out_dir.glob("launcher_meta_modal_*.json")):
        aggregated_files.add(lm_p)
        lm = json.loads(lm_p.read_text(encoding="utf-8"))
        action_tag = str(lm.get("action_tag", ""))
        wh_p = out_dir / f"wheel_install_modal_{action_tag}.json"
        da_p = out_dir / f"dispatch_assertion_{action_tag}.json"
        wh_d: dict[str, Any] = {}
        da_d: dict[str, Any] = {}
        if wh_p.is_file():
            aggregated_files.add(wh_p)
            wh_d = json.loads(wh_p.read_text(encoding="utf-8"))
        if da_p.is_file():
            aggregated_files.add(da_p)
            da_d = json.loads(da_p.read_text(encoding="utf-8"))
        modal_runs.append(
            {
                "action_tag": action_tag,
                "sub_action": lm.get("sub_action"),
                "gpu_requested": lm.get("gpu_requested", lm.get("gpu")),
                "gpu_provisioned": wh_d.get("gpu_name") or lm.get("gpu_provisioned"),
                "gpu_sm": wh_d.get("sm") or lm.get("gpu_sm"),
                "gpu_vram_gb": wh_d.get("vram_gb") or lm.get("gpu_vram_gb"),
                "started_utc": lm.get("started_utc"),
                "finished_utc": lm.get("finished_utc"),
                "remote_rc": lm.get("remote_rc"),
                "launcher_rc": lm.get("launcher_rc"),
                "container_check_clean": bool((lm.get("container_check") or {}).get("clean", False)),
                "fast_stack_status": (da_d.get("dispatch_eval") or {}).get("fast_stack_status"),
                "clean_bypass_max_abs_diff": (da_d.get("clean_bypass_parity") or {}).get("clean_bypass_max_abs_diff"),
                "billing_before": lm.get("billing_before"),
                "billing_after": lm.get("billing_after"),
            }
        )

    final_billing_run = next(
        (r for r in modal_runs if r.get("action_tag") == "eval_curve_arm_b_d750000"),
        modal_runs[-1] if modal_runs else None,
    )
    billing_after = dict(final_billing_run.get("billing_after") or {}) if final_billing_run else {}
    if billing_after:
        billing_after.setdefault("cap_usd", 27.5)
        if "compute_spend_usd" in billing_after:
            billing_after["within_cap"] = float(billing_after["compute_spend_usd"]) < float(billing_after["cap_usd"])

    # External checkpoints + modal sync assets (filenames + byte sizes + SHA-256s only)
    ext_ckpts_by_name: dict[str, dict[str, Any]] = {}
    sync_assets_p = out_dir / "modal_sync_assets_report.json"
    if sync_assets_p.is_file():
        aggregated_files.add(sync_assets_p)
        sa = json.loads(sync_assets_p.read_text(encoding="utf-8"))
        for asset in (sa.get("assets_manifest") or {}).get("assets", []):
            r_rel = str(asset.get("remote_rel", ""))
            if r_rel.endswith(".pt"):
                fn = Path(r_rel).name
                ext_ckpts_by_name[fn] = {
                    "filename": fn,
                    "size_bytes": asset.get("size_bytes"),
                    "sha256": asset.get("sha256"),
                    "source": "modal_sync_assets_report.json",
                }
    for sm_p in sorted(out_dir.glob("_ckpt_sync_manifest_*.json")):
        aggregated_files.add(sm_p)
        sm = json.loads(sm_p.read_text(encoding="utf-8"))
        for ck in sm.get("checkpoints", []):
            fn = str(ck.get("filename", ""))
            if fn:
                ext_ckpts_by_name[fn] = {
                    "filename": fn,
                    "size_bytes": ck.get("size_bytes"),
                    "sha256": ck.get("sha256"),
                    "source": sm_p.name,
                }

    phys_ref_block = (
        dict(cpu_physical_reference_check)
        if cpu_physical_reference_check is not None
        else {
            "status": "NOT_RUN_INLINE_IN_AGGREGATOR",
            "not_a_run_m3b_diagnostic_gpu_run": True,
            "gpu_spend_usd": 0.0,
            "phase1_512pair_p0_p1_table_status": "PENDING_PHASE1",
        }
    )

    source_artifacts = [
        {
            "filename": p.name,
            "bytes": int(p.stat().st_size),
            "sha256": sha256_file(p),
        }
        for p in sorted(aggregated_files, key=lambda x: x.name)
    ]

    ledger: dict[str, Any] = {
        "schema": "stage15_m3b_phase0_negative_closure_v1",
        "generated_utc": generated_utc or dt.datetime.now(dt.timezone.utc).isoformat(),
        "milestone": "M3B.2c",
        "path": "Path_B",
        "status": "V2_NEGATIVE_STOPPED_FOR_PHASE1",
        "curve_selection_status": str(sel_data["status"]),
        "should_extend_to_1_5m": bool(auto_ext.get("should_extend_to_1_5m", False)),
        "failure_diagnosis_label": str((sel_data.get("failure_diagnosis") or {}).get("diagnosis", "zero_gap_failure")),
        "protocol_attestations": {
            "qual_opened": False,
            "qual_bridge_opened": False,
            "opened_panels": dict(opened_ledger.get("panels", {})),
            "ad_hoc_v2_gpu_diagnostics_launched": False,
            "in_proj_ab_lora_launched": False,
            "givens_mixed_launched": False,
            "selected_arm": sel_data.get("curve_selection", {}).get("selected_arm"),
            "selected_dose_tokens": sel_data.get("curve_selection", {}).get("selected_dose_tokens"),
            "handoff_target": "Phase 1 (P0/P1 Frozen-Token Legibility Probe)",
            "qual_artifacts_present": qual_artifacts,
            "diagnostic_artifacts_present": diag_artifacts,
        },
        "frozen_baselines": frozen_baselines,
        "training_telemetry": training_telemetry,
        "curve_and_donor_by_dose": curve_and_donor_by_dose,
        "auto_extend_500k_to_750k": auto_ext,
        "failure_diagnosis_and_probe_evidence": {
            "curve_selection_750k": sel_data.get("failure_diagnosis"),
            "probe_evidence_all_doses": probe_evidence_all_doses,
        },
        "cpu_physical_reference_check_on_curve_panel": phys_ref_block,
        "ebq_4cell_and_0_32_96_trajectories": ebq_4cell_and_0_32_96_trajectories,
        "reload_reverification_by_dose": reload_reverification_by_dose,
        "hardware_and_resource_closure": {
            "hardware_provenance": sel_data.get("hardware_provenance"),
            "modal_runs": modal_runs,
            "modal_billing_final_snapshot": billing_after,
            "all_containers_clean": bool(modal_runs) and all(r["container_check_clean"] for r in modal_runs),
            "external_checkpoints": [ext_ckpts_by_name[k] for k in sorted(ext_ckpts_by_name.keys())],
        },
        "source_artifacts": source_artifacts,
    }

    if output_json is not None:
        json_p = Path(output_json).resolve()
        _write_sanitized_json(json_p, ledger)
        ledger = json.loads(json_p.read_text(encoding="utf-8"))

    if output_md is not None:
        md_p = Path(output_md).resolve()
        md_p.parent.mkdir(parents=True, exist_ok=True)
        md_text = render_m3b_phase0_negative_closure_markdown(ledger)
        md_p.write_text(sanitize_for_hygiene(md_text), encoding="utf-8")

    return ledger


def render_m3b_phase0_negative_closure_markdown(ledger: Mapping[str, Any]) -> str:
    """Render a clean, hygiene-safe Markdown report for M3B.2c Path B Phase 0 negative closure."""
    lines: list[str] = []
    att = ledger.get("protocol_attestations", {})
    lines.append("# M3B.2c Path B — Honest Phase 0 Negative Closure Report")
    lines.append("")
    lines.append(f"- **Schema**: `{ledger.get('schema')}`")
    lines.append(f"- **Generated UTC**: `{ledger.get('generated_utc')}`")
    lines.append(f"- **Milestone / Path**: `{ledger.get('milestone')}` / `{ledger.get('path')}`")
    lines.append(f"- **Verdict Status**: `{ledger.get('status')}`")
    lines.append(f"- **Curve Selection Status**: `{ledger.get('curve_selection_status')}`")
    lines.append(f"- **Auto-Extend (`500k -> 750k`)**: `should_extend_to_1_5m = {ledger.get('should_extend_to_1_5m')}`")
    lines.append(f"- **Failure Diagnosis Label**: `{ledger.get('failure_diagnosis_label')}`")
    lines.append(f"- **Handoff Target**: `{att.get('handoff_target')}`")
    lines.append("")
    lines.append("## 1. Protocol & Non-Opening Attestations")
    lines.append("")
    lines.append(f"- `qual_opened`: `{att.get('qual_opened')}`")
    lines.append(f"- `qual_bridge_opened`: `{att.get('qual_bridge_opened')}`")
    lines.append(f"- `opened_panels`: `{json.dumps(att.get('opened_panels', {}))}`")
    lines.append(f"- `ad_hoc_v2_gpu_diagnostics_launched`: `{att.get('ad_hoc_v2_gpu_diagnostics_launched')}`")
    lines.append(f"- `in_proj_ab_lora_launched`: `{att.get('in_proj_ab_lora_launched')}`")
    lines.append(f"- `givens_mixed_launched`: `{att.get('givens_mixed_launched')}`")
    lines.append("")

    # Frozen baselines
    lines.append("## 2. Frozen Baselines & Cross-Device Parity")
    lines.append("")
    frz = ledger.get("frozen_baselines", {})
    for b_key, label in (("active_l4", "Active L4 (`B=8`, `equal_len_scored_exact`)"), ("archived_a100", "Archived A100 (`B=1`, `b1_authoritative`)")):
        b_rec = frz.get(b_key)
        if not isinstance(b_rec, Mapping):
            continue
        hw = b_rec.get("hardware") or {}
        by_fam = b_rec.get("by_family") or {}
        amp = by_fam.get("amplitude_ordering") or {}
        frq = by_fam.get("signed_frequency_offset") or {}
        c5 = by_fam.get("c5_relative_phase") or {}
        cd = b_rec.get("cont_diag") or {}
        lines.append(
            f"- **{label}** (`{b_rec.get('filename')}`, `{hw.get('gpu_name')}`): "
            f"amp={amp.get('both_correct_count', 0)}/{amp.get('num_pairs', 0)} ({amp.get('both_correct_acc', 0.0):.4f}), "
            f"freq={frq.get('both_correct_count', 0)}/{frq.get('num_pairs', 0)} ({frq.get('both_correct_acc', 0.0):.4f}), "
            f"c5={c5.get('both_correct_count', 0)}/{c5.get('num_pairs', 0)} ({c5.get('both_correct_acc', 0.0):.4f}), "
            f"cont_diag={cd.get('both_correct_count', 0)}/{cd.get('num_pairs', 0)} ({cd.get('both_correct_acc', 0.0):.4f})"
        )
    parity = (frz.get("cross_device_parity") or {}).get("summary")
    if isinstance(parity, Mapping):
        lines.append(
            f"- **A100 (`B=1`) vs L4 (`B=8`) Parity** (`{parity.get('total_rows')}` rows / `{parity.get('total_pairs')}` pairs): "
            f"row_correct_agree={parity.get('overall_correct_agreement_rate'):.6f}, "
            f"pair_both_agree={parity.get('overall_pair_both_correct_agreement_rate'):.6f}, "
            f"parsed_agree={parity.get('overall_parsed_agreement_rate'):.6f}"
        )
    lines.append("")

    # Training telemetry
    lines.append("## 3. Training Telemetry (`750k` Target)")
    lines.append("")
    lines.append("| Arm | Provisioned GPU | Updates | Tokens | Start/End Grounded CE | Frontend SHA Unchanged | Max Q Delta | `log_beta` Unchanged |")
    lines.append("|---|---|---:|---:|---|---|---|---|")
    tr_map = ledger.get("training_telemetry", {})
    for arm_name in ("arm_a", "arm_b"):
        tr = tr_map.get(arm_name)
        if not isinstance(tr, Mapping):
            continue
        hw = tr.get("provisioned_hardware") or {}
        hs = tr.get("history_summary") or {}
        fw = hs.get("first_window") or {}
        lw = hs.get("last_window") or {}
        lines.append(
            f"| `{arm_name}` | `{hw.get('gpu_name')}` | {tr.get('num_updates')} | {tr.get('processed_student_tokens')} | "
            f"{fw.get('grounded_ce')} -> {lw.get('grounded_ce')} | `{tr.get('frontend_state_unchanged')}` | "
            f"{tr.get('max_q_delta')} | `{tr.get('log_beta_unchanged')}` |"
        )
    lines.append("")

    # Curve + Donor + Cont-angle
    lines.append("## 4. Curve Margins, Donor Tracking & Continuous-Angle Diagnostics")
    lines.append("")
    lines.append("| Dose | Arm | Worst Margin | Amp (`p / s / b_14b / b_cur / m`) | Freq (`p / m`) | C5 (`p / m`) | Amp Donor (`both / marg / repro`) | ContAngle (`both / donor_repro / c5_pow_eq`) |")
    lines.append("|---:|---|---:|---|---|---|---|---|")
    curve_map = ledger.get("curve_and_donor_by_dose", {})
    for d_str in sorted(curve_map.keys(), key=int):
        for arm_name in ("arm_a", "arm_b"):
            entry = curve_map[d_str].get(arm_name)
            if not isinstance(entry, Mapping):
                continue
            pf = entry.get("per_family") or {}
            amp = pf.get("amplitude_ordering") or {}
            frq = pf.get("signed_frequency_offset") or {}
            c5 = pf.get("c5_relative_phase") or {}
            cd = entry.get("continuous_angle_diag") or {}
            cds = cd.get("scores") or {}
            c5sep = cd.get("c5_collision_separation") or {}
            b_cur_s = "null" if amp.get("b_cur") is None else f"{amp['b_cur']:.3f}"
            lines.append(
                f"| {d_str} | `{arm_name}` | {entry.get('worst_margin'):.4f} | "
                f"{amp.get('p', 0.0):.3f} / {amp.get('s', 0.0):.3f} / {amp.get('b_14b', 0.0):.3f} / {b_cur_s} / {amp.get('margin', 0.0):.3f} | "
                f"{frq.get('p', 0.0):.3f} / {frq.get('margin', 0.0):.3f} | "
                f"{c5.get('p', 0.0):.3f} / {c5.get('margin', 0.0):.3f} | "
                f"{amp.get('swap_donor_correct_both_acc', 0.0):.3f} / {amp.get('swap_donor_correct_marginal_acc', 0.0):.3f} / {amp.get('donor_prediction_reproduction_rate', 0.0):.3f} | "
                f"{cds.get('both_correct_acc', 0.0):.3f} / {cds.get('donor_prediction_reproduction_rate', 0.0):.3f} / {c5sep.get('power_only_equal_count', 0)}/{c5sep.get('num_pairs', 0)} |"
            )
    lines.append("")

    # Auto-extend + Probe evidence
    lines.append("## 5. `500k -> 750k` Auto-Extend & `probe_evidence`")
    lines.append("")
    ext_arms = (ledger.get("auto_extend_500k_to_750k") or {}).get("arms") or {}
    for arm_name in ("arm_a", "arm_b"):
        ea = ext_arms.get(arm_name)
        if isinstance(ea, Mapping):
            lines.append(
                f"- **`{arm_name}` Auto-Extend (`n_boot={ea.get('n_boot')}`, `alpha={ea.get('alpha')}`)**: "
                f"`500k={ea.get('worst_margin_500k')}`, `750k={ea.get('worst_margin_750k')}`, "
                f"`delta={ea.get('delta_margin_500k_to_750k')}`, `lcb90={ea.get('bootstrap_lcb90')}`, "
                f"`qualifies={ea.get('qualifies_for_extension')}`"
            )
    lines.append("")
    lines.append("| Arm | Dose | `gap0_ll` | `gap0_pos` | `gap0_ebq` | `d32` | `d96` | `gap96_pos` | `useful_0` | `decayed` | Diagnosis |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---|---|---|")
    for pe in (ledger.get("failure_diagnosis_and_probe_evidence") or {}).get("probe_evidence_all_doses", []):
        lines.append(
            f"| `{pe.get('arm')}` | {pe.get('dose_tokens')} | {pe.get('gap0_mean_ll_margin'):+.6f} | "
            f"{pe.get('gap0_both_margin_pos_rate'):.4f} | {pe.get('gap0_ebq_both_acc'):.4f} | "
            f"{pe.get('gap32_margin_delta_vs_gap0'):+.6f} | {pe.get('gap96_margin_delta_vs_gap0'):+.6f} | "
            f"{pe.get('gap96_both_margin_pos_rate'):.4f} | `{pe.get('useful_zero_gap')}` | "
            f"`{pe.get('decayed_with_delay')}` | `{pe.get('indicated_diagnostic')}` |"
        )
    lines.append("")

    # CPU physical reference check
    lines.append("## 6. CPU-Only `score_independent_physical_reference` Check (Curve Panel)")
    lines.append("")
    pref = ledger.get("cpu_physical_reference_check_on_curve_panel") or {}
    lines.append(f"- **Status**: `{pref.get('status')}` (GPU spend: `${pref.get('gpu_spend_usd', 0.0):.2f}`, Phase 1 512-pair P0/P1 table: `{pref.get('phase1_512pair_p0_p1_table_status')}`)")
    for arm_k, label in (("arm_a_frozen_stage14b", "Arm A (Frozen Stage 14B)"), ("arm_b_tok750000", "Arm B (750k Joint QR)")):
        ar = pref.get(arm_k)
        if isinstance(ar, Mapping) and isinstance(ar.get("result"), Mapping):
            fams = ar["result"].get("families") or {}
            parts = [
                f"{f}: raw={fv.get('raw_both_correct_acc'):.3f}, bf16_inv={fv.get('bf16_inverted_both_correct_acc'):.3f}"
                for f, fv in fams.items()
            ]
            lines.append(
                f"- **{label}** (`{ar.get('checkpoint_filename')}`, `wall={ar.get('wall_s')}s`): "
                + "; ".join(parts)
                + f" (`all_raw={ar['result'].get('all_raw_recovered')}`, `all_bf16_inv={ar['result'].get('all_bf16_inverted_recovered')}`)"
            )
    lines.append("")

    # EBQ 4-cell & 0/32/96 + DeltaNet
    lines.append("## 7. 4-Cell `B=1` EBQ, `0/32/96` Delay Trajectories & 24-Layer DeltaNet Summary")
    lines.append("")
    lines.append("| Dose | Arm | `nat/nat` | `nat/adp` | `adp/nat` | `adp/adp` | `adp/adp` `gap0 -> gap32 -> gap96` LL (`first_diff` / `both_pos`) |")
    lines.append("|---:|---|---:|---:|---:|---:|---|")
    ebq_map = ledger.get("ebq_4cell_and_0_32_96_trajectories", {})
    for d_str in sorted(ebq_map.keys(), key=int):
        for arm_name in ("arm_a", "arm_b"):
            er = ebq_map[d_str].get(arm_name)
            if not isinstance(er, Mapping):
                continue
            cb = er.get("cell_both_acc") or {}
            gp = er.get("gap_probe") or {}
            c0 = ((gp.get("0") or {}).get("cells") or {}).get("adapted_write_adapted_read") or {}
            c32 = ((gp.get("32") or {}).get("cells") or {}).get("adapted_write_adapted_read") or {}
            c96 = ((gp.get("96") or {}).get("cells") or {}).get("adapted_write_adapted_read") or {}
            lines.append(
                f"| {d_str} | `{arm_name}` | {cb.get('native_write_native_read', 0.0):.4f} | "
                f"{cb.get('native_write_adapted_read', 0.0):.4f} | {cb.get('adapted_write_native_read', 0.0):.4f} | "
                f"{cb.get('adapted_write_adapted_read', 0.0):.4f} | "
                f"{c0.get('mean_ll_margin', 0.0):+.4f} ({c0.get('mean_first_diff_margin', 0.0):+.4f}/{c0.get('both_margin_pos_rate', 0.0):.3f}) -> "
                f"{c32.get('mean_ll_margin', 0.0):+.4f} ({c32.get('mean_first_diff_margin', 0.0):+.4f}/{c32.get('both_margin_pos_rate', 0.0):.3f}) -> "
                f"{c96.get('mean_ll_margin', 0.0):+.4f} ({c96.get('mean_first_diff_margin', 0.0):+.4f}/{c96.get('both_margin_pos_rate', 0.0):.3f}) |"
            )
    lines.append("")
    lines.append("### DeltaNet `24/24` Layer Gate Summary (`750k`, `gap=96`)")
    lines.append("")
    lines.append("| Arm | Stage | Layers Observed | Real Qwen Params | `mean_step_log_decay` | `mean_retention_exp_cum_g` | `mean_beta` |")
    lines.append("|---|---|---:|---|---:|---:|---:|")
    max_d_str = max(ebq_map.keys(), key=int) if ebq_map else ""
    if max_d_str:
        for arm_name in ("arm_a", "arm_b"):
            dn96 = (((ebq_map[max_d_str].get(arm_name) or {}).get("gap_probe") or {}).get("96") or {}).get("deltanet") or {}
            stages_dn = dn96.get("stages") or {}
            for st_name in ("signal", "gap", "post_prompt", "answer_prefix", "answer_suffix", "all"):
                st = stages_dn.get(st_name)
                if not isinstance(st, Mapping):
                    continue
                lines.append(
                    f"| `{arm_name}` | `{st_name}` | {st.get('num_deltanet_layers_observed')} | "
                    f"`{st.get('all_real_qwen_params')}` | {st.get('mean_step_log_decay', 0.0):.6f} | "
                    f"{st.get('mean_retention_exp_cum_g', 0.0):.6f} | {st.get('mean_beta', 0.0):.6f} |"
                )
    lines.append("")

    # Reload reverification
    lines.append("## 8. Reload Re-Verification & Geometry Invariants")
    lines.append("")
    lines.append("| Dose | Arm | Passed | Clean Bypass Diff | Isometry Max Err | BF16 NRMSE `<2%` | Silence Max | Weak `-30 dBc` | C5 Pow Equal |")
    lines.append("|---:|---|---|---:|---:|---:|---:|---:|---|")
    rel_map = ledger.get("reload_reverification_by_dose", {})
    for d_str in sorted(rel_map.keys(), key=int):
        for arm_name in ("arm_a", "arm_b"):
            rv = rel_map[d_str].get(arm_name)
            if not isinstance(rv, Mapping):
                continue
            c5a = rv.get("c5_collision_admission") or {}
            lines.append(
                f"| {d_str} | `{arm_name}` | `{rv.get('passed')}` | {rv.get('clean_bypass_max_abs_diff')} | "
                f"{rv.get('isometry_max_error'):.3e} | {rv.get('bf16_nrmse_lt_2pct_frac')} | "
                f"{rv.get('silence_max_abs')} | {rv.get('weak_30dbc_recovery')} | "
                f"{c5a.get('power_only_equal_count')}/{c5a.get('num_pairs')} |"
            )
    lines.append("")

    # Hardware & Billing closure
    lines.append("## 9. Hardware Provenance & Modal Billing Closure")
    lines.append("")
    hw_res = ledger.get("hardware_and_resource_closure") or {}
    bill = hw_res.get("modal_billing_final_snapshot") or {}
    lines.append(
        f"- **Final Modal Billing Snapshot**: `compute_spend_usd=${bill.get('compute_spend_usd')}`, "
        f"`metered_cost_usd=${bill.get('metered_cost_usd')}`, `billed_cost_usd=${bill.get('billed_cost_usd')}`, "
        f"`cap_usd=${bill.get('cap_usd')}`, `within_cap={bill.get('within_cap')}`"
    )
    lines.append(f"- **All Modal Containers Clean (`[]`)**: `{hw_res.get('all_containers_clean')}`")
    lines.append(f"- **External Checkpoints Registered**: `{len(hw_res.get('external_checkpoints', []))}` (filenames + byte sizes + SHA-256s only; zero local paths)")
    lines.append("")
    return sanitize_for_hygiene("\n".join(lines).rstrip() + "\n")


def _load_opened_panels_ledger(out_dir: Path) -> dict[str, Any]:
    ledger_p = out_dir / "pilot_v2_opened_panels.json"
    panels: dict[str, Any] = {}
    if ledger_p.is_file():
        try:
            data = json.loads(ledger_p.read_text(encoding="utf-8"))
            if isinstance(data, Mapping) and isinstance(data.get("panels"), Mapping):
                panels.update({str(k): v for k, v in data["panels"].items()})
        except Exception:
            pass
    if "qual" not in panels and (out_dir / "pilot_v2_qual_report.json").is_file():
        try:
            qr = json.loads((out_dir / "pilot_v2_qual_report.json").read_text(encoding="utf-8"))
            if isinstance(qr, Mapping) and isinstance(qr.get("qualification_result"), Mapping):
                panels["qual"] = {
                    "recorded_utc": qr.get("generated_utc"),
                    "passed": qr["qualification_result"].get("passed"),
                    "source": "pilot_v2_qual_report.json",
                }
        except Exception:
            pass
    if "qual_bridge" not in panels and (out_dir / "pilot_v2_bridge_qual_report.json").is_file():
        try:
            br = json.loads((out_dir / "pilot_v2_bridge_qual_report.json").read_text(encoding="utf-8"))
            if isinstance(br, Mapping) and isinstance(br.get("qual_bridge_result"), Mapping):
                panels["qual_bridge"] = {
                    "recorded_utc": br.get("generated_utc"),
                    "passed": br.get("passed"),
                    "source": "pilot_v2_bridge_qual_report.json",
                }
        except Exception:
            pass
    return {"schema": "stage15_m3b_opened_panels_v1", "panels": panels}


def _record_opened_panel_ledger(out_dir: Path, panel_id: str, meta: Mapping[str, Any]) -> None:
    ledger = _load_opened_panels_ledger(out_dir)
    ledger["panels"][str(panel_id)] = {
        **dict(meta),
        "recorded_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
    }
    _write_sanitized_json(out_dir / "pilot_v2_opened_panels.json", ledger)


def _resolve_m3b_curve_selection_params(
    *,
    sub_action: str,
    out_dir: Path,
    curve_selection_json: Path | str | None,
    arm: str | None,
    target_tokens: int | None,
    require_arm_b: bool = False,
) -> tuple[str, int, Path | None]:
    if require_arm_b and arm is not None and str(arm) != "arm_b":
        raise RuntimeError(f"Refusing {sub_action}: transfer bridge only supports arm='arm_b', got {arm!r}")

    cs_p = (
        Path(curve_selection_json).resolve()
        if curve_selection_json is not None and str(curve_selection_json).strip()
        else (out_dir / "pilot_v2_curve_selection.json")
    )
    explicit_cs = curve_selection_json is not None and str(curve_selection_json).strip() != ""
    if (arm is None and not require_arm_b) or target_tokens is None or explicit_cs or cs_p.is_file():
        if not cs_p.is_file():
            raise FileNotFoundError(
                f"Missing curve selection JSON for {sub_action}: {cs_p}. "
                "Run m3b_select_curve first or provide --curve-selection-json."
            )
        cs_data = json.loads(cs_p.read_text(encoding="utf-8"))
        status = cs_data.get("status")
        if status != "CURVE_SELECTED":
            raise RuntimeError(
                f"Refusing {sub_action}: curve selection status is {status!r} (expected 'CURVE_SELECTED') in {cs_p}"
            )
        sel = cs_data.get("curve_selection")
        if not isinstance(sel, Mapping) or not sel.get("found_pass"):
            raise RuntimeError(f"Invalid CURVE_SELECTED payload in {cs_p}: {sel!r}")
        sel_arm = str(sel.get("selected_arm", ""))
        if sel_arm not in ("arm_a", "arm_b"):
            raise RuntimeError(f"Invalid selected_arm {sel_arm!r} in {cs_p}")
        sel_tok = sel.get("selected_dose_tokens")
        if sel_tok is None or int(sel_tok) <= 0:
            raise RuntimeError(f"Invalid selected_dose_tokens {sel_tok!r} in {cs_p}")
        sel_tok_i = int(sel_tok)

        if require_arm_b and sel_arm != "arm_b":
            raise RuntimeError(
                f"Refusing {sub_action}: selected_arm in {cs_p} is {sel_arm!r}, but bridge only applies when selected_arm == 'arm_b'."
            )
        if arm is not None and str(arm) != sel_arm:
            raise ValueError(
                f"Explicit arm={arm!r} conflicts with CURVE_SELECTED selected_arm={sel_arm!r} in {cs_p}"
            )
        if target_tokens is not None and int(target_tokens) != sel_tok_i:
            raise ValueError(
                f"Explicit target_tokens={int(target_tokens)} conflicts with CURVE_SELECTED selected_dose_tokens={sel_tok_i} in {cs_p}"
            )
        return sel_arm, sel_tok_i, cs_p

    return ("arm_b" if require_arm_b else str(arm)), int(target_tokens), None


def run_m3b_eval_qual(
    *,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    output_dir: Path | str,
    checkpoint_dir: Path | str,
    arm: Literal["arm_a", "arm_b"] | None = None,
    target_tokens: int | None = None,
    curve_selection_json: Path | str | None = None,
    output_json: Path | str | None = None,
    opened_panels_guard: set[str] | None = None,
    device: torch.device | str | None = None,
) -> dict[str, Any]:
    """M3B sub-action: reload (arm*, T*) and run one-shot B=1 qualification on sealed 500-pair qual panel."""
    if arm is not None and arm not in ("arm_a", "arm_b"):
        raise ValueError(f"Expected arm in ('arm_a', 'arm_b'), got {arm!r}")
    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    resolved_arm, t_star, _ = _resolve_m3b_curve_selection_params(
        sub_action="eval_qual",
        out_dir=out_dir,
        curve_selection_json=curve_selection_json,
        arm=arm,
        target_tokens=target_tokens,
        require_arm_b=False,
    )
    ledger = _load_opened_panels_ledger(out_dir)
    guard = (set(opened_panels_guard) if opened_panels_guard is not None else set()) | set(ledger["panels"].keys())
    if "qual" in guard:
        raise RuntimeError("One-shot qualification violation: panel 'qual' was already opened once!")

    resolved_device, embed_dtype = _resolve_m3b_device_and_dtype(device)
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    _assert_authoritative_b1_config(cfg)
    curve_bsz, curve_eq, _ = resolve_non_ebq_curve_eval_batch_strategy(cfg)
    ckpt_dir = Path(checkpoint_dir).resolve()
    s14b_cfg = cfg["stage14b_checkpoint"]
    lora_cfg = cfg["lora"]
    tr_cfg = cfg["training"]
    ev_cfg = cfg["eval"]
    gates_cfg = cfg["pilot_gates"]
    seed = int(cfg["pilot"]["seed"])

    fe_14b, fe_info = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=resolved_device,
        freeze_all=True,
    )
    fe_pow = ReversibleIQFrontend(
        hidden_size=int(fe_info["hidden_size"]),
        beta_init=1.0,
        learn_beta=True,
        ablation_mode="power_only",
        seed=14001,
    ).to(device=resolved_device)
    fe_pow.load_state_dict(fe_14b.state_dict(), strict=True)
    fe_pow.eval()

    fe_win, _ = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=resolved_device,
        freeze_all=(resolved_arm == "arm_a"),
    )
    model, tokenizer, _ = _load_qwen35_with_gated_lora(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=resolved_device,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
        drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
        seed=seed,
    )

    qual_suites = generate_m3b_qual_panels(
        bridge=False,
        pairs_per_family=int(ev_cfg.get("qual_pairs_per_family", 500)),
        seed=int(ev_cfg.get("qual_seed", 152200)),
        c5_power_check_frontend=fe_pow,
    )
    cont_diag_suite = generate_continuous_angle_diag_suite(
        num_pairs=int(ev_cfg.get("continuous_angle_diag_pairs", 200)),
        seed=int(ev_cfg.get("cont_angle_seed", 152400)),
        c5_power_check_frontend=fe_pow,
    )

    win_ckpt = ckpt_dir / f"stage15_m3b_{resolved_arm}_s{seed}_tok{t_star}.pt"
    tr_reload, reload_inv = resume_and_reverify_stage15_checkpoint(
        model=model,
        frontend=fe_win,
        tokenizer=tokenizer,
        checkpoint_path=win_ckpt,
        c5_suite=qual_suites["c5_relative_phase"],
        expected_arm="prefix_latched",
        expected_seed=seed,
        device=resolved_device,
        embed_dtype=embed_dtype,
        num_stress_pages=int(ev_cfg.get("reversibility_stress_pages", 1000)),
        num_weak_cases=int(ev_cfg.get("reversibility_weak_cases", 200)),
        c5_batch_size=int(ev_cfg.get("c5_batch_size", 16)),
    )

    ev_max_new = int(ev_cfg.get("max_new_tokens", 96))
    ev_max_seq = int(tr_cfg["max_seq_len"])
    ev_think = bool(tr_cfg.get("enable_thinking", False))

    frz14b_cont_diag = evaluate_paired_suites_b1_rows(
        frontend=fe_14b,
        model=model,
        tokenizer=tokenizer,
        suites={"c5_relative_phase": cont_diag_suite},
        gate_mode="frozen",
        device=resolved_device,
        embed_dtype=embed_dtype,
        batch_size=curve_bsz,
        equal_length_buckets=curve_eq,
        max_new_tokens=ev_max_new,
        max_seq_len=ev_max_seq,
        enable_thinking=ev_think,
        include_swaps=False,
    )["intact_rows_by_family"]["c5_relative_phase"]
    cont_diag = _eval_cont_diag_for_frontend(
        fe_eval=fe_win,
        arm_name=resolved_arm,
        eval_model=model,
        tokenizer=tokenizer,
        cont_diag_suite=cont_diag_suite,
        frz14b_cont_diag=frz14b_cont_diag,
        cfg=cfg,
        device=resolved_device,
        embed_dtype=embed_dtype,
        eval_batch_size=curve_bsz,
        equal_length_buckets=curve_eq,
    )

    frz14b_qual = evaluate_paired_suites_b1_rows(
        frontend=fe_14b,
        model=model,
        tokenizer=tokenizer,
        suites=qual_suites,
        gate_mode="frozen",
        device=resolved_device,
        embed_dtype=embed_dtype,
        batch_size=1,
        equal_length_buckets=True,
        max_new_tokens=ev_max_new,
        max_seq_len=ev_max_seq,
        enable_thinking=ev_think,
        include_swaps=False,
    )["intact_rows_by_family"]
    win_qual_rows = evaluate_paired_suites_b1_rows(
        frontend=fe_win,
        model=model,
        tokenizer=tokenizer,
        suites=qual_suites,
        gate_mode="prefix_latched",
        device=resolved_device,
        embed_dtype=embed_dtype,
        batch_size=1,
        equal_length_buckets=True,
        max_new_tokens=ev_max_new,
        max_seq_len=ev_max_seq,
        enable_thinking=ev_think,
        include_swaps=True,
    )
    frz_cur_qual = (
        evaluate_paired_suites_b1_rows(
            frontend=fe_win,
            model=model,
            tokenizer=tokenizer,
            suites=qual_suites,
            gate_mode="frozen",
            device=resolved_device,
            embed_dtype=embed_dtype,
            batch_size=1,
            equal_length_buckets=True,
            max_new_tokens=ev_max_new,
            max_seq_len=ev_max_seq,
            enable_thinking=ev_think,
            include_swaps=False,
        )["intact_rows_by_family"]
        if resolved_arm == "arm_b"
        else None
    )
    qual_result = evaluate_one_shot_qualification(
        qual_suites,
        intact_rows_by_family=win_qual_rows["intact_rows_by_family"],
        swap_rows_by_family=win_qual_rows["swap_rows_by_family"],
        frozen_14b_rows_by_family=frz14b_qual,
        frozen_b_current_rows_by_family=frz_cur_qual,
        require_frozen_b_current=(resolved_arm == "arm_b"),
        both_correct_min_count=int(gates_cfg.get("qual_both_correct_min_count", 350)),
        lead_min_count=int(gates_cfg.get("qual_lead_min_count", 75)),
        panel_id="qual",
        opened_panels_guard=guard,
    )
    if opened_panels_guard is not None:
        opened_panels_guard.add("qual")

    payload = {
        "schema": "stage15_m3b_qual_report_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "arm": resolved_arm,
        "target_tokens": t_star,
        "qualification_batch_size": 1,
        "checkpoint_filename": tr_reload["checkpoint_filename"],
        "checkpoint_sha256": tr_reload["checkpoint_sha256"],
        "learned_frontend_sha256": compute_state_dict_sha256(fe_win.state_dict()),
        "reload_reverification": reload_inv,
        "continuous_angle_diag": cont_diag,
        "qualification_result": qual_result,
    }
    target_json = Path(output_json).resolve() if output_json else (out_dir / "pilot_v2_qual_report.json")
    _write_sanitized_json(target_json, payload)
    _record_opened_panel_ledger(
        out_dir,
        "qual",
        {
            "arm": resolved_arm,
            "target_tokens": t_star,
            "passed": bool(qual_result["passed"]),
            "checkpoint_filename": tr_reload["checkpoint_filename"],
        },
    )
    return json.loads(target_json.read_text(encoding="utf-8"))


def run_m3b_train_bridge(
    *,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    output_dir: Path | str,
    checkpoint_dir: Path | str,
    target_tokens: int | None = None,
    arm: Literal["arm_a", "arm_b"] | None = None,
    curve_selection_json: Path | str | None = None,
    arm_b_checkpoint: Path | str | None = None,
    bridge_manifest_path: Path | str | None = None,
    resume_checkpoint: Path | str | None = None,
    real_iq_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    max_wall_s: float | None = None,
    save_every_updates: int | None = None,
    output_json: Path | str | None = None,
    device: torch.device | str | None = None,
) -> dict[str, Any]:
    """M3B sub-action: freeze Arm B frontend at T*, discard LoRA, train fresh prefix_latched LoRA on bridge stream."""
    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    _, t_star, _ = _resolve_m3b_curve_selection_params(
        sub_action="train_bridge",
        out_dir=out_dir,
        curve_selection_json=curve_selection_json,
        arm=arm,
        target_tokens=target_tokens,
        require_arm_b=True,
    )
    resolved_device, embed_dtype = _resolve_m3b_device_and_dtype(device)
    t_pipeline = time.perf_counter()
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    ckpt_dir = Path(checkpoint_dir).resolve()
    ckpt_dir.mkdir(parents=True, exist_ok=True)
    s14b_cfg = cfg["stage14b_checkpoint"]
    lora_cfg = cfg["lora"]
    tr_cfg = cfg["training"]
    seed = int(cfg["pilot"]["seed"])

    arm_b_ckpt_p = (
        Path(arm_b_checkpoint).resolve()
        if arm_b_checkpoint is not None and str(arm_b_checkpoint).strip()
        else (ckpt_dir / f"stage15_m3b_arm_b_s{seed}_tok{t_star}.pt")
    )
    if not arm_b_ckpt_p.is_file():
        raise FileNotFoundError(f"Missing Arm B checkpoint for transfer bridge: {arm_b_ckpt_p}")
    arm_b_pay = torch.load(arm_b_ckpt_p, map_location="cpu", weights_only=False)
    fe_b, _ = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=resolved_device,
        freeze_all=True,
    )
    fe_b.load_state_dict(
        {k: v.to(device=resolved_device, dtype=fe_b.state_dict()[k].dtype) for k, v in arm_b_pay["frontend_state_dict"].items()},
        strict=True,
    )
    configure_frontend_trainability(fe_b, train_frontend=False)
    iso_err = fe_b.max_isometry_error()
    if iso_err["max"] >= 1e-4:
        raise RuntimeError(f"Arm B learned frontend failed isometry before bridge: {iso_err}")
    del arm_b_pay
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    fe_pow = ReversibleIQFrontend(
        hidden_size=int(fe_b.hidden_size),
        beta_init=1.0,
        learn_beta=True,
        ablation_mode="power_only",
        seed=14001,
    ).to(device=resolved_device)
    fe_pow.load_state_dict(fe_b.state_dict(), strict=True)
    fe_pow.eval()

    model_bridge, tokenizer, _ = _load_qwen35_with_gated_lora(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=resolved_device,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
        drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
        seed=seed,
    )

    bridge_pairs = generate_m3b_train_twins(
        num_pairs=int(tr_cfg.get("train_twin_pairs", 4500)),
        family_weights=tr_cfg.get("family_mix", M3B_TRAIN_FAMILY_MIX),
        seed=int(tr_cfg.get("train_seed", seed)),
        split="train",
        group_tag=str(tr_cfg.get("bridge_group_tag", "m3b_bridge")),
        c5_power_check_frontend=fe_pow,
    )
    bridge_exs = flatten_m3b_twin_pairs(bridge_pairs, shuffle_pairs=True, seed=seed + 901)
    bridge_anchors = generate_m3b_anchor_candidates(
        num_candidates=int(tr_cfg.get("anchor_candidates_num", 4500)),
        seed=int(tr_cfg.get("anchor_seed", seed)),
        split="train_bridge",
        group_tag="m3b_bridge_anchor",
    )
    real_iq_pool, real_pool_audit = build_train_real_iq_pool(
        tr_cfg["real_iq_train_assets"],
        local_real_dir=real_iq_dir,
        cache_dir=public_cache_dir,
        max_pages_per_asset=int(tr_cfg.get("max_real_pages_per_asset", 128)),
        min_pages=128,
        allow_remote_fetch=True,
    )
    br_cfg = cfg.get("pretrain_artifacts", {}).get("bridge_stream_manifest", {})
    br_fname = str(br_cfg.get("filename", "m3b_bridge_pretokenized_stream.pt"))
    br_manifest_p = (
        Path(bridge_manifest_path).resolve()
        if bridge_manifest_path is not None and str(bridge_manifest_path).strip()
        else (ckpt_dir / br_fname)
    )
    target_g_toks = int(tr_cfg.get("max_grounded_student_tokens", 1_125_000))
    exp_br_sha = (
        str(br_cfg["manifest_sha256"])
        if (br_manifest_p.is_file() and target_g_toks == 1_125_000 and seed == 15002 and br_cfg.get("manifest_sha256"))
        else None
    )
    bridge_manifest = build_or_load_m3b_pretokenized_stream(
        grounded_examples=bridge_exs,
        anchors=bridge_anchors,
        real_iq_pool=real_iq_pool,
        tokenizer=tokenizer,
        arm="prefix_latched",
        target_grounded_tokens=target_g_toks,
        target_anchor_tokens=int(tr_cfg.get("max_anchor_student_tokens", 375_000)),
        grad_accum_target_tokens=int(tr_cfg["grad_accum_target_tokens"]),
        max_seq_len=int(tr_cfg["max_seq_len"]),
        enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        anchor_attach_seed=seed + 902,
        manifest_path=br_manifest_p,
        expected_manifest_sha256=exp_br_sha,
        load_if_exists=True,
    )

    bridge_train_summary = train_stage15_m3b_arm(
        arm="prefix_latched",
        arm_tag="bridge",
        seed=seed,
        train_frontend=False,
        model=model_bridge,
        tokenizer=tokenizer,
        frontend=fe_b,
        stream_manifest=bridge_manifest,
        grounded_examples_by_id={ex.example_id: ex for ex in bridge_exs},
        anchors_by_id={str(a["anchor_id"]): a for a in bridge_anchors},
        real_iq_pool=real_iq_pool,
        cfg=cfg,
        checkpoint_dir=ckpt_dir,
        device=resolved_device,
        embed_dtype=embed_dtype,
        stop_at_tokens=t_star,
        checkpoints_at_tokens=[t_star],
        resume_checkpoint_path=resume_checkpoint,
        max_wall_s=max_wall_s,
        t_pipeline_start=t_pipeline,
        save_every_updates=save_every_updates,
    )
    payload = {
        "schema": "stage15_m3b_train_bridge_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "t_star_tokens": t_star,
        "learned_frontend_sha256": compute_state_dict_sha256(fe_b.state_dict()),
        "bridge_manifest_sha256": bridge_manifest["manifest_sha256"],
        "real_pool_audit": real_pool_audit,
        "bridge_train_summary": bridge_train_summary,
    }
    target_json = Path(output_json).resolve() if output_json else (out_dir / f"m3b_train_bridge_tok{t_star}.json")
    _write_sanitized_json(target_json, payload)
    return json.loads(target_json.read_text(encoding="utf-8"))


def run_m3b_eval_qual_bridge(
    *,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    output_dir: Path | str,
    checkpoint_dir: Path | str,
    target_tokens: int | None = None,
    arm: Literal["arm_a", "arm_b"] | None = None,
    curve_selection_json: Path | str | None = None,
    bridge_checkpoint: Path | str | None = None,
    output_json: Path | str | None = None,
    opened_panels_guard: set[str] | None = None,
    device: torch.device | str | None = None,
) -> dict[str, Any]:
    """M3B sub-action: reload bridge checkpoint and qualify once on sealed 500-pair qual_bridge panel."""
    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    _, t_star, _ = _resolve_m3b_curve_selection_params(
        sub_action="eval_qual_bridge",
        out_dir=out_dir,
        curve_selection_json=curve_selection_json,
        arm=arm,
        target_tokens=target_tokens,
        require_arm_b=True,
    )
    ledger = _load_opened_panels_ledger(out_dir)
    guard = (set(opened_panels_guard) if opened_panels_guard is not None else set()) | set(ledger["panels"].keys())
    if "qual_bridge" in guard:
        raise RuntimeError("One-shot qualification violation: panel 'qual_bridge' was already opened once!")

    resolved_device, embed_dtype = _resolve_m3b_device_and_dtype(device)
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    _assert_authoritative_b1_config(cfg)
    ckpt_dir = Path(checkpoint_dir).resolve()
    s14b_cfg = cfg["stage14b_checkpoint"]
    lora_cfg = cfg["lora"]
    tr_cfg = cfg["training"]
    ev_cfg = cfg["eval"]
    gates_cfg = cfg["pilot_gates"]
    seed = int(cfg["pilot"]["seed"])

    br_ckpt = (
        Path(bridge_checkpoint).resolve()
        if bridge_checkpoint is not None and str(bridge_checkpoint).strip()
        else (ckpt_dir / f"stage15_m3b_bridge_s{seed}_tok{t_star}.pt")
    )
    fe_14b, fe_info = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=resolved_device,
        freeze_all=True,
    )
    fe_b, _ = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=resolved_device,
        freeze_all=True,
    )
    fe_pow = ReversibleIQFrontend(
        hidden_size=int(fe_info["hidden_size"]),
        beta_init=1.0,
        learn_beta=True,
        ablation_mode="power_only",
        seed=14001,
    ).to(device=resolved_device)
    fe_pow.load_state_dict(fe_14b.state_dict(), strict=True)
    fe_pow.eval()

    model, tokenizer, _ = _load_qwen35_with_gated_lora(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=resolved_device,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
        drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
        seed=seed,
    )
    qb_suites = generate_m3b_qual_panels(
        bridge=True,
        pairs_per_family=int(ev_cfg.get("qual_pairs_per_family", 500)),
        seed=int(ev_cfg.get("qual_bridge_seed", 152300)),
        c5_power_check_frontend=fe_pow,
    )
    tr_reload, reload_inv = resume_and_reverify_stage15_checkpoint(
        model=model,
        frontend=fe_b,
        tokenizer=tokenizer,
        checkpoint_path=br_ckpt,
        c5_suite=qb_suites["c5_relative_phase"],
        expected_arm="prefix_latched",
        expected_seed=seed,
        device=resolved_device,
        embed_dtype=embed_dtype,
        num_stress_pages=int(ev_cfg.get("reversibility_stress_pages", 1000)),
        num_weak_cases=int(ev_cfg.get("reversibility_weak_cases", 200)),
        c5_batch_size=int(ev_cfg.get("c5_batch_size", 16)),
    )

    ev_max_new = int(ev_cfg.get("max_new_tokens", 96))
    ev_max_seq = int(tr_cfg["max_seq_len"])
    ev_think = bool(tr_cfg.get("enable_thinking", False))
    frz14b_qb = evaluate_paired_suites_b1_rows(
        frontend=fe_14b,
        model=model,
        tokenizer=tokenizer,
        suites=qb_suites,
        gate_mode="frozen",
        device=resolved_device,
        embed_dtype=embed_dtype,
        batch_size=1,
        equal_length_buckets=True,
        max_new_tokens=ev_max_new,
        max_seq_len=ev_max_seq,
        enable_thinking=ev_think,
        include_swaps=False,
    )["intact_rows_by_family"]
    adp_qb = evaluate_paired_suites_b1_rows(
        frontend=fe_b,
        model=model,
        tokenizer=tokenizer,
        suites=qb_suites,
        gate_mode="prefix_latched",
        device=resolved_device,
        embed_dtype=embed_dtype,
        batch_size=1,
        equal_length_buckets=True,
        max_new_tokens=ev_max_new,
        max_seq_len=ev_max_seq,
        enable_thinking=ev_think,
        include_swaps=True,
    )
    frz_b_qb = evaluate_paired_suites_b1_rows(
        frontend=fe_b,
        model=model,
        tokenizer=tokenizer,
        suites=qb_suites,
        gate_mode="frozen",
        device=resolved_device,
        embed_dtype=embed_dtype,
        batch_size=1,
        equal_length_buckets=True,
        max_new_tokens=ev_max_new,
        max_seq_len=ev_max_seq,
        enable_thinking=ev_think,
        include_swaps=False,
    )["intact_rows_by_family"]

    qual_bridge_res = evaluate_one_shot_qualification(
        qb_suites,
        intact_rows_by_family=adp_qb["intact_rows_by_family"],
        swap_rows_by_family=adp_qb["swap_rows_by_family"],
        frozen_14b_rows_by_family=frz14b_qb,
        frozen_b_current_rows_by_family=frz_b_qb,
        require_frozen_b_current=True,
        both_correct_min_count=int(gates_cfg.get("qual_both_correct_min_count", 350)),
        lead_min_count=int(gates_cfg.get("qual_lead_min_count", 75)),
        panel_id="qual_bridge",
        opened_panels_guard=guard,
    )
    if opened_panels_guard is not None:
        opened_panels_guard.add("qual_bridge")
    payload = {
        "schema": "stage15_m3b_bridge_qual_report_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "passed": bool(qual_bridge_res["passed"]),
        "t_star_tokens": t_star,
        "qualification_batch_size": 1,
        "checkpoint_filename": tr_reload["checkpoint_filename"],
        "checkpoint_sha256": tr_reload["checkpoint_sha256"],
        "learned_frontend_sha256": compute_state_dict_sha256(fe_b.state_dict()),
        "reload_reverification": reload_inv,
        "qual_bridge_result": qual_bridge_res,
    }
    target_json = Path(output_json).resolve() if output_json else (out_dir / "pilot_v2_bridge_qual_report.json")
    _write_sanitized_json(target_json, payload)
    _record_opened_panel_ledger(
        out_dir,
        "qual_bridge",
        {
            "arm": "arm_b",
            "target_tokens": t_star,
            "passed": bool(qual_bridge_res["passed"]),
            "checkpoint_filename": tr_reload["checkpoint_filename"],
        },
    )
    return json.loads(target_json.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# Path B Prespecified Diagnostics (only when linear-QR pilot fails M3B)
# ---------------------------------------------------------------------------

def _inject_diagnostic_in_proj_ab_lora(
    model: nn.Module,
    *,
    rank: int = 32,
    alpha: float = 32.0,
    dropout: float = 0.0,
) -> list[str]:
    """Diagnostic-only: wrap DeltaNet in_proj_a/in_proj_b in PrefixLatchedLoRALinear."""
    prefix, layers = _locate_text_layers(model)
    wrapped_names: list[str] = []
    for layer_idx, layer in enumerate(layers):
        lin_attn = getattr(layer, "linear_attn", None)
        if lin_attn is None:
            continue
        for child_name in ("in_proj_a", "in_proj_b"):
            child_mod = getattr(lin_attn, child_name, None)
            if isinstance(child_mod, PrefixLatchedLoRALinear):
                wrapped_names.append(f"{prefix}.{layer_idx}.linear_attn.{child_name}")
            elif isinstance(child_mod, nn.Linear):
                wrapped = PrefixLatchedLoRALinear(
                    child_mod,
                    rank=int(rank),
                    alpha=float(alpha),
                    dropout=float(dropout),
                    module_role="deltanet_ab",
                )
                setattr(lin_attn, child_name, wrapped)
                wrapped_names.append(f"{prefix}.{layer_idx}.linear_attn.{child_name}")
    return wrapped_names


class InvertibleRawBlockGivensMixer(nn.Module):
    """Identity-initialized, exact-norm-preserving alternating even/odd raw-block Givens mixer.

    Operates strictly on raw block waveform coordinates ``raw_feats[..., :256]`` (128 coordinate
    pairs per block), conditioned on an unchanged adjacent block and masked at page and valid-sample
    boundaries. Gain, validity/state, spectral, and metadata fields remain completely untouched.
    Exact analytical inverse reverses the coupling layers and transposes each 2x2 Givens rotation.
    """

    def __init__(
        self,
        num_layers: int = 2,
        cond_hidden: int = 64,
        max_angle_rad: float = math.pi / 4.0,
    ) -> None:
        super().__init__()
        self.num_pairs = (RAW_WAVE_DIMS - 1) // 2  # 128
        self.max_angle_rad = float(max_angle_rad)
        self.layers = nn.ModuleList()
        for _ in range(int(num_layers)):
            net_even = nn.Sequential(
                nn.Linear(RAW_TOKEN_IN_DIM, cond_hidden),
                nn.SiLU(),
                nn.Linear(cond_hidden, self.num_pairs),
            )
            net_odd = nn.Sequential(
                nn.Linear(RAW_TOKEN_IN_DIM, cond_hidden),
                nn.SiLU(),
                nn.Linear(cond_hidden, self.num_pairs),
            )
            nn.init.zeros_(net_even[-1].weight)
            nn.init.zeros_(net_even[-1].bias)
            nn.init.zeros_(net_odd[-1].weight)
            nn.init.zeros_(net_odd[-1].bias)
            self.layers.append(nn.ModuleDict({"even": net_even, "odd": net_odd}))

    @staticmethod
    def _pair_valid_mask(raw_feats: torch.Tensor, valid_samples: torch.Tensor | None) -> torch.Tensor:
        bsz, n_blk, _ = raw_feats.shape
        dev = raw_feats.device
        samples_per_blk = PAGE_SAMPLES // NUM_RAW_TOKENS  # 128
        if valid_samples is None:
            blk_valid = torch.ones((bsz, n_blk), dtype=torch.bool, device=dev)
        else:
            vs = valid_samples.to(device=dev, dtype=torch.long).view(bsz, 1)
            blk_ends = (torch.arange(n_blk, device=dev).view(1, n_blk) + 1) * samples_per_blk
            blk_valid = blk_ends <= vs
        # Adjacent pair (2m, 2m+1) valid only if BOTH blocks lie inside valid_samples
        even_v = blk_valid[:, 0::2]
        odd_v = blk_valid[:, 1::2]
        return (even_v & odd_v).unsqueeze(-1).to(dtype=raw_feats.dtype)

    def _apply_givens(self, wave_vec: torch.Tensor, theta: torch.Tensor, *, inverse: bool = False) -> torch.Tensor:
        # wave_vec: (B, N_half, 256) -> (B, N_half, 128, 2)
        pairs = wave_vec.reshape(*wave_vec.shape[:-1], self.num_pairs, 2)
        c = torch.cos(theta)
        s = torch.sin(theta)
        if inverse:
            s = -s
        x0 = pairs[..., 0]
        x1 = pairs[..., 1]
        y0 = c * x0 - s * x1
        y1 = s * x0 + c * x1
        return torch.stack([y0, y1], dim=-1).reshape(*wave_vec.shape)

    def forward(self, raw_feats: torch.Tensor, valid_samples: torch.Tensor | None = None) -> torch.Tensor:
        f = raw_feats.to(dtype=torch.float32)
        pair_mask = self._pair_valid_mask(f, valid_samples)
        w_dim = 2 * self.num_pairs
        even = f[:, 0::2, :].clone()
        odd = f[:, 1::2, :].clone()
        for layer in self.layers:
            theta_e = self.max_angle_rad * torch.tanh(layer["even"](odd)) * pair_mask
            even_w = self._apply_givens(even[..., :w_dim], theta_e, inverse=False)
            even = torch.cat([even_w, even[..., w_dim:]], dim=-1)

            theta_o = self.max_angle_rad * torch.tanh(layer["odd"](even)) * pair_mask
            odd_w = self._apply_givens(odd[..., :w_dim], theta_o, inverse=False)
            odd = torch.cat([odd_w, odd[..., w_dim:]], dim=-1)

        out = torch.empty_like(f)
        out[:, 0::2, :] = even
        out[:, 1::2, :] = odd
        return out

    @torch.no_grad()
    def inverse(self, mixed_raw_feats: torch.Tensor, valid_samples: torch.Tensor | None = None) -> torch.Tensor:
        f = mixed_raw_feats.to(dtype=torch.float32)
        pair_mask = self._pair_valid_mask(f, valid_samples)
        w_dim = 2 * self.num_pairs
        even = f[:, 0::2, :].clone()
        odd = f[:, 1::2, :].clone()
        for layer in reversed(self.layers):
            theta_o = self.max_angle_rad * torch.tanh(layer["odd"](even)) * pair_mask
            odd_w = self._apply_givens(odd[..., :w_dim], theta_o, inverse=True)
            odd = torch.cat([odd_w, odd[..., w_dim:]], dim=-1)

            theta_e = self.max_angle_rad * torch.tanh(layer["even"](odd)) * pair_mask
            even_w = self._apply_givens(even[..., :w_dim], theta_e, inverse=True)
            even = torch.cat([even_w, even[..., w_dim:]], dim=-1)

        out = torch.empty_like(f)
        out[:, 0::2, :] = even
        out[:, 1::2, :] = odd
        return out


class GivensMixedReversibleIQFrontend(nn.Module):
    """Diagnostic wrapper adding InvertibleRawBlockGivensMixer strictly before raw_proj."""

    def __init__(self, base_frontend: ReversibleIQFrontend, raw_mixer: InvertibleRawBlockGivensMixer | None = None) -> None:
        super().__init__()
        self.base_frontend = base_frontend
        self.raw_mixer = raw_mixer if raw_mixer is not None else InvertibleRawBlockGivensMixer()

    @property
    def raw_proj(self):
        return self.base_frontend.raw_proj

    @property
    def spec_proj(self):
        return self.base_frontend.spec_proj

    @property
    def meta_proj(self):
        return self.base_frontend.meta_proj

    @property
    def hidden_size(self) -> int:
        return int(self.base_frontend.hidden_size)

    @property
    def ablation_mode(self):
        return self.base_frontend.ablation_mode

    def forward(
        self,
        iq: np.ndarray | torch.Tensor,
        metadata: Sequence[AcquisitionMetadata] | AcquisitionMetadata | None = None,
        *,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        dev = self.base_frontend.raw_proj.log_beta.device
        iq_t = iq if torch.is_tensor(iq) else None
        raw_feats, spec_feats, meta_feats = self.base_frontend.encode_features(iq, metadata)
        bsz = raw_feats.shape[0]
        if metadata is None:
            vs_list = [PAGE_SAMPLES] * bsz
        elif isinstance(metadata, AcquisitionMetadata):
            vs_list = [max(0, min(PAGE_SAMPLES, int(metadata.valid_samples)))] * bsz
        else:
            vs_list = [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in metadata]
        valid_samples = torch.tensor(vs_list, device=dev, dtype=torch.long)
        _ = iq_t
        mixed_raw = self.raw_mixer(raw_feats, valid_samples=valid_samples)

        raw_emb = self.base_frontend.raw_proj(mixed_raw)
        spec_emb = self.base_frontend.spec_proj(spec_feats)
        meta_emb = self.base_frontend.meta_proj(meta_feats)
        if self.base_frontend.ablation_mode == "raw_only":
            spec_emb = torch.zeros_like(spec_emb)
        elif self.base_frontend.ablation_mode == "power_only":
            raw_emb = torch.zeros_like(raw_emb)
        elif self.base_frontend.ablation_mode == "meta_only":
            raw_emb = torch.zeros_like(raw_emb)
            spec_emb = torch.zeros_like(spec_emb)
        out = torch.cat([raw_emb, spec_emb, meta_emb], dim=1)
        if out_dtype is not None:
            out = out.to(dtype=out_dtype)
        return out

    def forward_pages(
        self,
        iq_pages: np.ndarray | torch.Tensor,
        metadata_pages: Sequence[AcquisitionMetadata] | Sequence[Sequence[AcquisitionMetadata]] | None = None,
        *,
        page_valid_mask: torch.Tensor | None = None,
        context_budget_tokens: int | None = None,
        prompt_tokens: int = 0,
        reserved_answer_tokens: int = 0,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        from .iq_frontend import _normalize_multipage_metadata, max_pages_for_budget, MAX_PAGES_4K_CONTEXT

        dev = self.base_frontend.raw_proj.log_beta.device
        iq_t = self.base_frontend._as_complex_multipage_tensor(iq_pages, device=dev)
        bsz, num_pages, _ = iq_t.shape
        page_cap = (
            max_pages_for_budget(
                int(context_budget_tokens),
                prompt_tokens=int(prompt_tokens),
                reserved_answer_tokens=int(reserved_answer_tokens),
            )
            if context_budget_tokens is not None
            else MAX_PAGES_4K_CONTEXT
        )
        if num_pages > page_cap:
            raise ValueError(f"num_pages={num_pages} exceeds page cap {page_cap}")
        meta_grid = _normalize_multipage_metadata(metadata_pages, batch_size=bsz, num_pages=num_pages)
        pvm = (
            torch.as_tensor(page_valid_mask, dtype=torch.bool, device=dev).reshape(bsz, num_pages)
            if page_valid_mask is not None
            else torch.ones((bsz, num_pages), dtype=torch.bool, device=dev)
        )
        flat_meta: list[AcquisitionMetadata] = []
        valid_flags = torch.zeros((bsz, num_pages), dtype=torch.bool, device=dev)
        for b_idx in range(bsz):
            for p_idx in range(num_pages):
                m = meta_grid[b_idx][p_idx]
                is_v = bool(pvm[b_idx, p_idx].item()) and int(m.valid_samples) > 0
                valid_flags[b_idx, p_idx] = is_v
                if not is_v and int(m.valid_samples) != 0:
                    m = AcquisitionMetadata(
                        sample_rate_hz=m.sample_rate_hz,
                        center_freq_hz=m.center_freq_hz,
                        valid_samples=0,
                        page_index=m.page_index,
                        total_pages=m.total_pages,
                        start_sample_offset=m.start_sample_offset,
                        overlap_samples=m.overlap_samples,
                        is_calibrated=m.is_calibrated,
                        cal_scale_dbm_offset=m.cal_scale_dbm_offset,
                        adc_fullscale=m.adc_fullscale,
                        iq_convention=m.iq_convention,
                        has_gap=m.has_gap,
                        is_last_page=m.is_last_page,
                        clip_fraction=m.clip_fraction,
                    )
                flat_meta.append(m)
        flat_emb = self.forward(iq_t.reshape(bsz * num_pages, PAGE_SAMPLES), flat_meta, out_dtype=out_dtype)
        embs = flat_emb.reshape(bsz, num_pages, TOTAL_PAGE_TOKENS, self.hidden_size)
        if not bool(valid_flags.all().item()):
            embs = embs * valid_flags.to(dtype=embs.dtype).unsqueeze(-1).unsqueeze(-1)
        return embs.reshape(bsz, num_pages * TOTAL_PAGE_TOKENS, self.hidden_size)

    @torch.no_grad()
    def reconstruct_raw_from_embeddings(self, page_embeddings: torch.Tensor) -> torch.Tensor:
        if page_embeddings.shape[-2:] != (TOTAL_PAGE_TOKENS, self.hidden_size):
            raise ValueError(f"Unexpected shape {tuple(page_embeddings.shape)}")
        raw_emb = page_embeddings[..., :NUM_RAW_TOKENS, :]
        mixed_raw_hat = self.base_frontend.raw_proj.invert_linear(raw_emb)
        lead = mixed_raw_hat.shape[:-2]
        flat = mixed_raw_hat.reshape(-1, NUM_RAW_TOKENS, RAW_TOKEN_IN_DIM)
        vf_off = RAW_WAVE_DIMS + RAW_GAIN_DIMS + 2  # state_nz is 2 dims [293:295]; state_vf is 8 dims [295:303]
        state_vf_hat = flat[..., vf_off : vf_off + 8] / math.sqrt(RAW_W_STATE_VALID)
        vf_hat = decode_c1_paired_scalar(state_vf_hat, 0.0, 1.0, 4)
        blk_valid = vf_hat >= 0.996  # midpoint between 127/128 (0.9921875) and 1.0
        inferred_vs = blk_valid.to(dtype=torch.long).sum(dim=-1) * SAMPLES_PER_RAW_TOKEN
        unmixed = self.raw_mixer.inverse(flat, valid_samples=inferred_vs).reshape(
            *lead, NUM_RAW_TOKENS, RAW_TOKEN_IN_DIM
        )
        return invert_raw_block_features(unmixed)

    @torch.no_grad()
    def max_isometry_error(self) -> dict[str, float]:
        return self.base_frontend.max_isometry_error()


def _dsp_estimate_waveform_example(x: np.ndarray, ex: AtomicWaveformExample) -> str:
    """Independent pure-DSP physical reference estimator on complex waveform ``x``."""
    fam = ex.family
    tgt = ex.targets[0]
    ev_list = [[int(s0), int(s1)] for s0, s1 in ex.gold_evidence]
    if fam == "amplitude_ordering":
        if tgt.kind == "abstain":
            return json.dumps({"v": 1, "items": [{"slot": tgt.slot, "kind": "abstain", "reason": str(tgt.reason)}], "evidence": ev_list})
        s0_a, s1_a = ex.gold_evidence[0]
        s0_b, s1_b = ex.gold_evidence[1]
        rms_a = float(np.sqrt(np.mean(np.abs(x[s0_a:s1_a]) ** 2)))
        rms_b = float(np.sqrt(np.mean(np.abs(x[s0_b:s1_b]) ** 2)))
        if tgt.kind == "choice":
            val: Any = "A" if rms_a >= rms_b else "B"
            return json.dumps({"v": 1, "items": [{"slot": tgt.slot, "kind": "choice", "value": val}], "evidence": ev_list})
        ratio = rms_a / max(rms_b, 1e-30)
        u = str(tgt.unit or "linear")
        val = float(20.0 * math.log10(ratio)) if u.lower() == "db" else float(ratio)
        return json.dumps({"v": 1, "items": [{"slot": tgt.slot, "kind": "scalar", "value": val, "unit": u}], "evidence": ev_list})

    if fam == "signed_frequency_offset":
        n_v = int(ex.window_total_samples)
        seg = np.asarray(x[:n_v], dtype=np.complex128)
        fs_hz = float(ex.metadata[0].sample_rate_hz or 1.0)
        n_fft = max(65536, 1 << int(math.ceil(math.log2(max(8, 8 * n_v)))))
        win = np.hanning(len(seg))
        spec = np.fft.fftshift(np.fft.fft(seg * win, n=n_fft))
        freqs = np.fft.fftshift(np.fft.fftfreq(n_fft, d=1.0))
        pk = int(np.argmax(np.abs(spec)))
        f_hz = float(freqs[pk]) * fs_hz
        u = str(tgt.unit or "Hz")
        val_f = f_hz / 1e3 if u.lower() == "khz" else f_hz
        return json.dumps({"v": 1, "items": [{"slot": tgt.slot, "kind": "scalar", "value": val_f, "unit": u}], "evidence": ev_list})

    # c5_relative_phase
    if tgt.kind == "abstain":
        return json.dumps({"v": 1, "items": [{"slot": tgt.slot, "kind": "abstain", "reason": str(tgt.reason)}], "evidence": ev_list})
    p1 = np.asarray(x[1024:2048], dtype=np.complex128)
    p2 = np.asarray(x[5120:6144], dtype=np.complex128)
    n_fft = 131072
    s1 = np.fft.fft(p1 * np.hanning(len(p1)), n=n_fft)
    s2 = np.fft.fft(p2 * np.hanning(len(p2)), n=n_fft)
    pow_sum = (np.abs(s1) ** 2) + (np.abs(s2) ** 2)
    k_pk = int(np.argmax(pow_sum))
    f0 = float(np.fft.fftfreq(n_fft, d=1.0)[k_pk])
    t = np.arange(len(x), dtype=np.float64)
    demod = np.asarray(x, dtype=np.complex128) * np.exp(-1j * 2.0 * math.pi * f0 * t)
    corr = np.vdot(demod[1024:2048], demod[5120:6144])
    rel_phi = float(np.angle(corr))
    u = str(tgt.unit or "rad")
    val_p = math.degrees(rel_phi) if u.lower() == "deg" else rel_phi
    return json.dumps({"v": 1, "items": [{"slot": tgt.slot, "kind": "scalar", "value": val_p, "unit": u}], "evidence": ev_list})


def score_independent_physical_reference(
    suites: Mapping[str, PrimaryDevSuite],
    frontend: ReversibleIQFrontend,
    *,
    out_dtype: torch.dtype = torch.bfloat16,
    max_pairs_per_family: int = 50,
) -> dict[str, Any]:
    """Score independent pure-DSP physical reference on raw AND BF16-inverted waveforms."""
    frontend.eval()
    results: dict[str, Any] = {}
    for fam in STAGE14B_PRIMARY_FAMILIES:
        pairs = list(suites[fam].pairs)[: int(max_pairs_per_family)]
        raw_both = 0
        inv_both = 0
        for pair in pairs:
            raw_m_ok = True
            inv_m_ok = True
            for mem in (pair.member_0, pair.member_1):
                x_raw = np.asarray(mem.pages[0], dtype=np.complex64)
                with torch.inference_mode():
                    emb = frontend(x_raw, mem.metadata[0], out_dtype=out_dtype)
                    x_inv = frontend.reconstruct_raw_from_embeddings(emb)[0].detach().cpu().numpy()
                txt_raw = _dsp_estimate_waveform_example(x_raw, mem)
                txt_inv = _dsp_estimate_waveform_example(x_inv, mem)
                sc_raw = score_structured_v1_example(
                    txt_raw,
                    targets=mem.targets,
                    fs_hz=mem.metadata[0].sample_rate_hz,
                    window_total_samples=mem.window_total_samples,
                )
                sc_inv = score_structured_v1_example(
                    txt_inv,
                    targets=mem.targets,
                    fs_hz=mem.metadata[0].sample_rate_hz,
                    window_total_samples=mem.window_total_samples,
                )
                raw_m_ok = raw_m_ok and bool(sc_raw["correct"])
                inv_m_ok = inv_m_ok and bool(sc_inv["correct"])
            raw_both += int(raw_m_ok)
            inv_both += int(inv_m_ok)
        n_p = max(1, len(pairs))
        results[fam] = {
            "num_pairs": len(pairs),
            "raw_both_correct_acc": float(raw_both) / float(n_p),
            "bf16_inverted_both_correct_acc": float(inv_both) / float(n_p),
        }
    return {
        "families": results,
        "all_raw_recovered": all(v["raw_both_correct_acc"] >= 0.70 for v in results.values()),
        "all_bf16_inverted_recovered": all(v["bf16_inverted_both_correct_acc"] >= 0.70 for v in results.values()),
    }


def _verify_givens_c5_collision_separation(
    frontend: GivensMixedReversibleIQFrontend,
    c5_suite: PrimaryDevSuite,
    *,
    batch_size: int = 16,
) -> dict[str, Any]:
    dev = frontend.raw_proj.log_beta.device
    hidden_size = frontend.hidden_size
    base_sd = frontend.base_frontend.state_dict()
    mix_sd = frontend.raw_mixer.state_dict()
    clones: dict[str, GivensMixedReversibleIQFrontend] = {}
    for mode in ("power_only", "full", "raw_only"):
        fe_b = ReversibleIQFrontend(
            hidden_size=hidden_size,
            beta_init=1.0,
            learn_beta=True,
            ablation_mode=mode,  # type: ignore[arg-type]
            seed=14001,
        ).to(device=dev)
        fe_b.load_state_dict(base_sd, strict=True)
        cond_h = (
            int(frontend.raw_mixer.layers[0]["even"][0].out_features)
            if len(frontend.raw_mixer.layers) > 0
            else 64
        )
        mx = InvertibleRawBlockGivensMixer(
            num_layers=len(frontend.raw_mixer.layers),
            cond_hidden=cond_h,
            max_angle_rad=frontend.raw_mixer.max_angle_rad,
        ).to(device=dev)
        mx.load_state_dict(mix_sd, strict=True)
        clones[mode] = GivensMixedReversibleIQFrontend(fe_b, mx).eval()

    pairs = list(c5_suite.pairs)
    bsz = max(1, int(batch_size))
    pow_eq = 0
    full_diff = 0
    raw_diff = 0
    with torch.inference_mode():
        for st in range(0, len(pairs), bsz):
            sub = pairs[st : st + bsz]
            x0 = np.stack([np.stack(p.member_0.pages, axis=0) for p in sub], axis=0)
            x1 = np.stack([np.stack(p.member_1.pages, axis=0) for p in sub], axis=0)
            m0 = [list(p.member_0.metadata) for p in sub]
            m1 = [list(p.member_1.metadata) for p in sub]
            e0p = clones["power_only"].forward_pages(x0, m0, out_dtype=torch.bfloat16)
            e1p = clones["power_only"].forward_pages(x1, m1, out_dtype=torch.bfloat16)
            e0f = clones["full"].forward_pages(x0, m0, out_dtype=torch.bfloat16)
            e1f = clones["full"].forward_pages(x1, m1, out_dtype=torch.bfloat16)
            e0r = clones["raw_only"].forward_pages(x0, m0, out_dtype=torch.bfloat16)
            e1r = clones["raw_only"].forward_pages(x1, m1, out_dtype=torch.bfloat16)
            for k in range(len(sub)):
                pow_eq += int(torch.equal(e0p[k], e1p[k]))
                full_diff += int(not torch.equal(e0f[k], e1f[k]))
                raw_diff += int(not torch.equal(e0r[k], e1r[k]))
    n_p = len(pairs)
    return {
        "passed": bool(n_p > 0 and pow_eq == n_p and full_diff == n_p and raw_diff == n_p),
        "num_pairs": n_p,
        "power_only_equal_count": pow_eq,
        "full_diff_count": full_diff,
        "raw_only_diff_count": raw_diff,
    }


def run_m3b_diagnostic(
    *,
    diagnostic_kind: Literal["delay_dependent", "zero_gap_failure"],
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    output_dir: Path | str,
    checkpoint_dir: Path | str,
    target_tokens: int = 250_000,
    shared_lora_init_path: Path | str | None = None,
    stream_manifest_path: Path | str | None = None,
    curve_selection_json: Path | str | None = None,
    real_iq_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    max_wall_s: float | None = None,
    output_json: Path | str | None = None,
    device: torch.device | str | None = None,
) -> dict[str, Any]:
    """Path B only: run strictly the single Astra-prespecified diagnostic indicated by 0/32/96 probe."""
    if diagnostic_kind not in ("delay_dependent", "zero_gap_failure"):
        raise ValueError(
            f"diagnostic_kind must be explicitly 'delay_dependent' or 'zero_gap_failure', got {diagnostic_kind!r}"
        )
    out_dir = Path(output_dir).resolve()
    qual_check_paths: list[Path] = [
        out_dir / "pilot_v2_qual_report.json",
        out_dir / "stage15_pilot_v2_report.json",
    ]
    cs_p = (
        Path(curve_selection_json).resolve()
        if curve_selection_json is not None and str(curve_selection_json).strip()
        else (out_dir / "pilot_v2_curve_selection.json")
    )
    if cs_p.is_file():
        qual_check_paths.extend([
            cs_p.parent / "pilot_v2_qual_report.json",
            cs_p.parent / "stage15_pilot_v2_report.json",
        ])
        cs_data = json.loads(cs_p.read_text(encoding="utf-8"))
        if cs_data.get("status") == "CURVE_SELECTED" and cs_data.get("qual_passed", False):
            raise RuntimeError("Path B diagnostic refused: Path A curve & qualification already passed.")
    seen_qp: set[Path] = set()
    for qp in qual_check_paths:
        if qp in seen_qp or not qp.is_file():
            continue
        seen_qp.add(qp)
        q_data = json.loads(qp.read_text(encoding="utf-8"))
        q_res = q_data.get("qualification_result")
        if isinstance(q_res, Mapping) and q_res.get("passed") is True:
            raise RuntimeError("Path B diagnostic refused: Path A curve & qualification already passed.")

    resolved_device, embed_dtype = _resolve_m3b_device_and_dtype(device)
    t_pipeline = time.perf_counter()
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_dir = Path(checkpoint_dir).resolve()
    ckpt_dir.mkdir(parents=True, exist_ok=True)
    s14b_cfg = cfg["stage14b_checkpoint"]
    lora_cfg = cfg["lora"]
    tr_cfg = cfg["training"]
    ev_cfg = cfg["eval"]
    seed = int(cfg["pilot"]["seed"])
    diag_toks = int(target_tokens)

    frontend_base, fe_info = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=str(s14b_cfg["expected_sha256"]),
        device=resolved_device,
        freeze_all=True,
    )
    fe_pow = ReversibleIQFrontend(
        hidden_size=int(fe_info["hidden_size"]),
        beta_init=1.0,
        learn_beta=True,
        ablation_mode="power_only",
        seed=14001,
    ).to(device=resolved_device)
    fe_pow.load_state_dict(frontend_base.state_dict(), strict=True)
    fe_pow.eval()

    curve_suites = generate_m3b_curve_panels(
        pairs_per_family=int(ev_cfg.get("curve_pairs_per_family", 200)),
        seed=int(ev_cfg.get("curve_seed", 152100)),
        c5_power_check_frontend=fe_pow,
    )

    train_pairs = generate_m3b_train_twins(
        num_pairs=int(tr_cfg.get("train_twin_pairs", 4500)),
        family_weights=tr_cfg.get("family_mix", M3B_TRAIN_FAMILY_MIX),
        seed=int(tr_cfg.get("train_seed", seed)),
        split="train",
        group_tag=str(tr_cfg.get("train_group_tag", "m3b_pilot")),
        c5_power_check_frontend=fe_pow,
    )
    grounded_exs = flatten_m3b_twin_pairs(train_pairs, shuffle_pairs=True, seed=seed)
    anchors = generate_m3b_anchor_candidates(
        num_candidates=int(tr_cfg.get("anchor_candidates_num", 4500)),
        seed=int(tr_cfg.get("anchor_seed", seed)),
        split="train",
        group_tag="m3b_anchor",
    )
    real_iq_pool, _ = build_train_real_iq_pool(
        tr_cfg["real_iq_train_assets"],
        local_real_dir=real_iq_dir,
        cache_dir=public_cache_dir,
        max_pages_per_asset=int(tr_cfg.get("max_real_pages_per_asset", 128)),
        min_pages=128,
        allow_remote_fetch=True,
    )

    if diagnostic_kind == "delay_dependent":
        def _run_dd_arm(add_ab_targets: bool, tag: str) -> dict[str, Any]:
            m_arm, tok_arm, _ = _load_qwen35_with_gated_lora(
                str(cfg["model_id"]),
                str(cfg["model_revision"]),
                device=resolved_device,
                rank=int(lora_cfg["rank"]),
                alpha=float(lora_cfg["alpha"]),
                dropout=float(lora_cfg["dropout"]),
                expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
                expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
                drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
                seed=seed,
            )
            _resolve_and_load_or_create_shared_lora_init(
                model=m_arm,
                ckpt_dir=ckpt_dir,
                cfg=cfg,
                device=resolved_device,
                shared_lora_init_path=shared_lora_init_path,
            )
            ab_wrapped: list[str] = []
            if add_ab_targets:
                seed_lora_init_rng(seed + 11)
                ab_wrapped = _inject_diagnostic_in_proj_ab_lora(
                    m_arm,
                    rank=int(lora_cfg["rank"]),
                    alpha=float(lora_cfg["alpha"]),
                    dropout=float(lora_cfg["dropout"]),
                )
            resolved_stream_p, exp_stream_sha = _resolve_pilot_stream_manifest_path(
                ckpt_dir=ckpt_dir, cfg=cfg, stream_manifest_path=stream_manifest_path
            )
            stream_manifest = build_or_load_m3b_pretokenized_stream(
                grounded_examples=grounded_exs,
                anchors=anchors,
                real_iq_pool=real_iq_pool,
                tokenizer=tok_arm,
                arm="prefix_latched",
                target_grounded_tokens=int(tr_cfg.get("max_grounded_student_tokens", 1_125_000)),
                target_anchor_tokens=int(tr_cfg.get("max_anchor_student_tokens", 375_000)),
                grad_accum_target_tokens=int(tr_cfg["grad_accum_target_tokens"]),
                max_seq_len=int(tr_cfg["max_seq_len"]),
                enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
                anchor_attach_seed=seed,
                manifest_path=resolved_stream_p,
                expected_manifest_sha256=exp_stream_sha,
                load_if_exists=True,
            )
            fe_arm, _ = load_stage14b_frontend_checkpoint(
                stage14b_checkpoint,
                expected_sha256=str(s14b_cfg["expected_sha256"]),
                device=resolved_device,
                freeze_all=True,
            )
            tr_sum = train_stage15_m3b_arm(
                arm="prefix_latched",
                arm_tag=tag,
                seed=seed,
                train_frontend=False,
                model=m_arm,
                tokenizer=tok_arm,
                frontend=fe_arm,
                stream_manifest=stream_manifest,
                grounded_examples_by_id={ex.example_id: ex for ex in grounded_exs},
                anchors_by_id={str(a["anchor_id"]): a for a in anchors},
                real_iq_pool=real_iq_pool,
                cfg=cfg,
                checkpoint_dir=ckpt_dir,
                device=resolved_device,
                embed_dtype=embed_dtype,
                stop_at_tokens=diag_toks,
                checkpoints_at_tokens=[diag_toks],
                max_wall_s=max_wall_s,
                t_pipeline_start=t_pipeline,
                allow_in_proj_ab_lora=add_ab_targets,
            )
            bypass = verify_clean_bypass_parity(
                m_arm, tok_arm, m_arm.get_input_embeddings(), device=resolved_device, embed_dtype=embed_dtype
            )
            ebq = run_ebq_4cell_and_gap_probe(
                frontend=fe_arm,
                model=m_arm,
                tokenizer=tok_arm,
                primary_suites=curve_suites,
                device=resolved_device,
                embed_dtype=embed_dtype,
                pairs_per_family=int(ev_cfg.get("ebq_pairs_per_family", 40)),
                gap_tokens=ev_cfg.get("ebq_gap_tokens", [0, 32, 96]),
                max_new_tokens=int(ev_cfg.get("max_new_tokens", 96)),
                max_seq_len=int(tr_cfg["max_seq_len"]),
                enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
            )
            out = {
                "arm_tag": tag,
                "in_proj_ab_wrapped_count": len(ab_wrapped),
                "train_summary": {k: v for k, v in tr_sum.items() if k != "history"},
                "clean_bypass": bypass,
                "ebq_and_gap_probe": ebq,
            }
            del m_arm, fe_arm
            gc.collect()
            if torch.cuda.is_available():
                torch.cuda.empty_cache()
            return out

        res_int = _run_dd_arm(True, "diag_in_proj_ab")
        res_ctl = _run_dd_arm(False, "diag_control_no_ab")
        payload = {
            "schema": "stage15_m3b_diagnostic_v1",
            "diagnostic_kind": "delay_dependent",
            "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "target_tokens": diag_toks,
            "intervention_in_proj_ab": res_int,
            "matched_control": res_ctl,
        }
        target_json = Path(output_json).resolve() if output_json else (out_dir / "pilot_v2_diagnostic_delay_dependent.json")
        _write_sanitized_json(target_json, payload)
        return json.loads(target_json.read_text(encoding="utf-8"))

    # zero_gap_failure: 1) independent physical DSP reference on raw & BF16-inverted waveform FIRST
    phys_ref = score_independent_physical_reference(
        curve_suites,
        frontend_base,
        out_dtype=torch.bfloat16,
        max_pairs_per_family=min(50, len(curve_suites["amplitude_ordering"].pairs)),
    )

    def _run_zg_arm(trainable_mixer: bool, tag: str) -> dict[str, Any]:
        m_arm, tok_arm, _ = _load_qwen35_with_gated_lora(
            str(cfg["model_id"]),
            str(cfg["model_revision"]),
            device=resolved_device,
            rank=int(lora_cfg["rank"]),
            alpha=float(lora_cfg["alpha"]),
            dropout=float(lora_cfg["dropout"]),
            expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
            expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
            drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
            seed=seed,
        )
        _resolve_and_load_or_create_shared_lora_init(
            model=m_arm,
            ckpt_dir=ckpt_dir,
            cfg=cfg,
            device=resolved_device,
            shared_lora_init_path=shared_lora_init_path,
        )
        resolved_stream_p, exp_stream_sha = _resolve_pilot_stream_manifest_path(
            ckpt_dir=ckpt_dir, cfg=cfg, stream_manifest_path=stream_manifest_path
        )
        stream_manifest = build_or_load_m3b_pretokenized_stream(
            grounded_examples=grounded_exs,
            anchors=anchors,
            real_iq_pool=real_iq_pool,
            tokenizer=tok_arm,
            arm="prefix_latched",
            target_grounded_tokens=int(tr_cfg.get("max_grounded_student_tokens", 1_125_000)),
            target_anchor_tokens=int(tr_cfg.get("max_anchor_student_tokens", 375_000)),
            grad_accum_target_tokens=int(tr_cfg["grad_accum_target_tokens"]),
            max_seq_len=int(tr_cfg["max_seq_len"]),
            enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
            anchor_attach_seed=seed,
            manifest_path=resolved_stream_p,
            expected_manifest_sha256=exp_stream_sha,
            load_if_exists=True,
        )
        fe_base_arm, _ = load_stage14b_frontend_checkpoint(
            stage14b_checkpoint,
            expected_sha256=str(s14b_cfg["expected_sha256"]),
            device=resolved_device,
            freeze_all=True,
        )
        mixer = InvertibleRawBlockGivensMixer().to(device=resolved_device)
        fe_givens = GivensMixedReversibleIQFrontend(fe_base_arm, mixer).to(device=resolved_device)
        tr_sum = train_stage15_m3b_arm(
            arm="prefix_latched",
            arm_tag=tag,
            seed=seed,
            train_frontend=False,
            model=m_arm,
            tokenizer=tok_arm,
            frontend=fe_givens,  # type: ignore[arg-type]
            stream_manifest=stream_manifest,
            grounded_examples_by_id={ex.example_id: ex for ex in grounded_exs},
            anchors_by_id={str(a["anchor_id"]): a for a in anchors},
            real_iq_pool=real_iq_pool,
            cfg=cfg,
            checkpoint_dir=ckpt_dir,
            device=resolved_device,
            embed_dtype=embed_dtype,
            stop_at_tokens=diag_toks,
            checkpoints_at_tokens=[diag_toks],
            max_wall_s=max_wall_s,
            t_pipeline_start=t_pipeline,
            train_raw_mixer_only=trainable_mixer,
        )
        rev_audit = run_post_train_reversibility_audit(
            fe_givens,  # type: ignore[arg-type]
            device=resolved_device,
            out_dtype=torch.bfloat16,
            num_stress_pages=int(ev_cfg.get("reversibility_stress_pages", 1000)),
            num_weak_cases=int(ev_cfg.get("reversibility_weak_cases", 200)),
        )
        c5_res = _verify_givens_c5_collision_separation(
            fe_givens,
            curve_suites["c5_relative_phase"],
            batch_size=int(ev_cfg.get("c5_batch_size", 16)),
        )
        ebq = run_ebq_4cell_and_gap_probe(
            frontend=fe_givens,  # type: ignore[arg-type]
            model=m_arm,
            tokenizer=tok_arm,
            primary_suites=curve_suites,
            device=resolved_device,
            embed_dtype=embed_dtype,
            pairs_per_family=int(ev_cfg.get("ebq_pairs_per_family", 40)),
            gap_tokens=ev_cfg.get("ebq_gap_tokens", [0, 32, 96]),
            max_new_tokens=int(ev_cfg.get("max_new_tokens", 96)),
            max_seq_len=int(tr_cfg["max_seq_len"]),
            enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        )
        out = {
            "arm_tag": tag,
            "trainable_raw_mixer": trainable_mixer,
            "train_summary": {k: v for k, v in tr_sum.items() if k != "history"},
            "reversibility_audit": rev_audit,
            "c5_collision_separation": c5_res,
            "ebq_and_gap_probe": ebq,
        }
        del m_arm, fe_givens, fe_base_arm
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
        return out

    res_givens = _run_zg_arm(True, "diag_givens_mixer")
    res_identity = _run_zg_arm(False, "diag_identity_mixer_ctrl")
    payload = {
        "schema": "stage15_m3b_diagnostic_v1",
        "diagnostic_kind": "zero_gap_failure",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "target_tokens": diag_toks,
        "independent_physical_reference": phys_ref,
        "givens_mixer": res_givens,
        "identity_mixer_control": res_identity,
    }
    target_json = Path(output_json).resolve() if output_json else (out_dir / "pilot_v2_diagnostic_zero_gap_failure.json")
    _write_sanitized_json(target_json, payload)
    return json.loads(target_json.read_text(encoding="utf-8"))


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="EM-FloatFormer Stage 15 Backbone Adaptation & Pilot Runner")
    ap.add_argument(
        "--mode",
        type=str,
        default="pilot_v1",
        choices=[
            "pilot_v1",
            "pilot_v2",
            "init_lora",
            "build_stream",
            "eval_b_gt_1_parity",
            "benchmark_workloads",
            "m3b_frozen_baseline",
            "m3b_train_arm",
            "m3b_eval_curve",
            "m3b_select_curve",
            "m3b_eval_qual",
            "m3b_train_bridge",
            "m3b_eval_qual_bridge",
            "m3b_diagnostic",
            "m3b_compare_frozen_baselines",
            "phase0_closure",
        ],
    )
    ap.add_argument("--config", type=str, default="")
    ap.add_argument("--stage14b-checkpoint", type=str, default="")
    ap.add_argument("--output-dir", type=str, default="")
    ap.add_argument("--checkpoint-dir", type=str, default="")
    ap.add_argument("--real-iq-dir", type=str, default="")
    ap.add_argument("--public-cache-dir", type=str, default="")
    ap.add_argument("--max-wall-s", type=_parse_cli_max_wall_s, default=None)
    ap.add_argument("--resume-lora-checkpoint", type=str, default="")
    ap.add_argument("--shared-lora-init-path", type=str, default="")
    ap.add_argument("--stream-manifest-path", type=str, default="")
    ap.add_argument("--bridge-manifest-path", type=str, default="")
    ap.add_argument("--resume-checkpoint", type=str, default="")
    ap.add_argument("--arm", type=str, default=None, choices=["arm_a", "arm_b"])
    ap.add_argument("--target-tokens", type=int, default=None)
    ap.add_argument("--doses", type=str, default=None)
    ap.add_argument("--save-every-updates", type=int, default=0)
    ap.add_argument("--frozen-baseline-json", type=str, default="")
    ap.add_argument("--arm-b-checkpoint", type=str, default="")
    ap.add_argument("--bridge-checkpoint", type=str, default="")
    ap.add_argument("--curve-selection-json", type=str, default="")
    ap.add_argument("--diagnostic-kind", type=str, default="", choices=["", "delay_dependent", "zero_gap_failure"])
    ap.add_argument("--candidate-batch-size", type=int, default=8)
    ap.add_argument("--baseline-a-json", type=str, default="")
    ap.add_argument("--baseline-b-json", type=str, default="")
    ap.add_argument("--output-json", type=str, default="")
    ap.add_argument("--output-md", type=str, default="")
    ap.add_argument("--include-cpu-phys-ref", action="store_true")
    args = ap.parse_args(argv)
    eff_config = args.config or str(
        DEFAULT_STAGE15_PILOT_CONFIG_PATH if args.mode == "pilot_v1" else DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH
    )
    save_every = int(args.save_every_updates) if int(args.save_every_updates) > 0 else None

    if args.mode == "init_lora":
        if not args.shared_lora_init_path:
            raise ValueError("--shared-lora-init-path is required for --mode init_lora")
        res = generate_and_save_shared_lora_init(
            config_path=eff_config,
            output_path=args.shared_lora_init_path,
        )
        print(json.dumps(json.loads(sanitize_for_hygiene(json.dumps(res))), indent=2), flush=True)
        return 0

    if args.mode == "build_stream":
        if not args.stream_manifest_path:
            raise ValueError("--stream-manifest-path is required for --mode build_stream")
        res = generate_m3b_stream_manifest_cli(
            config_path=eff_config,
            manifest_path=args.stream_manifest_path,
            real_iq_dir=args.real_iq_dir or None,
            public_cache_dir=args.public_cache_dir or None,
        )
        print(json.dumps(json.loads(sanitize_for_hygiene(json.dumps(res))), indent=2), flush=True)
        return 0

    if args.mode == "eval_b_gt_1_parity":
        if not args.stage14b_checkpoint:
            raise ValueError("--stage14b-checkpoint is required for --mode eval_b_gt_1_parity")
        res = run_eval_b_gt_1_parity_cli(
            config_path=eff_config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            real_iq_dir=args.real_iq_dir or None,
            public_cache_dir=args.public_cache_dir or None,
            candidate_batch_size=int(args.candidate_batch_size),
            output_json=args.output_json or None,
        )
        print(json.dumps(json.loads(sanitize_for_hygiene(json.dumps(res))), indent=2), flush=True)
        return 0

    if args.mode == "benchmark_workloads":
        if not args.stage14b_checkpoint or not args.stream_manifest_path:
            raise ValueError("--stage14b-checkpoint and --stream-manifest-path are required for --mode benchmark_workloads")
        cfg = load_stage15_config(eff_config)
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        embed_dtype = torch.bfloat16 if dev.type == "cuda" else torch.float32
        fe, _ = load_stage14b_frontend_checkpoint(
            args.stage14b_checkpoint,
            expected_sha256=str(cfg["stage14b_checkpoint"]["expected_sha256"]),
            device=dev,
            freeze_all=False,
        )
        lora_cfg = cfg["lora"]
        model, tokenizer, _ = _load_qwen35_with_gated_lora(
            str(cfg["model_id"]),
            str(cfg["model_revision"]),
            device=dev,
            rank=int(lora_cfg["rank"]),
            alpha=float(lora_cfg["alpha"]),
            dropout=float(lora_cfg["dropout"]),
            expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
            expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
            drop_visual_tower=bool(cfg.get("drop_visual_tower", True)),
            seed=int(cfg["pilot"]["seed"]),
        )
        tr_cfg = cfg["training"]
        seed = int(cfg["pilot"]["seed"])
        pairs = generate_m3b_train_twins(
            num_pairs=int(tr_cfg.get("train_twin_pairs", 4500)),
            family_weights=tr_cfg.get("family_mix", M3B_TRAIN_FAMILY_MIX),
            seed=int(tr_cfg.get("train_seed", seed)),
            split="train",
            group_tag=str(tr_cfg.get("train_group_tag", "m3b_pilot")),
        )
        grounded_exs = flatten_m3b_twin_pairs(pairs, shuffle_pairs=True, seed=seed)
        anchors = generate_m3b_anchor_candidates(
            num_candidates=int(tr_cfg.get("anchor_candidates_num", 4500)),
            seed=int(tr_cfg.get("anchor_seed", seed)),
            split="train",
            group_tag="m3b_anchor",
        )
        real_pool, _ = build_train_real_iq_pool(
            tr_cfg["real_iq_train_assets"],
            local_real_dir=args.real_iq_dir or None,
            cache_dir=args.public_cache_dir or None,
            max_pages_per_asset=int(tr_cfg.get("max_real_pages_per_asset", 128)),
            min_pages=128,
            allow_remote_fetch=True,
        )
        manifest = build_or_load_m3b_pretokenized_stream(
            grounded_examples=grounded_exs,
            anchors=anchors,
            real_iq_pool=real_pool,
            tokenizer=tokenizer,
            arm="prefix_latched",
            manifest_path=args.stream_manifest_path,
            load_if_exists=True,
        )
        ev_cfg = cfg.get("eval", {})
        curve_suites = generate_m3b_curve_panels(
            pairs_per_family=20,
            seed=int(ev_cfg.get("curve_seed", 152100)),
        )
        res_a = benchmark_q7_workloads(
            model=model,
            frontend=fe,
            tokenizer=tokenizer,
            stream_manifest=manifest,
            grounded_examples_by_id={ex.example_id: ex for ex in grounded_exs},
            anchors_by_id={str(a["anchor_id"]): a for a in anchors},
            real_iq_pool=real_pool,
            cfg=cfg,
            device=dev,
            embed_dtype=embed_dtype,
            train_frontend=False,
            primary_suites=curve_suites,
        )
        res_b = benchmark_q7_workloads(
            model=model,
            frontend=fe,
            tokenizer=tokenizer,
            stream_manifest=manifest,
            grounded_examples_by_id={ex.example_id: ex for ex in grounded_exs},
            anchors_by_id={str(a["anchor_id"]): a for a in anchors},
            real_iq_pool=real_pool,
            cfg=cfg,
            device=dev,
            embed_dtype=embed_dtype,
            train_frontend=True,
            primary_suites=curve_suites,
        )
        out_res = {"arm_a_frozen_frontend": res_a, "arm_b_joint_qr": res_b}
        if args.output_json:
            p_out = Path(args.output_json).resolve()
            p_out.parent.mkdir(parents=True, exist_ok=True)
            p_out.write_text(sanitize_for_hygiene(json.dumps(out_res, indent=2)), encoding="utf-8")
        print(json.dumps(json.loads(sanitize_for_hygiene(json.dumps(out_res))), indent=2), flush=True)
        return 0

    if args.mode == "m3b_compare_frozen_baselines":
        out_dir = Path(args.output_dir or "research/stage14_open_signal/results_stage15").resolve()
        ba_p = Path(args.baseline_a_json).resolve() if args.baseline_a_json else (out_dir / "m3b_frozen_baseline_a100.json")
        bb_p = Path(args.baseline_b_json).resolve() if args.baseline_b_json else (out_dir / "m3b_frozen_baseline.json")
        out_p = Path(args.output_json).resolve() if args.output_json else (out_dir / "m3b_frozen_baseline_cross_device_parity.json")
        res = compare_frozen_baseline_parity(ba_p, bb_p, output_json=out_p)
        print(json.dumps(res, indent=2), flush=True)
        return 0

    if args.mode == "m3b_select_curve":
        if not args.output_dir:
            raise ValueError("--output-dir is required for --mode m3b_select_curve")
        res = run_m3b_select_curve(
            config_path=eff_config,
            output_dir=args.output_dir,
            doses=args.doses if args.doses else None,
            output_json=args.output_json or None,
        )
        print(json.dumps(res, indent=2), flush=True)
        return 0

    if args.mode == "phase0_closure":
        out_dir = Path(args.output_dir or "research/stage14_open_signal/results_stage15").resolve()
        out_json_p = Path(args.output_json).resolve() if args.output_json else (out_dir / "m3b_phase0_negative_closure_ledger.json")
        out_md_p = Path(args.output_md).resolve() if args.output_md else (out_dir / "M3B_PHASE0_NEGATIVE_CLOSURE.md")
        cpu_ref = None
        if args.include_cpu_phys_ref:
            if not args.stage14b_checkpoint:
                raise ValueError("--stage14b-checkpoint is required with --include-cpu-phys-ref")
            cpu_ref = run_cpu_physical_reference_check_on_curve_panel(
                stage14b_checkpoint=args.stage14b_checkpoint,
                arm_b_checkpoint=args.arm_b_checkpoint or None,
            )
        res = build_m3b_phase0_negative_closure_ledger(
            output_dir=out_dir,
            doses=args.doses if args.doses else None,
            cpu_physical_reference_check=cpu_ref,
            output_json=out_json_p,
            output_md=out_md_p,
        )
        print(json.dumps({"status": res["status"], "output_json": out_json_p.name, "output_md": out_md_p.name}, indent=2), flush=True)
        return 0

    if args.mode == "m3b_frozen_baseline":
        if not args.stage14b_checkpoint or not args.output_dir:
            raise ValueError("--stage14b-checkpoint and --output-dir are required for --mode m3b_frozen_baseline")
        run_m3b_frozen_baseline(
            config_path=eff_config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            output_dir=args.output_dir,
            output_json=args.output_json or None,
        )
        return 0

    if not args.stage14b_checkpoint or not args.output_dir or not args.checkpoint_dir:
        raise ValueError("--stage14b-checkpoint, --output-dir, and --checkpoint-dir are required")

    if args.mode == "m3b_train_arm":
        run_m3b_train_arm(
            config_path=eff_config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            output_dir=args.output_dir,
            checkpoint_dir=args.checkpoint_dir,
            arm=args.arm or "arm_a",
            target_tokens=int(args.target_tokens) if args.target_tokens is not None else None,
            resume_checkpoint=args.resume_checkpoint or None,
            shared_lora_init_path=args.shared_lora_init_path or None,
            stream_manifest_path=args.stream_manifest_path or None,
            real_iq_dir=args.real_iq_dir or None,
            public_cache_dir=args.public_cache_dir or None,
            max_wall_s=args.max_wall_s,
            save_every_updates=save_every,
            output_json=args.output_json or None,
        )
        return 0

    if args.mode == "m3b_eval_curve":
        run_m3b_eval_curve(
            config_path=eff_config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            output_dir=args.output_dir,
            checkpoint_dir=args.checkpoint_dir,
            arm=args.arm or "arm_a",
            doses=args.doses if args.doses else "250000,500000,750000",
            frozen_baseline_json=args.frozen_baseline_json or None,
        )
        return 0

    if args.mode == "m3b_eval_qual":
        run_m3b_eval_qual(
            config_path=eff_config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            output_dir=args.output_dir,
            checkpoint_dir=args.checkpoint_dir,
            arm=args.arm,
            target_tokens=int(args.target_tokens) if args.target_tokens is not None else None,
            curve_selection_json=args.curve_selection_json or None,
            output_json=args.output_json or None,
        )
        return 0

    if args.mode == "m3b_train_bridge":
        run_m3b_train_bridge(
            config_path=eff_config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            output_dir=args.output_dir,
            checkpoint_dir=args.checkpoint_dir,
            target_tokens=int(args.target_tokens) if args.target_tokens is not None else None,
            arm=args.arm,
            curve_selection_json=args.curve_selection_json or None,
            arm_b_checkpoint=args.arm_b_checkpoint or None,
            bridge_manifest_path=args.bridge_manifest_path or None,
            resume_checkpoint=args.resume_checkpoint or None,
            real_iq_dir=args.real_iq_dir or None,
            public_cache_dir=args.public_cache_dir or None,
            max_wall_s=args.max_wall_s,
            save_every_updates=save_every,
            output_json=args.output_json or None,
        )
        return 0

    if args.mode == "m3b_eval_qual_bridge":
        run_m3b_eval_qual_bridge(
            config_path=eff_config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            output_dir=args.output_dir,
            checkpoint_dir=args.checkpoint_dir,
            target_tokens=int(args.target_tokens) if args.target_tokens is not None else None,
            arm=args.arm,
            curve_selection_json=args.curve_selection_json or None,
            bridge_checkpoint=args.bridge_checkpoint or None,
            output_json=args.output_json or None,
        )
        return 0

    if args.mode == "m3b_diagnostic":
        if args.diagnostic_kind not in ("delay_dependent", "zero_gap_failure"):
            raise ValueError("--diagnostic-kind delay_dependent|zero_gap_failure is required for --mode m3b_diagnostic")
        run_m3b_diagnostic(
            diagnostic_kind=args.diagnostic_kind,
            config_path=eff_config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            output_dir=args.output_dir,
            checkpoint_dir=args.checkpoint_dir,
            target_tokens=int(args.target_tokens) if args.target_tokens is not None else 250_000,
            shared_lora_init_path=args.shared_lora_init_path or None,
            stream_manifest_path=args.stream_manifest_path or None,
            curve_selection_json=args.curve_selection_json or None,
            real_iq_dir=args.real_iq_dir or None,
            public_cache_dir=args.public_cache_dir or None,
            max_wall_s=args.max_wall_s,
            output_json=args.output_json or None,
        )
        return 0

    if args.mode == "pilot_v2":
        run_stage15_pilot_v2_pipeline(
            config_path=eff_config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            output_dir=args.output_dir,
            checkpoint_dir=args.checkpoint_dir,
            real_iq_dir=args.real_iq_dir or None,
            public_cache_dir=args.public_cache_dir or None,
            max_wall_s=args.max_wall_s,
            shared_lora_init_path=args.shared_lora_init_path or None,
            stream_manifest_path=args.stream_manifest_path or None,
            bridge_manifest_path=args.bridge_manifest_path or None,
            save_every_updates=save_every,
        )
        return 0

    pilot_v1_max_wall = 10000.0 if args.max_wall_s is None else float(args.max_wall_s)
    run_stage15_pilot_pipeline(
        config_path=eff_config,
        stage14b_checkpoint=args.stage14b_checkpoint,
        output_dir=args.output_dir,
        checkpoint_dir=args.checkpoint_dir,
        real_iq_dir=args.real_iq_dir or None,
        public_cache_dir=args.public_cache_dir or None,
        max_wall_s=pilot_v1_max_wall,
        resume_lora_checkpoint=args.resume_lora_checkpoint or None,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
