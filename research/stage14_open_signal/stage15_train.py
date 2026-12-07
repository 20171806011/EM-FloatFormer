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
from typing import Any, Mapping, Sequence

import numpy as np
import torch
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
    lora_parameters,
    modality_gate_context,
    score_twin_candidate_ll_margin,
    verify_ebq_hybrid_cache_fork,
)
from .iq_frontend import (
    AcquisitionMetadata,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    TOTAL_PAGE_TOKENS,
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
    if bool(tr_cfg.get("use_gradient_checkpointing", True)) and hasattr(model, "gradient_checkpointing_enable"):
        if getattr(model, "_require_grads_hook", None) is not None and hasattr(model, "disable_input_require_grads"):
            model.disable_input_require_grads()
        model.gradient_checkpointing_enable(
            gradient_checkpointing_kwargs={"use_reentrant": bool(tr_cfg.get("use_reentrant", False))}
        )
        # Arm A (train_frontend=False) requires inputs_embeds.requires_grad == False;
        # HF gradient_checkpointing_enable() registers enable_input_require_grads() hook.
        if not train_frontend and hasattr(model, "disable_input_require_grads"):
            model.disable_input_require_grads()
    elif not train_frontend and getattr(model, "_require_grads_hook", None) is not None and hasattr(model, "disable_input_require_grads"):
        model.disable_input_require_grads()
    tb = text_backbone if text_backbone is not None else model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()

    frontend_proj_params = configure_frontend_trainability(frontend, train_frontend=bool(train_frontend))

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
    clip_params = list(lora_params) + list(frontend_proj_params)

    t_start = time.perf_counter()
    if torch.cuda.is_available():
        torch.cuda.reset_peak_memory_stats(device)

    saved_doses = {int(c["dose_tokens"]) for c in checkpoints_saved}
    for step_idx in range(start_step_idx, len(windows)):
        if stop_at_tokens is not None and int(accounting["processed_student_tokens"]) >= int(stop_at_tokens):
            break
        if max_wall_s is not None and t_pipeline_start is not None:
            if (time.perf_counter() - t_pipeline_start) > float(max_wall_s):
                raise TimeoutError(f"Soft wall-clock cap {max_wall_s}s reached before M3B update {step_idx + 1}")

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
                    train_frontend=train_frontend,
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
                    train_frontend=train_frontend,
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
            else:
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

    if torch.cuda.is_available():
        torch.cuda.synchronize()
    wall_s = round(time.perf_counter() - t_start, 4)
    peak_vram = round(torch.cuda.max_memory_allocated(device) / (1024**3), 2) if torch.cuda.is_available() else 0.0

    post_snap = snapshot_frontend_q_and_hashes(frontend)
    if post_snap["log_beta_hashes"] != pre_snap["log_beta_hashes"]:
        raise RuntimeError("Post-train violation: log_beta hashes changed!")
    if not train_frontend and post_snap["frontend_state_sha256"] != pre_snap["frontend_state_sha256"]:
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

    # 1. Encode & prefill roots ONCE per member (shared identically across 0/32/96 gap lengths)
    prefilled_pairs: list[dict[str, Any]] = []
    with deltanet_gate_probe_context(model) as signal_probe:
        for p_idx, pair in enumerate(subset):
            fam_s = by_family.setdefault(
                pair.family,
                {"pairs": 0, **{c[0]: 0 for c in cells}},
            )
            fam_s["pairs"] += 1
            ev_info = classify_ebq_evidence_bucket(pair)
            mem_entries: list[dict[str, Any]] = []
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

                mem_entries.append(
                    {
                        "mem": mem,
                        "opp_mem": opp_mem,
                        "post_e": post_e,
                        "roots": {"frozen": root_nat, adp_mode: root_adp},
                    }
                )
            prefilled_pairs.append({"pair": pair, "ev_info": ev_info, "members": mem_entries})
        signal_summary = signal_probe.summary()

    # 2a. Greedy decode at gap=0 OUTSIDE deltanet_gate_probe_context so decode tokens never pollute gap/suffix probes
    if 0 in gap_list:
        for p_entry in prefilled_pairs:
            pair = p_entry["pair"]
            cell_pair_ok = {c[0]: True for c in cells}
            for m_entry in p_entry["members"]:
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
                    by_family[pair.family][c_name] += 1

    # 2b. Fork from identical prefilled roots across gap_tokens=[0, 32, 96] with per-cell DeltaNet probes
    for g_len in gap_list:
        gap_ids = build_neutral_gap_ids(tokenizer, g_len)
        gap_t = (
            torch.tensor(gap_ids, dtype=torch.long, device=device).unsqueeze(0)
            if g_len > 0
            else None
        )
        with torch.inference_mode():
            gap_e = embed_layer(gap_t).to(dtype=embed_dtype) if gap_t is not None else None

        deltanet_by_cell: dict[str, Any] = {}
        pooled_probe: DeltaNetGateProbe | None = None
        nat_read_probe: DeltaNetGateProbe | None = None
        adp_read_probe: DeltaNetGateProbe | None = None

        for c_name, w_mode, r_mode in cells:
            with deltanet_gate_probe_context(model) as cell_probe:
                if pooled_probe is None:
                    pooled_probe = DeltaNetGateProbe(cell_probe.layer_indices, cell_probe.uses_real_qwen_params)
                    nat_read_probe = DeltaNetGateProbe(cell_probe.layer_indices, cell_probe.uses_real_qwen_params)
                    adp_read_probe = DeltaNetGateProbe(cell_probe.layer_indices, cell_probe.uses_real_qwen_params)
                for p_entry in prefilled_pairs:
                    pair = p_entry["pair"]
                    ev_info = p_entry["ev_info"]
                    mem_margins: list[float] = []
                    mem_fd_margins: list[float] = []

                    for m_entry in p_entry["members"]:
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
            cell_dn_sum = cell_probe.summary()
            if "signal" in signal_summary.get("stages", {}):
                cell_dn_sum["stages"]["signal"] = signal_summary["stages"]["signal"]
            deltanet_by_cell[c_name] = cell_dn_sum
            assert pooled_probe is not None and nat_read_probe is not None and adp_read_probe is not None
            pooled_probe.merge(cell_probe)
            if r_mode == "frozen":
                nat_read_probe.merge(cell_probe)
            else:
                adp_read_probe.merge(cell_probe)

        dn_sum = pooled_probe.summary() if pooled_probe is not None else {"stages": {}, "all": {}}
        nat_sum = nat_read_probe.summary() if nat_read_probe is not None else {"stages": {}, "all": {}}
        adp_sum = adp_read_probe.summary() if adp_read_probe is not None else {"stages": {}, "all": {}}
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
    bridge_manifest = build_or_load_m3b_pretokenized_stream(
        grounded_examples=bridge_exs,
        anchors=bridge_anchors,
        real_iq_pool=real_iq_pool,
        tokenizer=tokenizer,
        arm="prefix_latched",
        target_grounded_tokens=int(tr_cfg.get("max_grounded_student_tokens", 1_125_000)),
        target_anchor_tokens=int(tr_cfg.get("max_anchor_student_tokens", 375_000)),
        grad_accum_target_tokens=int(tr_cfg["grad_accum_target_tokens"]),
        max_seq_len=int(tr_cfg["max_seq_len"]),
        enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        anchor_attach_seed=seed + 902,
        manifest_path=ckpt_dir / "m3b_bridge_pretokenized_stream.pt",
        load_if_exists=False,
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
    max_new_tokens: int = 96,
    max_seq_len: int = 1024,
    enable_thinking: bool = False,
    include_swaps: bool = True,
) -> dict[str, dict[str, list[dict[str, Any]]]]:
    """Evaluate PrimaryDevSuite(s) authoritatively at B=1 and emit strict-scorer row ledgers."""
    tb = text_backbone if text_backbone is not None else model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()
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
            batch_size=1,
            max_new_tokens=max_new_tokens,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            equal_length_buckets=True,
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
                batch_size=1,
                max_new_tokens=max_new_tokens,
                max_seq_len=max_seq_len,
                enable_thinking=enable_thinking,
                equal_length_buckets=True,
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

    # 1. Shared model load + seeded shared LoRA init serialization
    shared_init_path = ckpt_dir / f"stage15_shared_lora_init_s{seed}.pt"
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
    shared_init_info = save_shared_lora_init(
        model,
        shared_init_path,
        seed=seed,
        lora_cfg=lora_cfg,
        expected_wrapped_modules=int(lora_cfg["expected_wrapped_modules"]),
        expected_trainable_params=int(lora_cfg["expected_trainable_params"]),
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
        manifest_path=ckpt_dir / "m3b_pretokenized_stream_manifest.pt",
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
    frz14b_curve = evaluate_paired_suites_b1_rows(
        frontend=frontend,
        model=model,
        tokenizer=tokenizer,
        suites=curve_suites,
        gate_mode="frozen",
        device=device,
        embed_dtype=embed_dtype,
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
        frz14b_qual = evaluate_paired_suites_b1_rows(
            frontend=frontend,
            model=model,
            tokenizer=tokenizer,
            suites=qual_suites,
            gate_mode="frozen",
            device=device,
            embed_dtype=embed_dtype,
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
                    gate_mode="prefix_latched", device=device, embed_dtype=embed_dtype, include_swaps=True,
                )
                frz_r = evaluate_paired_suites_b1_rows(
                    frontend=fe_br, model=m_br, tokenizer=tokenizer, suites=suites_br,
                    gate_mode="frozen", device=device, embed_dtype=embed_dtype, include_swaps=False,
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


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="EM-FloatFormer Stage 15 Backbone Adaptation & Pilot Runner")
    ap.add_argument(
        "--mode",
        type=str,
        default="pilot_v1",
        choices=["pilot_v1", "pilot_v2", "init_lora", "build_stream", "eval_b_gt_1_parity", "benchmark_workloads"],
    )
    ap.add_argument("--config", type=str, default="")
    ap.add_argument("--stage14b-checkpoint", type=str, default="")
    ap.add_argument("--output-dir", type=str, default="")
    ap.add_argument("--checkpoint-dir", type=str, default="")
    ap.add_argument("--real-iq-dir", type=str, default="")
    ap.add_argument("--public-cache-dir", type=str, default="")
    ap.add_argument("--max-wall-s", type=float, default=10000.0)
    ap.add_argument("--resume-lora-checkpoint", type=str, default="")
    ap.add_argument("--shared-lora-init-path", type=str, default="")
    ap.add_argument("--stream-manifest-path", type=str, default="")
    ap.add_argument("--candidate-batch-size", type=int, default=8)
    ap.add_argument("--output-json", type=str, default="")
    args = ap.parse_args(argv)
    eff_config = args.config or str(
        DEFAULT_STAGE15_PILOT_CONFIG_PATH if args.mode == "pilot_v1" else DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH
    )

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

    if not args.stage14b_checkpoint or not args.output_dir or not args.checkpoint_dir:
        raise ValueError("--stage14b-checkpoint, --output-dir, and --checkpoint-dir are required")

    if args.mode == "pilot_v2":
        run_stage15_pilot_v2_pipeline(
            config_path=eff_config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            output_dir=args.output_dir,
            checkpoint_dir=args.checkpoint_dir,
            real_iq_dir=args.real_iq_dir or None,
            public_cache_dir=args.public_cache_dir or None,
            max_wall_s=args.max_wall_s,
        )
        return 0

    run_stage15_pilot_pipeline(
        config_path=eff_config,
        stage14b_checkpoint=args.stage14b_checkpoint,
        output_dir=args.output_dir,
        checkpoint_dir=args.checkpoint_dir,
        real_iq_dir=args.real_iq_dir or None,
        public_cache_dir=args.public_cache_dir or None,
        max_wall_s=args.max_wall_s,
        resume_lora_checkpoint=args.resume_lora_checkpoint or None,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
