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
    PrimaryDevSuite,
    generate_atomic_manifest,
    generate_primary_dev_500_pairs,
    verify_train_dev_zero_leakage,
)
from .colab_utils import sanitize_for_hygiene
from .gated_lora import (
    ConversationSignalSession,
    GateMode,
    ModalityGateState,
    QWEN35_FULL_ATTN_LAYER_INDICES,
    QWEN35_NUM_TEXT_LAYERS,
    VALID_GATE_MODES,
    audit_injected_modules,
    build_causal_gate_mask,
    greedy_decode_from_session,
    inject_gated_lora_qwen35,
    lora_parameters,
    modality_gate_context,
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
    _tokenize_ids,
    chunked_vocab_ce_sum,
    evaluate_frontend_stage14b,
    format_qwen35_signal_prompt,
    prepare_conversation_tensors,
    sha256_file,
    verify_c5_checkpoint_collision_separation,
)
from .structured_eval import STAGE14B_PRIMARY_FAMILIES, score_structured_v1_example

DEFAULT_STAGE15_PILOT_CONFIG_PATH = Path(__file__).resolve().parent / "configs" / "stage15_pilot.json"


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


def verify_zero_init_adapter_parity(
    model: torch.nn.Module,
    tokenizer: Any,
    embed_layer: torch.nn.Module,
    *,
    device: torch.device,
    embed_dtype: torch.dtype,
    sample_prompt: str = "Verify zero-init parity for Stage 15 gated LoRA.",
) -> dict[str, Any]:
    """Verify both clean_bypass=True and zero-init active prefix_latched match native Qwen bit-exactly."""
    text_backbone = model.model.language_model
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
        # 1. Native model(...) oracle (same position_ids & full-seq lm_head call shape)
        with modality_gate_context(None):
            try:
                native_out = model(inputs_embeds=emb, attention_mask=attn_mask, position_ids=pos_ids, use_cache=False)
            except TypeError:
                native_out = model(inputs_embeds=emb, attention_mask=attn_mask, use_cache=False)
        native_logits = native_out.logits[:, -1, :].float()

        # 2. text_backbone + lm_head with clean_bypass=True (matching full-seq lm_head shape)
        st_bypass = ModalityGateState(mode="prefix_latched", gate_mask=None, clean_bypass=True)
        with modality_gate_context(st_bypass):
            out_bp = text_backbone(inputs_embeds=emb, attention_mask=attn_mask, position_ids=pos_ids, use_cache=False)
            h_bp = _extract_hidden_states(out_bp)
            bp_logits = lm_head(h_bp)[:, -1, :].float()

        # 3. Active prefix_latched g_t=1 at zero-init lora_B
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
            out_act = text_backbone(inputs_embeds=emb, attention_mask=attn_mask, position_ids=pos_ids, use_cache=False)
            h_act = _extract_hidden_states(out_act)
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
) -> tuple[Any, Any, dict[str, Any]]:
    """Lazy-import transformers, load BF16 Qwen3.5-4B, inject rank-32 gated LoRA, and drop visual."""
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
) -> dict[str, Any]:
    """Prepare a Stage 15 grounded example with frozen frontend (no frontend grad) and signal_token_mask."""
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

    with torch.no_grad():
        pre_e = embed_layer(pre_ids).to(dtype=embed_dtype)
        post_e = embed_layer(post_ids).to(dtype=embed_dtype)
        ans_e = embed_layer(ans_ids).to(dtype=embed_dtype)
        iq_np = np.stack(ex.pages, axis=0)
        sig_e = frontend.forward_pages(iq_np, ex.metadata, out_dtype=embed_dtype)

    inputs_embeds = torch.cat([pre_e, sig_e, post_e, ans_e], dim=1)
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
) -> dict[str, Any]:
    """Prepare Q3 anchor tensors: attached irrelevant real I/Q + clean teacher for gated arms, or clean CE for ungated."""
    prompt_text = str(anchor["prompt_text"])
    gold_answer = str(anchor["gold_answer"])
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
        }

    if real_page is None or frontend is None:
        raise ValueError(f"Arm {arm!r} requires real_page and frontend for attached Q3 anchors")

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
    with torch.no_grad():
        pre_e = embed_layer(pre_ids).to(dtype=embed_dtype)
        post_e = embed_layer(post_ids).to(dtype=embed_dtype)
        ans_e = embed_layer(ans_ids).to(dtype=embed_dtype)
        sig_e = frontend.forward_pages(
            real_page.iq[None, None, :],
            [[real_page.metadata]],
            out_dtype=embed_dtype,
        )
        tea_e = embed_layer(teacher_ids).to(dtype=embed_dtype)

    stu_emb = torch.cat([pre_e, sig_e, post_e, ans_e], dim=1)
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
        model.gradient_checkpointing_enable(
            gradient_checkpointing_kwargs={"use_reentrant": bool(tr_cfg.get("use_reentrant", False))}
        )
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

    # 7. Train 1 prefix_latched pilot seed (250k tokens) OR resume from saved LoRA checkpoint
    pilot_cfg = cfg["pilot"]
    pilot_arm: GateMode = str(pilot_cfg["arm"])  # type: ignore[assignment]
    pilot_seed = int(pilot_cfg["seed"])
    if resume_lora_checkpoint:
        resumed = load_stage15_lora_checkpoint(
            model,
            resume_lora_checkpoint,
            expected_arm=pilot_arm,
            expected_seed=pilot_seed,
            device=device,
        )
        hist = list(resumed["history"])
        tok_plan = dict(resumed["token_accounting"])
        last_rec = hist[-1] if hist else {}
        train_summary = {
            "arm": pilot_arm,
            "seed": pilot_seed,
            "processed_student_tokens": int(last_rec.get("tokens", tok_plan.get("total_nonpad_tokens", 0))),
            "processed_supervised_tokens": int(last_rec.get("sup_tokens", tok_plan.get("total_supervised_tokens", 0))),
            "processed_conversations": int(last_rec.get("conversations", 0)),
            "mean_tokens_per_conv": round(
                float(last_rec.get("tokens", 0)) / float(max(1, int(last_rec.get("conversations", 1)))), 2
            ),
            "token_accounting": tok_plan,
            "num_updates": len(hist),
            "train_wall_s": 0.0,
            "tokens_per_sec": 0.0,
            "peak_vram_gb": 0.0,
            "final_loss": float(last_rec.get("loss", 0.0)),
            "final_grounded_ce": float(last_rec.get("grounded_ce", 0.0)),
            "final_anchor_ce": float(last_rec.get("anchor_ce", 0.0)),
            "final_anchor_kl": float(last_rec.get("anchor_kl", 0.0)),
            "post_train_clean_bypass_max_abs_diff": 0.0,
            "post_train_frontend_isometry_max": float(frontend.max_isometry_error()["max"]),
            "checkpoint_filename": resumed["checkpoint_filename"],
            "checkpoint_sha256": resumed["checkpoint_sha256"],
            "resumed_from_checkpoint": True,
            "history": hist,
        }
        print(
            f"[Stage15Pilot] Resumed LoRA checkpoint {resumed['checkpoint_filename']} "
            f"(sha256={resumed['checkpoint_sha256'][:12]}..., updates={len(hist)})",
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
        "anchor_data_audit": real_pool_audit,
        "train_dev_zero_leakage": leak_audit,
        "c5_collision_admission": adp_eval["c5_collision_verification"],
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


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="EM-FloatFormer Stage 15 Backbone Adaptation & Pilot Runner")
    ap.add_argument("--config", type=str, default=str(DEFAULT_STAGE15_PILOT_CONFIG_PATH))
    ap.add_argument("--stage14b-checkpoint", type=str, required=True)
    ap.add_argument("--output-dir", type=str, required=True)
    ap.add_argument("--checkpoint-dir", type=str, required=True)
    ap.add_argument("--real-iq-dir", type=str, default="")
    ap.add_argument("--public-cache-dir", type=str, default="")
    ap.add_argument("--max-wall-s", type=float, default=10000.0)
    ap.add_argument("--resume-lora-checkpoint", type=str, default="")
    args = ap.parse_args(argv)

    run_stage15_pilot_pipeline(
        config_path=args.config,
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
