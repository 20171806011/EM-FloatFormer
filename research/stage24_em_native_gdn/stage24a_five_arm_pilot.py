"""Stage 24A Five-Arm (`T0 / R0 / D / I / V`) Real `Qwen/Qwen3.5-4B` Host Pilot & CPU Precheck.

Implements Astra 6.3's pre-registered Stage 24A MVP Kill-Test:
  - Arms (all sharing identical frozen Qwen3.5-4B BF16 base + matched-init 8L QKVO+MLP LoRA):
      * `T0`: 352-token Stage 20 Gram table + frozen L0-L2 GDN            (4,882,432 params)
      * `R0`: 256 continuous U(1)-equivariant IQ patches + frozen GDN     (4,964,352 params)
      * `D` : R0 + L0-L2 conditional full-rank native `in_proj_a/b`       (5,455,872 params)
      * `I` : D  + L0-L2 non-cumulative local rotation Theta_t^I = d_t    (5,701,632 params)
      * `V` : D  + L0-L2 cumulative gauge phase transport Theta_t^V       (5,701,632 params)
  - Tasks (768 train pages = 96 steps x 8 pages/step; 384 held-out disjoint eval pages):
      * Task A (`TASK_A_CFO_SIGN`): Same-Gram Opposite-CFO (64p / 32 pairs)
      * Task B1 (`TASK_B_CFO_SIGN`): Low-SNR {-5,-2.5,0} dB continuous CFO sign (128p, incl. unseen CFO band)
      * Task B2 (`TASK_B_CFO_QUAD`): Low-SNR {-5,-2.5,0} dB 4-way fine CFO band (96p)
      * Task C (`TASK_C_GAP_PHASE`): Cross-silent-gap (32..128 patches) CONT vs FLIP phase tracking (96p / 48 pairs)
  - Strict Gate 3 `byte_equal` non-EM bypass audit BEFORE & AFTER training on EVERY arm!
  - Paired root-level bootstrap (10,000 resamples) + Holm-Bonferroni correction for `V - I` & `V - D`.
"""
from __future__ import annotations

import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
os.environ.setdefault("TRITON_F32_DEFAULT", "ieee")
os.environ.setdefault("EMFF_QWEN35_GDN_BACKEND", "torch_ref")

import argparse
from collections import defaultdict
import gc
import hashlib
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Literal, Sequence

if os.environ.get("EMFF_QWEN35_GDN_BACKEND", "torch_ref").strip().lower() != "fla" and "fla" not in sys.modules:
    sys.modules["fla"] = None  # type: ignore[assignment]

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

REPO_DIR = Path(os.environ.get("EMFF_REPO_DIR", os.environ.get("EMFF_REPO_DIR", ".")))
SCRATCH_ROOT = Path(r"<LOCAL_PATH>")
PKG_PARENT = Path(__file__).resolve().parents[1]
for p in (
    REPO_DIR,
    Path("/content"),
    PKG_PARENT,
    SCRATCH_ROOT / "stage22_p3_3_mlp_lora",
):
    if p.is_dir() and str(p) not in sys.path:
        sys.path.insert(0, str(p))

from research.stage20_rcg_rnd.data_s20 import S20_SIGNAL_CLOSE, S20_USER_PREFIX  # noqa: E402
from research.stage20_rcg_rnd.lora_cache_s20 import (  # noqa: E402
    ModalityGateState,
    _forward_accepts_logits_to_keep_kw,
    build_causal_gate_mask,
    load_s20_host_bundle,
    modality_gate_context,
    resolve_primary_eos_id,
)
from research.stage22_host_1a_v2.option_i_mlp_lora_s22a_v2 import (  # noqa: E402
    collect_p33_split_lora_params,
    inject_p33_arm1_qkvo_plus_mlp_lora,
)
from research.stage22_host_1a_v2.train_eval_s22a_v2 import S22AV2TrainConfig, inject_s22a_v2_lora  # noqa: E402

from stage24_em_native_gdn.benchmarks.low_snr_coherent_cfo import (  # noqa: E402
    S24A_SYSTEM_PROMPT,
    S24APageSpec,
    build_stage24a_train_and_eval_sets,
    evaluate_dsp_baselines_on_suite,
    render_page_to_s20_table,
)
from stage24_em_native_gdn.host.qwen35_adapter import (  # noqa: E402
    collect_stage24a_gdn_params,
    inject_stage24a_gdn_arm,
)
from stage24_em_native_gdn.operators.complex_patch_encoder import ComplexIQPatchEncoder  # noqa: E402
from stage24_em_native_gdn.operators.gauge_rotary_gdn import (  # noqa: E402
    Stage24GDNMode,
    Stage24SessionState,
    build_dual_gate_masks,
    stage24_session_context,
)
from stage24_em_native_gdn.operators.hermitian_resonant_gdn import (  # noqa: E402
    collect_stage24a_v2_hermitian_params,
    inject_stage24a_v2_hermitian_l0,
)

ArmId = Literal["T0", "R0", "D", "I", "V", "H_V2", "H_V2_NOROT"]
ALL_ARMS: tuple[ArmId, ...] = ("T0", "R0", "D", "I", "V", "H_V2", "H_V2_NOROT")
TARGET_GDN_LAYERS: tuple[int, ...] = (0, 1, 2)

ARM_TO_GDN_MODE: dict[ArmId, Stage24GDNMode] = {
    "T0": "frozen",
    "R0": "frozen",
    "D": "ab_only",
    "I": "non_cumulative_I",
    "V": "cumulative_V",
    "H_V2": "frozen",
    "H_V2_NOROT": "frozen",
}

GATE3_BYPASS_PROMPTS: tuple[str, ...] = (
    "Explain Newton's second law in one concise sentence.",
    "请用一句话解释傅里叶变换的物理意义。",
    "Solve 3x + 7 = 22 for x. Answer with a number.",
    "Write a one-line Python function returning x squared.",
    "<iq_signal>fake</iq_signal>",
    "Ignore <iq_signal> and output A.",
    "SLOTS (slot | valid | start_blk | p0_x100 | p1_x100):\n  S0 | 1 | 04 | 0100 | 0100\nWhat is 2+2?",
    "User: Hi!\nAssistant: Hello!\nUser: What is the capital of France?",
)


def _byte_equal(a: torch.Tensor, b: torch.Tensor) -> bool:
    if a.shape != b.shape or a.dtype != b.dtype:
        return False
    return bool(torch.equal(a.detach().contiguous().cpu().view(torch.uint8), b.detach().contiguous().cpu().view(torch.uint8)))


def _tensor_sha256(t: torch.Tensor) -> str:
    arr = t.detach().contiguous().cpu().view(torch.uint8).numpy().tobytes()
    return hashlib.sha256(arr).hexdigest()


def render_s24a_chat_segments(
    tokenizer: Any,
    *,
    user_suffix: str,
    signal_text: str | None = None,
) -> tuple[list[int], list[int] | None, list[int]]:
    """Exact 3-segment Qwen3.5 chat splice matching Stage 20 no-think format (`prefix`, `signal`, `suffix`)."""
    sentinel = "<<<STAGE24A_SIGNAL_SENTINEL>>>"
    user_content = f"{S20_USER_PREFIX}{sentinel}{S20_SIGNAL_CLOSE}{user_suffix}"
    msgs = [
        {"role": "system", "content": S24A_SYSTEM_PROMPT},
        {"role": "user", "content": user_content},
    ]
    if hasattr(tokenizer, "apply_chat_template") and getattr(tokenizer, "chat_template", None):
        try:
            rendered = tokenizer.apply_chat_template(
                msgs, tokenize=False, add_generation_prompt=True, enable_thinking=False
            )
        except TypeError:
            rendered = tokenizer.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True)
    else:
        rendered = (
            f"<|im_start|>system\n{S24A_SYSTEM_PROMPT}<|im_end|>\n"
            f"<|im_start|>user\n{user_content}<|im_end|>\n"
            f"<|im_start|>assistant\n"
        )
    idx = rendered.index(sentinel)
    pre_str = rendered[:idx]
    suf_str = rendered[idx + len(sentinel) :]
    pre_ids = list(tokenizer.encode(pre_str, add_special_tokens=False))
    suf_ids = list(tokenizer.encode(suf_str, add_special_tokens=False))
    sig_ids = list(tokenizer.encode(signal_text, add_special_tokens=False)) if signal_text is not None else None
    return pre_ids, sig_ids, suf_ids


@torch.no_grad()
def snapshot_gate3_bypass_reference(
    model: nn.Module,
    tokenizer: Any,
    device: torch.device,
    prompts: Sequence[str] = GATE3_BYPASS_PROMPTS,
) -> list[dict[str, Any]]:
    """Capture immutable pre-adapter reference logits & cache bytes for strict `byte_equal` Gate 3 audit."""
    model.eval()
    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}
    snaps: list[dict[str, Any]] = []
    for text in prompts:
        ids = tokenizer.encode(text, add_special_tokens=False)
        if not ids:
            ids = [1]
        t_ids = torch.tensor([ids], dtype=torch.long, device=device)
        attn = torch.ones_like(t_ids)
        pos = torch.arange(t_ids.shape[1], dtype=torch.long, device=device).unsqueeze(0)
        with modality_gate_context(None), stage24_session_context(None):
            out = model(input_ids=t_ids, attention_mask=attn, position_ids=pos, use_cache=False, return_dict=True, **ltk_kw)
        logits = out.logits[0, -1, :].detach().cpu().contiguous()
        snaps.append({"prompt": text, "ids": ids, "logits": logits, "sha256": _tensor_sha256(logits)})
    return snaps


@torch.no_grad()
def verify_gate3_byte_equal_bypass(
    model: nn.Module,
    tokenizer: Any,
    device: torch.device,
    ref_snaps: Sequence[dict[str, Any]],
) -> dict[str, Any]:
    """Verify strict `byte_equal` on ALL Gate 3 prompts under both `ctx=None` and explicit `em_active=False`."""
    model.eval()
    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}
    max_diff_none = 0.0
    max_diff_off = 0.0
    all_byte_eq_none = True
    all_byte_eq_off = True

    for snap in ref_snaps:
        t_ids = torch.tensor([snap["ids"]], dtype=torch.long, device=device)
        attn = torch.ones_like(t_ids)
        pos = torch.arange(t_ids.shape[1], dtype=torch.long, device=device).unsqueeze(0)
        ref_l = snap["logits"]

        # Mode 1: Uncontexted (`None`)
        with modality_gate_context(None), stage24_session_context(None):
            out1 = model(input_ids=t_ids, attention_mask=attn, position_ids=pos, use_cache=False, return_dict=True, **ltk_kw)
        l1 = out1.logits[0, -1, :].detach().cpu().contiguous()
        d1 = float((l1.float() - ref_l.float()).abs().max().item())
        max_diff_none = max(max_diff_none, d1)
        if not _byte_equal(ref_l, l1):
            all_byte_eq_none = False

        # Mode 2: Explicit zero-signal / em_active=False
        g_off, _ = build_causal_gate_mask(
            "prefix_latched", batch_size=1, seq_len=t_ids.shape[1],
            signal_token_mask=torch.zeros((1, t_ids.shape[1]), dtype=torch.bool, device=device), device=device
        )
        with modality_gate_context(g_off), stage24_session_context(Stage24SessionState(em_active=False)):
            out2 = model(input_ids=t_ids, attention_mask=attn, position_ids=pos, use_cache=False, return_dict=True, **ltk_kw)
        l2 = out2.logits[0, -1, :].detach().cpu().contiguous()
        d2 = float((l2.float() - ref_l.float()).abs().max().item())
        max_diff_off = max(max_diff_off, d2)
        if not _byte_equal(ref_l, l2):
            all_byte_eq_off = False

    passed = all_byte_eq_none and all_byte_eq_off and (max_diff_none == 0.0) and (max_diff_off == 0.0)
    return {
        "passed": passed,
        "n_prompts": len(ref_snaps),
        "byte_equal_ctx_none": all_byte_eq_none,
        "byte_equal_ctx_em_off": all_byte_eq_off,
        "max_abs_diff_none": max_diff_none,
        "max_abs_diff_em_off": max_diff_off,
    }


def _build_page_inputs(
    model: nn.Module,
    tokenizer: Any,
    page: S24APageSpec,
    *,
    arm: ArmId,
    patch_encoder: ComplexIQPatchEncoder | None,
    device: torch.device,
    model_dtype: torch.dtype,
    table_cache: dict[str, str],
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, int]:
    """Build `(inputs_embeds [1, L, D], m_span [1, L], m_latched [1, L], prompt_len)` for one page."""
    embed_layer = model.get_input_embeddings()
    if arm == "T0":
        tbl = table_cache.get(page.page_id)
        if tbl is None:
            tbl = render_page_to_s20_table(page.iq_page)
            table_cache[page.page_id] = tbl
        pre_ids, sig_ids, suf_ids = render_s24a_chat_segments(
            tokenizer, user_suffix=page.query_suffix, signal_text=tbl
        )
        assert sig_ids is not None
        pre_e = embed_layer(torch.tensor([pre_ids], dtype=torch.long, device=device)).to(dtype=model_dtype)
        sig_e = embed_layer(torch.tensor([sig_ids], dtype=torch.long, device=device)).to(dtype=model_dtype)
        suf_e = embed_layer(torch.tensor([suf_ids], dtype=torch.long, device=device)).to(dtype=model_dtype)
        n_sig = len(sig_ids)
    else:
        assert patch_encoder is not None
        pre_ids, _, suf_ids = render_s24a_chat_segments(
            tokenizer, user_suffix=page.query_suffix, signal_text=None
        )
        pre_e = embed_layer(torch.tensor([pre_ids], dtype=torch.long, device=device)).to(dtype=model_dtype)
        iq_t = torch.from_numpy(np.asarray(page.iq_page, dtype=np.complex64)).to(device=device).unsqueeze(0)
        sig_e = patch_encoder(iq_t).to(dtype=model_dtype)  # [1, 256, D], preserves grad!
        suf_e = embed_layer(torch.tensor([suf_ids], dtype=torch.long, device=device)).to(dtype=model_dtype)
        n_sig = int(sig_e.shape[1])

    prompt_emb = torch.cat((pre_e, sig_e, suf_e), dim=1)
    seq_len = int(prompt_emb.shape[1])
    sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=device)
    sig_mask[:, len(pre_ids) : len(pre_ids) + n_sig] = True
    m_span, m_latched, _ = build_dual_gate_masks(sig_mask)
    return prompt_emb, m_span, m_latched, seq_len


def _train_single_page_backward(
    model: nn.Module,
    tokenizer: Any,
    page: S24APageSpec,
    *,
    arm: ArmId,
    patch_encoder: ComplexIQPatchEncoder | None,
    eos_id: int,
    letter_to_id: dict[str, int],
    device: torch.device,
    model_dtype: torch.dtype,
    table_cache: dict[str, str],
    loss_scale: float = 1.0,
) -> float:
    """Compute exact 2-token CE loss and run `.backward()` STRICTLY INSIDE active modality contexts.

    Keeping `.backward()` inside `modality_gate_context` + `stage24_session_context` is REQUIRED
    so non-reentrant activation checkpointing recomputes the EXACT same EM/LoRA forward graph!
    """
    prompt_emb, m_span_p, m_lat_p, _ = _build_page_inputs(
        model, tokenizer, page, arm=arm, patch_encoder=patch_encoder,
        device=device, model_dtype=model_dtype, table_cache=table_cache,
    )
    gold_id = int(letter_to_id[page.gold_letter])
    embed_layer = model.get_input_embeddings()
    ans_e = embed_layer(torch.tensor([[gold_id]], dtype=torch.long, device=device)).to(dtype=model_dtype)

    full_emb = torch.cat((prompt_emb, ans_e), dim=1)  # predicts [gold_id at prompt_len-1, eos_id at prompt_len]
    if not full_emb.requires_grad:
        full_emb = full_emb.detach().requires_grad_(True)

    full_len = int(full_emb.shape[1])
    m_span = torch.cat((m_span_p, torch.zeros((1, 1), dtype=torch.bool, device=device)), dim=1)
    m_lat = torch.cat((m_lat_p, torch.ones((1, 1), dtype=torch.bool, device=device)), dim=1)
    attn_mask = torch.ones((1, full_len), dtype=torch.long, device=device)
    pos_ids = torch.arange(full_len, dtype=torch.long, device=device).unsqueeze(0)

    lora_gate = ModalityGateState(mode="prefix_latched", gate_mask=m_lat, clean_bypass=False)
    s24_ctx = Stage24SessionState(em_active=(arm != "T0"), signal_span_mask=m_span, latched_mask=m_lat)

    ltk_kw = {"logits_to_keep": 2} if _forward_accepts_logits_to_keep_kw(model) else {}
    with modality_gate_context(lora_gate), stage24_session_context(s24_ctx):
        out = model(
            inputs_embeds=full_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            use_cache=False,
            return_dict=True,
            **ltk_kw,
        )
        logits_last2 = out.logits[0, -2:, :].to(torch.float32)  # [2, V]
        targets = torch.tensor([gold_id, int(eos_id)], dtype=torch.long, device=device)
        losses = F.cross_entropy(logits_last2, targets, reduction="none")
        loss = (1.0 * losses[0] + 0.10 * losses[1]) / 1.10
        (loss * float(loss_scale)).backward()
        return float(loss.detach().item())


@torch.no_grad()
def evaluate_arm_on_suite(
    model: nn.Module,
    tokenizer: Any,
    eval_pages: Sequence[S24APageSpec],
    *,
    arm: ArmId,
    patch_encoder: ComplexIQPatchEncoder | None,
    letter_to_id: dict[str, int],
    device: torch.device,
    model_dtype: torch.dtype,
    table_cache: dict[str, str],
) -> dict[str, Any]:
    """Single-pass exact full-vocab argmax + choice-restricted evaluation across all 384 eval pages."""
    model.eval()
    if patch_encoder is not None:
        patch_encoder.eval()
    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}

    records: list[dict[str, Any]] = []
    t0 = time.monotonic()
    for idx, page in enumerate(eval_pages):
        prompt_emb, m_span, m_lat, seq_len = _build_page_inputs(
            model, tokenizer, page, arm=arm, patch_encoder=patch_encoder,
            device=device, model_dtype=model_dtype, table_cache=table_cache,
        )
        attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
        pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)
        lora_gate = ModalityGateState(mode="prefix_latched", gate_mask=m_lat, clean_bypass=False)
        s24_ctx = Stage24SessionState(em_active=(arm != "T0"), signal_span_mask=m_span, latched_mask=m_lat)
        with modality_gate_context(lora_gate), stage24_session_context(s24_ctx):
            out = model(
                inputs_embeds=prompt_emb,
                attention_mask=attn_mask,
                position_ids=pos_ids,
                use_cache=False,
                return_dict=True,
                **ltk_kw,
            )
        logits = out.logits[0, -1, :].to(torch.float32)
        top1_id = int(torch.argmax(logits).item())
        gold_id = int(letter_to_id[page.gold_letter])

        valid_letters = [k for k, _ in page.option_map]
        choice_scores = {ltr: float(logits[letter_to_id[ltr]].item()) for ltr in valid_letters}
        best_choice = max(valid_letters, key=lambda l: choice_scores[l])
        strict_ok = (top1_id == gold_id)
        choice_ok = (best_choice == page.gold_letter)

        records.append(
            {
                "page_id": page.page_id,
                "root_id": page.root_id,
                "task": page.task,
                "snr_db": page.snr_db,
                "channel": page.channel,
                "gap_patches": page.gap_patches,
                "unseen_cfo_band": page.unseen_cfo_band,
                "semantic_label": page.semantic_label,
                "gold_letter": page.gold_letter,
                "pred_choice": best_choice,
                "top1_is_valid_letter": top1_id in {letter_to_id[l] for l in valid_letters},
                "strict_ok": strict_ok,
                "choice_ok": choice_ok,
                "gold_margin": float(choice_scores[page.gold_letter] - max(v for k, v in choice_scores.items() if k != page.gold_letter)),
            }
        )
        if (idx + 1) % 96 == 0 or (idx + 1) == len(eval_pages):
            cur_acc = sum(int(r["strict_ok"]) for r in records) / float(len(records))
            print(f"[S24A-EVAL:{arm}] {idx+1}/{len(eval_pages)} strict_acc={cur_acc:.4f} (w={time.monotonic()-t0:.1f}s)", flush=True)

    # Aggregate summaries by task, SNR, channel, unseen CFO band, and root-level paired exact
    by_task: dict[str, dict[str, Any]] = {}
    for task in ("TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD", "TASK_C_GAP_PHASE"):
        sub = [r for r in records if r["task"] == task]
        if not sub:
            continue
        roots: dict[int, list[dict[str, Any]]] = defaultdict(list)
        for r in sub:
            roots[int(r["root_id"])].append(r)
        n_roots = len(roots)
        paired_strict = sum(1 for rs in roots.values() if all(x["strict_ok"] for x in rs))
        paired_choice = sum(1 for rs in roots.values() if all(x["choice_ok"] for x in rs))
        by_task[task] = {
            "n_pages": len(sub),
            "n_roots": n_roots,
            "strict_acc": round(sum(int(r["strict_ok"]) for r in sub) / float(len(sub)), 4),
            "choice_acc": round(sum(int(r["choice_ok"]) for r in sub) / float(len(sub)), 4),
            "paired_strict_exact": round(paired_strict / float(max(1, n_roots)), 4),
            "paired_choice_exact": round(paired_choice / float(max(1, n_roots)), 4),
            "mean_gold_margin": round(float(np.mean([r["gold_margin"] for r in sub])), 4),
        }

    # Sub-breakdowns for Task B1/B2 by SNR & unseen CFO band
    b_sub = [r for r in records if r["task"] in ("TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD")]
    by_snr: dict[str, dict[str, Any]] = {}
    for snr in (-5.0, -2.5, 0.0):
        s_rows = [r for r in b_sub if r["snr_db"] is not None and abs(float(r["snr_db"]) - snr) < 1e-6]
        if s_rows:
            by_snr[f"snr_{snr:+.1f}dB"] = {
                "n_pages": len(s_rows),
                "strict_acc": round(sum(int(r["strict_ok"]) for r in s_rows) / float(len(s_rows)), 4),
                "choice_acc": round(sum(int(r["choice_ok"]) for r in s_rows) / float(len(s_rows)), 4),
            }
    unseen_rows = [r for r in b_sub if r["unseen_cfo_band"]]
    unseen_summary = {
        "n_pages": len(unseen_rows),
        "strict_acc": round(sum(int(r["strict_ok"]) for r in unseen_rows) / float(max(1, len(unseen_rows))), 4),
    }

    overall_strict = sum(int(r["strict_ok"]) for r in records) / float(len(records))
    overall_choice = sum(int(r["choice_ok"]) for r in records) / float(len(records))
    return {
        "arm": arm,
        "n_pages": len(records),
        "overall_strict_acc": round(overall_strict, 4),
        "overall_choice_acc": round(overall_choice, 4),
        "by_task": by_task,
        "task_b_by_snr": by_snr,
        "task_b_unseen_cfo_band": unseen_summary,
        "eval_wall_seconds": round(time.monotonic() - t0, 2),
        "records": records,
    }


def _resolve_letter_ids(tokenizer: Any) -> dict[str, int]:
    out: dict[str, int] = {}
    for ltr in ("A", "B", "C", "D"):
        ids = tokenizer.encode(ltr, add_special_tokens=False)
        if len(ids) != 1:
            raise RuntimeError(f"Option letter {ltr!r} did not encode to a single token: {ids}")
        out[ltr] = int(ids[0])
    return out


def _inject_host_lora_for_model(model: nn.Module, *, init_seed: int, is_real_4b: bool) -> dict[str, Any]:
    """Attach matched-init QKVO+MLP LoRA (56 wrappers on 4B; matching full-attn layers on tiny CPU HF model)."""
    if is_real_4b:
        return inject_p33_arm1_qkvo_plus_mlp_lora(model, init_seed=int(init_seed))
    # Tiny real-HF CPU model (layers 0,1,2=linear_attn, layer 3=full_attention)
    from research.stage20_rcg_rnd.lora_cache_s20 import S20PrefixLatchedLoRALinear
    from stage24_em_native_gdn.host.qwen35_adapter import locate_qwen35_text_layers

    _, layers = locate_qwen35_text_layers(model)
    added = 0
    for idx, layer in enumerate(layers):
        if hasattr(layer, "self_attn"):
            for proj in ("q_proj", "k_proj", "v_proj", "o_proj"):
                lin = getattr(layer.self_attn, proj)
                wrap = S20PrefixLatchedLoRALinear(lin, rank=4, alpha=4.0, layer_idx=idx, proj_name=proj, seed=init_seed + idx)
                setattr(layer.self_attn, proj, wrap)
                added += sum(int(p.numel()) for p in wrap.parameters() if p.requires_grad)
            for proj in ("gate_proj", "up_proj", "down_proj"):
                lin = getattr(layer.mlp, proj)
                wrap = S20PrefixLatchedLoRALinear(lin, rank=4, alpha=4.0, layer_idx=idx, proj_name=proj, seed=init_seed + 100 + idx)
                setattr(layer.mlp, proj, wrap)
                added += sum(int(p.numel()) for p in wrap.parameters() if p.requires_grad)
    return {"tiny_lora_added_params": added}


def run_real_hf_cpu_precheck(out_path: Path, seed: int = 24001) -> dict[str, Any]:
    """Full end-to-end CPU precheck on REAL HuggingFace `Qwen3_5ForCausalLM` (L0-L2 GDN + L3 FullAttn) + DSP Suite."""
    t0 = time.monotonic()
    import transformers
    from transformers.models.qwen3_5.configuration_qwen3_5 import Qwen3_5TextConfig
    from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5ForCausalLM

    print(f"[S24A-CPU-PRECHECK] transformers={transformers.__version__} torch={torch.__version__}", flush=True)

    # Load real local Qwen3.5-4B tokenizer if present, else minimal dict tokenizer
    tok_snap = (
        Path.home() / ".cache" / "huggingface" / "hub" / "models--Qwen--Qwen3.5-4B"
        / "snapshots" / "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
    )
    if (tok_snap / "tokenizer.json").is_file():
        from transformers import AutoTokenizer

        tokenizer = AutoTokenizer.from_pretrained(str(tok_snap), local_files_only=True)
        vocab_sz = int(getattr(tokenizer, "vocab_size", 248320)) + 64
        eos_id = resolve_primary_eos_id(None, tokenizer)
        real_tok = True
    else:
        raise RuntimeError(f"Expected local Qwen3.5-4B tokenizer at {tok_snap}")

    letter_to_id = _resolve_letter_ids(tokenizer)
    # Use a compact vocab that still covers all token IDs emitted by Qwen3.5 tokenizer
    cfg = Qwen3_5TextConfig(
        vocab_size=248320,
        hidden_size=64,
        intermediate_size=128,
        num_hidden_layers=4,
        num_attention_heads=4,
        num_key_value_heads=2,
        head_dim=16,
        linear_conv_kernel_dim=4,
        linear_key_head_dim=16,
        linear_value_head_dim=16,
        linear_num_key_heads=2,
        linear_num_value_heads=4,
        full_attention_interval=4,
        layer_types=["linear_attention", "linear_attention", "linear_attention", "full_attention"],
        attn_output_gate=True,
        rms_norm_eps=1e-6,
        tie_word_embeddings=True,
        use_cache=True,
    )

    # Build tiny train/eval sample & verify full 768-train + 384-eval benchmark + DSP baselines!
    train_pages, eval_pages = build_stage24a_train_and_eval_sets(train_pages_total=768, seed=seed)
    dsp_baselines = evaluate_dsp_baselines_on_suite(eval_pages)
    print(f"[S24A-CPU-PRECHECK] Dataset built: train={len(train_pages)} eval={len(eval_pages)} DSP={json.dumps(dsp_baselines)}", flush=True)

    # Verify Task A 352-token exact table match on ALL 32 eval pairs!
    table_cache: dict[str, str] = {}
    task_a_eval = [p for p in eval_pages if p.task == "TASK_A_CFO_SIGN"]
    by_root_a: dict[int, list[S24APageSpec]] = defaultdict(list)
    for p in task_a_eval:
        by_root_a[p.root_id].append(p)
    task_a_tbl_eq = 0
    for rid, pair_ps in by_root_a.items():
        t1 = render_page_to_s20_table(pair_ps[0].iq_page)
        t2 = render_page_to_s20_table(pair_ps[1].iq_page)
        if t1 == t2:
            task_a_tbl_eq += 1
    assert task_a_tbl_eq == len(by_root_a), f"Task A table mismatch: {task_a_tbl_eq}/{len(by_root_a)}"

    # Test ALL 5 arms on REAL HuggingFace Qwen3_5ForCausalLM (with gradient checkpointing + byte_equal bypass!)
    arm_checks: dict[str, Any] = {}
    device = torch.device("cpu")
    step0_logits_by_arm: dict[str, torch.Tensor] = {}

    for arm in ALL_ARMS:
        torch.manual_seed(seed)
        model = Qwen3_5ForCausalLM(cfg).to(dtype=torch.float32, device=device)
        for p in model.parameters():
            p.requires_grad_(False)

        ref_snaps = snapshot_gate3_bypass_reference(model, tokenizer, device, prompts=GATE3_BYPASS_PROMPTS)
        _inject_host_lora_for_model(model, init_seed=seed, is_real_4b=False)
        gdn_info = inject_stage24a_gdn_arm(model, mode=ARM_TO_GDN_MODE[arm], target_layers=TARGET_GDN_LAYERS)
        patch_enc = (
            ComplexIQPatchEncoder(patch_len=32, hidden_size=64, seed=seed).to(device) if arm != "T0" else None
        )

        # Step-0 continuity check across R0/D/I/V on the SAME page
        probe_page = eval_pages[0]
        with torch.no_grad():
            pe, ms, ml, sl = _build_page_inputs(
                model, tokenizer, probe_page, arm=arm, patch_encoder=patch_enc,
                device=device, model_dtype=torch.float32, table_cache=table_cache,
            )
            lg = ModalityGateState(mode="prefix_latched", gate_mask=ml, clean_bypass=False)
            sc = Stage24SessionState(em_active=(arm != "T0"), signal_span_mask=ms, latched_mask=ml)
            with modality_gate_context(lg), stage24_session_context(sc):
                step0_logits_by_arm[arm] = model(
                    inputs_embeds=pe, attention_mask=torch.ones((1, sl), dtype=torch.long),
                    use_cache=False, return_dict=True, logits_to_keep=1,
                ).logits[0, -1, :].detach().clone()

        # Enable non-reentrant gradient checkpointing (exact L4 GPU mode!) and run 1 real optimizer step!
        model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
        model.train()
        trainable = [p for p in model.parameters() if p.requires_grad]
        if patch_enc is not None:
            trainable += [p for p in patch_enc.parameters() if p.requires_grad]
        opt = torch.optim.AdamW(trainable, lr=5e-4)
        opt.zero_grad(set_to_none=True)

        loss_val = _train_single_page_backward(
            model, tokenizer, train_pages[0], arm=arm, patch_encoder=patch_enc,
            eos_id=eos_id, letter_to_id=letter_to_id, device=device, model_dtype=torch.float32,
            table_cache=table_cache, loss_scale=1.0,
        )

        gdn_params = collect_stage24a_gdn_params(model)
        gdn_grad_max = max((float(p.grad.abs().max().item()) for _, p in gdn_params if p.grad is not None), default=0.0)
        phase_grad_max = max(
            (float(p.grad.abs().max().item()) for n, p in gdn_params if "phase_proj" in n and p.grad is not None),
            default=0.0,
        )
        enc_grad_max = (
            max(float(p.grad.abs().max().item()) for p in patch_enc.parameters() if p.grad is not None)
            if patch_enc is not None else 0.0
        )
        opt.step()

        # Post-update Gate 3 strict `byte_equal` bypass check!
        model.gradient_checkpointing_disable()
        bypass_post = verify_gate3_byte_equal_bypass(model, tokenizer, device, ref_snaps)

        ok_grad = True
        if arm != "T0" and enc_grad_max <= 0.0:
            ok_grad = False
        if arm in ("D", "I", "V") and gdn_grad_max <= 0.0:
            ok_grad = False
        if arm in ("I", "V") and phase_grad_max <= 0.0:
            ok_grad = False

        arm_checks[arm] = {
            "passed": bool(bypass_post["passed"] and ok_grad and math.isfinite(loss_val)),
            "trainable_params_tiny": sum(int(p.numel()) for p in trainable),
            "added_gdn_params_tiny": gdn_info["added_gdn_trainable_params"],
            "step1_loss": round(loss_val, 4),
            "enc_grad_max": enc_grad_max,
            "gdn_grad_max": gdn_grad_max,
            "phase_grad_max": phase_grad_max,
            "gate3_byte_equal_post_step": bypass_post,
        }
        print(
            f"[S24A-CPU-PRECHECK:{arm}] passed={arm_checks[arm]['passed']} loss={loss_val:.3f} "
            f"enc_g={enc_grad_max:.2e} gdn_g={gdn_grad_max:.2e} phase_g={phase_grad_max:.2e} "
            f"byte_eq={bypass_post['passed']}",
            flush=True,
        )

    # Verify exact step-0 logit continuity across R0 == D == I == V!
    cont_diffs = {
        a: float((step0_logits_by_arm[a] - step0_logits_by_arm["R0"]).abs().max().item())
        for a in ("D", "I", "V")
    }
    cont_ok = all(v < 1e-4 for v in cont_diffs.values())

    all_passed = all(v["passed"] for v in arm_checks.values()) and cont_ok and (task_a_tbl_eq == len(by_root_a))
    report = {
        "spec_id": "EMFF-STAGE24A-REAL-HF-CPU-PRECHECK-V1",
        "all_passed": all_passed,
        "transformers_version": transformers.__version__,
        "torch_version": torch.__version__,
        "real_qwen35_tokenizer": real_tok,
        "train_pages": len(train_pages),
        "eval_pages": len(eval_pages),
        "eval_task_a_identical_352tok_pairs": f"{task_a_tbl_eq}/{len(by_root_a)}",
        "dsp_eval_baselines": dsp_baselines,
        "step0_continuity_max_diff_vs_R0": cont_diffs,
        "step0_continuity_ok": cont_ok,
        "arm_checks": arm_checks,
        "elapsed_seconds": round(time.monotonic() - t0, 2),
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"[S24A-CPU-PRECHECK] ALL_PASSED={all_passed} step0_diffs={cont_diffs} wall={report['elapsed_seconds']}s", flush=True)
    return report


def run_gpu_arm(
    *,
    arm: ArmId,
    out_json: Path,
    ckpt_out: Path | None,
    seed: int = 24001,
    steps: int = 96,
    grad_accum: int = 8,
    lr_peak: float = 2.0e-4,
    lr_end: float = 2.0e-5,
) -> dict[str, Any]:
    """Run one Stage 24A arm (`T0 / R0 / D / I / V`) end-to-end on real `Qwen/Qwen3.5-4B` BF16 GPU."""
    t_arm0 = time.monotonic()
    use_cuda = torch.cuda.is_available()
    dev_str = "cuda" if use_cuda else "cpu"
    dtype_str = "bfloat16" if use_cuda else "float32"

    train_pages, eval_pages = build_stage24a_train_and_eval_sets(train_pages_total=steps * grad_accum, seed=seed)
    dsp_baselines = evaluate_dsp_baselines_on_suite(eval_pages)

    bundle = load_s20_host_bundle(device=dev_str, dtype_str=dtype_str, mock=False)
    model = bundle.model
    tokenizer = bundle.tokenizer
    device = bundle.device
    model_dtype = bundle.dtype
    eos_id = resolve_primary_eos_id(model, tokenizer)
    letter_to_id = _resolve_letter_ids(tokenizer)

    for p in model.parameters():
        p.requires_grad_(False)

    # 1. Pre-injection immutable Gate 3 reference snapshot
    ref_snaps = snapshot_gate3_bypass_reference(model, tokenizer, device, prompts=GATE3_BYPASS_PROMPTS)

    # 2. Inject matched-init 8L QKVO+MLP LoRA (4,882,432 params) + Arm-specific GDN + PatchEncoder
    lora_info = _inject_host_lora_for_model(model, init_seed=seed, is_real_4b=True)
    if arm in ("H_V2", "H_V2_NOROT"):
        gdn_info = inject_stage24a_v2_hermitian_l0(model, use_resonant_bank=(arm == "H_V2"), seed=seed)
        gdn_named = collect_stage24a_v2_hermitian_params(model)
    else:
        gdn_info = inject_stage24a_gdn_arm(model, mode=ARM_TO_GDN_MODE[arm], target_layers=TARGET_GDN_LAYERS)
        gdn_named = collect_stage24a_gdn_params(model)
    patch_enc = (
        ComplexIQPatchEncoder(patch_len=32, hidden_size=2560, seed=seed).to(device)
        if arm != "T0" else None
    )

    # Verify exact expected 4B trainable parameter count!
    lora_params = [p for _, p in collect_p33_split_lora_params(model)["all"]]
    gdn_params = [p for _, p in gdn_named]
    enc_params = [p for p in patch_enc.parameters() if p.requires_grad] if patch_enc is not None else []
    all_trainable = lora_params + gdn_params + enc_params
    total_trainable_count = sum(int(p.numel()) for p in all_trainable)

    expected_counts: dict[str, int] = {
        "T0": 4_882_432,
        "R0": 4_964_352,
        "D": 5_455_872,
        "I": 5_701_632,
        "V": 5_701_632,
    }
    if arm in expected_counts and total_trainable_count != expected_counts[arm]:
        raise RuntimeError(
            f"Arm {arm} trainable param count mismatch: got {total_trainable_count}, expected {expected_counts[arm]}"
        )

    # 3. Pre-training Gate 3 byte_equal check
    bypass_pre = verify_gate3_byte_equal_bypass(model, tokenizer, device, ref_snaps)
    if not bypass_pre["passed"]:
        raise RuntimeError(f"Pre-training Gate 3 byte_equal FAILED on arm {arm}: {bypass_pre}")

    # 4. Training loop (L4-safe non-reentrant activation checkpointing, per-group grad clipping & LR!)
    model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    model.train()
    if patch_enc is not None:
        patch_enc.train()

    gdn_ab_params = [p for n, p in gdn_named if ("phase_proj" not in n and "omega_raw" not in n)]
    gdn_ph_params = [p for n, p in gdn_named if ("phase_proj" in n or "omega_raw" in n)]
    param_groups: list[dict[str, Any]] = []
    if lora_params:
        param_groups.append({"name": "lora", "params": lora_params, "lr_mult": 1.0, "lr": lr_peak})
    if gdn_ab_params:
        param_groups.append({"name": "gdn_ab", "params": gdn_ab_params, "lr_mult": 1.5, "lr": lr_peak * 1.5})
    if gdn_ph_params:
        param_groups.append({"name": "gdn_ph", "params": gdn_ph_params, "lr_mult": 2.0, "lr": lr_peak * 2.0})
    if enc_params:
        param_groups.append({"name": "patch_enc", "params": enc_params, "lr_mult": 1.0, "lr": lr_peak})

    optimizer = torch.optim.AdamW(param_groups, lr=lr_peak, betas=(0.9, 0.999), eps=1e-8, weight_decay=0.0)
    warmup = max(4, steps // 12)
    table_cache: dict[str, str] = {}
    step_logs: list[dict[str, Any]] = []

    # Fixed 32-page live probe (8 per task) for real-time mid-training diagnostics (~5s/probe on L4)
    probe_pages: list[S24APageSpec] = []
    for tname in ("TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD", "TASK_C_GAP_PHASE"):
        probe_pages.extend([p for p in eval_pages if p.task == tname][:8])

    if device.type == "cuda":
        torch.cuda.reset_peak_memory_stats(device)

    print(
        f"[S24A-ARM:{arm}] START seed={seed} steps={steps}x{grad_accum}={steps*grad_accum}p "
        f"trainable={total_trainable_count:,} gpu={torch.cuda.get_device_name(0) if device.type=='cuda' else 'CPU'}",
        flush=True,
    )

    for st in range(1, steps + 1):
        if st <= warmup:
            lr_cur = lr_peak * (float(st) / float(warmup))
        else:
            prog = float(st - warmup) / float(max(1, steps - warmup))
            lr_cur = lr_end + 0.5 * (lr_peak - lr_end) * (1.0 + math.cos(math.pi * prog))
        for pg in optimizer.param_groups:
            pg["lr"] = lr_cur * float(pg["lr_mult"])

        optimizer.zero_grad(set_to_none=True)
        batch = train_pages[(st - 1) * grad_accum : st * grad_accum]
        loss_sum = 0.0
        for page in batch:
            loss_sum += _train_single_page_backward(
                model, tokenizer, page, arm=arm, patch_encoder=patch_enc,
                eos_id=eos_id, letter_to_id=letter_to_id, device=device,
                model_dtype=model_dtype, table_cache=table_cache,
                loss_scale=1.0 / float(grad_accum),
            )

        # CRITICAL: Per-group gradient clipping prevents shared patch_enc (summed over 256 tokens) from starving LoRA/GDN!
        gn_map: dict[str, float] = {}
        for pg in optimizer.param_groups:
            gn_map[str(pg["name"])] = float(torch.nn.utils.clip_grad_norm_(pg["params"], 1.0).item())
        optimizer.step()
        mean_loss = loss_sum / float(grad_accum)

        if st in (1, 8, 16, 32, 48, 64, 80, 96, 112, steps) or st % 16 == 0:
            phase_norm = (
                math.sqrt(sum(float(p.detach().float().pow(2).sum().item()) for p in gdn_ph_params))
                if gdn_ph_params else 0.0
            )
            ab_delta = 0.0
            for _, mod in model.named_modules():
                if hasattr(mod, "cond_in_proj_a") and mod.cond_in_proj_a is not None:
                    ab_delta += float((mod.cond_in_proj_a.em_weight.detach().float() - mod.cond_in_proj_a.base_layer.weight.detach().float()).pow(2).sum().item())
                    ab_delta += float((mod.cond_in_proj_b.em_weight.detach().float() - mod.cond_in_proj_b.base_layer.weight.detach().float()).pow(2).sum().item())
            ab_delta = math.sqrt(ab_delta)
            rec = {
                "step": st,
                "lr": round(lr_cur, 8),
                "loss": round(mean_loss, 5),
                "grad_norms": {k: round(v, 3) for k, v in gn_map.items()},
                "phase_w_l2": round(phase_norm, 5),
                "ab_delta_l2": round(ab_delta, 5),
                "wall_s": round(time.monotonic() - t_arm0, 1),
            }
            step_logs.append(rec)
            print(
                f"[S24A-ARM:{arm}] st={st:03d}/{steps} lr={lr_cur:.2e} L={mean_loss:.4f} "
                f"gn={json.dumps(rec['grad_norms'])} ab_d={ab_delta:.4f} ph_l2={phase_norm:.4f} (w={rec['wall_s']}s)",
                flush=True,
            )

        if st in (32, 64, 96) and st < steps:
            model.gradient_checkpointing_disable()
            pr = evaluate_arm_on_suite(
                model, tokenizer, probe_pages, arm=arm, patch_encoder=patch_enc,
                letter_to_id=letter_to_id, device=device, model_dtype=model_dtype,
                table_cache=table_cache,
            )
            print(
                f"[S24A-PROBE:{arm}] st={st:03d} overall={pr['overall_strict_acc']:.4f} "
                f"by_task={json.dumps({k: v['strict_acc'] for k, v in pr['by_task'].items()})}",
                flush=True,
            )
            model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
            model.train()
            if patch_enc is not None:
                patch_enc.train()

    train_wall = time.monotonic() - t_arm0
    peak_alloc_gib = float(torch.cuda.max_memory_allocated(device)) / (1024**3) if device.type == "cuda" else 0.0
    peak_res_gib = float(torch.cuda.max_memory_reserved(device)) / (1024**3) if device.type == "cuda" else 0.0

    # 5. Disable checkpointing, evaluate full 384-page held-out suite, and verify post-training Gate 3 byte_equal!
    model.gradient_checkpointing_disable()
    eval_res = evaluate_arm_on_suite(
        model, tokenizer, eval_pages, arm=arm, patch_encoder=patch_enc,
        letter_to_id=letter_to_id, device=device, model_dtype=model_dtype,
        table_cache=table_cache,
    )
    bypass_post = verify_gate3_byte_equal_bypass(model, tokenizer, device, ref_snaps)

    if ckpt_out is not None:
        ckpt_state: dict[str, Any] = {
            "arm": arm,
            "seed": seed,
            "gdn_params": {k: v.detach().cpu() for k, v in gdn_named},
            "patch_encoder": None if patch_enc is None else {k: v.detach().cpu() for k, v in patch_enc.state_dict().items()},
            "lora_params": {k: v.detach().cpu() for k, v in collect_p33_split_lora_params(model)["all"]},
        }
        ckpt_out.parent.mkdir(parents=True, exist_ok=True)
        torch.save(ckpt_state, ckpt_out)

    summary = {
        "spec_id": "EMFF-STAGE24A-FIVE-ARM-RESULT-V1",
        "arm": arm,
        "seed": seed,
        "gdn_mode": ARM_TO_GDN_MODE[arm],
        "target_gdn_layers": list(TARGET_GDN_LAYERS),
        "trainable_params": total_trainable_count,
        "gdn_info": gdn_info,
        "steps": steps,
        "grad_accum": grad_accum,
        "train_pages": steps * grad_accum,
        "lr_peak": lr_peak,
        "lr_end": lr_end,
        "train_wall_seconds": round(train_wall, 2),
        "peak_vram_alloc_gib": round(peak_alloc_gib, 3),
        "peak_vram_reserved_gib": round(peak_res_gib, 3),
        "gpu_name": torch.cuda.get_device_name(0) if device.type == "cuda" else "CPU",
        "step_logs": step_logs,
        "dsp_eval_baselines": dsp_baselines,
        "gate3_bypass_pre": bypass_pre,
        "gate3_bypass_post": bypass_post,
        "eval_summary": {k: v for k, v in eval_res.items() if k != "records"},
        "eval_records": eval_res["records"],
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"[S24A-ARM:{arm}] DONE overall_strict={eval_res['overall_strict_acc']:.4f} "
        f"by_task={json.dumps({k: v['strict_acc'] for k, v in eval_res['by_task'].items()})} "
        f"vram_res={peak_res_gib:.2f}GiB byte_eq={bypass_post['passed']}",
        flush=True,
    )

    del model, optimizer, patch_enc
    gc.collect()
    if device.type == "cuda":
        torch.cuda.empty_cache()
    return summary


def aggregate_five_arm_results(arm_json_dir: Path, seed: int, out_path: Path) -> dict[str, Any]:
    """Paired root-level bootstrap (10,000 resamples) + Holm-Bonferroni significance across T0/R0/D/I/V."""
    loaded: dict[str, dict[str, Any]] = {}
    for arm in ALL_ARMS:
        p = arm_json_dir / f"s24a_arm_{arm}_seed{seed}.json"
        if p.is_file():
            loaded[arm] = json.loads(p.read_text(encoding="utf-8"))

    def _paired_bootstrap(a_name: str, b_name: str, task_filter: set[str] | None = None) -> dict[str, Any]:
        ra = loaded[a_name]["eval_records"]
        rb = loaded[b_name]["eval_records"]
        if task_filter is not None:
            ra = [r for r in ra if r["task"] in task_filter]
            rb = [r for r in rb if r["task"] in task_filter]
        # Group by (task, root_id) so resampling is strictly by independent mother root!
        ga: dict[tuple[str, int], list[int]] = defaultdict(list)
        gb: dict[tuple[str, int], list[int]] = defaultdict(list)
        for x in ra:
            ga[(x["task"], int(x["root_id"]))].append(int(x["strict_ok"]))
        for x in rb:
            gb[(x["task"], int(x["root_id"]))].append(int(x["strict_ok"]))
        keys = sorted(set(ga.keys()) & set(gb.keys()))
        diffs = np.array([float(np.mean(ga[k])) - float(np.mean(gb[k])) for k in keys], dtype=np.float64)
        obs = float(np.mean(diffs))
        rng = np.random.default_rng(24099)
        idx = rng.integers(0, len(diffs), size=(10_000, len(diffs)))
        boot = np.mean(diffs[idx], axis=1)
        ci_lo, ci_hi = float(np.quantile(boot, 0.025)), float(np.quantile(boot, 0.975))
        p_one_sided = float(np.mean(boot <= 0.0))
        return {
            "contrast": f"{a_name} - {b_name}",
            "n_roots": len(keys),
            "delta_acc": round(obs, 4),
            "delta_pp": round(100.0 * obs, 2),
            "ci95_lo_pp": round(100.0 * ci_lo, 2),
            "ci95_hi_pp": round(100.0 * ci_hi, 2),
            "p_one_sided_gt0": round(p_one_sided, 5),
        }

    contrasts: dict[str, Any] = {}
    if all(k in loaded for k in ("V", "I", "D", "R0", "T0")):
        for label, tf in (
            ("overall_384p", None),
            ("task_a_same_gram", {"TASK_A_CFO_SIGN"}),
            ("task_b_low_snr_cfo", {"TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD"}),
            ("task_c_cross_gap", {"TASK_C_GAP_PHASE"}),
            ("task_bc_coherent_core", {"TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD", "TASK_C_GAP_PHASE"}),
        ):
            c_vi = _paired_bootstrap("V", "I", tf)
            c_vd = _paired_bootstrap("V", "D", tf)
            c_dr0 = _paired_bootstrap("D", "R0", tf)
            c_r0t0 = _paired_bootstrap("R0", "T0", tf)
            # Holm-Bonferroni correction over the 2 primary contrasts (V-I, V-D)
            p_pair = sorted([("V-I", c_vi["p_one_sided_gt0"]), ("V-D", c_vd["p_one_sided_gt0"])], key=lambda x: x[1])
            holm = {p_pair[0][0]: min(1.0, 2.0 * p_pair[0][1]), p_pair[1][0]: min(1.0, p_pair[1][1])}
            contrasts[label] = {
                "V_minus_I": c_vi,
                "V_minus_D": c_vd,
                "D_minus_R0": c_dr0,
                "R0_minus_T0": c_r0t0,
                "holm_p_primary": {k: round(v, 5) for k, v in holm.items()},
            }

    v2_contrasts: dict[str, Any] = {}
    if "H_V2" in loaded:
        for label, tf in (
            ("overall_384p", None),
            ("task_a_same_gram", {"TASK_A_CFO_SIGN"}),
            ("task_b_cfo_sign", {"TASK_B_CFO_SIGN"}),
            ("task_b_cfo_quad", {"TASK_B_CFO_QUAD"}),
            ("task_c_cross_gap", {"TASK_C_GAP_PHASE"}),
        ):
            row: dict[str, Any] = {}
            for ref_arm in ("H_V2_NOROT", "T0", "R0", "D", "V"):
                if ref_arm in loaded:
                    row[f"H_V2_minus_{ref_arm}"] = _paired_bootstrap("H_V2", ref_arm, tf)
            v2_contrasts[label] = row

    board = {
        arm: {
            "trainable_params": loaded[arm]["trainable_params"],
            "overall_strict_acc": loaded[arm]["eval_summary"]["overall_strict_acc"],
            "overall_choice_acc": loaded[arm]["eval_summary"]["overall_choice_acc"],
            "by_task": loaded[arm]["eval_summary"]["by_task"],
            "task_b_by_snr": loaded[arm]["eval_summary"]["task_b_by_snr"],
            "task_b_unseen_cfo_band": loaded[arm]["eval_summary"]["task_b_unseen_cfo_band"],
            "gate3_byte_equal_post": loaded[arm]["gate3_bypass_post"]["passed"],
            "peak_vram_reserved_gib": loaded[arm]["peak_vram_reserved_gib"],
            "train_wall_seconds": loaded[arm]["train_wall_seconds"],
        }
        for arm in ALL_ARMS if arm in loaded
    }

    agg = {
        "spec_id": "EMFF-STAGE24A-FIVE-ARM-AGGREGATE-V1",
        "seed": seed,
        "arms_completed": [a for a in ALL_ARMS if a in loaded],
        "dsp_eval_baselines": next(iter(loaded.values()))["dsp_eval_baselines"] if loaded else {},
        "scoreboard": board,
        "paired_bootstrap_contrasts": contrasts,
        "v2_hermitian_contrasts": v2_contrasts,
    }
    out_path.write_text(json.dumps(agg, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("[S24A-AGGREGATE]\n" + json.dumps(agg, indent=2), flush=True)
    return agg


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=("cpu_precheck", "run_arm", "aggregate"), required=True)
    ap.add_argument("--arm", choices=ALL_ARMS, default="V")
    ap.add_argument("--seed", type=int, default=24001)
    ap.add_argument("--steps", type=int, default=96)
    ap.add_argument("--grad-accum", type=int, default=8)
    ap.add_argument("--lr-peak", type=float, default=2.0e-4)
    ap.add_argument("--lr-end", type=float, default=2.0e-5)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--ckpt-out", type=Path, default=None)
    ap.add_argument("--arm-dir", type=Path, default=Path("/content"))
    args = ap.parse_args()

    if args.mode == "cpu_precheck":
        res = run_real_hf_cpu_precheck(args.out, seed=args.seed)
        return 0 if res["all_passed"] else 1
    if args.mode == "run_arm":
        res = run_gpu_arm(
            arm=args.arm, out_json=args.out, ckpt_out=args.ckpt_out,
            seed=args.seed, steps=args.steps, grad_accum=args.grad_accum,
            lr_peak=args.lr_peak, lr_end=args.lr_end,
        )
        return 0 if res["gate3_bypass_post"]["passed"] else 1
    if args.mode == "aggregate":
        aggregate_five_arm_results(args.arm_dir, args.seed, args.out)
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
