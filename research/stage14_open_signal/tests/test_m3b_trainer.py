"""Comprehensive CPU & Subprocess Tests for M3B.1c Trainer, Joint-QR, Schedule, EBQ/Gap Probe & Scorer."""
from __future__ import annotations

import copy
import gc
import json
import math
import os
import subprocess
import sys
import types
import weakref
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np
import pytest
import torch
import torch.nn.functional as F
import torch.utils.checkpoint as ckpt

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal.atomic_suite import (
    M3B_TRAIN_FAMILY_MIX,
    PrimaryDevSuite,
    flatten_m3b_twin_pairs,
    generate_m3b_anchor_candidates,
    generate_m3b_curve_panels,
    generate_m3b_qual_panels,
    generate_m3b_train_twins,
    generate_primary_split_pairs,
)
from research.stage14_open_signal.e2e_tests.gate_auditor_e2e import audit_repo_hygiene_and_immutability
from research.stage14_open_signal.gated_lora import (
    ConversationSignalSession,
    DeltaNetGateProbe,
    QWEN35_FULL_ATTN_LAYER_INDICES,
    QWEN35_NUM_TEXT_LAYERS,
    TinyHybridQwen35,
    _collect_cache_ptrs,
    _snapshot_cache_tensors,
    build_neutral_gap_ids,
    deltanet_gate_probe_context,
    greedy_decode_from_session,
    inject_gated_lora_qwen35,
    lora_parameters,
    score_twin_candidate_ll_margin,
)
from research.stage14_open_signal.iq_frontend import AcquisitionMetadata, PAGE_SAMPLES, ReversibleIQFrontend
from research.stage14_open_signal.public_datasets import (
    CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS,
    PUBLIC_RF_ASSETS,
    ModelVisibleIQPage,
    assign_parent_group_split,
)
from research.stage14_open_signal.stage15_train import (
    DEFAULT_STAGE15_PILOT_CONFIG_PATH,
    DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH,
    benchmark_q7_workloads,
    build_or_load_m3b_pretokenized_stream,
    build_sealed_engineering_panel,
    build_token_indexed_cosine_scheduler,
    build_train_real_iq_pool,
    compute_and_backward_stage15_example,
    compute_curve_gate_margin,
    compute_state_dict_sha256,
    configure_frontend_trainability,
    evaluate_auto_extend_500k_to_750k,
    evaluate_one_shot_qualification,
    extract_lora_state_dict,
    load_shared_lora_init,
    load_stage15_config,
    prepare_stage15_anchor_tensors,
    prepare_stage15_grounded_tensors,
    resume_and_reverify_stage15_checkpoint,
    run_arm_b_transfer_bridge,
    run_ebq_4cell_and_gap_probe,
    run_eval_b_gt_1_parity_cli,
    run_stage15_pilot_v2_pipeline,
    save_shared_lora_init,
    seed_lora_init_rng,
    select_earliest_curve_pass,
    select_ebq_per_family_subset,
    snapshot_frontend_q_and_hashes,
    strict_score_paired_suite,
    train_stage15_arm,
    train_stage15_m3b_arm,
    verify_clean_bypass_parity,
    verify_engineering_panel_batch_parity,
    verify_reloaded_checkpoint_invariants,
)
from research.stage14_open_signal.structured_eval import STAGE14B_PRIMARY_FAMILIES


class _LosslessAsciiTokenizer:
    """Deterministic ASCII tokenizer with eos=2, pad=0 for CPU tests."""

    eos_token_id = 2
    pad_token_id = 0

    def apply_chat_template(self, msgs, tokenize=False, add_generation_prompt=True, enable_thinking=False):
        think = "" if enable_thinking else "<think>\n\n</think>\n\n"
        return f"<|im_start|>user\n{msgs[0]['content']}<|im_end|>\n<|im_start|>assistant\n{think}"

    def __call__(self, text: str, add_special_tokens: bool = False) -> dict[str, list[int]]:
        ids = [3 + (ord(ch) % 240) for ch in text] or [3]
        return {"input_ids": ids}

    def decode(self, ids: list[int], skip_special_tokens: bool = True) -> str:
        chars: list[str] = []
        for x in ids:
            if skip_special_tokens and x in (0, 1, 2):
                continue
            chars.append(chr(max(32, min(126, (x - 3) % 127))))
        return "".join(chars)


class _CompactChunkTokenizer:
    """Fast chunk tokenizer for CPU tests (preserves distinct suffixes & neutral gap lengths)."""

    eos_token_id = 2
    pad_token_id = 0

    def __init__(self, chunk_size: int = 16) -> None:
        self.chunk_size = max(1, int(chunk_size))

    def apply_chat_template(self, msgs, tokenize=False, add_generation_prompt=True, enable_thinking=False):
        think = "" if enable_thinking else "<think>\n\n</think>\n\n"
        return f"<|im_start|>user\n{msgs[0]['content']}<|im_end|>\n<|im_start|>assistant\n{think}"

    def __call__(self, text: str, add_special_tokens: bool = False) -> dict[str, list[int]]:
        step = self.chunk_size
        ids = [
            3 + (sum((i + 1) * ord(c) for i, c in enumerate(text[k : k + step])) % 240)
            for k in range(0, len(text), step)
        ]
        return {"input_ids": ids or [3]}

    def decode(self, ids: list[int], skip_special_tokens: bool = True) -> str:
        return " ".join(str(x) for x in ids if not (skip_special_tokens and x in (0, 1, 2)))


class _MockTinyBackbone(torch.nn.Module):
    """Wrap TinyHybridQwen35 with language_model contract accepting past_key_values & checkpointing."""

    def __init__(self, tiny: TinyHybridQwen35, *, use_ckpt: bool = False) -> None:
        super().__init__()
        self.tiny = tiny
        self.use_ckpt = bool(use_ckpt)

    def forward(
        self,
        *,
        inputs_embeds: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        past_key_values: Any = None,
        use_cache: bool = True,
    ) -> dict[str, Any]:
        h = inputs_embeds
        new_cache: list[Any] = []
        for idx, layer in enumerate(self.tiny.model.language_model.layers):
            pst = None if past_key_values is None else past_key_values[idx]
            if self.use_ckpt and torch.is_grad_enabled() and not use_cache:
                def _fn(inp: torch.Tensor, ly=layer) -> torch.Tensor:
                    out, _ = ly(inp, past_layer_state=None)
                    return out

                h = ckpt.checkpoint(_fn, h, use_reentrant=False)
            else:
                h, nst = layer(h, past_layer_state=pst)
                if use_cache:
                    new_cache.append(nst)
        h = self.tiny.model.language_model.norm(h)
        return {"last_hidden_state": h, "past_key_values": new_cache if use_cache else None}


def _make_mock_real_page(seed: int = 15901) -> ModelVisibleIQPage:
    rng = np.random.default_rng(seed)
    iq = (rng.normal(0.0, 0.18, PAGE_SAMPLES) + 1j * rng.normal(0.0, 0.18, PAGE_SAMPLES)).astype(np.complex64)
    return ModelVisibleIQPage(iq=iq, metadata=AcquisitionMetadata(sample_rate_hz=1_000_000.0, center_freq_hz=2.4e9))


def test_carry_forward_cleanups_dynamic_cache_and_resume_reverification(tmp_path: Path) -> None:
    # 1. Verify prefill_root handles missing transformers (DynamicCache ModuleNotFoundError)
    # both via cfg.cache_class (when backbone accepts `cache`) and via `past_key_values` fallback.
    @dataclass
    class _MockAttnLayer:
        keys: torch.Tensor | None = None
        values: torch.Tensor | None = None

    class _MockDeltaLayer:
        def __init__(self) -> None:
            self.conv_states: dict[int, torch.Tensor | None] = {0: None}
            self.recurrent_states: dict[int, torch.Tensor | None] = {0: None}
            self.has_previous_state: dict[int, bool] = {0: False}
            self.record_past: bool = False
            self.conv_kernel_size: dict[int, int] = {0: 4}

        def update_conv_state(self, st: torch.Tensor, state_idx: int = 0, conv_kernel_size: int = 4) -> None:
            self.conv_states[state_idx] = st.clone()
            self.conv_kernel_size[state_idx] = int(conv_kernel_size)
            self.has_previous_state[state_idx] = True

        def update_recurrent_state(self, st: torch.Tensor, state_idx: int = 0) -> None:
            self.recurrent_states[state_idx] = st.clone()
            self.has_previous_state[state_idx] = True

    class _MockDynamicCache:
        def __init__(self, *, config: Any, offloading: bool = False) -> None:
            self.config = config
            self.offloading = offloading
            self.seq_len = 0
            self.layers = [
                _MockAttnLayer() if i in QWEN35_FULL_ATTN_LAYER_INDICES else _MockDeltaLayer()
                for i in range(config.num_hidden_layers)
            ]

        def update(self, k: torch.Tensor, v: torch.Tensor, layer_idx: int) -> None:
            self.layers[layer_idx].keys = k.clone()
            self.layers[layer_idx].values = v.clone()
            self.seq_len = int(k.shape[2])

        def get_seq_length(self) -> int:
            return self.seq_len

    @dataclass
    class _MockCfg:
        num_hidden_layers: int = QWEN35_NUM_TEXT_LAYERS
        layer_types: tuple[str, ...] = tuple(
            "full_attention" if i in QWEN35_FULL_ATTN_LAYER_INDICES else "linear_attention"
            for i in range(QWEN35_NUM_TEXT_LAYERS)
        )
        cache_class: Any = _MockDynamicCache

    class _CacheAcceptingBackbone(torch.nn.Module):
        def forward(
            self,
            *,
            inputs_embeds: torch.Tensor,
            attention_mask: torch.Tensor | None = None,
            position_ids: torch.Tensor | None = None,
            cache: Any = None,
            use_cache: bool = True,
        ) -> dict[str, Any]:
            assert cache is not None
            seq = int(inputs_embeds.shape[1])
            prev = cache.get_seq_length()
            for i in range(QWEN35_NUM_TEXT_LAYERS):
                if i in QWEN35_FULL_ATTN_LAYER_INDICES:
                    k_prev = cache.layers[i].keys
                    v_prev = cache.layers[i].values
                    k_new = torch.zeros((1, 2, seq, 8))
                    v_new = torch.zeros((1, 2, seq, 8))
                    if k_prev is not None:
                        k_new = torch.cat([k_prev, k_new], dim=2)
                        v_new = torch.cat([v_prev, v_new], dim=2)
                    cache.update(k_new, v_new, i)
                else:
                    cache.layers[i].update_conv_state(torch.ones((1, 16, 4)) * (prev + seq), state_idx=0)
                    cache.layers[i].update_recurrent_state(torch.ones((1, 2, 8, 8)) * (prev + seq), state_idx=0)
            return {"last_hidden_state": inputs_embeds, "cache": cache if use_cache else None}

    cfg_mock = _MockCfg()
    sess_dc = ConversationSignalSession(model_revision="r", adapter_revision="a", text_config=cfg_mock)
    bb_dc = _CacheAcceptingBackbone()
    sess_dc.prefill_root(bb_dc, torch.randn((1, 5, 32)), text_config=cfg_mock)
    assert sess_dc.consumed_tokens == 5
    fk_dc = sess_dc.fork(text_config=cfg_mock)
    assert fk_dc.consumed_tokens == 5

    # 2. Resume re-verification: verify live clean_bypass & post_train_isometry_max_error + full invariants
    torch.manual_seed(15002)
    tiny = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4)
    inject_gated_lora_qwen35(tiny, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
    with torch.no_grad():
        for name, p in tiny.named_parameters():
            if name.endswith(".lora_B"):
                p.normal_(0.0, 0.02)
    bb = _MockTinyBackbone(tiny)
    tok = _CompactChunkTokenizer()
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="power_only", seed=14001)
    fe_pow.load_state_dict(fe.state_dict(), strict=True)
    c5_suite = generate_primary_split_pairs(
        "c5_relative_phase", split="curve", num_pairs=20, seed=152100, c5_power_check_frontend=fe_pow
    )

    lora_sd = extract_lora_state_dict(tiny)
    ckpt_p = tmp_path / "stage15_pilot_prefix_latched_s15002_final.pt"
    torch.save(
        {
            "schema": "stage15_lora_checkpoint_v1",
            "arm": "prefix_latched",
            "seed": 15002,
            "lora_state_dict": lora_sd,
            "token_accounting": {"total_nonpad_tokens": 1024, "total_supervised_tokens": 128},
            "history": [{"update": 1, "tokens": 1024, "sup_tokens": 128, "conversations": 4, "loss": 0.5}],
        },
        ckpt_p,
    )

    tiny_reload = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4)
    inject_gated_lora_qwen35(tiny_reload, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
    tiny_reload.load_state_dict(tiny.state_dict(), strict=True)
    with torch.no_grad():
        for n, p in tiny_reload.named_parameters():
            if n.endswith(".lora_B"):
                p.zero_()
    bb_reload = _MockTinyBackbone(tiny_reload)

    tr_sum, inv = resume_and_reverify_stage15_checkpoint(
        model=tiny_reload,
        frontend=fe,
        tokenizer=tok,
        checkpoint_path=ckpt_p,
        c5_suite=c5_suite,
        expected_arm="prefix_latched",
        expected_seed=15002,
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        text_backbone=bb_reload,
        num_stress_pages=8,
        num_weak_cases=4,
        c5_batch_size=20,
    )
    assert "post_train_isometry_max_error" in tr_sum
    assert "post_train_frontend_isometry_max" not in tr_sum
    assert tr_sum["post_train_clean_bypass_max_abs_diff"] == 0.0
    assert tr_sum["post_train_isometry_max_error"] < 1e-4
    assert inv["passed"] is True
    assert inv["ebq_fork_release_gate"]["passed"] is True
    assert inv["c5_collision_admission"]["passed"] is True
    assert inv["reversibility_audit"]["bf16_nrmse_lt_2pct_frac"] >= 0.99
    assert inv["reversibility_audit"]["weak_30dbc_recovery"] >= 0.95

    # Negative check: corrupting raw_proj.log_beta scale or bypass fails loudly rather than hardcoding 0.0
    class _BrokenBypassBackbone(_MockTinyBackbone):
        def forward(self, **kwargs: Any) -> dict[str, Any]:
            out = super().forward(**kwargs)
            out["last_hidden_state"] = out["last_hidden_state"] + 0.25
            return out

    with pytest.raises(RuntimeError, match="clean_bypass_max_abs_diff"):
        verify_reloaded_checkpoint_invariants(
            model=tiny_reload,
            frontend=fe,
            tokenizer=tok,
            c5_suite=c5_suite,
            device=torch.device("cpu"),
            embed_dtype=torch.float32,
            text_backbone=_BrokenBypassBackbone(tiny_reload),
            num_stress_pages=8,
            num_weak_cases=4,
            c5_batch_size=20,
            raise_on_fail=True,
        )


def test_pilot_v2_config_clean_camras_assets_and_v1_untouched(tmp_path: Path) -> None:
    cfg_v1 = load_stage15_config(DEFAULT_STAGE15_PILOT_CONFIG_PATH)
    assert cfg_v1["schema"] == "stage15_pilot_config_v1"
    assert cfg_v1["training"]["target_student_tokens"] == 250000

    cfg_v2 = load_stage15_config(DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    assert cfg_v2["schema"] == "stage15_pilot_config_v2"
    assert cfg_v2["model_revision"] == "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
    assert cfg_v2["stage14b_checkpoint"]["expected_sha256"] == (
        "ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698"
    )
    assert cfg_v2["pilot"]["seed"] == 15002
    assert cfg_v2["lora"]["expected_wrapped_modules"] == 200
    assert cfg_v2["lora"]["expected_trainable_params"] == 60948480
    assert cfg_v2["lora"]["freeze_in_proj_ab"] is True

    tr = cfg_v2["training"]
    assert tr["grad_accum_target_tokens"] == 2048
    assert tr["target_student_tokens"] == 750000
    assert tr["max_target_student_tokens"] == 1500000
    assert tr["schedule_total_tokens"] == 1500000
    assert tr["warmup_tokens"] == 22500
    assert tr["min_lr_ratio"] == 0.1
    assert tr["checkpoints_at_tokens"] == [250000, 500000, 750000, 1000000, 1250000, 1500000]
    assert tr["lora_lr"] == 1e-4
    assert tr["arm_b_frontend_lr"] == 3e-5
    assert tr["family_mix"] == M3B_TRAIN_FAMILY_MIX

    ev = cfg_v2["eval"]
    assert ev["ebq_pairs_per_family"] == 40
    assert ev["ebq_gap_tokens"] == [0, 32, 96]
    assert ev["curve_pairs_per_family"] == 200
    assert ev["qual_pairs_per_family"] == 500
    assert ev["max_new_tokens"] == 96
    assert ev["greedy"] is True

    assets = tr["real_iq_train_assets"]
    assert "camras_satnogs_4554491" not in assets
    assert "camras_satnogs_7883687" not in assets
    for obs_id in CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS:
        assert f"camras_satnogs_{obs_id}" not in assets
    for aid in assets:
        a = PUBLIC_RF_ASSETS[aid]
        assert assign_parent_group_split(a.source_family, a.parent_group_id) == "train"

    # Simulate local CAMRAS files only (CTTC absent/unavailable) -> guarantees non-empty clean pages
    local_dir = tmp_path / "real_iq"
    local_dir.mkdir(parents=True, exist_ok=True)
    camras_assets = [a for a in assets if a.startswith("camras_satnogs_")]
    raw_i16 = np.zeros((PAGE_SAMPLES * 4, 2), dtype="<i2")
    raw_i16[:, 0] = 75
    for aid in camras_assets[:2]:
        (local_dir / PUBLIC_RF_ASSETS[aid].filename).write_bytes(raw_i16.tobytes())
    pages, audit = build_train_real_iq_pool(
        assets,
        local_real_dir=local_dir,
        min_pages=8,
        allow_remote_fetch=False,
    )
    assert len(pages) == 8
    assert audit["zero_overlap_passed"] is True


def test_shared_serialized_lora_init_and_arm_a_vs_arm_b_gradients(tmp_path: Path) -> None:
    tok = _CompactChunkTokenizer()
    seed_lora_init_rng(15002)
    m_src = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4)
    audit = inject_gated_lora_qwen35(m_src, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
    assert audit["audit_passed"] is True
    for pname, p in m_src.named_parameters():
        if "in_proj_a" in pname or "in_proj_b" in pname:
            assert p.requires_grad is False

    init_path = tmp_path / "shared_lora_init.pt"
    init_meta = save_shared_lora_init(
        m_src,
        init_path,
        seed=15002,
        expected_wrapped_modules=audit["num_wrapped_modules"],
        expected_trainable_params=audit["total_lora_params"],
    )

    # Load identical initial weights into Arm A and Arm B models (cloned base)
    m_a = copy.deepcopy(m_src)
    m_b = copy.deepcopy(m_src)
    with torch.no_grad():
        for p in lora_parameters(m_a) + lora_parameters(m_b):
            p.add_(1.0)  # perturb before load to prove load_shared_lora_init restores exact hashes
    # Restore zero B manually before load? No, load_shared_lora_init overwrites both A & B!
    info_a = load_shared_lora_init(
        m_a,
        init_path,
        device=torch.device("cpu"),
        expected_seed=15002,
        expected_state_sha256=init_meta["lora_state_sha256"],
        expected_file_sha256=init_meta["file_sha256"],
    )
    info_b = load_shared_lora_init(
        m_b,
        init_path,
        device=torch.device("cpu"),
        expected_seed=15002,
        expected_state_sha256=init_meta["lora_state_sha256"],
    )
    assert info_a["lora_state_sha256"] == info_b["lora_state_sha256"] == init_meta["lora_state_sha256"]

    fe_a = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    fe_b = copy.deepcopy(fe_a)

    # Frozen frontend compatibility check (preserves test_stage15_pilot.py:332)
    configure_frontend_trainability(fe_a, train_frontend=False)
    twins = generate_m3b_train_twins(num_pairs=4, seed=15002, split="train", group_tag="m3b_grad_test")
    exs = flatten_m3b_twin_pairs(twins, shuffle_pairs=False)
    ancs = generate_m3b_anchor_candidates(num_candidates=4, seed=15002, split="train", group_tag="m3b_grad_anc")
    real_pg = _make_mock_real_page()

    prep_g_frozen = prepare_stage15_grounded_tensors(
        exs[0], fe_a, tok, m_a.get_input_embeddings(), device=torch.device("cpu"), embed_dtype=torch.float32
    )
    assert prep_g_frozen["inputs_embeds"].requires_grad is False

    # Arm B: verify finite nonzero grads on BOTH grounded AND attached-anchor paths independently
    proj_params_b = configure_frontend_trainability(fe_b, train_frontend=True)
    assert len(proj_params_b) == 3
    for bname in ("raw_proj", "spec_proj", "meta_proj"):
        assert getattr(fe_b, bname).raw_weight.requires_grad is True
        assert getattr(fe_b, bname).log_beta.requires_grad is False

    from research.stage14_open_signal.stage15_train import compute_and_backward_stage15_example

    bb_b = _MockTinyBackbone(m_b, use_ckpt=True)
    # Grounded path alone
    m_b.zero_grad(set_to_none=True)
    fe_b.zero_grad(set_to_none=True)
    prep_g_b = prepare_stage15_grounded_tensors(
        exs[0], fe_b, tok, m_b.get_input_embeddings(), device=torch.device("cpu"), embed_dtype=torch.float32, train_frontend=True
    )
    assert prep_g_b["inputs_embeds"].requires_grad is True
    compute_and_backward_stage15_example(
        model=m_b, text_backbone=bb_b, lm_head=m_b.lm_head, arm="prefix_latched",
        prep=prep_g_b, n_sup_window=prep_g_b["sup_tokens"], chunk_size=8, do_backward=True,
    )
    for bname in ("raw_proj", "spec_proj", "meta_proj"):
        g_rw = getattr(fe_b, bname).raw_weight.grad
        assert g_rw is not None and bool(torch.isfinite(g_rw).all().item())
        assert float(g_rw.abs().max().item()) > 0.0
        assert getattr(fe_b, bname).log_beta.grad is None

    # Attached-anchor path alone
    m_b.zero_grad(set_to_none=True)
    fe_b.zero_grad(set_to_none=True)
    prep_a_b = prepare_stage15_anchor_tensors(
        ancs[0], "prefix_latched", real_pg, fe_b, tok, m_b.get_input_embeddings(),
        device=torch.device("cpu"), embed_dtype=torch.float32, train_frontend=True,
    )
    assert prep_a_b["inputs_embeds"].requires_grad is True
    compute_and_backward_stage15_example(
        model=m_b, text_backbone=bb_b, lm_head=m_b.lm_head, arm="prefix_latched",
        prep=prep_a_b, n_sup_window=prep_a_b["sup_tokens"], chunk_size=8, do_backward=True,
    )
    for bname in ("raw_proj", "spec_proj", "meta_proj"):
        g_rw = getattr(fe_b, bname).raw_weight.grad
        assert g_rw is not None and bool(torch.isfinite(g_rw).all().item())
        assert float(g_rw.abs().max().item()) > 0.0
        assert getattr(fe_b, bname).log_beta.grad is None

    # Full Arm A vs Arm B trainer step verification (step-0 Q delta > 0 in B, immutable frontend in A)
    stream = build_or_load_m3b_pretokenized_stream(
        grounded_examples=exs,
        anchors=ancs,
        real_iq_pool=[real_pg],
        tokenizer=tok,
        arm="prefix_latched",
        target_grounded_tokens=300,
        target_anchor_tokens=120,
        grad_accum_target_tokens=200,
        max_seq_len=1024,
        enable_thinking=False,
        anchor_attach_seed=15002,
    )
    cfg = load_stage15_config(DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    cfg_small = copy.deepcopy(cfg)
    cfg_small["training"]["warmup_tokens"] = 150
    cfg_small["training"]["schedule_total_tokens"] = 400
    cfg_small["training"]["checkpoints_at_tokens"] = [200]

    res_a = train_stage15_m3b_arm(
        arm="prefix_latched",
        arm_tag="arm_a",
        seed=15002,
        train_frontend=False,
        model=m_a,
        tokenizer=tok,
        frontend=fe_a,
        stream_manifest=stream,
        grounded_examples_by_id={e.example_id: e for e in exs},
        anchors_by_id={a["anchor_id"]: a for a in ancs},
        real_iq_pool=[real_pg],
        cfg=cfg_small,
        checkpoint_dir=tmp_path / "ckpt_a",
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        text_backbone=_MockTinyBackbone(m_a, use_ckpt=False),
    )
    assert res_a["pre_frontend_state_sha256"] == res_a["post_frontend_state_sha256"]
    assert res_a["log_beta_unchanged"] is True
    assert res_a["max_q_delta"] == 0.0

    res_b = train_stage15_m3b_arm(
        arm="prefix_latched",
        arm_tag="arm_b",
        seed=15002,
        train_frontend=True,
        model=m_b,
        tokenizer=tok,
        frontend=fe_b,
        stream_manifest=stream,
        grounded_examples_by_id={e.example_id: e for e in exs},
        anchors_by_id={a["anchor_id"]: a for a in ancs},
        real_iq_pool=[real_pg],
        cfg=cfg_small,
        checkpoint_dir=tmp_path / "ckpt_b",
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        text_backbone=bb_b,
    )
    assert res_b["log_beta_unchanged"] is True
    assert res_b["max_q_delta"] > 0.0
    assert res_b["post_train_isometry_max_error"] < 1e-4


def test_pretokenized_stream_token_indexed_schedule_and_subprocess_resume_equivalence(tmp_path: Path) -> None:
    tok = _CompactChunkTokenizer()
    twins = generate_m3b_train_twins(num_pairs=6, seed=15002, split="train", group_tag="m3b_stream_test")
    exs = flatten_m3b_twin_pairs(twins, shuffle_pairs=True, seed=15002)
    ancs = generate_m3b_anchor_candidates(num_candidates=6, seed=15002, split="train", group_tag="m3b_stream_anc")
    real_pool = [_make_mock_real_page(15901 + k) for k in range(4)]

    manifest_p = tmp_path / "stream_manifest.pt"
    stream = build_or_load_m3b_pretokenized_stream(
        grounded_examples=exs,
        anchors=ancs,
        real_iq_pool=real_pool,
        tokenizer=tok,
        arm="prefix_latched",
        target_grounded_tokens=750,
        target_anchor_tokens=250,
        grad_accum_target_tokens=100,
        max_seq_len=1024,
        enable_thinking=False,
        anchor_attach_seed=15002,
        manifest_path=manifest_p,
        load_if_exists=False,
    )
    assert len(stream["windows"]) >= 6
    acc = stream["accounting"]
    assert acc["grounded_nonpad_tokens"] >= 750
    assert acc["anchor_nonpad_tokens"] >= 250
    assert acc["teacher_reprocessed_tokens"] > 0
    assert acc["physical_value_tokens"] > 0

    # Reload manifest and verify SHA-256 + real_page_sha256 verification
    reloaded = build_or_load_m3b_pretokenized_stream(
        grounded_examples=exs,
        anchors=ancs,
        real_iq_pool=real_pool,
        tokenizer=tok,
        arm="prefix_latched",
        manifest_path=manifest_p,
        expected_manifest_sha256=stream["manifest_sha256"],
        load_if_exists=True,
    )
    assert reloaded["manifest_sha256"] == stream["manifest_sha256"]

    # Token-indexed LR schedule check (identical prefix regardless of truncation)
    p_dummy = torch.nn.Parameter(torch.zeros(2, 2))
    opt_full = torch.optim.AdamW([p_dummy], lr=1e-4)
    cum_full = [250_000 * k for k in range(1, 7)]  # 250k..1.5M
    sch_full = build_token_indexed_cosine_scheduler(
        opt_full, cum_full, warmup_tokens=22500, schedule_total_tokens=1_500_000, min_lr_ratio=0.1
    )
    lrs_full = []
    for _ in cum_full:
        lrs_full.append(float(opt_full.param_groups[0]["lr"]))
        opt_full.step()
        sch_full.step()
    assert abs(lrs_full[-1] - 1e-5) < 1e-12  # exact 0.1x peak at 1.5M

    opt_half = torch.optim.AdamW([p_dummy], lr=1e-4)
    sch_half = build_token_indexed_cosine_scheduler(
        opt_half, cum_full, warmup_tokens=22500, schedule_total_tokens=1_500_000, min_lr_ratio=0.1
    )
    lrs_half = []
    for _ in range(3):
        lrs_half.append(float(opt_half.param_groups[0]["lr"]))
        opt_half.step()
        sch_half.step()
    assert lrs_half == lrs_full[:3]

    # Fresh-process subprocess.run checkpoint-resume equivalence test (Arm B with gradient clipping!)
    repo_root = Path(__file__).resolve().parents[3]
    env = dict(os.environ)
    env["KMP_DUPLICATE_LIB_OK"] = "TRUE"
    env["PYTHONPATH"] = str(repo_root)

    driver_code = """
import copy, json, sys
from pathlib import Path
import numpy as np
import torch
from research.stage14_open_signal.atomic_suite import flatten_m3b_twin_pairs, generate_m3b_anchor_candidates, generate_m3b_train_twins
from research.stage14_open_signal.gated_lora import ConversationSignalSession, TinyHybridQwen35, greedy_decode_from_session, inject_gated_lora_qwen35
from research.stage14_open_signal.iq_frontend import AcquisitionMetadata, PAGE_SAMPLES, ReversibleIQFrontend
from research.stage14_open_signal.public_datasets import ModelVisibleIQPage
from research.stage14_open_signal.stage15_train import (
    DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH, build_or_load_m3b_pretokenized_stream, compute_state_dict_sha256,
    extract_lora_state_dict, load_stage15_config, snapshot_frontend_q_and_hashes, train_stage15_m3b_arm
)
from research.stage14_open_signal.tests.test_m3b_trainer import _CompactChunkTokenizer, _MockTinyBackbone

mode, work_dir_s = sys.argv[1], sys.argv[2]
work_dir = Path(work_dir_s)
tok = _CompactChunkTokenizer()
twins = generate_m3b_train_twins(num_pairs=6, seed=15002, split="train", group_tag="m3b_subproc")
exs = flatten_m3b_twin_pairs(twins, shuffle_pairs=True, seed=15002)
ancs = generate_m3b_anchor_candidates(num_candidates=6, seed=15002, split="train", group_tag="m3b_subproc_anc")
rng = np.random.default_rng(15901)
real_pool = [
    ModelVisibleIQPage(
        iq=(rng.normal(0.0, 0.18, PAGE_SAMPLES) + 1j * rng.normal(0.0, 0.18, PAGE_SAMPLES)).astype(np.complex64),
        metadata=AcquisitionMetadata(sample_rate_hz=1_000_000.0, center_freq_hz=2.4e9),
    )
]
stream = build_or_load_m3b_pretokenized_stream(
    grounded_examples=exs, anchors=ancs, real_iq_pool=real_pool, tokenizer=tok,
    arm="prefix_latched", manifest_path=work_dir / "stream.pt", load_if_exists=True,
)
torch.manual_seed(15002)
tiny = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4)
inject_gated_lora_qwen35(tiny, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
cfg = load_stage15_config(DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
cfg_run = copy.deepcopy(cfg)
cfg_run["training"]["warmup_tokens"] = 300
cfg_run["training"]["schedule_total_tokens"] = 1100
cfg_run["training"]["grad_clip_norm"] = 0.05
w3_tok = int(stream["window_cum_tokens"][2])
w6_tok = int(stream["window_cum_tokens"][5])
cfg_run["training"]["checkpoints_at_tokens"] = [w3_tok, w6_tok]

if mode == "continuous":
    res = train_stage15_m3b_arm(
        arm="prefix_latched", arm_tag="arm_b", seed=15002, train_frontend=True,
        model=tiny, tokenizer=tok, frontend=fe, stream_manifest=stream,
        grounded_examples_by_id={e.example_id: e for e in exs},
        anchors_by_id={a["anchor_id"]: a for a in ancs},
        real_iq_pool=real_pool, cfg=cfg_run, checkpoint_dir=work_dir / "ckpt",
        device=torch.device("cpu"), embed_dtype=torch.float32,
        text_backbone=_MockTinyBackbone(tiny, use_ckpt=True),
        stop_at_tokens=w6_tok, checkpoints_at_tokens=[w3_tok, w6_tok],
    )
else:
    ckpt_w3 = work_dir / "ckpt" / f"stage15_m3b_arm_b_s15002_tok{w3_tok}.pt"
    res = train_stage15_m3b_arm(
        arm="prefix_latched", arm_tag="arm_b", seed=15002, train_frontend=True,
        model=tiny, tokenizer=tok, frontend=fe, stream_manifest=stream,
        grounded_examples_by_id={e.example_id: e for e in exs},
        anchors_by_id={a["anchor_id"]: a for a in ancs},
        real_iq_pool=real_pool, cfg=cfg_run, checkpoint_dir=work_dir / "ckpt_resumed",
        device=torch.device("cpu"), embed_dtype=torch.float32,
        text_backbone=_MockTinyBackbone(tiny, use_ckpt=True),
        stop_at_tokens=w6_tok, checkpoints_at_tokens=[w3_tok, w6_tok],
        resume_checkpoint_path=ckpt_w3,
    )

# Post-training greedy decode prediction check
tiny.eval()
fe.eval()
ex0 = exs[0]
bb = _MockTinyBackbone(tiny)
with torch.inference_mode():
    sig_e = fe.forward_pages(np.stack(ex0.pages, axis=0), ex0.metadata, out_dtype=torch.float32)
    pre_e = tiny.get_input_embeddings()(torch.tensor([[3, 4, 5]], dtype=torch.long))
    post_e = tiny.get_input_embeddings()(torch.tensor([[6, 7, 8]], dtype=torch.long))
    root_e = torch.cat([pre_e, sig_e], dim=1)
    smask = torch.zeros((1, int(root_e.shape[1])), dtype=torch.bool)
    smask[:, 3:] = True
    sess = ConversationSignalSession(model_revision="r", adapter_revision="a", gate_mode="prefix_latched")
    sess.prefill_root(bb, root_e, signal_token_mask=smask)
    pred_txt, pred_det = greedy_decode_from_session(
        sess, bb, tiny.lm_head, tiny.get_input_embeddings(), tok, post_e, max_new_tokens=6
    )

out = {
    "lora_sha": compute_state_dict_sha256(extract_lora_state_dict(tiny)),
    "frontend_sha": snapshot_frontend_q_and_hashes(fe)["frontend_state_sha256"],
    "history": res["history"],
    "pred_tokens": pred_det["token_ids"],
    "clipped_updates": res["clipped_updates"],
    "independent_twins": res["independent_twins"],
}
(work_dir / f"out_{mode}.json").write_text(json.dumps(out), encoding="utf-8")
"""
    sub_dir = tmp_path / "subproc_resume"
    sub_dir.mkdir(parents=True, exist_ok=True)
    twins_sub = generate_m3b_train_twins(num_pairs=6, seed=15002, split="train", group_tag="m3b_subproc")
    exs_sub = flatten_m3b_twin_pairs(twins_sub, shuffle_pairs=True, seed=15002)
    ancs_sub = generate_m3b_anchor_candidates(num_candidates=6, seed=15002, split="train", group_tag="m3b_subproc_anc")
    stream_sub = build_or_load_m3b_pretokenized_stream(
        grounded_examples=exs_sub,
        anchors=ancs_sub,
        real_iq_pool=[real_pool[0]],
        tokenizer=tok,
        arm="prefix_latched",
        target_grounded_tokens=750,
        target_anchor_tokens=250,
        grad_accum_target_tokens=100,
        max_seq_len=1024,
        enable_thinking=False,
        anchor_attach_seed=15002,
        manifest_path=sub_dir / "stream.pt",
        load_if_exists=False,
    )
    assert len(stream_sub["windows"]) >= 6
    driver_py = sub_dir / "run_sub.py"
    driver_py.write_text(driver_code, encoding="utf-8")

    p1 = subprocess.run([sys.executable, str(driver_py), "continuous", str(sub_dir)], cwd=repo_root, env=env, capture_output=True, text=True)
    assert p1.returncode == 0, f"Process 1 failed:\n{p1.stderr}"
    p2 = subprocess.run([sys.executable, str(driver_py), "resume", str(sub_dir)], cwd=repo_root, env=env, capture_output=True, text=True)
    assert p2.returncode == 0, f"Process 2 failed:\n{p2.stderr}"

    out1 = json.loads((sub_dir / "out_continuous.json").read_text(encoding="utf-8"))
    out2 = json.loads((sub_dir / "out_resume.json").read_text(encoding="utf-8"))
    assert out1["lora_sha"] == out2["lora_sha"]
    assert out1["frontend_sha"] == out2["frontend_sha"]
    assert out1["pred_tokens"] == out2["pred_tokens"]
    assert out1["clipped_updates"] == out2["clipped_updates"]
    assert out1["clipped_updates"] >= 1
    assert out1["history"] == out2["history"]


def test_4cell_ebq_gap_probe_deltanet_decay_and_ll_margin() -> None:
    torch.manual_seed(15002)
    tok = _CompactChunkTokenizer(chunk_size=16)
    tiny = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4)
    inject_gated_lora_qwen35(tiny, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
    with torch.no_grad():
        for name, p in tiny.named_parameters():
            if name.endswith(".lora_B"):
                p.normal_(0.0, 0.05)
    bb = _MockTinyBackbone(tiny)
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="power_only", seed=14001)
    fe_pow.load_state_dict(fe.state_dict(), strict=True)

    suites = {
        fam: generate_primary_split_pairs(
            fam, split="curve", num_pairs=20, seed=152100 + i * 10, c5_power_check_frontend=fe_pow if fam == "c5_relative_phase" else None
        )
        for i, fam in enumerate(STAGE14B_PRIMARY_FAMILIES)
    }
    sub = select_ebq_per_family_subset(suites, pairs_per_family=1)
    assert len(sub) == 3

    # Check non-mutating score_twin_candidate_ll_margin directly
    p0 = sub[0]
    with torch.inference_mode():
        sig_e = fe.forward_pages(np.stack(p0.member_0.pages, axis=0), p0.member_0.metadata, out_dtype=torch.float32)
        pre_e = tiny.get_input_embeddings()(torch.tensor([[3, 4, 5]], dtype=torch.long))
        post_e = tiny.get_input_embeddings()(torch.tensor([[6, 7, 8]], dtype=torch.long))
        root_e = torch.cat([pre_e, sig_e], dim=1)
        smask = torch.zeros((1, int(root_e.shape[1])), dtype=torch.bool)
        smask[:, 3:] = True
    root_s = ConversationSignalSession(model_revision="r", adapter_revision="a", gate_mode="prefix_latched")
    root_s.prefill_root(bb, root_e, signal_token_mask=smask)
    snap_before = _snapshot_cache_tensors(root_s.past_key_values, full_attn_layers=frozenset({3}))

    ll_res = score_twin_candidate_ll_margin(
        root_s, bb, tiny.lm_head, tiny.get_input_embeddings(), tok, post_e,
        p0.member_0.gold_json, p0.member_1.gold_json, gate_mode_override="prefix_latched", chunk_size=4,
    )
    assert math.isfinite(ll_res["ll_margin"])
    assert ll_res["lcp_len"] > 0.0
    snap_after = _snapshot_cache_tensors(root_s.past_key_values, full_attn_layers=frozenset({3}))
    for (a0, b0), (a1, b1) in zip(snap_before, snap_after):
        assert torch.equal(a0, a1) and torch.equal(b0, b1)

    # Verify neutral gap IDs exact length
    assert len(build_neutral_gap_ids(tok, 0)) == 0
    assert len(build_neutral_gap_ids(tok, 32)) == 32
    assert len(build_neutral_gap_ids(tok, 96)) == 96

    # Run full 4-cell B=1 EBQ + 0/32/96 gap probe with pairs_per_family=1 (6 seqs/cell, 24 pooled)
    ebq_res = run_ebq_4cell_and_gap_probe(
        frontend=fe,
        model=tiny,
        tokenizer=tok,
        primary_suites=suites,
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        text_backbone=bb,
        pairs_per_family=1,
        gap_tokens=(0, 32, 96),
        max_new_tokens=4,
    )
    assert ebq_res["disjoint_pointer_check_passed"] is True
    for c_key in (
        "native_write_native_read_both_acc",
        "native_write_adapted_read_both_acc",
        "adapted_write_native_read_both_acc",
        "adapted_write_adapted_read_both_acc",
    ):
        assert c_key in ebq_res
    assert set(ebq_res["gap_probe"].keys()) == {"0", "32", "96"}
    dn_0 = ebq_res["gap_probe"]["0"]["deltanet"]
    dn_32 = ebq_res["gap_probe"]["32"]["deltanet"]
    dn_96 = ebq_res["gap_probe"]["96"]["deltanet"]
    assert "gap" in dn_96["stages"]
    assert dn_96["stages"]["gap"]["num_deltanet_layers_observed"] == 3
    assert dn_96["stages"]["gap"]["mean_cum_log_decay"] < 0.0
    assert 0.0 < dn_96["stages"]["gap"]["mean_beta"] < 1.0
    # Verify per-sequence normalization (cum_log_decay = 96 * mean_step_log_decay) & equal answer_suffix tokens across 0/32/96
    for l_str, l_row in dn_96["stages"]["gap"]["per_layer"].items():
        assert l_row["tokens_g"] == 96 * l_row["num_sequences"]
        exp_cum = [96.0 * m for m in l_row["mean_log_decay_per_head"]]
        assert l_row["cum_log_decay_per_head"] == pytest.approx(exp_cum, rel=1e-5, abs=1e-5)
        exp_ret = [math.exp(max(-80.0, c)) for c in l_row["cum_log_decay_per_head"]]
        assert l_row["retention_exp_cum_g_per_head"] == pytest.approx(exp_ret, rel=1e-5, abs=1e-6)
        assert dn_0["stages"]["answer_suffix"]["per_layer"][l_str]["tokens_g"] == dn_32["stages"]["answer_suffix"]["per_layer"][l_str]["tokens_g"]
        assert dn_32["stages"]["answer_suffix"]["per_layer"][l_str]["tokens_g"] == dn_96["stages"]["answer_suffix"]["per_layer"][l_str]["tokens_g"]
    # Verify per-cell and per-read-mode DeltaNet summaries are populated
    assert set(ebq_res["gap_probe"]["96"]["deltanet_by_cell"].keys()) == {
        "native_write_native_read",
        "native_write_adapted_read",
        "adapted_write_native_read",
        "adapted_write_adapted_read",
    }
    assert set(ebq_res["gap_probe"]["96"]["deltanet_by_read_mode"].keys()) == {"native_read", "adapted_read"}

    # Verify real Qwen3.5 formula g = -exp(A_log) * softplus(a + dt_bias) and N=100 multi-call invariance (N*g_exp < -80)
    tiny_real_dn = TinyHybridQwen35(vocab_size=64, hidden_size=64, intermediate_size=128, num_layers=4)
    lin0 = tiny_real_dn.model.language_model.layers[0].linear_attn
    lin0.A_log = torch.nn.Parameter(torch.full((4,), -1.0), requires_grad=False)
    lin0.dt_bias = torch.nn.Parameter(torch.ones(4) * 0.5, requires_grad=False)
    x_in = torch.randn((1, 4, 64))
    with deltanet_gate_probe_context(tiny_real_dn) as probe:
        probe.set_stage("gap")
        tiny_real_dn(inputs_embeds=x_in, use_cache=False)
        summ = probe.summarize_stage("gap")
    assert summ["per_layer"]["0"]["uses_real_qwen_params"] is True
    with torch.no_grad():
        a_exp = lin0.in_proj_a(tiny_real_dn.model.language_model.layers[0].input_layernorm(x_in))
        g_exp = (-torch.exp(lin0.A_log) * F.softplus(a_exp + lin0.dt_bias)).sum(dim=(0, 1))
    assert float((100.0 * g_exp).max().item()) < -80.0
    assert torch.allclose(torch.tensor(summ["per_layer"]["0"]["cum_log_decay_per_head"]), g_exp, atol=1e-5)

    with deltanet_gate_probe_context(tiny_real_dn) as probe_100:
        probe_100.set_stage("gap")
        for _ in range(100):
            tiny_real_dn(inputs_embeds=x_in, use_cache=False)
        summ_100 = probe_100.summarize_stage("gap")
    row_100 = summ_100["per_layer"]["0"]
    assert row_100["tokens_g"] == 100 * 4
    assert row_100["num_sequences"] == 100
    assert torch.allclose(torch.tensor(row_100["cum_log_decay_per_head"]), g_exp, atol=1e-5)
    assert torch.allclose(torch.tensor(row_100["total_cum_log_decay_sum_per_head"]), 100.0 * g_exp, atol=1e-3)
    assert torch.allclose(
        torch.tensor(row_100["retention_exp_cum_g_per_head"]),
        torch.exp(g_exp.clamp(min=-80.0)),
        atol=1e-5,
    )
    assert min(row_100["retention_exp_cum_g_per_head"]) > 1e-4

    # Verify score_twin_candidate_ll_margin resets probe stage to "all" & token_stages=None (even on error)
    probe_reset = DeltaNetGateProbe([0, 1, 2], {0: False, 1: False, 2: False})
    score_twin_candidate_ll_margin(
        root_s,
        bb,
        tiny.lm_head,
        tiny.get_input_embeddings(),
        tok,
        post_e,
        p0.member_0.gold_json,
        p0.member_1.gold_json,
        gate_mode_override="prefix_latched",
        chunk_size=4,
        probe=probe_reset,
        continuation_stages=[("post_prompt", int(post_e.shape[1]))],
    )
    assert probe_reset.current_stage == "all"
    assert probe_reset.token_stages is None

    class _ExplodingLMHead(torch.nn.Module):
        def forward(self, _h: torch.Tensor) -> torch.Tensor:
            raise RuntimeError("injected lm_head error")

    with pytest.raises(RuntimeError, match="injected lm_head error"):
        score_twin_candidate_ll_margin(
            root_s,
            bb,
            _ExplodingLMHead(),
            tiny.get_input_embeddings(),
            tok,
            post_e,
            p0.member_0.gold_json,
            p0.member_1.gold_json,
            gate_mode_override="prefix_latched",
            chunk_size=4,
            probe=probe_reset,
            continuation_stages=[("post_prompt", int(post_e.shape[1]))],
        )
    assert probe_reset.current_stage == "all"
    assert probe_reset.token_stages is None

    # Verify ConversationSignalSession & score_twin_candidate_ll_margin forward non-32-layer DynamicCache layouts
    @dataclass
    class _AttnLayer4:
        keys: torch.Tensor | None = None
        values: torch.Tensor | None = None

    class _DeltaLayer4:
        def __init__(self) -> None:
            self.conv_states: dict[int, torch.Tensor | None] = {0: torch.zeros((1, 4, 4))}
            self.recurrent_states: dict[int, torch.Tensor | None] = {0: torch.zeros((1, 2, 4, 4))}
            self.has_previous_state: dict[int, bool] = {0: True}
            self.record_past: bool = False
            self.conv_kernel_size: dict[int, int] = {0: 4}

        def update_conv_state(self, st: torch.Tensor, state_idx: int = 0, conv_kernel_size: int = 4) -> None:
            self.conv_states[state_idx] = st.clone()
            self.conv_kernel_size[state_idx] = int(conv_kernel_size)
            self.has_previous_state[state_idx] = True

        def update_recurrent_state(self, st: torch.Tensor, state_idx: int = 0) -> None:
            self.recurrent_states[state_idx] = st.clone()
            self.has_previous_state[state_idx] = True

    class _DynCache4:
        def __init__(self, *, config: Any, offloading: bool = False) -> None:
            self.config = config
            self.offloading = offloading
            self.seq_len = 0
            self.layers = [_AttnLayer4() if i == 3 else _DeltaLayer4() for i in range(4)]

        def update(self, k: torch.Tensor, v: torch.Tensor, layer_idx: int) -> None:
            self.layers[layer_idx].keys = k.clone()
            self.layers[layer_idx].values = v.clone()
            self.seq_len = int(k.shape[2])

        def get_seq_length(self) -> int:
            return self.seq_len

    cfg4 = types.SimpleNamespace(
        num_hidden_layers=4,
        layer_types=("linear_attention", "linear_attention", "linear_attention", "full_attention"),
        cache_class=_DynCache4,
    )

    class _Dyn4Backbone(torch.nn.Module):
        def forward(
            self,
            *,
            inputs_embeds: torch.Tensor,
            attention_mask: torch.Tensor | None = None,
            position_ids: torch.Tensor | None = None,
            cache: Any = None,
            use_cache: bool = True,
        ) -> dict[str, Any]:
            assert cache is not None and len(cache.layers) == 4
            s_len = int(inputs_embeds.shape[1])
            prev = cache.get_seq_length()
            k_tot = torch.zeros((1, 2, prev + s_len, 4))
            cache.update(k_tot, k_tot.clone(), 3)
            return {"last_hidden_state": inputs_embeds, "past_key_values": cache}

    sess4 = ConversationSignalSession(
        model_revision="r",
        adapter_revision="a",
        gate_mode="prefix_latched",
        text_config=cfg4,
        full_attn_layers=frozenset({3}),
        expected_num_layers=4,
    )
    sess4.prefill_root(_Dyn4Backbone(), root_e, signal_token_mask=smask, text_config=cfg4)
    ll4 = score_twin_candidate_ll_margin(
        sess4,
        _Dyn4Backbone(),
        tiny.lm_head,
        tiny.get_input_embeddings(),
        tok,
        post_e,
        p0.member_0.gold_json,
        p0.member_1.gold_json,
        gate_mode_override="prefix_latched",
        chunk_size=4,
    )
    assert math.isfinite(ll4["ll_margin"])


def test_curve_margin_bootstrap_auto_extend_qual_bridge_strict_scorer_and_b_gt_1_parity(tmp_path: Path) -> None:
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="power_only", seed=14001)
    fe_pow.load_state_dict(fe.state_dict(), strict=True)
    suites = generate_m3b_curve_panels(pairs_per_family=20, seed=152100, c5_power_check_frontend=fe_pow)

    def _make_rows(suite: PrimaryDevSuite, *, is_swap: bool, correct_flags: list[bool]) -> list[dict[str, Any]]:
        rows: list[dict[str, Any]] = []
        target_pairs = suite.swapped_pairs if is_swap else suite.pairs
        for p_idx, pair in enumerate(target_pairs):
            ok = bool(correct_flags[p_idx])
            for m_idx, mem in ((0, pair.member_0), (1, pair.member_1)):
                r: dict[str, Any] = {
                    "pair_id": pair.pair_id,
                    "example_id": mem.example_id,
                    "family": suite.family,
                    "member_index": m_idx,
                    "is_swap": is_swap,
                    "raw_output": mem.gold_json if (ok and not is_swap) else (mem.gold_json if ok else "{}"),
                    "correct": ok,
                }
                if is_swap:
                    r["donor_example_id"] = mem.donor_example_id
                    r["donor_pair_id"] = pair.donor_pair_id
                    # Make swap output match donor_targets on pair 0 to test donor_truth scoring
                    if p_idx == 0:
                        d_tgts = suite.donor_targets_by_pair[pair.pair_id][m_idx]
                        if d_tgts:
                            tgt0 = d_tgts[0]
                            payload: dict[str, Any] = {"slot": tgt0.slot, "kind": tgt0.kind}
                            if tgt0.kind == "choice":
                                payload["value"] = str(tgt0.value)
                            elif tgt0.kind == "scalar":
                                payload["value"] = float(tgt0.value)
                                payload["unit"] = str(tgt0.unit)
                            r["raw_output"] = json.dumps({"v": 1, "items": [payload], "evidence": [[0, 100]]})
                rows.append(r)
        return rows

    # Build strict scores: 14/20 = 0.70, swap 11/20 = 0.55 -> IEEE boundary 0.70 - 0.55 - 0.15
    sc_a_500: dict[str, Any] = {}
    sc_a_750: dict[str, Any] = {}
    sc_b_500: dict[str, Any] = {}
    sc_b_750: dict[str, Any] = {}
    for fam in STAGE14B_PRIMARY_FAMILIES:
        su = suites[fam]
        frz14 = _make_rows(su, is_swap=False, correct_flags=[i < 8 for i in range(20)])   # 0.40
        frz_cur = _make_rows(su, is_swap=False, correct_flags=[i < 10 for i in range(20)]) # 0.50
        sw_rows = _make_rows(su, is_swap=True, correct_flags=[i < 11 for i in range(20)])  # 0.55
        int_500 = _make_rows(su, is_swap=False, correct_flags=[i < 12 for i in range(20)]) # 0.60
        int_750 = _make_rows(su, is_swap=False, correct_flags=[i < 14 for i in range(20)]) # 0.70

        sc_a_500[fam] = strict_score_paired_suite(
            su, intact_rows=int_500, swap_rows=sw_rows, frozen_14b_rows=frz14
        )
        sc_a_750[fam] = strict_score_paired_suite(
            su, intact_rows=int_750, swap_rows=sw_rows, frozen_14b_rows=frz14
        )
        sc_b_500[fam] = strict_score_paired_suite(
            su, intact_rows=int_500, swap_rows=sw_rows, frozen_14b_rows=frz14,
            frozen_b_current_rows=frz_cur, require_frozen_b_current=True,
        )
        sc_b_750[fam] = strict_score_paired_suite(
            su, intact_rows=int_750, swap_rows=sw_rows, frozen_14b_rows=frz14,
            frozen_b_current_rows=frz_cur, require_frozen_b_current=True,
        )
        # Verify donor-truth scoring on swap pair 0
        assert sc_a_750[fam]["swap_donor_correct_both_acc"] >= (1.0 / 20.0)

    # Margin check & Arm A tie-breaker
    m_a750 = compute_curve_gate_margin(sc_a_750, arm_type="arm_a")
    m_b750 = compute_curve_gate_margin(sc_b_750, arm_type="arm_b")
    assert m_a750["passed"] is True and m_b750["passed"] is True
    sel_tie = select_earliest_curve_pass({750_000: {"arm_a": m_a750, "arm_b": m_b750}}, doses=(250_000, 500_000, 750_000))
    assert sel_tie["selected_arm"] == "arm_a"

    # Bootstrap auto-extend (+10 pp gain from 500k -> 750k with LCB90 > 0)
    ext_pass = evaluate_auto_extend_500k_to_750k(
        arm_scores_500k={"arm_a": sc_a_500, "arm_b": sc_b_500},
        arm_scores_750k={"arm_a": sc_a_750, "arm_b": sc_b_750},
        n_boot=500,
    )
    assert ext_pass["should_extend_to_1_5m"] is True
    assert ext_pass["arms"]["arm_a"]["delta_margin_500k_to_750k"] >= 0.05
    assert ext_pass["arms"]["arm_a"]["bootstrap_lcb90"] > 0.0

    # Non-improving auto-extend stays False
    ext_fail = evaluate_auto_extend_500k_to_750k(
        arm_scores_500k={"arm_a": sc_a_500},
        arm_scores_750k={"arm_a": sc_a_500},
        n_boot=500,
    )
    assert ext_fail["should_extend_to_1_5m"] is False

    # Strict scorer fail-loud checks
    su0 = suites["amplitude_ordering"]
    r_ok = _make_rows(su0, is_swap=False, correct_flags=[True] * 20)
    s_ok = _make_rows(su0, is_swap=True, correct_flags=[False] * 20)
    with pytest.raises(ValueError, match="Missing or empty frozen_14b"):
        strict_score_paired_suite(su0, intact_rows=r_ok, swap_rows=s_ok, frozen_14b_rows=[])
    with pytest.raises(ValueError, match="Missing or empty frozen_b_current"):
        strict_score_paired_suite(
            su0, intact_rows=r_ok, swap_rows=s_ok, frozen_14b_rows=r_ok, require_frozen_b_current=True
        )
    with pytest.raises(ValueError, match="duplicate"):
        r_dup = list(r_ok[:-1]) + [r_ok[0]]
        strict_score_paired_suite(su0, intact_rows=r_dup, swap_rows=s_ok, frozen_14b_rows=r_ok)
    with pytest.raises(ValueError, match="donor_example_id mismatch"):
        s_bad = copy.deepcopy(s_ok)
        s_bad[0]["donor_example_id"] = "wrong_donor_id"
        strict_score_paired_suite(su0, intact_rows=r_ok, swap_rows=s_bad, frozen_14b_rows=r_ok)
    with pytest.raises(ValueError, match="missing required key 'donor_example_id'"):
        s_no_ex = copy.deepcopy(s_ok)
        s_no_ex[0].pop("donor_example_id")
        strict_score_paired_suite(su0, intact_rows=r_ok, swap_rows=s_no_ex, frozen_14b_rows=r_ok)
    with pytest.raises(ValueError, match="missing required key 'donor_pair_id'"):
        s_no_pair = copy.deepcopy(s_ok)
        s_no_pair[0].pop("donor_pair_id")
        strict_score_paired_suite(su0, intact_rows=r_ok, swap_rows=s_no_pair, frozen_14b_rows=r_ok)
    with pytest.raises(ValueError, match="missing required key 'donor_pair_id'"):
        s_none_pair = copy.deepcopy(s_ok)
        s_none_pair[0]["donor_pair_id"] = None
        strict_score_paired_suite(su0, intact_rows=r_ok, swap_rows=s_none_pair, frozen_14b_rows=r_ok)

    # One-shot qualification (70% / +15 pp -> 28/40, lead=6) + single-open guard
    qual_suites = generate_m3b_qual_panels(pairs_per_family=40, seed=152200, c5_power_check_frontend=None)
    q_int, q_sw, q_frz = {}, {}, {}
    for fam in STAGE14B_PRIMARY_FAMILIES:
        qs = qual_suites[fam]
        q_int[fam] = [
            {
                "pair_id": p.pair_id, "example_id": m.example_id, "family": fam,
                "member_index": m_idx, "is_swap": False, "correct": i < 28,
            }
            for i, p in enumerate(qs.pairs) for m_idx, m in ((0, p.member_0), (1, p.member_1))
        ]
        q_sw[fam] = [
            {
                "pair_id": sw.pair_id, "example_id": m.example_id, "family": fam,
                "member_index": m_idx, "is_swap": True, "donor_example_id": m.donor_example_id,
                "donor_pair_id": sw.donor_pair_id, "correct": i < 22,
            }
            for i, sw in enumerate(qs.swapped_pairs) for m_idx, m in ((0, sw.member_0), (1, sw.member_1))
        ]
        q_frz[fam] = [
            {
                "pair_id": p.pair_id, "example_id": m.example_id, "family": fam,
                "member_index": m_idx, "is_swap": False, "correct": i < 20,
            }
            for i, p in enumerate(qs.pairs) for m_idx, m in ((0, p.member_0), (1, p.member_1))
        ]
    opened: set[str] = set()
    q_res = evaluate_one_shot_qualification(
        qual_suites,
        intact_rows_by_family=q_int,
        swap_rows_by_family=q_sw,
        frozen_14b_rows_by_family=q_frz,
        panel_id="qual",
        both_correct_min_count=28,
        lead_min_count=6,
        opened_panels_guard=opened,
    )
    assert q_res["passed"] is True
    with pytest.raises(RuntimeError, match="already opened once"):
        evaluate_one_shot_qualification(
            qual_suites,
            intact_rows_by_family=q_int,
            swap_rows_by_family=q_sw,
            frozen_14b_rows_by_family=q_frz,
            panel_id="qual",
            both_correct_min_count=28,
            lead_min_count=6,
            opened_panels_guard=opened,
        )

    # Arm B transfer bridge dry-run on CPU (qual_bridge + train_bridge namespace)
    tok = _CompactChunkTokenizer()
    cfg_br = copy.deepcopy(load_stage15_config(DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH))
    cfg_br["training"]["train_twin_pairs"] = 8
    cfg_br["training"]["anchor_candidates_num"] = 8
    cfg_br["training"]["max_grounded_student_tokens"] = 300
    cfg_br["training"]["max_anchor_student_tokens"] = 100
    cfg_br["training"]["grad_accum_target_tokens"] = 200
    cfg_br["training"]["warmup_tokens"] = 150
    cfg_br["training"]["schedule_total_tokens"] = 400
    cfg_br["eval"]["qual_pairs_per_family"] = 40
    cfg_br["pilot_gates"]["qual_both_correct_min_count"] = 28
    cfg_br["pilot_gates"]["qual_lead_min_count"] = 6

    def _fresh_tiny():
        m = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4)
        inject_gated_lora_qwen35(m, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
        return m

    qb_suites = generate_m3b_qual_panels(bridge=True, pairs_per_family=40, seed=152300, c5_power_check_frontend=fe_pow)
    qb_frz14 = {
        fam: [
            {"pair_id": p.pair_id, "example_id": m.example_id, "family": fam, "member_index": m_idx, "is_swap": False, "correct": i < 19}
            for i, p in enumerate(qb_suites[fam].pairs) for m_idx, m in ((0, p.member_0), (1, p.member_1))
        ]
        for fam in STAGE14B_PRIMARY_FAMILIES
    }

    def _eval_bridge_mock(_m_br, _fe_br, s_map):
        out_i, out_s, out_fb = {}, {}, {}
        for fam, s in s_map.items():
            out_i[fam] = [
                {"pair_id": p.pair_id, "example_id": m.example_id, "family": fam, "member_index": m_idx, "is_swap": False, "correct": i < 30}
                for i, p in enumerate(s.pairs) for m_idx, m in ((0, p.member_0), (1, p.member_1))
            ]
            out_s[fam] = [
                {
                    "pair_id": sw.pair_id, "example_id": m.example_id, "family": fam, "member_index": m_idx,
                    "is_swap": True, "donor_example_id": m.donor_example_id, "donor_pair_id": sw.donor_pair_id, "correct": i < 20,
                }
                for i, sw in enumerate(s.swapped_pairs) for m_idx, m in ((0, sw.member_0), (1, sw.member_1))
            ]
            out_fb[fam] = [
                {"pair_id": p.pair_id, "example_id": m.example_id, "family": fam, "member_index": m_idx, "is_swap": False, "correct": i < 21}
                for i, p in enumerate(s.pairs) for m_idx, m in ((0, p.member_0), (1, p.member_1))
            ]
        return {"intact_rows_by_family": out_i, "swap_rows_by_family": out_s, "frozen_b_learned_rows_by_family": out_fb}

    br_res = run_arm_b_transfer_bridge(
        learned_frontend_b=fe,
        fresh_model_factory=_fresh_tiny,
        tokenizer=tok,
        real_iq_pool=[_make_mock_real_page()],
        cfg=cfg_br,
        checkpoint_dir=tmp_path / "bridge",
        device=torch.device("cpu"),
        t_star_tokens=300,
        eval_suite_fn=_eval_bridge_mock,
        frozen_14b_qual_bridge_rows=qb_frz14,
        embed_dtype=torch.float32,
        text_backbone_getter=lambda m: _MockTinyBackbone(m, use_ckpt=False),
        opened_panels_guard=opened,
        qual_bridge_suites=qb_suites,
    )
    assert br_res["passed"] is True
    assert br_res["qual_bridge_result"]["panel_id"] == "qual_bridge"

    # B>1 vs B=1 engineering-panel parity checker + mismatch fallback to B=1
    tiny_par = _fresh_tiny()
    bb_par = _MockTinyBackbone(tiny_par)
    anc_eng = generate_m3b_anchor_candidates(num_candidates=4, seed=15002)
    eng_panel = build_sealed_engineering_panel(suites, anc_eng, _make_mock_real_page(), examples_per_bucket=1)
    par_ok = verify_engineering_panel_batch_parity(
        frontend=fe,
        text_backbone=bb_par,
        lm_head=tiny_par.lm_head,
        embed_layer=tiny_par.get_input_embeddings(),
        tokenizer=tok,
        panel=eng_panel,
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        candidate_batch_size=4,
        max_new_tokens=2,
        gate_mode="frozen",
    )
    assert par_ok["ebq_batch_size"] == 1
    assert par_ok["qualification_batch_size"] == 1
    assert set(par_ok["workloads"].keys()) == {"intact", "swap", "retention_clean", "retention_attached"}

    # Force a deterministic B>1 vs B=1 score mismatch -> must fall back to B=1 ("b1_fallback")
    tok_ascii = _LosslessAsciiTokenizer()
    gold_ex = eng_panel["retention_clean"][0]
    gold_tok_id = tok_ascii(gold_ex.gold_json)["input_ids"][0]
    wrong_tok_id = (gold_tok_id + 5) % 240 + 3

    class _BatchDriftingLMHead(torch.nn.Module):
        def forward(self, h: torch.Tensor) -> torch.Tensor:
            bsz, seq, _ = h.shape
            out = torch.full((bsz, seq, 256), -10.0, dtype=h.dtype, device=h.device)
            # B==1 predicts exact gold token + eos; B>1 predicts wrong token -> score mismatch!
            if bsz == 1:
                out[:, :, gold_tok_id] = 10.0
            else:
                out[:, :, wrong_tok_id] = 10.0
            return out

    # Use a single-token gold retention example so B==1 matches exact gold_json and B>1 fails
    drift_ex = copy.deepcopy(gold_ex)
    object.__setattr__(drift_ex, "gold_json", tok_ascii.decode([gold_tok_id]))
    drift_ex2 = copy.deepcopy(drift_ex)
    object.__setattr__(drift_ex2, "example_id", "eng_ret_clean_drift_2")
    par_drift = verify_engineering_panel_batch_parity(
        frontend=fe,
        text_backbone=bb_par,
        lm_head=_BatchDriftingLMHead(),
        embed_layer=tiny_par.get_input_embeddings(),
        tokenizer=tok_ascii,
        panel={"retention_clean": [drift_ex, drift_ex2]},
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        candidate_batch_size=2,
        max_new_tokens=1,
        gate_mode="frozen",
    )
    assert par_drift["workloads"]["retention_clean"]["equal_len"]["admitted"] is False
    assert par_drift["workloads"]["retention_clean"]["left_pad"]["admitted"] is False
    assert par_drift["workloads"]["retention_clean"]["selected_batch_size"] == 1
    assert par_drift["workloads"]["retention_clean"]["selected_strategy"] == "b1_fallback"

    # Repo hygiene & immutability gate
    s14_dir = Path(__file__).resolve().parents[1]
    for rel in (
        "stage15_train.py",
        "gated_lora.py",
        "configs/stage15_pilot_v2.json",
        "tests/test_m3b_trainer.py",
    ):
        assert check_hygiene(s14_dir / rel)["hygiene_hits"] == 0
    repo_aud = audit_repo_hygiene_and_immutability()
    assert repo_aud["passed"] is True
    assert repo_aud["hygiene_hits"] == 0
    assert repo_aud["all_oids_ok"] is True


def test_pilot_v2_pipeline_mocked_report_schema_and_model_release(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import research.stage14_open_signal.stage15_train as s15_mod

    # Production CUDA BF16 guard remains intact when device=None
    if not torch.cuda.is_available():
        with pytest.raises(RuntimeError, match="Qualifying CUDA BF16 GPU"):
            run_stage15_pilot_v2_pipeline(
                stage14b_checkpoint=tmp_path / "missing.pt",
                output_dir=tmp_path / "no_gpu_out",
                checkpoint_dir=tmp_path / "no_gpu_ckpt",
            )

    tok = _CompactChunkTokenizer()
    fe_init = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    ckpt_14b = tmp_path / "s14b_fe.pt"
    torch.save(
        {
            "schema": "stage14b_frontend_checkpoint_v1",
            "hidden_size": 320,
            "beta_init": 0.65,
            "ablation_mode": "full",
            "frontend_state_dict": fe_init.state_dict(),
        },
        ckpt_14b,
    )
    fe_sha = compute_state_dict_sha256_file_helper(ckpt_14b)

    cfg = copy.deepcopy(load_stage15_config(DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH))
    cfg["stage14b_checkpoint"]["expected_sha256"] = fe_sha
    cfg["lora"]["rank"] = 4
    cfg["lora"]["alpha"] = 4.0
    cfg["lora"]["dropout"] = 0.0
    cfg["training"]["train_twin_pairs"] = 20
    cfg["training"]["anchor_candidates_num"] = 12
    cfg["training"]["max_grounded_student_tokens"] = 150
    cfg["training"]["max_anchor_student_tokens"] = 50
    cfg["training"]["grad_accum_target_tokens"] = 150
    cfg["training"]["target_student_tokens"] = 200
    cfg["training"]["max_target_student_tokens"] = 200
    cfg["training"]["warmup_tokens"] = 100
    cfg["training"]["schedule_total_tokens"] = 200
    cfg["training"]["checkpoints_at_tokens"] = [200]
    cfg["training"]["use_gradient_checkpointing"] = False
    cfg["eval"]["curve_pairs_per_family"] = 20
    cfg["eval"]["qual_pairs_per_family"] = 20
    cfg["eval"]["continuous_angle_diag_pairs"] = 20
    cfg["eval"]["ebq_pairs_per_family"] = 1
    cfg["eval"]["ebq_gap_tokens"] = [0]
    cfg["eval"]["max_new_tokens"] = 2
    cfg["eval"]["reversibility_stress_pages"] = 8
    cfg["eval"]["reversibility_weak_cases"] = 4
    cfg["eval"]["c5_batch_size"] = 20
    cfg["pilot_gates"]["qual_both_correct_min_count"] = 15
    cfg["pilot_gates"]["qual_lead_min_count"] = 4

    cfg_path = tmp_path / "pilot_v2_tiny.json"
    cfg_path.write_text(json.dumps(cfg), encoding="utf-8")

    def _lm_forward_cycle_free(
        self_lm: torch.nn.Module,
        *,
        inputs_embeds: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        past_key_values: Any = None,
        use_cache: bool = True,
    ) -> dict[str, Any]:
        h = inputs_embeds
        new_cache: list[Any] = []
        for idx, layer in enumerate(self_lm.layers):
            pst = None if past_key_values is None else past_key_values[idx]
            h, nst = layer(h, past_layer_state=pst)
            if use_cache:
                new_cache.append(nst)
        h = self_lm.norm(h)
        return {"last_hidden_state": h, "past_key_values": new_cache if use_cache else None}

    def _make_tiny_model(seed_val: int) -> TinyHybridQwen35:
        seed_lora_init_rng(seed_val)
        m = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4)
        inject_gated_lora_qwen35(m, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
        m.model.language_model.forward = types.MethodType(_lm_forward_cycle_free, m.model.language_model)
        return m

    ebq_calls = {"count": 0}

    def _mock_ebq_probe(*, pairs_per_family=1, gap_tokens=(0,), **_kw):
        ebq_calls["count"] += 1
        n_fam = int(pairs_per_family)
        cell_acc = {
            "native_write_native_read": 0.5,
            "native_write_adapted_read": 0.5,
            "adapted_write_native_read": 0.5,
            "adapted_write_adapted_read": 0.75,
        }
        return {
            "num_pairs": 3 * n_fam,
            "pairs_per_family": n_fam,
            "disjoint_pointer_check_passed": True,
            "wall_s": 0.001,
            "native_write_native_read_both_acc": cell_acc["native_write_native_read"],
            "native_write_adapted_read_both_acc": cell_acc["native_write_adapted_read"],
            "adapted_write_native_read_both_acc": cell_acc["adapted_write_native_read"],
            "adapted_write_adapted_read_both_acc": cell_acc["adapted_write_adapted_read"],
            "cell_both_acc": cell_acc,
            "cell_marginal_acc": dict(cell_acc),
            "write_gain_given_nat_read": 0.0,
            "write_gain_given_adp_read": 0.25,
            "read_gain_given_nat_write": 0.0,
            "read_gain_given_adp_write": 0.25,
            "total_gain": 0.25,
            "by_family": {fam: {"pairs": n_fam, **cell_acc} for fam in STAGE14B_PRIMARY_FAMILIES},
            "gap_probe": {
                str(int(g)): {
                    "gap_tokens": int(g),
                    "cells": {c: {"mean_ll_margin": 0.1, "margin_delta_vs_gap0": 0.0} for c in cell_acc},
                    "deltanet": {"stages": {}},
                    "deltanet_by_cell": {},
                    "deltanet_by_read_mode": {},
                }
                for g in gap_tokens
            },
        }

    monkeypatch.setattr(s15_mod, "run_ebq_4cell_and_gap_probe", _mock_ebq_probe)

    monkeypatch.setattr(
        s15_mod,
        "build_train_real_iq_pool",
        lambda *a, **kw: ([_make_mock_real_page(15901 + i) for i in range(4)], {"zero_overlap_passed": True}),
    )

    # Case A: Arm B wins -> Qual passes -> Bridge executes AFTER outer model is freed
    outer_ref_holder: dict[str, Any] = {"ref": None, "calls": 0, "outer_released_before_bridge": False}

    def _mock_load_case_a(_mid, _mrev, *, device, rank, alpha, dropout, seed, **kw):
        outer_ref_holder["calls"] += 1
        m = _make_tiny_model(seed)
        if outer_ref_holder["calls"] == 1:
            outer_ref_holder["ref"] = weakref.ref(m)
        elif outer_ref_holder["calls"] == 2:
            gc.collect()
            outer_ref_holder["outer_released_before_bridge"] = outer_ref_holder["ref"]() is None
            assert outer_ref_holder["outer_released_before_bridge"] is True
        return m, tok, {"num_wrapped_modules": 20, "total_lora_params": sum(p.numel() for p in lora_parameters(m))}

    def _make_mock_eval_fn(*, force_fail: bool):
        def _mock_eval(*, frontend, model, tokenizer, suites, gate_mode, include_swaps=True, **kw):
            is_arm_b_fe = bool(frontend.raw_proj.raw_weight.requires_grad) or not torch.equal(
                frontend.raw_proj.raw_weight.detach().cpu(),
                fe_init.raw_proj.raw_weight.detach().cpu(),
            )
            intact_out: dict[str, list[dict[str, Any]]] = {}
            swap_out: dict[str, list[dict[str, Any]]] = {}
            for fam, suite in suites.items():
                pass_arm = (not force_fail) and (gate_mode == "prefix_latched") and (is_arm_b_fe or outer_ref_holder["calls"] >= 2)
                n_ok = max(1, int(0.85 * len(suite.pairs))) if pass_arm else 0
                intact_out[fam] = [
                    {
                        "pair_id": p.pair_id,
                        "example_id": m.example_id,
                        "family": fam,
                        "member_index": m_idx,
                        "is_swap": False,
                        "raw_output": m.gold_json if p_i < n_ok else "{}",
                        "correct": bool(p_i < n_ok),
                    }
                    for p_i, p in enumerate(suite.pairs)
                    for m_idx, m in ((0, p.member_0), (1, p.member_1))
                ]
                if include_swaps:
                    s_rows: list[dict[str, Any]] = []
                    for p_i, sw in enumerate(suite.swapped_pairs):
                        for m_idx, m in ((0, sw.member_0), (1, sw.member_1)):
                            raw = "{}"
                            if p_i == 0 and pass_arm:
                                d_tgts = suite.donor_targets_by_pair.get(sw.pair_id, (sw.donor_targets_0, sw.donor_targets_1))[m_idx]
                                if d_tgts:
                                    t0 = d_tgts[0]
                                    pay_d: dict[str, Any] = {"slot": t0.slot, "kind": t0.kind}
                                    if t0.kind == "choice":
                                        pay_d["value"] = str(t0.value)
                                    elif t0.kind == "scalar":
                                        pay_d["value"] = float(t0.value)
                                        pay_d["unit"] = str(t0.unit)
                                    raw = json.dumps({"v": 1, "items": [pay_d], "evidence": [[0, 100]]})
                            s_rows.append(
                                {
                                    "pair_id": sw.pair_id,
                                    "example_id": m.example_id,
                                    "family": fam,
                                    "member_index": m_idx,
                                    "is_swap": True,
                                    "donor_example_id": m.donor_example_id,
                                    "donor_pair_id": sw.donor_pair_id,
                                    "raw_output": raw,
                                    "correct": False,
                                }
                            )
                    swap_out[fam] = s_rows
            return {"intact_rows_by_family": intact_out, "swap_rows_by_family": swap_out}

        return _mock_eval

    monkeypatch.setattr(s15_mod, "_load_qwen35_with_gated_lora", _mock_load_case_a)
    monkeypatch.setattr(s15_mod, "evaluate_paired_suites_b1_rows", _make_mock_eval_fn(force_fail=False))
    monkeypatch.setattr(s15_mod, "save_shared_lora_init", lambda m, p, **kw: (torch.save({"lora": extract_lora_state_dict(m)}, p) or {"lora_state_sha256": "mock_sha"}))
    monkeypatch.setattr(s15_mod, "load_shared_lora_init", lambda m, p, **kw: None)

    out_a = tmp_path / "out_case_a"
    ckpt_a = tmp_path / "ckpt_case_a"
    rep_a = run_stage15_pilot_v2_pipeline(
        config_path=cfg_path,
        stage14b_checkpoint=ckpt_14b,
        output_dir=out_a,
        checkpoint_dir=ckpt_a,
        device="cpu",
    )
    assert outer_ref_holder["calls"] == 2
    assert outer_ref_holder["outer_released_before_bridge"] is True
    assert rep_a["curve_selection"]["found_pass"] is True
    assert rep_a["curve_selection"]["selected_arm"] == "arm_b"
    assert rep_a["arm_b_transfer_bridge"]["passed"] is True
    assert rep_a["reload_reverification"]["passed"] is True
    assert rep_a["reload_reverification"]["selection_status"] == "selected_checkpoint_verified"
    for arm_k in ("arm_a", "arm_b"):
        ph1 = rep_a["train_summaries"][arm_k]["phase1"]
        for req_k in (
            "independent_twins",
            "processed_physical_value_tokens",
            "processed_supervised_tokens",
            "by_unit",
            "by_stratum",
            "clipped_grad_frequency",
            "q_max_delta_by_branch",
            "checkpoints_saved",
            "history",
        ):
            assert req_k in ph1
    for fam in STAGE14B_PRIMARY_FAMILIES:
        sc_fam = rep_a["curve_scores_by_arm_and_dose"]["arm_b"]["200"][fam]
        assert sc_fam["both_correct_acc"] > 0.70
        assert "swap_donor_correct_both_acc" in sc_fam
        assert "donor_prediction_reproduction_rate" in sc_fam
    assert rep_a["continuous_angle_diag"]["split"] == "continuous_angle_diag"
    assert rep_a["continuous_angle_diag"]["num_pairs"] == 20
    assert rep_a["continuous_angle_diag"]["c5_collision_separation"]["passed"] is True
    disk_rep = json.loads((out_a / "stage15_pilot_v2_report.json").read_text(encoding="utf-8"))
    assert "train_summaries" in disk_rep and "curve_scores_by_arm_and_dose" in disk_rep and "continuous_angle_diag" in disk_rep

    # Case B: found_pass=False -> reload_reverification is still populated (non-None structured dict)
    monkeypatch.setattr(s15_mod, "evaluate_paired_suites_b1_rows", _make_mock_eval_fn(force_fail=True))
    out_b = tmp_path / "out_case_b"
    ckpt_b = tmp_path / "ckpt_case_b"
    rep_b = run_stage15_pilot_v2_pipeline(
        config_path=cfg_path,
        stage14b_checkpoint=ckpt_14b,
        output_dir=out_b,
        checkpoint_dir=ckpt_b,
        device="cpu",
    )
    assert ebq_calls["count"] == 4
    assert rep_b["curve_selection"]["found_pass"] is False
    assert rep_b["reload_reverification"] is not None
    assert rep_b["reload_reverification"]["selection_status"] == "no_curve_pass_verified_best_checkpoint"
    assert rep_b["reload_reverification"]["passed"] is True
    assert rep_b["continuous_angle_diag"]["split"] == "continuous_angle_diag"
    assert "arm_a" in rep_b["train_summaries"] and "arm_b" in rep_b["curve_scores_by_arm_and_dose"]


def compute_state_dict_sha256_file_helper(p: Path) -> str:
    import hashlib

    return hashlib.sha256(p.read_bytes()).hexdigest()


def test_q7_benchmark_eval_parity_cli_and_qual_bridge_passthrough(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import research.stage14_open_signal.stage15_train as s15_mod

    tok = _CompactChunkTokenizer()
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    tiny = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4)
    inject_gated_lora_qwen35(tiny, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
    bb = _MockTinyBackbone(tiny)

    cfg = copy.deepcopy(load_stage15_config(DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH))
    cfg["training"]["max_grounded_student_tokens"] = 150
    cfg["training"]["max_anchor_student_tokens"] = 50
    cfg["training"]["grad_accum_target_tokens"] = 150
    cfg["eval"]["max_new_tokens"] = 1
    cfg["eval"]["ebq_gap_tokens"] = [0]

    pairs = generate_m3b_train_twins(num_pairs=20, family_weights=M3B_TRAIN_FAMILY_MIX, seed=15002, split="train")
    exs = flatten_m3b_twin_pairs(pairs, shuffle_pairs=True, seed=15002)
    ancs = generate_m3b_anchor_candidates(num_candidates=12, seed=15002)
    real_pool = [_make_mock_real_page()]
    manifest = build_or_load_m3b_pretokenized_stream(
        grounded_examples=exs,
        anchors=ancs,
        real_iq_pool=real_pool,
        tokenizer=tok,
        arm="prefix_latched",
        target_grounded_tokens=150,
        target_anchor_tokens=50,
        grad_accum_target_tokens=150,
        max_seq_len=1024,
        manifest_path=tmp_path / "q7_manifest.pt",
        load_if_exists=False,
    )
    curve_suites = generate_m3b_curve_panels(pairs_per_family=20, seed=152100)
    for tf in (False, True):
        q7 = benchmark_q7_workloads(
            model=tiny,
            frontend=fe,
            tokenizer=tok,
            stream_manifest=manifest,
            grounded_examples_by_id={ex.example_id: ex for ex in exs},
            anchors_by_id={str(a["anchor_id"]): a for a in ancs},
            real_iq_pool=real_pool,
            cfg=cfg,
            device=torch.device("cpu"),
            embed_dtype=torch.float32,
            text_backbone=bb,
            num_train_windows=1,
            train_frontend=tf,
            primary_suites=curve_suites,
            num_primary_gen_pairs=1,
            num_ebq_pairs_per_family=1,
            ebq_gap_tokens=(0,),
            num_retention_examples=1,
        )
        assert q7["windows_timed"] == 1
        assert q7["tokens_timed"] > 0
        assert q7["train_wall_s"] > 0.0
        assert q7["train_tokens_per_sec"] > 0.0
        assert q7["num_lora_params"] > 0
        assert q7["primary_gen_wall_s"] > 0.0
        assert q7["ebq_b1_wall_s"] > 0.0
        assert q7["retention_clean_wall_s"] > 0.0
        assert q7["retention_attached_wall_s"] > 0.0

    # Verify build_sealed_engineering_panel retention_examples and run_eval_b_gt_1_parity_cli bucket sizes
    panel_8 = build_sealed_engineering_panel(
        curve_suites,
        ancs,
        real_pool[0],
        examples_per_bucket=4,
        retention_examples=8,
    )
    assert len(panel_8["retention_clean"]) == 8
    assert len(panel_8["retention_attached"]) == 8

    ckpt_14b = tmp_path / "cli_14b.pt"
    torch.save(
        {
            "schema": "stage14b_frontend_checkpoint_v1",
            "hidden_size": 320,
            "beta_init": 0.65,
            "ablation_mode": "full",
            "frontend_state_dict": fe.state_dict(),
        },
        ckpt_14b,
    )
    cli_cfg = copy.deepcopy(cfg)
    cli_cfg["stage14b_checkpoint"]["expected_sha256"] = compute_state_dict_sha256_file_helper(ckpt_14b)
    cli_cfg["eval"]["max_new_tokens"] = 1
    cli_cfg_path = tmp_path / "cli_cfg.json"
    cli_cfg_path.write_text(json.dumps(cli_cfg), encoding="utf-8")

    def _lm_fwd(self_lm, *, inputs_embeds, attention_mask=None, position_ids=None, past_key_values=None, use_cache=True):
        h = inputs_embeds
        nc = []
        for idx, ly in enumerate(self_lm.layers):
            pst = None if past_key_values is None else past_key_values[idx]
            h, nst = ly(h, past_layer_state=pst)
            if use_cache:
                nc.append(nst)
        return {"last_hidden_state": self_lm.norm(h), "past_key_values": nc if use_cache else None}

    tiny.model.language_model.forward = types.MethodType(_lm_fwd, tiny.model.language_model)
    monkeypatch.setattr(s15_mod, "_load_qwen35_with_gated_lora", lambda *a, **kw: (tiny, tok, {}))
    monkeypatch.setattr(s15_mod, "build_train_real_iq_pool", lambda *a, **kw: (real_pool, {}))
    cli_res = run_eval_b_gt_1_parity_cli(
        config_path=cli_cfg_path,
        stage14b_checkpoint=ckpt_14b,
        candidate_batch_size=4,
    )
    assert cli_res["workloads"]["retention_clean"]["equal_len"]["num_examples"] >= 8
    assert cli_res["workloads"]["retention_attached"]["equal_len"]["num_examples"] >= 8
    assert cli_res["workloads"]["intact"]["equal_len"]["num_examples"] >= 16

    # Verify qual_bridge_suites pass-through (exact object identity preserved without regeneration)
    qb_suites = generate_m3b_qual_panels(bridge=True, pairs_per_family=20, seed=152300)
    qb_frz = {
        fam: [
            {"pair_id": p.pair_id, "example_id": m.example_id, "family": fam, "member_index": m_idx, "is_swap": False, "correct": False}
            for p in qb_suites[fam].pairs
            for m_idx, m in ((0, p.member_0), (1, p.member_1))
        ]
        for fam in STAGE14B_PRIMARY_FAMILIES
    }
    seen_suite_objs: list[Any] = []

    def _eval_identity_check(_m, _fe, s_map):
        seen_suite_objs.append(s_map)
        out_i = {
            fam: [
                {"pair_id": p.pair_id, "example_id": m.example_id, "family": fam, "member_index": m_idx, "is_swap": False, "correct": True}
                for p in s.pairs
                for m_idx, m in ((0, p.member_0), (1, p.member_1))
            ]
            for fam, s in s_map.items()
        }
        out_s = {
            fam: [
                {
                    "pair_id": sw.pair_id,
                    "example_id": m.example_id,
                    "family": fam,
                    "member_index": m_idx,
                    "is_swap": True,
                    "donor_example_id": m.donor_example_id,
                    "donor_pair_id": sw.donor_pair_id,
                    "correct": False,
                }
                for sw in s.swapped_pairs
                for m_idx, m in ((0, sw.member_0), (1, sw.member_1))
            ]
            for fam, s in s_map.items()
        }
        return {"intact_rows_by_family": out_i, "swap_rows_by_family": out_s, "frozen_b_learned_rows_by_family": qb_frz}

    cfg_pt = copy.deepcopy(cfg)
    cfg_pt["training"]["train_twin_pairs"] = 20
    cfg_pt["training"]["anchor_candidates_num"] = 12
    cfg_pt["training"]["warmup_tokens"] = 100
    cfg_pt["training"]["schedule_total_tokens"] = 200
    cfg_pt["pilot_gates"]["qual_both_correct_min_count"] = 10
    cfg_pt["pilot_gates"]["qual_lead_min_count"] = 5
    br_pt = run_arm_b_transfer_bridge(
        learned_frontend_b=fe,
        fresh_model_factory=lambda: _make_tiny_for_pt(),
        tokenizer=tok,
        real_iq_pool=real_pool,
        cfg=cfg_pt,
        checkpoint_dir=tmp_path / "bridge_pt",
        device=torch.device("cpu"),
        t_star_tokens=150,
        eval_suite_fn=_eval_identity_check,
        frozen_14b_qual_bridge_rows=qb_frz,
        embed_dtype=torch.float32,
        text_backbone_getter=lambda m: _MockTinyBackbone(m, use_ckpt=False),
        qual_bridge_suites=qb_suites,
    )
    assert br_pt["passed"] is True
    assert seen_suite_objs and seen_suite_objs[0] is qb_suites


def _make_tiny_for_pt() -> TinyHybridQwen35:
    m = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4)
    inject_gated_lora_qwen35(m, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
    return m


class _HFCheckpointingTinyModel(TinyHybridQwen35):
    """TinyHybridQwen35 mirroring HF PreTrainedModel gradient_checkpointing_enable / input_require_grads hooks."""

    def __init__(self, vocab_size: int = 256, hidden_size: int = 320, intermediate_size: int = 128, num_layers: int = 4) -> None:
        super().__init__(
            vocab_size=vocab_size,
            hidden_size=hidden_size,
            intermediate_size=intermediate_size,
            num_layers=num_layers,
        )
        self.gradient_checkpointing_calls: list[dict[str, Any]] = []
        self._gc_enabled: bool = False
        self._gc_use_reentrant: bool = False
        tiny_outer = self

        def _lm_forward(
            self_lm: torch.nn.Module,
            *,
            inputs_embeds: torch.Tensor,
            attention_mask: torch.Tensor | None = None,
            position_ids: torch.Tensor | None = None,
            past_key_values: Any = None,
            use_cache: bool = True,
        ) -> dict[str, Any]:
            h = inputs_embeds
            new_cache: list[Any] = []
            for idx, layer in enumerate(self_lm.layers):
                pst = None if past_key_values is None else past_key_values[idx]
                if tiny_outer._gc_enabled and self_lm.training and torch.is_grad_enabled() and not use_cache:
                    def _fn(inp: torch.Tensor, ly: torch.nn.Module = layer) -> torch.Tensor:
                        out, _ = ly(inp, past_layer_state=None)
                        return out

                    h = ckpt.checkpoint(_fn, h, use_reentrant=tiny_outer._gc_use_reentrant)
                else:
                    h, nst = layer(h, past_layer_state=pst)
                    if use_cache:
                        new_cache.append(nst)
            h = self_lm.norm(h)
            return {"last_hidden_state": h, "past_key_values": new_cache if use_cache else None}

        self.model.language_model.forward = types.MethodType(_lm_forward, self.model.language_model)

    def forward(
        self,
        *,
        input_ids: torch.Tensor | None = None,
        inputs_embeds: torch.Tensor | None = None,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        past_key_values: list[Any] | None = None,
        use_cache: bool = True,
    ) -> dict[str, Any]:
        out = super().forward(
            input_ids=input_ids,
            inputs_embeds=inputs_embeds,
            past_key_values=past_key_values,
            use_cache=use_cache,
        )
        return types.SimpleNamespace(**out)

    def enable_input_require_grads(self) -> None:
        def _make_inputs_require_grads(_module: torch.nn.Module, _inputs: Any, output: torch.Tensor) -> None:
            output.requires_grad_(True)

        self._require_grads_hook = self.get_input_embeddings().register_forward_hook(_make_inputs_require_grads)

    def disable_input_require_grads(self) -> None:
        self._require_grads_hook.remove()
        del self._require_grads_hook

    def gradient_checkpointing_enable(self, gradient_checkpointing_kwargs: dict[str, Any] | None = None) -> None:
        kwargs = dict(gradient_checkpointing_kwargs or {})
        self.gradient_checkpointing_calls.append(kwargs)
        self._gc_enabled = True
        self._gc_use_reentrant = bool(kwargs.get("use_reentrant", False))
        self.enable_input_require_grads()


def test_gradient_checkpointing_input_require_grads_arm_a_vs_arm_b(tmp_path: Path) -> None:
    tok = _CompactChunkTokenizer()
    twins = generate_m3b_train_twins(num_pairs=6, seed=15002, split="train", group_tag="m3b_gc_test")
    exs = flatten_m3b_twin_pairs(twins, shuffle_pairs=False)
    ancs = generate_m3b_anchor_candidates(num_candidates=6, seed=15002, split="train", group_tag="m3b_gc_anc")
    real_pg = _make_mock_real_page()

    stream = build_or_load_m3b_pretokenized_stream(
        grounded_examples=exs,
        anchors=ancs,
        real_iq_pool=[real_pg],
        tokenizer=tok,
        arm="prefix_latched",
        target_grounded_tokens=200,
        target_anchor_tokens=80,
        grad_accum_target_tokens=200,
        max_seq_len=1024,
        enable_thinking=False,
        anchor_attach_seed=15002,
    )
    cfg = load_stage15_config(DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    cfg_small = copy.deepcopy(cfg)
    cfg_small["training"]["use_gradient_checkpointing"] = True
    cfg_small["training"]["use_reentrant"] = False
    cfg_small["training"]["warmup_tokens"] = 100
    cfg_small["training"]["schedule_total_tokens"] = 250
    cfg_small["training"]["checkpoints_at_tokens"] = [200]

    seed_lora_init_rng(15002)
    m_a = _HFCheckpointingTinyModel(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4)
    inject_gated_lora_qwen35(m_a, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
    m_b = copy.deepcopy(m_a)
    fe_a = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    fe_b = copy.deepcopy(fe_a)

    # 1. Confirm the HF hook bug triggers without disable_input_require_grads() on Arm A
    m_a.train()
    m_a.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    assert len(m_a.get_input_embeddings()._forward_hooks) == 1
    with pytest.raises(RuntimeError, match="Grounded inputs_embeds.requires_grad=True != expected False"):
        prepare_stage15_grounded_tensors(
            exs[0], fe_a, tok, m_a.get_input_embeddings(), device=torch.device("cpu"), embed_dtype=torch.float32, train_frontend=False
        )
    with pytest.raises(RuntimeError, match="Anchor stu_emb.requires_grad=True != expected False"):
        prepare_stage15_anchor_tensors(
            ancs[0], "prefix_latched", real_pg, fe_a, tok, m_a.get_input_embeddings(),
            device=torch.device("cpu"), embed_dtype=torch.float32, train_frontend=False,
        )
    m_a.disable_input_require_grads()
    assert len(m_a.get_input_embeddings()._forward_hooks) == 0
    m_a.gradient_checkpointing_calls.clear()

    # 2. Arm A (train_frontend=False): trainer enables checkpointing (use_reentrant=False) and calls disable_input_require_grads()
    res_a = train_stage15_m3b_arm(
        arm="prefix_latched",
        arm_tag="arm_a_gc",
        seed=15002,
        train_frontend=False,
        model=m_a,
        tokenizer=tok,
        frontend=fe_a,
        stream_manifest=stream,
        grounded_examples_by_id={e.example_id: e for e in exs},
        anchors_by_id={a["anchor_id"]: a for a in ancs},
        real_iq_pool=[real_pg],
        cfg=cfg_small,
        checkpoint_dir=tmp_path / "ckpt_a_gc",
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        stop_at_tokens=200,
    )
    assert m_a.gradient_checkpointing_calls == [{"use_reentrant": False}]
    assert getattr(m_a, "_require_grads_hook", None) is None
    assert len(m_a.get_input_embeddings()._forward_hooks) == 0
    assert res_a["pre_frontend_state_sha256"] == res_a["post_frontend_state_sha256"]
    assert res_a["max_q_delta"] == 0.0
    assert len(res_a["history"]) >= 1

    # Verify directly on trained Arm A model with checkpointing active + disable_input_require_grads()
    # that prepare_stage15_grounded_tensors passes AND backward yields finite nonzero LoRA A & B grads.
    m_a.train()
    m_a.zero_grad(set_to_none=True)
    prep_a_chk = prepare_stage15_grounded_tensors(
        exs[0], fe_a, tok, m_a.get_input_embeddings(), device=torch.device("cpu"), embed_dtype=torch.float32, train_frontend=False
    )
    assert prep_a_chk["inputs_embeds"].requires_grad is False
    prep_anc_chk = prepare_stage15_anchor_tensors(
        ancs[0], "prefix_latched", real_pg, fe_a, tok, m_a.get_input_embeddings(),
        device=torch.device("cpu"), embed_dtype=torch.float32, train_frontend=False,
    )
    assert prep_anc_chk["inputs_embeds"].requires_grad is False
    compute_and_backward_stage15_example(
        model=m_a, text_backbone=m_a.model.language_model, lm_head=m_a.lm_head, arm="prefix_latched",
        prep=prep_a_chk, n_sup_window=prep_a_chk["sup_tokens"], chunk_size=8, do_backward=True,
    )
    lora_params_a = lora_parameters(m_a)
    nonzero_a_grads = 0
    nonzero_b_grads = 0
    for idx in range(0, len(lora_params_a), 2):
        g_a = lora_params_a[idx].grad
        g_b = lora_params_a[idx + 1].grad
        assert g_a is not None and bool(torch.isfinite(g_a).all().item())
        assert g_b is not None and bool(torch.isfinite(g_b).all().item())
        if float(g_a.abs().max().item()) > 0.0:
            nonzero_a_grads += 1
        if float(g_b.abs().max().item()) > 0.0:
            nonzero_b_grads += 1
    assert nonzero_b_grads == len(lora_params_a) // 2
    assert nonzero_a_grads == len(lora_params_a) // 2

    # 3. Arm B (train_frontend=True): retains enable_input_require_grads() and updates both LoRA & frontend
    res_b = train_stage15_m3b_arm(
        arm="prefix_latched",
        arm_tag="arm_b_gc",
        seed=15002,
        train_frontend=True,
        model=m_b,
        tokenizer=tok,
        frontend=fe_b,
        stream_manifest=stream,
        grounded_examples_by_id={e.example_id: e for e in exs},
        anchors_by_id={a["anchor_id"]: a for a in ancs},
        real_iq_pool=[real_pg],
        cfg=cfg_small,
        checkpoint_dir=tmp_path / "ckpt_b_gc",
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        stop_at_tokens=200,
    )
    assert m_b.gradient_checkpointing_calls == [{"use_reentrant": False}]
    assert getattr(m_b, "_require_grads_hook", None) is not None
    assert len(m_b.get_input_embeddings()._forward_hooks) == 1
    assert res_b["max_q_delta"] > 0.0

    m_b.train()
    m_b.zero_grad(set_to_none=True)
    fe_b.zero_grad(set_to_none=True)
    prep_b_chk = prepare_stage15_grounded_tensors(
        exs[0], fe_b, tok, m_b.get_input_embeddings(), device=torch.device("cpu"), embed_dtype=torch.float32, train_frontend=True
    )
    assert prep_b_chk["inputs_embeds"].requires_grad is True
    compute_and_backward_stage15_example(
        model=m_b, text_backbone=m_b.model.language_model, lm_head=m_b.lm_head, arm="prefix_latched",
        prep=prep_b_chk, n_sup_window=prep_b_chk["sup_tokens"], chunk_size=8, do_backward=True,
    )
    lora_params_b = lora_parameters(m_b)
    assert all(
        p.grad is not None and bool(torch.isfinite(p.grad).all().item()) and float(p.grad.abs().max().item()) > 0.0
        for p in lora_params_b
    )
    for bname in ("raw_proj", "spec_proj", "meta_proj"):
        g_rw = getattr(fe_b, bname).raw_weight.grad
        assert g_rw is not None and bool(torch.isfinite(g_rw).all().item()) and float(g_rw.abs().max().item()) > 0.0

    # 4. Sequential reuse (Arm B -> Arm A on the SAME model instance, e.g., auto-extend) leaks zero hooks
    fe_a2 = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    configure_frontend_trainability(fe_a2, train_frontend=False)
    res_a2 = train_stage15_m3b_arm(
        arm="prefix_latched",
        arm_tag="arm_a_reuse",
        seed=15002,
        train_frontend=False,
        model=m_b,
        tokenizer=tok,
        frontend=fe_a2,
        stream_manifest=stream,
        grounded_examples_by_id={e.example_id: e for e in exs},
        anchors_by_id={a["anchor_id"]: a for a in ancs},
        real_iq_pool=[real_pg],
        cfg=cfg_small,
        checkpoint_dir=tmp_path / "ckpt_a_reuse",
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        stop_at_tokens=200,
    )
    assert getattr(m_b, "_require_grads_hook", None) is None
    assert len(m_b.get_input_embeddings()._forward_hooks) == 0
    assert res_a2["max_q_delta"] == 0.0

    # 5. Also verify M3A trainer (train_stage15_arm) disables input_require_grads cleanly
    cfg_v1 = copy.deepcopy(load_stage15_config(DEFAULT_STAGE15_PILOT_CONFIG_PATH))
    cfg_v1["training"]["use_gradient_checkpointing"] = True
    cfg_v1["training"]["use_reentrant"] = False
    cfg_v1["training"]["grounded_student_tokens"] = 120
    cfg_v1["training"]["anchor_student_tokens"] = 40
    cfg_v1["training"]["grad_accum_target_tokens"] = 160
    seed_lora_init_rng(15002)
    m_v1 = _HFCheckpointingTinyModel(vocab_size=256, hidden_size=320, intermediate_size=128, num_layers=4).to(dtype=torch.bfloat16)
    inject_gated_lora_qwen35(m_v1, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
    fe_v1 = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    res_v1 = train_stage15_arm(
        arm="prefix_latched",
        seed=15002,
        model=m_v1,
        tokenizer=tok,
        frontend=fe_v1,
        grounded_manifest=exs,
        anchors=ancs,
        real_iq_pool=[real_pg],
        cfg=cfg_v1,
        checkpoint_dir=tmp_path / "ckpt_v1",
        device=torch.device("cpu"),
    )
    assert m_v1.gradient_checkpointing_calls == [{"use_reentrant": False}]
    assert getattr(m_v1, "_require_grads_hook", None) is None
    assert len(m_v1.get_input_embeddings()._forward_hooks) == 0
    assert res_v1["processed_student_tokens"] > 0

