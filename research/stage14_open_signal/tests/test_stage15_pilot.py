"""Offline CPU Unit Tests for Stage 15 Core Infrastructure & Pilot (Q1 EBQ, Q3 Teacher-KL, 4 Arms, Reporting)."""
from __future__ import annotations

import copy
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np
import pytest
import torch
import torch.nn.functional as F
import torch.utils.checkpoint as ckpt

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal.atomic_suite import generate_atomic_manifest
from research.stage14_open_signal.e2e_tests.conftest import MilestoneResolver
from research.stage14_open_signal.e2e_tests.gate_auditor_e2e import audit_repo_hygiene_and_immutability
from research.stage14_open_signal.gated_lora import (
    ConversationSignalSession,
    EBQSnapshotKey,
    QWEN35_FULL_ATTN_LAYER_INDICES,
    QWEN35_NUM_TEXT_LAYERS,
    TinyHybridQwen35,
    build_followup_turn_ids,
    clone_session_cache,
    greedy_decode_from_session,
    inject_gated_lora_qwen35,
    lora_parameters,
    verify_ebq_hybrid_cache_fork,
)
from research.stage14_open_signal.iq_frontend import AcquisitionMetadata, PAGE_SAMPLES, ReversibleIQFrontend
from research.stage14_open_signal.plotting import plot_stage15_pilot_summary, plot_stage15_summary
from research.stage14_open_signal.public_datasets import PUBLIC_RF_ASSETS, assign_parent_group_split
from research.stage14_open_signal.stage15_train import (
    build_train_real_iq_pool,
    chunked_vocab_ce_and_kl_sum,
    compute_and_backward_stage15_example,
    evaluate_pilot_gates,
    format_qwen35_clean_prompt,
    generate_stage15_train_anchors,
    load_stage14b_frontend_checkpoint,
    load_stage15_config,
    prepare_stage15_anchor_tensors,
    prepare_stage15_grounded_tensors,
    render_stage15_pilot_markdown,
)


class _DummyTokenizer:
    eos_token_id = 2

    def apply_chat_template(self, msgs, tokenize=False, add_generation_prompt=True, enable_thinking=False):
        think = "" if enable_thinking else "<think>\n\n</think>\n\n"
        return f"<|im_start|>user\n{msgs[0]['content']}<|im_end|>\n<|im_start|>assistant\n{think}"

    def __call__(self, text: str, add_special_tokens: bool = False) -> dict[str, list[int]]:
        ids = [3 + (ord(ch) % 60) for ch in text] or [3]
        return {"input_ids": ids}

    def decode(self, ids: list[int], skip_special_tokens: bool = True) -> str:
        return "".join(chr(65 + (x % 26)) for x in ids)


class _MockTinyBackbone(torch.nn.Module):
    """Wrap TinyHybridQwen35 with HF-like language_model contract + position_ids/attention_mask/cache recording."""

    def __init__(self, tiny: TinyHybridQwen35, *, use_ckpt: bool = False) -> None:
        super().__init__()
        self.tiny = tiny
        self.use_ckpt = bool(use_ckpt)
        self.last_kwargs_history: list[dict[str, Any]] = []

    def forward(
        self,
        *,
        inputs_embeds: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        past_key_values: Any = None,
        use_cache: bool = True,
    ) -> dict[str, Any]:
        self.last_kwargs_history.append(
            {
                "seq_len": int(inputs_embeds.shape[1]),
                "attn_shape": None if attention_mask is None else tuple(attention_mask.shape),
                "pos_ids": None if position_ids is None else position_ids.detach().cpu().tolist(),
                "use_cache": bool(use_cache),
            }
        )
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


def test_m3a_cpu_import_safety_and_ebq_mock_hybrid_cache_fork() -> None:
    mod = MilestoneResolver.require_module("stage15_train", "M3")
    assert mod is not None

    torch.manual_seed(15001)
    tiny = TinyHybridQwen35(vocab_size=96, hidden_size=320, intermediate_size=640, num_layers=4)
    inject_gated_lora_qwen35(tiny, rank=4, alpha=4.0, freeze_base=True)
    for p in lora_parameters(tiny):
        with torch.no_grad():
            p.normal_(mean=0.0, std=0.05)

    bb = _MockTinyBackbone(tiny)
    root_emb = torch.randn((1, 10, 320), dtype=torch.float32)
    sig_mask = torch.zeros((1, 10), dtype=torch.bool)
    sig_mask[:, 3:7] = True
    cont_a = torch.randn((1, 5, 320), dtype=torch.float32)
    cont_b = torch.randn((1, 6, 320), dtype=torch.float32)
    step_a = [torch.randn((1, 1, 320), dtype=torch.float32) for _ in range(3)]
    step_b = [torch.randn((1, 1, 320), dtype=torch.float32) for _ in range(3)]

    res = verify_ebq_hybrid_cache_fork(
        bb,
        tiny.lm_head,
        root_embeds=root_emb,
        root_signal_mask=sig_mask,
        cont_a_embeds=cont_a,
        step_a_embeds=step_a,
        cont_b_embeds=cont_b,
        step_b_embeds=step_b,
        gate_mode="prefix_latched",
        full_attn_layers=frozenset({3}),
        expected_num_layers=4,
    )
    assert res["passed"] is True
    assert res["total_distinct_pointers"] == 3 * 4 * 2
    assert res["order_A_then_B"]["fork_a_vs_fresh_max_abs"] == 0.0
    assert res["order_B_then_A"]["fork_b_vs_fresh_max_abs"] == 0.0
    assert res["order_A_then_B"]["native_vs_adapted_readout_max_abs"] > 0.0

    # Verify explicit 2-D int64 position_ids [P..P+U), all-ones attention_mask [1, P+U], and pending_token_id
    tok = _DummyTokenizer()
    sess = ConversationSignalSession(model_revision="r", adapter_revision="a", gate_mode="prefix_latched")
    sess.prefill_root(bb, root_emb, signal_token_mask=sig_mask)
    bb.last_kwargs_history.clear()
    txt, det = greedy_decode_from_session(
        sess,
        bb,
        tiny.lm_head,
        tiny.get_input_embeddings(),
        tok,
        cont_a,
        max_new_tokens=3,
    )
    assert det["generated_tokens"] >= 1
    assert sess.pending_token_id == det["token_ids"][-1]
    assert bb.last_kwargs_history[0]["pos_ids"] == [[10, 11, 12, 13, 14]]
    assert bb.last_kwargs_history[0]["attn_shape"] == (1, 15)
    assert bb.last_kwargs_history[1]["pos_ids"] == [[15]]
    assert bb.last_kwargs_history[1]["attn_shape"] == (1, 16)

    follow_ids = build_followup_turn_ids(sess, tok, "Follow-up question")
    assert sess.pending_token_id is None
    assert follow_ids[0] == det["token_ids"][-1]


def test_q1_dynamic_cache_layout_cloning_32_layers() -> None:
    @dataclass
    class _MockTextCfg:
        num_hidden_layers: int
        layer_types: list[str]

    class _MockAttnLayer:
        def __init__(self) -> None:
            self.keys: torch.Tensor | None = None
            self.values: torch.Tensor | None = None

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
        def __init__(self, *, config: _MockTextCfg, offloading: bool = False) -> None:
            self.config = config
            self.offloading = offloading
            self.layers = [
                _MockAttnLayer() if i in QWEN35_FULL_ATTN_LAYER_INDICES else _MockDeltaLayer()
                for i in range(config.num_hidden_layers)
            ]

        def update(self, k: torch.Tensor, v: torch.Tensor, layer_idx: int) -> None:
            self.layers[layer_idx].keys = k.clone()
            self.layers[layer_idx].values = v.clone()

        def get_seq_length(self) -> int:
            first_attn = sorted(QWEN35_FULL_ATTN_LAYER_INDICES)[0]
            k = self.layers[first_attn].keys
            return 0 if k is None else int(k.shape[2])

    layer_types = [
        "full_attention" if i in QWEN35_FULL_ATTN_LAYER_INDICES else "linear_attention"
        for i in range(QWEN35_NUM_TEXT_LAYERS)
    ]
    cfg = _MockTextCfg(num_hidden_layers=QWEN35_NUM_TEXT_LAYERS, layer_types=layer_types)
    src = _MockDynamicCache(config=cfg, offloading=False)
    for i in range(QWEN35_NUM_TEXT_LAYERS):
        if i in QWEN35_FULL_ATTN_LAYER_INDICES:
            src.update(torch.randn((1, 4, 12, 16)), torch.randn((1, 4, 12, 16)), i)
        else:
            src.layers[i].update_conv_state(torch.randn((1, 32, 4)), state_idx=0, conv_kernel_size=4)
            src.layers[i].update_recurrent_state(torch.randn((1, 4, 16, 16)), state_idx=0)

    fork_a = clone_session_cache(src, text_config=cfg, expected_num_layers=32)
    fork_b = clone_session_cache(src, text_config=cfg, expected_num_layers=32)

    from research.stage14_open_signal.gated_lora import _collect_cache_ptrs

    ptrs = _collect_cache_ptrs(src) + _collect_cache_ptrs(fork_a) + _collect_cache_ptrs(fork_b)
    assert len(ptrs) == 192
    assert len(set(ptrs)) == 192

    # In-place mutation on fork_a must leave src and fork_b unchanged
    fork_a.layers[0].conv_states[0].zero_()
    assert not torch.equal(fork_a.layers[0].conv_states[0], src.layers[0].conv_states[0])
    assert torch.equal(fork_b.layers[0].conv_states[0], src.layers[0].conv_states[0])

    # Snapshot key determinism
    k1 = EBQSnapshotKey(
        model_revision="m",
        frontend_revision="f",
        adapter_revision="a",
        gate_mode="prefix_latched",
        dtype="bfloat16",
        backend="pytorch_ref",
        prefix_template_hash=EBQSnapshotKey.hash_text("<|im_start|>user\n"),
        attachment_hashes=("abc",),
        metadata_hashes=(EBQSnapshotKey.hash_metadata(AcquisitionMetadata(sample_rate_hz=1e6)),),
    )
    assert len(k1.prefix_template_hash) == 16 and len(k1.metadata_hashes[0]) == 16


def test_q3_chunked_teacher_kl_and_4arm_checkpointed_backward(tmp_path: Path) -> None:
    torch.manual_seed(15002)
    tok = _DummyTokenizer()
    tiny = TinyHybridQwen35(vocab_size=96, hidden_size=320, intermediate_size=640, num_layers=4)
    inject_gated_lora_qwen35(tiny, rank=4, alpha=4.0, freeze_base=True)
    for p in lora_parameters(tiny):
        with torch.no_grad():
            p.normal_(mean=0.0, std=0.04)

    # 1. Exact equivalence between chunked_vocab_ce_and_kl_sum and unchunked FP32 CE + KL (P_tea != P_stu)
    h_stu = torch.randn((1, 20, 320), dtype=torch.float32, requires_grad=True)
    h_stu_ref = h_stu.detach().clone().requires_grad_(True)
    h_tea = torch.randn((1, 11, 320), dtype=torch.float32)
    ans = torch.tensor([11, 17, 23, 29, 2], dtype=torch.long)
    lbl_stu = torch.full((1, 20), -100, dtype=torch.long)
    lbl_stu[:, 15:] = ans
    lbl_tea = torch.full((1, 11), -100, dtype=torch.long)
    lbl_tea[:, 6:] = ans

    ce_c, kl_c, n_sup = chunked_vocab_ce_and_kl_sum(
        h_stu, h_tea, tiny.lm_head, lbl_stu, lbl_tea, chunk_size=2, temperature=1.0
    )
    assert n_sup == 5
    (ce_c + kl_c).backward()

    logits_s_ref = tiny.lm_head(h_stu_ref[:, 14:19, :]).float()
    logits_t_ref = tiny.lm_head(h_tea[:, 5:10, :]).float().detach()
    log_ps = F.log_softmax(logits_s_ref, dim=-1)
    log_pt = F.log_softmax(logits_t_ref, dim=-1)
    ce_ref = F.nll_loss(log_ps.reshape(-1, 96), ans, reduction="sum")
    kl_ref = F.kl_div(log_ps, log_pt, log_target=True, reduction="sum")
    assert abs(float(ce_c.item()) - float(ce_ref.item())) < 1e-5
    assert abs(float(kl_c.item()) - float(kl_ref.item())) < 1e-5
    (ce_ref + kl_ref).backward()
    assert float((h_stu.grad - h_stu_ref.grad).abs().max().item()) < 1e-5

    # 2. Frozen Stage 14B frontend + gradient checkpointing backward across token_only / prefix_latched / ungated
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    ckpt_p = tmp_path / "stage14b_full_mock.pt"
    torch.save(
        {
            "schema": "stage14b_frontend_checkpoint_v1",
            "ablation_mode": "full",
            "hidden_size": 320,
            "beta_init": 0.65,
            "frontend_state_dict": fe.state_dict(),
        },
        ckpt_p,
    )
    fe_loaded, info = load_stage14b_frontend_checkpoint(ckpt_p, freeze_all=True)
    assert info["frozen"] is True
    assert all(not p.requires_grad for p in fe_loaded.parameters())

    rng = np.random.default_rng(15111)
    iq = (rng.normal(0.0, 0.2, PAGE_SAMPLES) + 1j * rng.normal(0.0, 0.2, PAGE_SAMPLES)).astype(np.complex64)
    from research.stage14_open_signal.public_datasets import ModelVisibleIQPage

    real_pg = ModelVisibleIQPage(iq=iq, metadata=AcquisitionMetadata(sample_rate_hz=1e6, center_freq_hz=2.4e9))
    anc = generate_stage15_train_anchors(4, seed=151500)[0]
    ex_grd = generate_atomic_manifest(split="train", total_examples=7, seed=151900)[0]

    bb_ckpt = _MockTinyBackbone(tiny, use_ckpt=True)
    clean_p = format_qwen35_clean_prompt(tok, "Clean check", enable_thinking=False)
    assert "<|im_start|>assistant" in clean_p

    for arm in ("token_only", "prefix_latched", "ungated"):
        tiny.zero_grad(set_to_none=True)
        prep_g = prepare_stage15_grounded_tensors(
            ex_grd, fe_loaded, tok, tiny.get_input_embeddings(), device=torch.device("cpu"), embed_dtype=torch.float32
        )
        assert prep_g["inputs_embeds"].requires_grad is False
        st_g = compute_and_backward_stage15_example(
            model=tiny,
            text_backbone=bb_ckpt,
            lm_head=tiny.lm_head,
            arm=arm,  # type: ignore[arg-type]
            prep=prep_g,
            n_sup_window=prep_g["sup_tokens"],
            chunk_size=4,
            do_backward=True,
        )
        assert st_g["ce_sum"] > 0.0

        prep_a = prepare_stage15_anchor_tensors(
            anc,
            arm,  # type: ignore[arg-type]
            real_pg,
            fe_loaded,
            tok,
            tiny.get_input_embeddings(),
            device=torch.device("cpu"),
            embed_dtype=torch.float32,
        )
        st_a = compute_and_backward_stage15_example(
            model=tiny,
            text_backbone=bb_ckpt,
            lm_head=tiny.lm_head,
            arm=arm,  # type: ignore[arg-type]
            prep=prep_a,
            n_sup_window=prep_a["sup_tokens"],
            chunk_size=4,
            do_backward=True,
        )
        if arm == "ungated":
            assert st_a["kl_sum"] == 0.0
        else:
            assert st_a["kl_sum"] >= 0.0

        b_grads = [lora_parameters(tiny)[i].grad for i in range(1, len(lora_parameters(tiny)), 2)]
        assert any(g is not None and float(g.abs().max().item()) > 0.0 for g in b_grads)
        assert all(p.grad is None for p in fe_loaded.parameters())


def test_real_iq_train_pool_zero_leakage_pilot_gates_and_plotting(tmp_path: Path) -> None:
    cfg = load_stage15_config()
    assert cfg["schema"] == "stage15_pilot_config_v1"
    assert cfg["training"]["target_student_tokens"] == 250000
    assert cfg["training"]["grounded_student_tokens"] == 187500
    assert cfg["training"]["anchor_student_tokens"] == 62500

    # Reject Madrid ADS-B or dev/test assets in train pool
    with pytest.raises(ValueError, match="Madrid ADS-B"):
        build_train_real_iq_pool(["madrid_adsb_sigmf_data"], allow_remote_fetch=False)

    dev_camras = next(
        aid
        for aid, a in PUBLIC_RF_ASSETS.items()
        if aid.startswith("camras_satnogs_") and assign_parent_group_split(a.source_family, a.parent_group_id) == "dev"
    )
    with pytest.raises(ValueError, match="expected 'train'"):
        build_train_real_iq_pool([dev_camras], allow_remote_fetch=False)

    # Local synthetic ci16_le file under a train-split CAMRAS filename validates decoding + zero-overlap audit
    train_camras = "camras_satnogs_7883687"
    local_dir = tmp_path / "real_iq"
    local_dir.mkdir(parents=True, exist_ok=True)
    raw_i16 = np.zeros((PAGE_SAMPLES * 4, 2), dtype="<i2")
    raw_i16[:, 0] = 100
    (local_dir / PUBLIC_RF_ASSETS[train_camras].filename).write_bytes(raw_i16.tobytes())
    pages, audit = build_train_real_iq_pool(
        [train_camras],
        local_real_dir=local_dir,
        min_pages=4,
        allow_remote_fetch=False,
    )
    assert len(pages) == 4
    assert audit["zero_overlap_passed"] is True

    # Pilot gate pass / fail boundaries & plot_stage15_pilot_summary PNG
    rep_pass = {
        "schema": "stage15_pilot_report_v1",
        "gpu_name": "NVIDIA L4",
        "train_summary": {"post_train_clean_bypass_max_abs_diff": 0.0, "post_train_isometry_max_error": 1e-6},
        "ebq_fork_release_gate": {"passed": True, "total_distinct_pointers": 192},
        "c5_collision_admission": {"passed": True},
        "primary_families": {
            "amplitude_ordering": {"both_correct_acc": 0.72, "evidence_swap_acc": 0.50},
            "signed_frequency_offset": {"both_correct_acc": 0.74, "evidence_swap_acc": 0.12},
            "c5_relative_phase": {"both_correct_acc": 0.70, "evidence_swap_acc": 0.50},
        },
        "frozen_control_primary_families": {
            "amplitude_ordering": {"both_correct_acc": 0.02},
            "signed_frequency_offset": {"both_correct_acc": 0.00},
            "c5_relative_phase": {"both_correct_acc": 0.00},
        },
        "ebq_readout_check": {
            "native_write_native_read_both_acc": 0.02,
            "adapted_write_native_read_both_acc": 0.10,
            "adapted_write_adapted_read_both_acc": 0.72,
            "write_gain": 0.08,
            "readout_gain": 0.62,
        },
        "train_history": [
            {"tokens": 4096, "grounded_ce": 0.9, "anchor_ce": 0.7, "anchor_kl": 0.2},
            {"tokens": 8192, "grounded_ce": 0.6, "anchor_ce": 0.6, "anchor_kl": 0.1},
        ],
        "throughput_and_phase_b_projection": {
            "pilot_total_gpu_hr": 1.35,
            "projected_phase_b_train_hr": 3.2,
            "projected_phase_b_eval_and_retention_hr": 9.1,
            "projected_phase_b_total_hr": 12.3,
            "fits_15h_stage15_cap": True,
        },
    }
    assert evaluate_pilot_gates(rep_pass, cfg)["pilot_status"] == "PILOT_PASSED"
    rep_fail = copy.deepcopy(rep_pass)
    rep_fail["primary_families"]["c5_relative_phase"]["evidence_swap_acc"] = 0.60  # lead 0.10 < 0.15
    g_fail = evaluate_pilot_gates(rep_fail, cfg)
    assert g_fail["pilot_status"] == "PILOT_FAILED"
    assert "family_c5_relative_phase" in g_fail["failed_gates"]

    rep_pass["pilot_gate_evaluation"] = evaluate_pilot_gates(rep_pass, cfg)
    md = render_stage15_pilot_markdown(rep_pass)
    assert "PILOT_PASSED" in md

    p1 = plot_stage15_pilot_summary(rep_pass, tmp_path / "pilot.png")
    p2 = plot_stage15_summary(rep_pass, tmp_path / "dispatch.png")
    for png in (p1, p2):
        assert png.is_file() and png.read_bytes()[:8] == b"\x89PNG\r\n\x1a\n"

    # Hygiene check on new M3A files & whole repo
    s14_dir = Path(__file__).resolve().parents[1]
    for rel in (
        "gated_lora.py",
        "stage15_train.py",
        "launch_colab_stage15.py",
        "configs/stage15_pilot.json",
        "tests/test_stage15_pilot.py",
    ):
        assert check_hygiene(s14_dir / rel)["hygiene_hits"] == 0
    hyg = audit_repo_hygiene_and_immutability()
    assert hyg["passed"] is True and hyg["hygiene_hits"] == 0


def test_stage15_lora_checkpoint_resume_roundtrip(tmp_path: Path) -> None:
    from research.stage14_open_signal.gated_lora import TinyHybridQwen35, inject_gated_lora_qwen35
    from research.stage14_open_signal.stage15_train import load_stage15_lora_checkpoint

    tiny = TinyHybridQwen35(vocab_size=64, hidden_size=64, intermediate_size=128, num_layers=2)
    inject_gated_lora_qwen35(tiny, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
    with torch.no_grad():
        for name, p in tiny.named_parameters():
            if name.endswith(".lora_B"):
                p.fill_(0.05)

    lora_sd = {k: v.detach().cpu().clone() for k, v in tiny.state_dict().items() if k.endswith(".lora_A") or k.endswith(".lora_B")}
    ckpt_p = tmp_path / "stage15_pilot_prefix_latched_s15001_final.pt"
    torch.save(
        {
            "schema": "stage15_lora_checkpoint_v1",
            "arm": "prefix_latched",
            "seed": 15001,
            "lora_state_dict": lora_sd,
            "token_accounting": {"total_nonpad_tokens": 250000, "total_supervised_tokens": 12000},
            "history": [{"update": 1, "tokens": 250000, "sup_tokens": 12000, "conversations": 100, "loss": 0.4}],
        },
        ckpt_p,
    )

    tiny2 = TinyHybridQwen35(vocab_size=64, hidden_size=64, intermediate_size=128, num_layers=2)
    inject_gated_lora_qwen35(tiny2, rank=4, alpha=4.0, dropout=0.0, freeze_base=True)
    meta = load_stage15_lora_checkpoint(
        tiny2,
        ckpt_p,
        expected_arm="prefix_latched",
        expected_seed=15001,
        device=torch.device("cpu"),
    )
    assert meta["checkpoint_filename"] == ckpt_p.name
    for k, v in lora_sd.items():
        assert torch.equal(tiny2.state_dict()[k], v)

    with pytest.raises(ValueError, match="Checkpoint mismatch"):
        load_stage15_lora_checkpoint(
            tiny2,
            ckpt_p,
            expected_arm="frozen",
            expected_seed=15001,
            device=torch.device("cpu"),
        )
