"""CPU Unit Tests ($0 GPU) for Phase 1.5 (Option B(i)) Frozen-Host S/P/A Diagnostic."""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import numpy as np  # noqa: E402
import json  # noqa: E402
import subprocess  # noqa: E402
import sys  # noqa: E402
from pathlib import Path  # noqa: E402
from types import SimpleNamespace  # noqa: E402
import pytest  # noqa: E402
import torch  # noqa: E402

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage14_open_signal import launch_modal_phase1_5 as launcher_p15  # noqa: E402
from research.stage14_open_signal import phase1_5_host_spa as p15  # noqa: E402
from research.stage14_open_signal.gated_lora import TinyHybridQwen35  # noqa: E402
from research.stage14_open_signal.iq_frontend import PAGE_SAMPLES, ReversibleIQFrontend, TOTAL_PAGE_TOKENS  # noqa: E402
from research.stage14_open_signal.stage14b_align import format_qwen35_signal_prompt  # noqa: E402


# ---------------------------------------------------------------------------
# Deterministic CPU Mock Tokenizer (supports return_offsets_mapping + BPE merge)
# & _MockTinyBackbone wrapping TinyHybridQwen35
# ---------------------------------------------------------------------------


class _DeterministicWordPieceMockTokenizer:
    """Deterministic CPU tokenizer supporting apply_chat_template, decode, and return_offsets_mapping.

    Optionally merges specified 2-char/3-char BPE sequences (e.g., '":', ':-', 'Hz"')
    to test ambiguous span detection and round-trip length equalization under real BPE merges.
    """

    eos_token_id = 2
    pad_token_id = 0

    def __init__(self, *, merge_digraphs: tuple[str, ...] = (":-", 'Hz"', '":')) -> None:
        self.merge_digraphs = tuple(merge_digraphs)
        self._special_tokens = (
            "<|im_start|>",
            "<|im_end|>",
            "<think>",
            "</think>",
        )
        self._vocab: dict[str, int] = {"<pad>": 0, "<unk>": 1, "<eos>": 2}
        self._inv_vocab: dict[int, str] = {0: "<pad>", 1: "<unk>", 2: "<eos>"}
        self._next_id = 10
        for sp in self._special_tokens:
            self._register(sp)
        for mg in self.merge_digraphs:
            self._register(mg)

    def _register(self, tok: str) -> int:
        if tok not in self._vocab:
            tid = self._next_id
            self._next_id += 1
            self._vocab[tok] = tid
            self._inv_vocab[tid] = tok
        return self._vocab[tok]

    def apply_chat_template(
        self,
        msgs,
        tokenize: bool = False,
        add_generation_prompt: bool = True,
        enable_thinking: bool = False,
    ) -> str:
        think = "" if enable_thinking else "<think>\n\n</think>\n\n"
        return f"<|im_start|>user\n{msgs[0]['content']}<|im_end|>\n<|im_start|>assistant\n{think}"

    def _encode_with_offsets(self, text: str) -> tuple[list[int], list[tuple[int, int]]]:
        ids: list[int] = []
        offsets: list[tuple[int, int]] = []
        i = 0
        n = len(text)
        while i < n:
            matched_sp = None
            for sp in self._special_tokens:
                if text.startswith(sp, i):
                    matched_sp = sp
                    break
            if matched_sp is not None:
                tid = self._register(matched_sp)
                ids.append(tid)
                offsets.append((i, i + len(matched_sp)))
                i += len(matched_sp)
                continue

            matched_mg = None
            for mg in self.merge_digraphs:
                if text.startswith(mg, i):
                    matched_mg = mg
                    break
            if matched_mg is not None:
                tid = self._register(matched_mg)
                ids.append(tid)
                offsets.append((i, i + len(matched_mg)))
                i += len(matched_mg)
                continue

            # Group contiguous ASCII letters (keeps words compact for fast CPU tests)
            if text[i].isalpha():
                j = i + 1
                while j < n and text[j].isalpha():
                    # Stop before any digraph merge
                    if any(text.startswith(mg, j) for mg in self.merge_digraphs):
                        break
                    j += 1
                piece = text[i:j]
                tid = self._register(piece)
                ids.append(tid)
                offsets.append((i, j))
                i = j
                continue

            piece = text[i : i + 1]
            tid = self._register(piece)
            ids.append(tid)
            offsets.append((i, i + 1))
            i += 1
        return ids, offsets

    def __call__(
        self,
        text: str,
        add_special_tokens: bool = False,
        return_offsets_mapping: bool = False,
    ) -> dict[str, Any]:
        ids, offsets = self._encode_with_offsets(text)
        # Keep token IDs within TinyHybridQwen35 vocab bounds via deterministic folding when needed
        # while keeping distinct tokens distinct inside tests
        out: dict[str, Any] = {"input_ids": ids}
        if return_offsets_mapping:
            out["offset_mapping"] = offsets
        return out

    def decode(self, ids: list[int], skip_special_tokens: bool = True) -> str:
        parts: list[str] = []
        for x in ids:
            if skip_special_tokens and x in (0, 1, 2):
                continue
            parts.append(self._inv_vocab.get(int(x), ""))
        return "".join(parts)


class _TinyVocabTokenizer(_DeterministicWordPieceMockTokenizer):
    """Wraps _DeterministicWordPieceMockTokenizer with fixed vocab_size <= 512 for TinyHybridQwen35."""

    def __init__(self, vocab_size: int = 512) -> None:
        self.vocab_size = int(vocab_size)
        super().__init__(merge_digraphs=(":-", " -", " +", 'Hz"'))

    def _register(self, tok: str) -> int:
        if tok not in self._vocab:
            if self._next_id < self.vocab_size:
                tid = self._next_id
                self._next_id += 1
            else:
                tid = 10 + (sum((i + 1) * ord(c) for i, c in enumerate(tok)) % (self.vocab_size - 12))
            self._vocab[tok] = tid
            self._inv_vocab.setdefault(tid, tok)
        return self._vocab[tok]


class _MockTinyBackbone(torch.nn.Module):
    """Wrap TinyHybridQwen35 exposing last_hidden_state + past_key_values contract."""

    def __init__(self, tiny: TinyHybridQwen35) -> None:
        super().__init__()
        self.tiny = tiny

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
            h, nst = layer(h, past_layer_state=pst)
            if use_cache:
                new_cache.append(nst)
        h = self.tiny.model.language_model.norm(h)
        return {"last_hidden_state": h, "past_key_values": new_cache if use_cache else None}


class _PositionAwareMockTinyBackbone(torch.nn.Module):
    """Position- and attention_mask-sensitive wrapper around TinyHybridQwen35 for falsifiable parity tests."""

    def __init__(self, tiny: TinyHybridQwen35) -> None:
        super().__init__()
        self.tiny = tiny

    def forward(
        self,
        *,
        inputs_embeds: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        past_key_values: Any = None,
        use_cache: bool = True,
    ) -> dict[str, Any]:
        seq_len = int(inputs_embeds.shape[1])
        past_len = 0
        if past_key_values is not None and len(past_key_values) > 0:
            # Find Full-Attn layer (idx 3) KV sequence length
            for idx, layer in enumerate(self.tiny.model.language_model.layers):
                if getattr(layer, "is_full_attn", False):
                    past_len = int(past_key_values[idx][0].shape[2])
                    break
        if attention_mask is not None:
            exp_total = past_len + seq_len
            if tuple(attention_mask.shape) != (int(inputs_embeds.shape[0]), exp_total):
                raise ValueError(f"attention_mask shape {tuple(attention_mask.shape)} != ({inputs_embeds.shape[0]}, {exp_total})")
            if not bool((attention_mask == 1).all().item()):
                raise ValueError("attention_mask contains non-1 entries in unpadded B=1 path")

        h = inputs_embeds
        if position_ids is not None:
            pos = position_ids.to(device=h.device, dtype=h.dtype)
            # Apply deterministic rotary pair rotation keyed by position_ids
            d_half = int(h.shape[-1]) // 2
            freq = torch.arange(1, d_half + 1, device=h.device, dtype=h.dtype) * 0.05
            ang = pos.unsqueeze(-1) * freq.view(1, 1, d_half)
            cos_a, sin_a = torch.cos(ang), torch.sin(ang)
            x_even = h[..., 0::2]
            x_odd = h[..., 1::2]
            h = torch.stack([x_even * cos_a - x_odd * sin_a, x_even * sin_a + x_odd * cos_a], dim=-1).reshape_as(h)

        new_cache: list[Any] = []
        for idx, layer in enumerate(self.tiny.model.language_model.layers):
            pst = None if past_key_values is None else past_key_values[idx]
            h, nst = layer(h, past_layer_state=pst)
            if use_cache:
                new_cache.append(nst)
        h = self.tiny.model.language_model.norm(h)
        return {"last_hidden_state": h, "past_key_values": new_cache if use_cache else None}


class _MockDynFullAttnLayer:
    def __init__(self) -> None:
        self.keys: torch.Tensor | None = None
        self.values: torch.Tensor | None = None


class _MockDynDeltaLayer:
    def __init__(self) -> None:
        self.conv_states: dict[int, torch.Tensor | None] = {0: None}
        self.recurrent_states: dict[int, torch.Tensor | None] = {0: None}
        self.has_previous_state: dict[int, bool] = {0: False}
        self.record_past: bool = False
        self.conv_kernel_size: dict[int, int | None] = {0: None}

    def update_conv_state(
        self, state: torch.Tensor, state_idx: int = 0, conv_kernel_size: int | None = None
    ) -> torch.Tensor:
        s_idx = int(state_idx)
        self.conv_states[s_idx] = state
        self.has_previous_state[s_idx] = True
        if conv_kernel_size is not None:
            self.conv_kernel_size[s_idx] = int(conv_kernel_size)
        elif self.conv_kernel_size.get(s_idx) is None:
            self.conv_kernel_size[s_idx] = int(state.shape[-1])
        return state

    def update_recurrent_state(self, state: torch.Tensor, state_idx: int = 0) -> torch.Tensor:
        s_idx = int(state_idx)
        self.recurrent_states[s_idx] = state
        self.has_previous_state[s_idx] = True
        return state


class _MockDynamicCache:
    """Faithful DynamicCache-layout mock compatible with clone_session_cache and extract_full_cache_snapshot."""

    def __init__(self, *, config: Any, offloading: bool = False) -> None:
        self.config = config
        self.offloading = bool(offloading)
        lt = list(getattr(config, "layer_types", ()))
        self.layers: list[Any] = [
            _MockDynFullAttnLayer() if t == "full_attention" else _MockDynDeltaLayer()
            for t in lt
        ]

    def update(self, k: torch.Tensor, v: torch.Tensor, layer_idx: int) -> tuple[torch.Tensor, torch.Tensor]:
        ly = self.layers[int(layer_idx)]
        if ly.keys is None:
            ly.keys = k
            ly.values = v
        else:
            ly.keys = torch.cat([ly.keys, k], dim=2)
            ly.values = torch.cat([ly.values, v], dim=2)
        return ly.keys, ly.values

    def get_seq_length(self, layer_idx: int | None = None) -> int:
        if layer_idx is not None:
            ly = self.layers[int(layer_idx)]
            return int(ly.keys.shape[2]) if getattr(ly, "keys", None) is not None else 0
        for ly in self.layers:
            if getattr(ly, "keys", None) is not None:
                return int(ly.keys.shape[2])
        return 0


class _MockLayerCallProxy(torch.nn.Module):
    """Wraps TinyHybrid layer to observe cache_position/position_ids/attention_mask/causal_mask via pre-hooks."""

    def __init__(self, inner: torch.nn.Module) -> None:
        super().__init__()
        self.inner = inner
        self.is_full_attn = bool(getattr(inner, "is_full_attn", False))

    def forward(
        self,
        hidden_states: torch.Tensor,
        *,
        past_layer_state: Any = None,
        cache_position: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        attention_mask: torch.Tensor | None = None,
        causal_mask: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, Any]:
        return self.inner(hidden_states, past_layer_state=past_layer_state)


class _StatefulDynamicCacheBackbone(_PositionAwareMockTinyBackbone):
    """Position-aware TinyHybridQwen35 wrapper storing state in _MockDynamicCache and propagating cache_position."""

    def __init__(self, tiny: TinyHybridQwen35) -> None:
        super().__init__(tiny)
        self.layers = torch.nn.ModuleList([_MockLayerCallProxy(ly) for ly in tiny.model.language_model.layers])
        self.norm = tiny.model.language_model.norm
        self.text_config = SimpleNamespace(
            num_hidden_layers=len(tiny.model.language_model.layers),
            layer_types=[
                ("full_attention" if getattr(ly, "is_full_attn", False) else "linear_attention")
                for ly in tiny.model.language_model.layers
            ],
            cache_class=_MockDynamicCache,
        )

    def forward(
        self,
        *,
        inputs_embeds: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        cache: _MockDynamicCache | None = None,
        use_cache: bool = True,
        cache_position: torch.Tensor | None = None,
    ) -> dict[str, Any]:
        seq_len = int(inputs_embeds.shape[1])
        past_len = int(cache.get_seq_length()) if (cache is not None) else 0
        if attention_mask is not None:
            exp_total = past_len + seq_len
            if tuple(attention_mask.shape) != (int(inputs_embeds.shape[0]), exp_total):
                raise ValueError(f"attention_mask shape {tuple(attention_mask.shape)} != ({inputs_embeds.shape[0]}, {exp_total})")

        h = inputs_embeds
        cp = (
            cache_position
            if cache_position is not None
            else torch.arange(past_len, past_len + seq_len, dtype=torch.int64, device=h.device)
        )
        layer_pos = position_ids if position_ids is not None else cp.unsqueeze(0)
        if position_ids is not None:
            pos = position_ids.to(device=h.device, dtype=h.dtype)
            d_half = int(h.shape[-1]) // 2
            freq = torch.arange(1, d_half + 1, device=h.device, dtype=h.dtype) * 0.05
            ang = pos.unsqueeze(-1) * freq.view(1, 1, d_half)
            cos_a, sin_a = torch.cos(ang), torch.sin(ang)
            h = torch.stack([h[..., 0::2] * cos_a - h[..., 1::2] * sin_a, h[..., 0::2] * sin_a + h[..., 1::2] * cos_a], dim=-1).reshape_as(h)

        out_cache = cache
        if use_cache and out_cache is None:
            out_cache = _MockDynamicCache(config=self.text_config, offloading=False)

        cm_fa = (
            torch.ones((1, 1, seq_len, past_len + seq_len), dtype=torch.bool, device=h.device)
            if (past_len > 0 and seq_len > 1)
            else None
        )
        for idx, layer in enumerate(self.layers):
            if getattr(layer, "is_full_attn", False):
                c_ly = out_cache.layers[idx] if out_cache is not None else None
                pst = (c_ly.keys, c_ly.values) if (c_ly is not None and c_ly.keys is not None) else None
                h, (k_full, v_full) = layer(
                    h,
                    past_layer_state=pst,
                    cache_position=cp,
                    position_ids=layer_pos,
                    attention_mask=attention_mask,
                    causal_mask=cm_fa,
                )
                if use_cache and out_cache is not None:
                    # layer returns concatenated (k_full, v_full); store directly as fresh tensors
                    out_cache.layers[idx].keys = k_full
                    out_cache.layers[idx].values = v_full
            else:
                c_ly = out_cache.layers[idx] if out_cache is not None else None
                pst = (
                    (c_ly.conv_states[0], c_ly.recurrent_states[0])
                    if (
                        c_ly is not None
                        and c_ly.conv_states.get(0) is not None
                        and c_ly.recurrent_states.get(0) is not None
                    )
                    else None
                )
                h, (new_conv, new_rec) = layer(
                    h,
                    past_layer_state=pst,
                    cache_position=cp,
                    position_ids=layer_pos,
                    attention_mask=attention_mask,
                    causal_mask=None,
                )
                if use_cache and out_cache is not None:
                    out_cache.layers[idx].update_conv_state(new_conv, state_idx=0, conv_kernel_size=4)
                    out_cache.layers[idx].update_recurrent_state(new_rec, state_idx=0)
        h = self.norm(h)
        return {"last_hidden_state": h, "cache": out_cache if use_cache else None}


# ---------------------------------------------------------------------------
# Test 1: 16-Split Disjointness, Stratification, Unchanged Fact, Negative & Amp Controls
# ---------------------------------------------------------------------------


def test_16_split_disjointness_and_panel_contracts() -> None:
    dev_p = p15.generate_phase1_5_frequency_suite("phase1_5_dev")
    sealed_p = p15.generate_phase1_5_frequency_suite("phase1_5_sealed")
    assert len(dev_p.pairs) == 16
    assert len(sealed_p.pairs) == 32

    audit = p15.verify_phase1_5_16_split_disjointness(dev_panel=dev_p, sealed_panel=sealed_p)
    assert audit["namespace_pools_disjoint"] is True
    assert audit["total_splits"] == 16
    assert audit["multi_split_audit"]["passed"] is True
    assert audit["passed"] is True

    # Verify 50/50 template & frequency pair stratification + |nu0 - nu1| > 2/64 + RMS/support match
    for panel, exp_n in ((dev_p, 16), (sealed_p, 32)):
        orig_cnt = sum(1 for p in panel.pairs if p.template_family == "orig")
        fresh_cnt = sum(1 for p in panel.pairs if p.template_family == "fresh")
        same_cnt = sum(1 for p in panel.pairs if p.freq_pair_type == "same_sign")
        cross_cnt = sum(1 for p in panel.pairs if p.freq_pair_type == "cross_sign")
        assert orig_cnt == exp_n // 2
        assert fresh_cnt == exp_n // 2
        assert same_cnt == exp_n // 2
        assert cross_cnt == exp_n // 2

        for p in panel.pairs:
            nu0, nu1 = float(p.member_0.target_value), float(p.member_1.target_value)
            if p.freq_pair_type == "same_sign":
                assert (nu0 > 0) == (nu1 > 0)
                assert abs(nu0 - nu1) > (2.0 / 64.0)
            else:
                assert abs(nu0 + nu1) < 1e-12
            assert p.local_update_claim is True
            assert p.donor_rms_rel_diff <= 0.02
            assert p.member_0.n_valid == p.member_1.n_valid
            assert p.same_truth_donor_0.parent_group_id != p.member_0.parent_group_id
            assert p.member_0.unchanged_required_slots == ("active_samples",)
            assert "Given measured" in p.member_0.text_only_oracle_prompt

    # Optional secondary amplitude_ordering: query-blind S + matched C(q) slots 15..18 + route_swap flip
    dev_amp = p15.generate_phase1_5_amplitude_suite("phase1_5_dev")
    sealed_amp = p15.generate_phase1_5_amplitude_suite("phase1_5_sealed")
    assert len(dev_amp.pairs) == 8
    assert len(sealed_amp.pairs) == 16
    fe_cpu = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    route_res = p15.verify_amplitude_route_swap(sealed_amp, fe_cpu, dev_amp_panel=dev_amp)
    assert route_res["ready_for_b1_secondary_control"] is True
    assert route_res["matched_routing_required"] is True
    assert route_res["slots_used"] == [15, 16, 17, 18]
    assert route_res["matched_routing_pair_acc"] >= 0.75
    assert route_res["route_swap_flip_rate"] >= 0.75


# ---------------------------------------------------------------------------
# Test 2: TinyHybridQwen35 B=1 Root Isolation, Disjoint Storages & Exact 0.0 Fork Parity
# ---------------------------------------------------------------------------


def test_tiny_hybrid_root_isolation_kv_bit_identity_and_exact_fork_parity() -> None:
    torch.manual_seed(1741)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    lm_head = tiny.lm_head
    embed = tiny.get_input_embeddings()

    root_toks = torch.randint(10, 500, (1, 4 + TOTAL_PAGE_TOKENS))
    root_emb = embed(root_toks)
    root_smask = torch.zeros((1, 4 + TOTAL_PAGE_TOKENS), dtype=torch.bool)
    root_smask[:, 4:] = True

    suf_emb = embed(torch.randint(10, 500, (1, 18)))
    lcp_emb = embed(torch.randint(10, 500, (1, 5)))

    par = p15.verify_fork_vs_unforked_parity(
        text_backbone=tb,
        lm_head=lm_head,
        root_embeds=root_emb,
        root_signal_mask=root_smask,
        suffix_embeds=suf_emb,
        lcp_embeds=lcp_emb,
        gate_mode="frozen",
    )
    assert par["ptrs_disjoint"] is True
    assert par["storages_disjoint"] is True
    assert par["root_invariant"] is True
    assert par["hidden_max_abs_diff"] <= 1e-5
    assert par["logits_max_abs_diff"] <= 1e-5

    # Exact 0.0 mathematical parity in FP64 on TinyHybridQwen35
    tiny64 = tiny.double()
    tb64 = _MockTinyBackbone(tiny64).eval()
    par64 = p15.verify_fork_vs_unforked_parity(
        text_backbone=tb64,
        lm_head=tiny64.lm_head,
        root_embeds=root_emb.double(),
        root_signal_mask=root_smask,
        suffix_embeds=suf_emb.double(),
        lcp_embeds=lcp_emb.double(),
        gate_mode="frozen",
    )
    assert par64["hidden_max_abs_diff"] == 0.0
    assert par64["logits_max_abs_diff"] == 0.0
    tiny.float()

    # Also verify old signal Full-Attn KV slots remain bit-identical across S -> P -> A
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    dev_p = p15.generate_phase1_5_frequency_suite("phase1_5_dev", num_pairs=4)
    m0 = dev_p.pairs[0].member_0
    pre_ids = torch.randint(10, 500, (1, 4))
    sess_s, _ = p15.prefill_question_free_root(
        text_backbone=tb, frontend=fe, embed_layer=embed, pre_ids=pre_ids,
        iq_waveform=m0.waveform, metadata=m0.metadata, device=torch.device("cpu"),
        embed_dtype=torch.float32, gate_mode="frozen",
    )
    snap_s = p15.extract_old_signal_kv_snapshot(sess_s.past_key_values, full_attn_layers=sess_s.full_attn_layers, sig_start=4, sig_end=4 + TOTAL_PAGE_TOKENS)
    fk_p = sess_s.fork()
    _ = fk_p.advance_continuation(tb, suf_emb, signal_token_mask=None, gate_mode_override="frozen")
    snap_p = p15.extract_old_signal_kv_snapshot(fk_p.past_key_values, full_attn_layers=fk_p.full_attn_layers, sig_start=4, sig_end=4 + TOTAL_PAGE_TOKENS)
    fk_a = fk_p.fork()
    _ = fk_a.advance_continuation(tb, lcp_emb, signal_token_mask=None, gate_mode_override="frozen")
    snap_a = p15.extract_old_signal_kv_snapshot(fk_a.past_key_values, full_attn_layers=fk_a.full_attn_layers, sig_start=4, sig_end=4 + TOTAL_PAGE_TOKENS)

    assert p15.check_old_signal_kv_bit_identical(snap_s, snap_p) is True
    assert p15.check_old_signal_kv_bit_identical(snap_s, snap_a) is True


# ---------------------------------------------------------------------------
# Test 3: F / C / N / Null Equal Token Length & Role-End Round-Trip Verification
# ---------------------------------------------------------------------------


def test_fcn_null_exact_token_length_and_role_end_round_trip() -> None:
    tok = _DeterministicWordPieceMockTokenizer(merge_digraphs=(":-", 'Hz"', '":', " ."))
    dev_p = p15.generate_phase1_5_frequency_suite("phase1_5_dev", num_pairs=4)
    for pair in dev_p.pairs:
        for mem in (pair.member_0, pair.member_1):
            res = p15.build_fcn_null_suffixes(tok, prompt_F=mem.prompt_F, prompt_C=mem.prompt_C)
            assert res["equal_length_verified"] is True
            assert res["role_end_aligned"] is True
            assert res["len_C"] < res["len_F"]
            assert res["len_N"] == res["len_F"]
            assert res["len_Null"] == res["len_F"]
            tail_len = res["tail_len"]
            assert res["ids_N"][-tail_len:] == res["ids_F"][-tail_len:]
            assert res["ids_Null"][-tail_len:] == res["ids_F"][-tail_len:]

            # Explicit round-trip decode -> encode parity
            rt_n = tok(tok.decode(res["ids_N"], skip_special_tokens=False), add_special_tokens=False)["input_ids"]
            assert rt_n == res["ids_N"]


# ---------------------------------------------------------------------------
# Test 4: 4-Span + Ambiguous CE Identity & Physical-Value First-Div Non-Conflation
# ---------------------------------------------------------------------------


def test_4span_ce_identity_and_first_div_vs_both_pos_non_conflation() -> None:
    tok = _DeterministicWordPieceMockTokenizer(merge_digraphs=(":-", 'Hz"'))
    gold_neg = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":-1250,"unit":"Hz"}],"evidence":[[0,2816]]}'
    gold_pos = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":1250,"unit":"Hz"}],"evidence":[[0,2816]]}'

    sp_neg = p15.map_answer_tokens_to_4spans(tok, gold_neg, include_eos=True)
    sp_pos = p15.map_answer_tokens_to_4spans(tok, gold_pos, include_eos=True)

    # Merged ':-' crosses template (':') and physical_value ('-') -> MUST be tagged 'ambiguous', never 'template'!
    assert "ambiguous" in sp_neg["span_labels"]
    assert "physical_value" in sp_neg["span_labels"]
    assert "unit" in sp_neg["span_labels"] or "ambiguous" in sp_neg["span_labels"]
    assert "evidence" in sp_neg["span_labels"]
    assert sp_neg["span_labels"][-1] == "template"  # EOS assigned explicitly to template

    torch.manual_seed(42)
    lm_head = torch.nn.Linear(64, 512, bias=False)
    pred_h = torch.randn(1, len(sp_neg["token_ids"]), 64)
    ce_res = p15.compute_4span_ce_breakdown(lm_head, pred_h, sp_neg["token_ids"], sp_neg["span_labels"], chunk_size=7)
    assert sum(ce_res["counts"].values()) == len(sp_neg["token_ids"])
    assert abs(sum(ce_res["ce_sums"].values()) - ce_res["total_ce_sum"]) < 1e-4

    # Construct an explicit counterexample where full-answer both_pos != physical_value first_div dual-win
    # AND where non-physical first divergence (unit mismatch) sets is_physical_first_div=False
    tiny_tok = _TinyVocabTokenizer(vocab_size=512)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()

    dev_p = p15.generate_phase1_5_frequency_suite("phase1_5_dev", num_pairs=4)
    pair = dev_p.pairs[0]
    pre_ids = torch.randint(10, 500, (1, 4))
    r0, _ = p15.prefill_question_free_root(
        text_backbone=tb, frontend=fe, embed_layer=tiny.get_input_embeddings(), pre_ids=pre_ids,
        iq_waveform=pair.member_0.waveform, metadata=pair.member_0.metadata, device=torch.device("cpu"), embed_dtype=torch.float32,
    )
    r1, _ = p15.prefill_question_free_root(
        text_backbone=tb, frontend=fe, embed_layer=tiny.get_input_embeddings(), pre_ids=pre_ids,
        iq_waveform=pair.member_1.waveform, metadata=pair.member_1.metadata, device=torch.device("cpu"), embed_dtype=torch.float32,
    )
    suf_e = tiny.get_input_embeddings()(torch.randint(10, 500, (1, 8)))
    hp0 = r0.advance_continuation(tb, suf_e)
    hp1 = r1.advance_continuation(tb, suf_e)

    # First-div on unit instead of physical_value (artificial mismatched-unit JSON)
    bad_g0 = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":100,"unit":"Hz"}],"evidence":[[0,2816]]}'
    bad_g1 = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":100,"unit":"kHz"}],"evidence":[[0,2816]]}'
    res_bad = p15.score_boundary_a_first_div_and_value_span(
        session_p_0=r0, h_p_0=hp0, session_p_1=r1, h_p_1=hp1,
        text_backbone=tb, lm_head=tiny.lm_head, embed_layer=tiny.get_input_embeddings(),
        tokenizer=tiny_tok, gold_json_0=bad_g0, gold_json_1=bad_g1,
    )
    assert res_bad["is_physical_first_div"] is False
    assert res_bad["dual_win_first_div"] is False

    # Construct an explicit counterexample where first-div physical token loses (m_A < 0 -> dual_win_first_div=False)
    # while later suffix tokens inflate full_ll_margin > 0 (full_ll_both_pos=True), proving non-conflation!
    g_a = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":12,"unit":"Hz"}],"evidence":[[0,2816]]}'
    g_b = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":34,"unit":"Hz"}],"evidence":[[0,2816]]}'
    tok_a_div = tiny_tok(g_a, add_special_tokens=False)["input_ids"]
    tok_b_div = tiny_tok(g_b, add_special_tokens=False)["input_ids"]
    lcp_ab = 0
    while tok_a_div[lcp_ab] == tok_b_div[lcp_ab]:
        lcp_ab += 1
    id_1, id_2 = tok_a_div[lcp_ab], tok_b_div[lcp_ab]
    id_3, id_4 = tok_a_div[lcp_ab + 1], tok_b_div[lcp_ab + 1]
    assert len({id_1, id_2, id_3, id_4}) == 4

    class _DivergingLMHead(torch.nn.Module):
        def forward(self, h: torch.Tensor) -> torch.Tensor:
            # Determine member from first feature sign (+ vs -)
            sgn = 1.0 if float(h[0, 0, 0].item()) >= 0.0 else -1.0
            logits = torch.zeros((h.shape[0], h.shape[1], 512), dtype=torch.float32)
            # At boundary A (h len 1), give negative margin on id_1 vs id_2; at suffix tokens, give large positive margin on id_3 vs id_4!
            if sgn > 0:
                logits[:, :, id_1] = -1.0
                logits[:, :, id_2] = 1.0
                logits[:, :, id_3] = 8.0
                logits[:, :, id_4] = -8.0
            else:
                logits[:, :, id_2] = -1.0
                logits[:, :, id_1] = 1.0
                logits[:, :, id_4] = 8.0
                logits[:, :, id_3] = -8.0
            return logits

    class _SignBackbone(torch.nn.Module):
        def __init__(self, sgn: float) -> None:
            super().__init__()
            self.sgn = sgn

        def forward(self, *, inputs_embeds, attention_mask=None, position_ids=None, past_key_values=None, use_cache=True):
            h = torch.full((1, inputs_embeds.shape[1], 320), self.sgn, dtype=torch.float32)
            return {"last_hidden_state": h, "past_key_values": [(torch.zeros(1, 1), torch.zeros(1, 1))] * 4}

    res_div = p15.score_boundary_a_first_div_and_value_span(
        session_p_0=r0, h_p_0=torch.ones(1, 1, 320), session_p_1=r1, h_p_1=-torch.ones(1, 1, 320),
        text_backbone=_SignBackbone(1.0), lm_head=_DivergingLMHead(), embed_layer=tiny.get_input_embeddings(),
        tokenizer=tiny_tok, gold_json_0=g_a, gold_json_1=g_b,
    )
    # Wait: _SignBackbone(1.0) runs for both sessions here, so check m_A < 0 directly AND full_ll_margin_0 > 0!
    assert res_div["is_physical_first_div"] is True
    assert res_div["m_A"] < 0.0
    assert res_div["dual_win_first_div"] is False
    assert res_div["full_ll_margin_0"] > 0.0


def test_end_to_end_evaluate_pair_on_mock_hybrid_host() -> None:
    torch.manual_seed(1742)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    tok = _TinyVocabTokenizer(vocab_size=512)

    dev_p = p15.generate_phase1_5_frequency_suite("phase1_5_dev", num_pairs=4)
    recs = [
        p15._evaluate_pair_on_host(
            pair=pair,
            text_backbone=tb,
            lm_head=tiny.lm_head,
            embed_layer=tiny.get_input_embeddings(),
            frontend=fe,
            tokenizer=tok,
            text_config=None,
            device=torch.device("cpu"),
            embed_dtype=torch.float32,
            gate_mode="frozen",
            run_greedy=True,
            max_greedy_tokens=6,
            amp_routing_mode="none",
        )
        for pair in dev_p.pairs[:2]
    ]
    assert len(recs) == 2
    for r in recs:
        assert r["kv_bit_identical_across_S_P_A"] is True
        assert r["self_donor_max_drift"] <= 1e-5
        assert r["fcn_audit"]["equal_length_verified"] is True
        assert r["fcn_audit"]["role_end_aligned"] is True
    probe = p15.fit_per_space_probe_directions(recs, suffix_cond="F")
    rt = p15.evaluate_per_space_rt(recs, probe)
    dsum = p15.aggregate_donor_and_control_metrics(recs)
    assert dsum["n_pairs"] == 2
    assert set(rt.keys()) == set(p15.PHASE1_5_STATE_SPACES)


# ---------------------------------------------------------------------------
# Test 5: Space-Separated R_t Filtering, Self-Donor, Stratified donor_repro & P/R/U (000..111)
# ---------------------------------------------------------------------------


def test_space_separated_rt_filtering_donor_repro_and_all_8_pru_outcomes() -> None:
    # Synthetic state records where pair 0 has near-zero S denom (must be excluded from R_t!)
    def _make_rec(dz_s: float, dz_p: float, dz_a: float, orth_sign: float = 0.0) -> dict[str, Any]:
        def _vec(val: float, dim: int) -> torch.Tensor:
            v = torch.zeros(dim, dtype=torch.float32)
            v[0] = val
            v[1] = 0.25 * orth_sign  # orthogonal component (zero-mean across dev)
            return v

        return {
            "target_diff": 1.0,
            "states_m0": {
                "S": {sp: _vec(dz_s, 16) for sp in p15.PHASE1_5_STATE_SPACES},
                "F": {
                    "P": {sp: _vec(dz_p, 16) for sp in p15.PHASE1_5_STATE_SPACES},
                    "A": {sp: _vec(dz_a, 16) for sp in p15.PHASE1_5_STATE_SPACES},
                },
            },
            "states_m1": {
                "S": {sp: torch.zeros(16, dtype=torch.float32) for sp in p15.PHASE1_5_STATE_SPACES},
                "F": {
                    "P": {sp: torch.zeros(16, dtype=torch.float32) for sp in p15.PHASE1_5_STATE_SPACES},
                    "A": {sp: torch.zeros(16, dtype=torch.float32) for sp in p15.PHASE1_5_STATE_SPACES},
                },
            },
        }

    dev_recs = [_make_rec(2.0, 1.5, 1.0, orth_sign=(1.0 if i % 2 == 0 else -1.0)) for i in range(4)]
    probe_bundle = p15.fit_per_space_probe_directions(dev_recs, suffix_cond="F")
    # Pair 0 has denom=1e-9 <= tau_s (~0.2), Pair 1 has denom=2.0 > tau_s (R_A = 0.5)
    sealed_recs = [_make_rec(1e-9, 1.0, 1.0, orth_sign=1.0), _make_rec(2.0, 1.5, 1.0, orth_sign=1.0)]
    rt = p15.evaluate_per_space_rt(sealed_recs, probe_bundle, suffix_conditions=("F",))
    for sp in p15.PHASE1_5_STATE_SPACES:
        a_res = rt[sp]["conditions"]["F"]["A"]
        assert a_res["n_pairs"] == 2
        assert a_res["n_valid_denom"] == 1
        assert abs(a_res["denom_near_zero_frac"] - 0.5) < 1e-6
        assert abs(a_res["R_t_median"] - 0.5) < 1e-4

    # Stratified donor_repro: donor right vs donor wrong ("reproducing donor error")
    donor_recs = [
        {
            "intact_both_correct": False,
            "anti_truth_donor_truth_both_correct": False,
            "anti_truth_recipient_residual_both_correct": False,
            "anti_truth_donor_repro_both": True,
            "anti_truth_donor_repro_m0": True,
            "anti_truth_donor_repro_m1": False,
            "donor_intact_m0_correct": True,
            "donor_intact_m1_correct": False,
            "unchanged_intact_both_correct": True,
            "unchanged_after_swap_both_correct": True,
            "unchanged_after_swap_matches_intact": True,
            "local_update_claim": True,
            "self_donor_max_drift": 0.0,
            "same_truth_abs_shift": 0.01,
            "empty_dual_win": False,
            "shuffled_dual_win": False,
            "mismatched_meta_dual_win": False,
            "text_only_oracle_both_correct": True,
        },
        {
            "intact_both_correct": False,
            "anti_truth_donor_truth_both_correct": False,
            "anti_truth_recipient_residual_both_correct": False,
            "anti_truth_donor_repro_both": True,
            "anti_truth_donor_repro_m0": False,
            "anti_truth_donor_repro_m1": True,
            "donor_intact_m0_correct": True,
            "donor_intact_m1_correct": False,
            "unchanged_intact_both_correct": True,
            "unchanged_after_swap_both_correct": True,
            "unchanged_after_swap_matches_intact": True,
            "local_update_claim": True,
            "self_donor_max_drift": 0.0,
            "same_truth_abs_shift": 0.02,
            "empty_dual_win": False,
            "shuffled_dual_win": False,
            "mismatched_meta_dual_win": False,
            "text_only_oracle_both_correct": True,
        },
    ]
    d_sum = p15.aggregate_donor_and_control_metrics(donor_recs)
    assert d_sum["donor_repro_when_donor_right"] == 0.5
    assert d_sum["donor_repro_when_donor_wrong"] == 0.5
    assert d_sum["self_donor_max_abs_margin_drift"] == 0.0

    # All 8 P/R/U outcomes (000..111) + P0/contract guards + F/C/N pattern
    seen_codes: set[str] = set()
    for pb in (False, True):
        for rb in (False, True):
            for ub in (False, True):
                out = p15.evaluate_pru_decision_table(p_bit=pb, r_bit=rb, u_bit=ub)
                seen_codes.add(out["pru_code"])
                assert out["gate_verdict"] == f"PRU_{out['pru_code']}"
                assert len(out["diagnosis"]) > 10
                assert len(out["next_action"]) > 10
    assert seen_codes == {"000", "001", "010", "011", "100", "101", "110", "111"}
    assert p15.evaluate_pru_decision_table(p_bit=True, r_bit=True, u_bit=True, raw_dsp_passed=False)["gate_verdict"] == "FIX_OBSERVABILITY_OR_REFERENCE"
    assert p15.evaluate_pru_decision_table(p_bit=True, r_bit=True, u_bit=True, bf16_inv_passed=False)["gate_verdict"] == "FIX_BF16_INTERFACE"
    assert p15.evaluate_pru_decision_table(p_bit=True, r_bit=True, u_bit=True, contract_clean=False)["gate_verdict"] == "FIX_CONTRACT_BEFORE_INTERPRETING_PRU"
    assert p15.interpret_fcn_pattern(r_f=0.1, r_c=0.8, r_n=0.8, u_f=0.1, u_c=0.8, u_n=0.8)["pattern"] == "WORDING_OR_INTERFERENCE_IN_F"
    assert p15.interpret_fcn_pattern(r_f=0.1, r_c=0.8, r_n=0.1, u_f=0.1, u_c=0.8, u_n=0.1)["pattern"] == "LENGTH_OR_POSITION_WASHOUT"


# ---------------------------------------------------------------------------
# Test 6: BudgetLedger Pre-Batch Abort & launch_modal_phase1_5 Guardrails / 4 MiB Sync
# ---------------------------------------------------------------------------


def test_budget_ledger_and_modal_launcher_guardrails_and_sync(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    ledger = p15.BudgetLedger(max_budget_usd=1.50, rate_usd_per_s=0.00030324, overhead_usd=0.15)
    ok1, cost1 = ledger.can_start_batch("dev", elapsed_s=100.0, est_batch_s=300.0)
    assert ok1 is True and cost1 <= 1.50
    # Next batch would exceed $1.50 -> hard abort BEFORE starting batch
    ok2, cost2 = ledger.can_start_batch("sealed", elapsed_s=4200.0, est_batch_s=500.0)
    assert ok2 is False and cost2 > 1.50

    # Dry-run CLI of phase1_5_host_spa writes sanitized <= 4 MiB JSON/MD to temp dir
    dry_out = tmp_path / "p15_dry"
    assert p15.main(["--dry-run", "--output-dir", str(dry_out)]) == 0
    assert (dry_out / "phase1_5_host_spa_report.json").is_file()
    assert (dry_out / "phase1_5_host_spa_report.md").is_file()

    # Launcher guardrails: L4-only, delta-cap <= 1.50, timeout bounded, --skip-billing-check forbidden
    assert launcher_p15.ALLOWED_GPUS == ("L4",)
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--gpu", "A100-40GB", "--dry-run"])
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--gpu", "T4", "--dry-run"])
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--delta-cap-usd", "1.60", "--dry-run"])
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--timeout-s", "4500", "--dry-run"])
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--sub-action", "run_phase1_5", "--skip-billing-check"])

    # Mock billing check (< $27.50)
    monkeypatch.setattr(
        launcher_p15,
        "_run_modal_cli_json",
        lambda exe, args, timeout_s=60: {
            "metered_cost": "21.00847410",
            "billed_cost": "0",
            "metered_cost_breakdown": {"volumes": "1.15789448"},
            "adjustments": {"free_storage": "-1.15789448"},
        },
    )
    b_res = launcher_p15._check_modal_billing_guardrail("modal", cap_usd=27.50, delta_cap_usd=1.50)
    assert b_res["within_cap"] is True and abs(b_res["compute_spend_usd"] - 19.850580) < 1e-5

    # Mock volume sync: enforces .json/.md only, <= 4 MiB, skips _logs/ and .pt
    class _MockVol:
        def __init__(self, files: dict[str, bytes]) -> None:
            self._files = files

        def listdir(self, prefix: str, recursive: bool = True):
            return [SimpleNamespace(path=k, size=len(v), type=1) for k, v in self._files.items()]

        def read_file_into_fileobj(self, rel: str, wf) -> None:
            wf.write(self._files[rel])

    mock_vol = _MockVol(
        {
            "results_phase1_5/phase1_5_host_spa_report.json": b'{"ok": true}\n',
            "results_phase1_5/phase1_5_host_spa_report.md": b"# Ok\n",
            "results_phase1_5/_logs/modal.log": b"log",
            "results_phase1_5/bad.pt": b"pt",
            "results_phase1_5/too_big.json": b"x" * (4 * 1024 * 1024 + 5),
        }
    )
    sync_out = tmp_path / "sync_out"
    s_res = launcher_p15._sync_outputs_from_volume(work_vol=mock_vol, out_dir=sync_out)
    assert set(s_res["downloaded_results"]) == {"phase1_5_host_spa_report.json", "phase1_5_host_spa_report.md"}
    assert len(s_res["skipped_files"]) == 3
    assert not (sync_out / "bad.pt").exists()
    assert not (sync_out / "too_big.json").exists()

    # Launcher --dry-run exits 0
    assert launcher_p15.main(["--dry-run"]) == 0


# ---------------------------------------------------------------------------
# Test 7: Regression Suite for All Pre-GPU Review Findings (r1_pre & r2_pre)
# ---------------------------------------------------------------------------


def test_score_decoded_json_gold_and_khz_hz_tolerances() -> None:
    dev_freq = p15.generate_phase1_5_frequency_suite("phase1_5_dev")
    sealed_freq = p15.generate_phase1_5_frequency_suite("phase1_5_sealed")
    dev_amp = p15.generate_phase1_5_amplitude_suite("phase1_5_dev")

    seen_units: set[str] = set()
    for pair in (*dev_freq.pairs, *sealed_freq.pairs[:4]):
        for m in (pair.member_0, pair.member_1):
            seen_units.add(m.unit)
            fs_hz = float(m.metadata.sample_rate_hz or 1.0)
            tol_hz_expected = fs_hz / float(m.n_valid)
            assert abs(float(m.targets[0].tol_abs) - tol_hz_expected) < 1e-9

            sc_gold = p15._score_decoded_json(
                m.gold_json,
                required_slots=m.required_slots,
                targets=m.targets,
                gold_evidence=m.gold_evidence,
                window_total_samples=p15.PAGE_SAMPLES,
                sample_rate_hz=m.metadata.sample_rate_hz,
            )
            assert sc_gold == {"schema_valid": True, "correct": True, "abstained": False}

            sc_unch = p15._score_decoded_json(
                m.unchanged_gold_json,
                required_slots=m.unchanged_required_slots,
                targets=m.unchanged_targets,
                gold_evidence=m.gold_evidence,
                window_total_samples=p15.PAGE_SAMPLES,
                sample_rate_hz=m.metadata.sample_rate_hz,
            )
            assert sc_unch == {"schema_valid": True, "correct": True, "abstained": False}

    assert seen_units == {"Hz", "kHz"}

    # Check +0.5 * tol passes and +1.5 * tol fails for BOTH Hz and kHz members
    hz_mem = next(p.member_0 for p in dev_freq.pairs if p.member_0.unit == "Hz")
    khz_mem = next(p.member_0 for p in dev_freq.pairs if p.member_0.unit == "kHz")
    for m in (hz_mem, khz_mem):
        scale = 1e-3 if m.unit == "kHz" else 1.0
        tol_unit = float(m.targets[0].tol_abs) * scale
        true_val_unit = float(m.targets[0].value)
        sgn = 1.0 if true_val_unit >= 0.0 else -1.0

        pass_payload = json.loads(m.gold_json)
        pass_payload["items"][0]["value"] = true_val_unit + sgn * 0.5 * tol_unit
        sc_pass = p15._score_decoded_json(
            json.dumps(pass_payload, separators=(",", ":")),
            required_slots=m.required_slots,
            targets=m.targets,
            gold_evidence=m.gold_evidence,
            window_total_samples=p15.PAGE_SAMPLES,
            sample_rate_hz=m.metadata.sample_rate_hz,
        )
        assert sc_pass["schema_valid"] is True and sc_pass["correct"] is True

        fail_payload = json.loads(m.gold_json)
        fail_payload["items"][0]["value"] = true_val_unit + sgn * 1.5 * tol_unit
        sc_fail = p15._score_decoded_json(
            json.dumps(fail_payload, separators=(",", ":")),
            required_slots=m.required_slots,
            targets=m.targets,
            gold_evidence=m.gold_evidence,
            window_total_samples=p15.PAGE_SAMPLES,
            sample_rate_hz=m.metadata.sample_rate_hz,
        )
        assert sc_fail["schema_valid"] is True and sc_fail["correct"] is False

    # Amplitude gold JSON
    amp_m = dev_amp.pairs[0].member_0
    sc_amp = p15._score_decoded_json(
        amp_m.gold_json,
        required_slots=amp_m.required_slots,
        targets=amp_m.targets,
        gold_evidence=amp_m.gold_evidence,
        window_total_samples=p15.PAGE_SAMPLES,
        sample_rate_hz=amp_m.metadata.sample_rate_hz,
    )
    assert sc_amp == {"schema_valid": True, "correct": True, "abstained": False}

    # Invalid JSON -> schema_valid=False; programming TypeError must NOT be swallowed
    assert p15._score_decoded_json(
        "not json",
        targets=hz_mem.targets,
        window_total_samples=p15.PAGE_SAMPLES,
        sample_rate_hz=hz_mem.metadata.sample_rate_hz,
    ) == {"schema_valid": False, "correct": False, "abstained": False}
    with pytest.raises(TypeError):
        p15._score_decoded_json(
            hz_mem.gold_json,
            targets=123,  # type: ignore[arg-type]
            window_total_samples=p15.PAGE_SAMPLES,
            sample_rate_hz=hz_mem.metadata.sample_rate_hz,
        )


def test_bpe_cross_sign_merge_first_div_and_4span_ce_preserved() -> None:
    tok = _DeterministicWordPieceMockTokenizer(merge_digraphs=('":-', '":', 'Hz"'))
    gold_neg = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":-1250,"unit":"Hz"}],"evidence":[[0,2816]]}'
    gold_pos = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":1250,"unit":"Hz"}],"evidence":[[0,2816]]}'

    # 4-span mapping MUST keep '":-' tagged as "ambiguous"
    sp_neg = p15.map_answer_tokens_to_4spans(tok, gold_neg, include_eos=True)
    sp_pos = p15.map_answer_tokens_to_4spans(tok, gold_pos, include_eos=True)
    lcp = 0
    while sp_neg["token_ids"][lcp] == sp_pos["token_ids"][lcp]:
        lcp += 1
    assert sp_neg["span_labels"][lcp] == "ambiguous"
    assert sp_pos["span_labels"][lcp] == "template"

    class _DummyLM(torch.nn.Module):
        def __init__(self, vocab_n: int) -> None:
            super().__init__()
            self.vocab_n = vocab_n

        def forward(self, h: torch.Tensor) -> torch.Tensor:
            return torch.zeros((h.shape[0], h.shape[1], self.vocab_n), dtype=torch.float32)

    class _DummyBackbone(torch.nn.Module):
        def forward(self, *, inputs_embeds, attention_mask=None, position_ids=None, past_key_values=None, use_cache=True):
            h = torch.zeros((1, inputs_embeds.shape[1], inputs_embeds.shape[2]), dtype=torch.float32)
            return {"last_hidden_state": h, "past_key_values": [(torch.zeros(1, 1), torch.zeros(1, 1))] * 2}

    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=32, intermediate_size=64, num_layers=2).eval()
    sess_0 = p15.ConversationSignalSession(
        model_revision="t", adapter_revision="t", gate_mode="frozen", full_attn_layers=frozenset({1}), expected_num_layers=2
    )
    sess_1 = p15.ConversationSignalSession(
        model_revision="t", adapter_revision="t", gate_mode="frozen", full_attn_layers=frozenset({1}), expected_num_layers=2
    )
    bb = _DummyBackbone()
    emb = torch.nn.Embedding(512, 32)
    lm = _DummyLM(512)
    sess_0.prefill_root(bb, torch.zeros(1, 4, 32))
    sess_1.prefill_root(bb, torch.zeros(1, 4, 32))

    for g0, g1 in ((gold_neg, gold_pos), (gold_pos, gold_neg)):
        res = p15.score_boundary_a_first_div_and_value_span(
            session_p_0=sess_0,
            h_p_0=torch.zeros(1, 1, 32),
            session_p_1=sess_1,
            h_p_1=torch.zeros(1, 1, 32),
            text_backbone=bb,
            lm_head=lm,
            embed_layer=emb,
            tokenizer=tok,
            gold_json_0=g0,
            gold_json_1=g1,
        )
        assert res["is_physical_first_div"] is True
        assert res["bpe_cross_sign_merge"] is True

    # Ensure unit mismatch does NOT trigger bpe_cross_sign_merge
    bad_g0 = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":100,"unit":"Hz"}],"evidence":[[0,2816]]}'
    bad_g1 = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":100,"unit":"kHz"}],"evidence":[[0,2816]]}'
    res_unit = p15.score_boundary_a_first_div_and_value_span(
        session_p_0=sess_0,
        h_p_0=torch.zeros(1, 1, 32),
        session_p_1=sess_1,
        h_p_1=torch.zeros(1, 1, 32),
        text_backbone=bb,
        lm_head=lm,
        embed_layer=emb,
        tokenizer=tok,
        gold_json_0=bad_g0,
        gold_json_1=bad_g1,
    )
    assert res_unit["is_physical_first_div"] is False
    assert res_unit["bpe_cross_sign_merge"] is False

    # Pure-whitespace leading-space BPE prefix (" -" / " +") on spaced JSON preserves equal token length
    # and must set bpe_whitespace_sign_prefix=True while keeping bpe_cross_sign_merge=False.
    tok_ws = _DeterministicWordPieceMockTokenizer(merge_digraphs=(" -", " +", '":', 'Hz"'))
    ws_neg = '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": -470.7, "unit": "kHz"}], "evidence": [[0, 4736]]}'
    ws_pos = '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": 470.7, "unit": "kHz"}], "evidence": [[0, 4736]]}'
    sp_ws_neg = p15.map_answer_tokens_to_4spans(tok_ws, ws_neg, include_eos=True)
    sp_ws_pos = p15.map_answer_tokens_to_4spans(tok_ws, ws_pos, include_eos=True)
    assert len(sp_ws_neg["token_ids"]) == len(sp_ws_pos["token_ids"])
    lcp_ws = 0
    while sp_ws_neg["token_ids"][lcp_ws] == sp_ws_pos["token_ids"][lcp_ws]:
        lcp_ws += 1
    assert sp_ws_neg["span_labels"][lcp_ws] == "ambiguous"
    assert sp_ws_pos["span_labels"][lcp_ws] == "template"
    res_ws = p15.score_boundary_a_first_div_and_value_span(
        session_p_0=sess_0,
        h_p_0=torch.zeros(1, 1, 32),
        session_p_1=sess_1,
        h_p_1=torch.zeros(1, 1, 32),
        text_backbone=bb,
        lm_head=lm,
        embed_layer=emb,
        tokenizer=tok_ws,
        gold_json_0=ws_neg,
        gold_json_1=ws_pos,
    )
    assert res_ws["is_physical_first_div"] is True
    assert res_ws["bpe_cross_sign_merge"] is False
    assert res_ws["bpe_whitespace_sign_prefix"] is True


def test_dynamic_cache_extract_boundary_state_features_and_ptrs() -> None:
    class _AttnLayerDyn:
        def __init__(self, seq_len: int) -> None:
            self.keys = torch.randn(1, 2, seq_len, 8)
            self.values = torch.randn(1, 2, seq_len, 8)

    class _DeltaLayerDyn:
        def __init__(self, conv_dim: int) -> None:
            self.conv_states = {0: torch.randn(1, conv_dim, 4)}
            self.recurrent_states = {0: torch.randn(1, 4, 8, 8)}

    class _DynCacheMock:
        def __init__(self, conv_dim: int, seq_len: int) -> None:
            self.layers = [
                _DeltaLayerDyn(conv_dim),
                _DeltaLayerDyn(conv_dim),
                _DeltaLayerDyn(conv_dim),
                _AttnLayerDyn(seq_len),
            ]

    pre_len = 4
    seq_len = pre_len + TOTAL_PAGE_TOKENS
    for conv_dim in (8, 128):
        cache = _DynCacheMock(conv_dim=conv_dim, seq_len=seq_len)
        sess = p15.ConversationSignalSession(
            model_revision="dyn",
            adapter_revision="dyn",
            gate_mode="frozen",
            full_attn_layers=frozenset({3}),
            expected_num_layers=4,
        )
        sess.past_key_values = cache
        last_h = torch.randn(1, 1, 32)

        ptrs = p15._collect_cache_ptrs_and_storages(cache, full_attn_layers=frozenset({3}))
        snaps = p15._snapshot_cache_bytes(cache, full_attn_layers=frozenset({3}))
        assert len(ptrs) == 8 and len(snaps) == 4

        feats_none = p15.extract_boundary_state_features(
            sess, last_h, pre_len=pre_len, query_intervals=(), valid_samples=PAGE_SAMPLES, amp_routing_mode="none"
        )
        assert set(feats_none.keys()) == {"dn_rec", "dn_conv", "attn_kv_sig", "resid"}
        assert feats_none["attn_kv_sig"].shape == (12 * 2 * 8,)
        exp_groups = min(64, conv_dim)
        assert feats_none["dn_conv"].shape == (3 * exp_groups * 4,)

        feats_routed = p15.extract_boundary_state_features(
            sess,
            last_h,
            pre_len=pre_len,
            query_intervals=((224, 992), (4096, 4864)),
            valid_samples=PAGE_SAMPLES,
            amp_routing_mode="matched_c_q",
        )
        assert set(feats_routed.keys()) == {"dn_rec", "dn_conv", "attn_kv_sig", "resid", "attn_kv_routed"}
        assert feats_routed["attn_kv_sig"].shape == feats_none["attn_kv_sig"].shape
        assert feats_routed["attn_kv_routed"].shape == (8 * 2 * 8,)


def test_matched_c_q_end_to_end_rt_no_shape_mismatch() -> None:
    torch.manual_seed(1749)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    tok = _TinyVocabTokenizer(vocab_size=512)

    dev_amp = p15.generate_phase1_5_amplitude_suite("phase1_5_dev", num_pairs=4)
    sealed_amp = p15.generate_phase1_5_amplitude_suite("phase1_5_sealed", num_pairs=4)

    dev_recs = [
        p15._evaluate_pair_on_host(
            pair=p,
            text_backbone=tb,
            lm_head=tiny.lm_head,
            embed_layer=tiny.get_input_embeddings(),
            frontend=fe,
            tokenizer=tok,
            text_config=None,
            device=torch.device("cpu"),
            embed_dtype=torch.float32,
            gate_mode="frozen",
            run_greedy=False,
            amp_routing_mode="matched_c_q",
        )
        for p in dev_amp.pairs[:2]
    ]
    seal_recs = [
        p15._evaluate_pair_on_host(
            pair=p,
            text_backbone=tb,
            lm_head=tiny.lm_head,
            embed_layer=tiny.get_input_embeddings(),
            frontend=fe,
            tokenizer=tok,
            text_config=None,
            device=torch.device("cpu"),
            embed_dtype=torch.float32,
            gate_mode="frozen",
            run_greedy=False,
            amp_routing_mode="matched_c_q",
        )
        for p in sealed_amp.pairs[:2]
    ]

    probe = p15.fit_per_space_probe_directions(dev_recs, suffix_cond="F")
    rt = p15.evaluate_per_space_rt(seal_recs, probe)
    assert "attn_kv_sig" in rt
    assert "attn_kv_routed" in rt
    assert rt["attn_kv_sig"]["dim"] != rt["attn_kv_routed"]["dim"]
    assert rt["attn_kv_sig"]["conditions"]["F"]["A"]["n_pairs"] == 2
    assert rt["attn_kv_routed"]["conditions"]["F"]["A"]["n_pairs"] == 2


def test_resolve_ckpt_deterministic_shuffle_shallow_p1_and_contract_clean(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # 1. resolve_stage14b_checkpoint(repo_root=...) with external cache strictly outside repo_root
    fake_repo = tmp_path / "repo"
    fake_repo.mkdir(parents=True, exist_ok=True)
    cache_dir = tmp_path / "ext_cache"
    ckpt_file = cache_dir / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    ckpt_file.parent.mkdir(parents=True, exist_ok=True)
    ckpt_file.write_bytes(b"stub")
    monkeypatch.setenv("STAGE14_PUBLIC_CACHE_DIR", str(cache_dir))
    resolved = p15.resolve_stage14b_checkpoint(repo_root=fake_repo)
    assert resolved == ckpt_file.resolve()

    # 2. Deterministic shuffled_signal seed across calls
    dev_freq = p15.generate_phase1_5_frequency_suite("phase1_5_dev", num_pairs=4)
    pid = dev_freq.pairs[0].pair_id
    p_a = np.random.default_rng(p15._mix_phase1_seed(p15.PHASE1_5_SHUFFLE_SEED, pid)).permutation(128)
    p_b = np.random.default_rng(p15._mix_phase1_seed(p15.PHASE1_5_SHUFFLE_SEED, pid)).permutation(128)
    assert np.array_equal(p_a, p_b)

    # 3. evaluate_p0_and_host_free_p1 uses CalibratedPhase1ShallowProbe on disjoint phase1_5_probe_train
    sealed_freq = p15.generate_phase1_5_frequency_suite("phase1_5_sealed", num_pairs=8)
    fe_cpu = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    p0_p1 = p15.evaluate_p0_and_host_free_p1(
        dev_panel=dev_freq,
        sealed_panel=sealed_freq,
        frontend=fe_cpu,
        run_stress=False,
        probe_train_pairs=16,
        probe_epochs=2,
        dry_run_mode=True,
    )
    hf = p0_p1["p1_host_free"]
    assert hf["reader"] == "CalibratedPhase1ShallowProbe_ptrain_to_sealed"
    assert hf["probe_train_split"] == "phase1_5_probe_train"
    assert hf["probe_train_pairs"] == 16
    assert "linear_probe_secondary" in hf
    assert hf["linear_probe_secondary"]["reader"] == "Phase1LinearProbe_dual_ridge_ptrain_to_sealed"
    assert hf["stronger_control"] in ("swap", "metadata_only")

    # 4. gpu_fork_parity gating in check_gpu_fork_parity_ok
    good_par = {
        "ptrs_disjoint": True,
        "storages_disjoint": True,
        "root_invariant": True,
        "hidden_max_abs_diff": 0.02,
        "logits_max_abs_diff": 0.1,
    }
    assert p15.check_gpu_fork_parity_ok(good_par) is True
    assert p15.check_gpu_fork_parity_ok({**good_par, "ptrs_disjoint": False}) is False
    assert p15.check_gpu_fork_parity_ok({**good_par, "storages_disjoint": False}) is False
    assert p15.check_gpu_fork_parity_ok({**good_par, "root_invariant": False}) is False
    assert p15.check_gpu_fork_parity_ok({**good_par, "hidden_max_abs_diff": 0.2}) is False
    assert p15.check_gpu_fork_parity_ok({**good_par, "logits_max_abs_diff": 0.8}) is False


# ---------------------------------------------------------------------------
# Test 8: Remediation 1 — 4-Way Fork Parity Ladder & 5 Falsifiable Corruptions
# ---------------------------------------------------------------------------


def test_4way_fork_parity_ladder_clean_and_5_falsifiable_corruptions(monkeypatch: pytest.MonkeyPatch) -> None:
    from research.stage14_open_signal.gated_lora import inject_gated_lora_qwen35

    torch.manual_seed(2026)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    dyn_bb = _StatefulDynamicCacheBackbone(tiny).eval()
    embed = tiny.get_input_embeddings()
    lm_head = tiny.lm_head

    root_toks = torch.randint(10, 500, (1, 4 + TOTAL_PAGE_TOKENS))
    root_emb = embed(root_toks)
    root_smask = torch.zeros((1, 4 + TOTAL_PAGE_TOKENS), dtype=torch.bool)
    root_smask[:, 4:] = True
    suf_emb = embed(torch.randint(10, 500, (1, 8)))
    lcp_emb = embed(torch.randint(10, 500, (1, 4)))

    # 1. Clean FP64 pass across all 4 matrix cases + swapped order + repeatability
    tiny.double()
    res64 = p15.verify_4way_fork_parity_ladder(
        text_backbone=dyn_bb,
        lm_head=lm_head,
        root_embeds=root_emb.double(),
        root_signal_mask=root_smask,
        suffix_embeds=suf_emb.double(),
        lcp_embeds=lcp_emb.double(),
        text_config=dyn_bb.text_config,
        gate_mode="frozen",
        tok_a=11,
        tok_b=12,
        ans_ids_0=[11, 13, 2],
        ans_ids_1=[12, 13, 2],
        embed_layer=embed,
    )
    assert p15.check_gpu_fork_parity_ok(res64) is True
    assert res64["same_segment_fork_parity"]["passed"] is True
    assert res64["same_segment_fork_parity"]["bitwise_equal"] is True
    assert res64["same_segment_fork_parity"]["full_cache_equal"] is True
    assert res64["same_segment_fork_parity"]["hidden_max_abs_diff"] == 0.0
    assert res64["same_segment_fork_parity"]["logits_max_abs_diff"] == 0.0
    assert res64["full_vs_segmented_arithmetic"]["passed"] is True
    assert res64["hidden_max_abs_diff"] <= 1e-5
    assert res64["logits_max_abs_diff"] <= 1e-5
    assert res64["decision_flips"] == 0
    assert res64["repeatability"]["repeat_3_hidden_max_abs"] == 0.0
    assert res64["repeatability"]["repeat_4_hidden_max_abs"] == 0.0

    # Clean FP32 pass + prefix_latched with non-zero LoRA
    tiny.float()
    inject_gated_lora_qwen35(tiny, rank=4, alpha=4.0)
    with torch.no_grad():
        for m in tiny.modules():
            if hasattr(m, "lora_B"):
                m.lora_B.normal_(mean=0.0, std=0.05)

    res_latched = p15.verify_4way_fork_parity_ladder(
        text_backbone=dyn_bb,
        lm_head=lm_head,
        root_embeds=root_emb,
        root_signal_mask=root_smask,
        suffix_embeds=suf_emb,
        lcp_embeds=lcp_emb,
        text_config=dyn_bb.text_config,
        gate_mode="prefix_latched",
        tok_a=11,
        tok_b=12,
        matrix_cases=("with_lcp_multi", "single_tok_cont"),
    )
    assert p15.check_gpu_fork_parity_ok(res_latched) is True
    assert res_latched["same_segment_fork_parity"]["passed"] is True

    # Reset LoRA to zero / keep non-zero for Mutation 4
    orig_fork = p15.ConversationSignalSession.fork

    # Mutation 1: Corrupt Full-Attn *new text* KV [sig_end:] in fork() while keeping old signal KV [sig_start:sig_end] identical
    def _mut_new_text_kv(self, **kw):
        cloned = orig_fork(self, **kw)
        ly3 = cloned.past_key_values.layers[3]
        if ly3.keys is not None and ly3.keys.shape[2] > 4 + TOTAL_PAGE_TOKENS:
            ly3.keys[:, :, 4 + TOTAL_PAGE_TOKENS :, :] += 1.5
        return cloned

    with monkeypatch.context() as mp:
        mp.setattr(p15.ConversationSignalSession, "fork", _mut_new_text_kv)
        m1_res = p15.verify_4way_fork_parity_ladder(
            text_backbone=dyn_bb,
            lm_head=lm_head,
            root_embeds=root_emb,
            root_signal_mask=root_smask,
            suffix_embeds=suf_emb,
            lcp_embeds=lcp_emb,
            text_config=dyn_bb.text_config,
            gate_mode="frozen",
            matrix_cases=("multi_tok_cont",),
        )
        assert p15.check_gpu_fork_parity_ok(m1_res) is False
        assert m1_res["same_segment_fork_parity"]["passed"] is False
        c34_1 = m1_res["cases"][0]["pair_comparisons"]["3_vs_4"]
        assert c34_1["cache_comparison"]["old_signal_kv_equal"] is True
        assert c34_1["cache_comparison"]["new_text_kv_equal"] is False
        assert c34_1["first_diverging_layer_gt0"] == 3

    # Mutation 2: Corrupt DeltaNet conv_states / recurrent_states in fork()
    def _mut_deltanet_state(self, **kw):
        cloned = orig_fork(self, **kw)
        cloned.past_key_values.layers[0].conv_states[0] += 0.75
        cloned.past_key_values.layers[0].recurrent_states[0] += 0.25
        return cloned

    with monkeypatch.context() as mp:
        mp.setattr(p15.ConversationSignalSession, "fork", _mut_deltanet_state)
        m2_res = p15.verify_4way_fork_parity_ladder(
            text_backbone=dyn_bb,
            lm_head=lm_head,
            root_embeds=root_emb,
            root_signal_mask=root_smask,
            suffix_embeds=suf_emb,
            lcp_embeds=lcp_emb,
            text_config=dyn_bb.text_config,
            gate_mode="frozen",
            matrix_cases=("multi_tok_cont",),
        )
        assert p15.check_gpu_fork_parity_ok(m2_res) is False
        assert m2_res["same_segment_fork_parity"]["passed"] is False
        c34_2 = m2_res["cases"][0]["pair_comparisons"]["3_vs_4"]
        assert c34_2["cache_comparison"]["deltanet_conv_equal"] is False
        assert c34_2["cache_comparison"]["deltanet_rec_equal"] is False
        assert c34_2["first_diverging_layer_gt0"] == 0

    # Mutation 3: Corrupt position_ids in advance_continuation (resets to 0..U-1)
    def _corrupt_cont_pos_hook(_mod, _args, kw):
        c_obj = kw.get("cache")
        if c_obj is not None and c_obj.get_seq_length() > 0 and kw.get("position_ids") is not None:
            u_len = int(kw["inputs_embeds"].shape[1])
            kw["position_ids"] = torch.arange(0, u_len, dtype=torch.int64, device=kw["inputs_embeds"].device).unsqueeze(0)

    h_pos_corrupt = dyn_bb.register_forward_pre_hook(_corrupt_cont_pos_hook, with_kwargs=True)
    try:
        m3_res = p15.verify_4way_fork_parity_ladder(
            text_backbone=dyn_bb,
            lm_head=lm_head,
            root_embeds=root_emb,
            root_signal_mask=root_smask,
            suffix_embeds=suf_emb,
            lcp_embeds=lcp_emb,
            text_config=dyn_bb.text_config,
            gate_mode="frozen",
            matrix_cases=("multi_tok_cont",),
        )
        assert p15.check_gpu_fork_parity_ok(m3_res) is False
        assert m3_res["full_vs_segmented_arithmetic"]["resolved_positions_match"] is False
        assert m3_res["full_vs_segmented_arithmetic"]["hidden_max_abs_diff"] > 0.1
    finally:
        h_pos_corrupt.remove()

    # Mutation 4: Corrupt latched in fork() under prefix_latched with non-zero LoRA
    def _mut_unlatch(self, **kw):
        cloned = orig_fork(self, **kw)
        cloned.latched = False
        return cloned

    with monkeypatch.context() as mp:
        mp.setattr(p15.ConversationSignalSession, "fork", _mut_unlatch)
        m4_res = p15.verify_4way_fork_parity_ladder(
            text_backbone=dyn_bb,
            lm_head=lm_head,
            root_embeds=root_emb,
            root_signal_mask=root_smask,
            suffix_embeds=suf_emb,
            lcp_embeds=lcp_emb,
            text_config=dyn_bb.text_config,
            gate_mode="prefix_latched",
            matrix_cases=("multi_tok_cont",),
        )
        assert p15.check_gpu_fork_parity_ok(m4_res) is False
        assert m4_res["same_segment_fork_parity"]["latched_equal"] is False
        assert m4_res["same_segment_fork_parity"]["passed"] is False

    # Mutation 5: Decision flip fails check_gpu_fork_parity_ok even when logits_max_abs_diff <= 0.5
    assert p15.check_gpu_fork_parity_ok(
        {
            "ptrs_disjoint": True,
            "storages_disjoint": True,
            "root_invariant": True,
            "hidden_max_abs_diff": 0.01,
            "logits_max_abs_diff": 0.05,
            "decision_flips": 1,
        }
    ) is False
    # Never relax 0.1 hidden threshold to 0.375
    assert p15.check_gpu_fork_parity_ok(
        {
            "ptrs_disjoint": True,
            "storages_disjoint": True,
            "root_invariant": True,
            "hidden_max_abs_diff": 0.375,
            "logits_max_abs_diff": 0.1875,
            "decision_flips": 0,
        }
    ) is False


# ---------------------------------------------------------------------------
# Test 9: Remediation 2 — Genuine Donor Swap, Unchanged-Fact, Pearson None, NaN Guards, 21-Split Disjointness
# ---------------------------------------------------------------------------


def test_genuine_donor_vs_noop_distinct_code_paths_and_no_reuse(monkeypatch: pytest.MonkeyPatch) -> None:
    torch.manual_seed(2027)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    tok = _TinyVocabTokenizer(vocab_size=512)
    pair = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev", num_pairs=4).pairs[0]
    assert pair.member_0.prompt_F == pair.member_1.prompt_F
    assert pair.member_0.metadata == pair.member_1.metadata

    donor_calls: list[str] = []
    noop_calls: list[int] = []
    orig_donor = p15._run_genuine_donor_intervention
    orig_noop = p15._run_noop_control

    def _spy_donor(**kw):
        donor_calls.append(str(kw["intervention_kind"]))
        return orig_donor(**kw)

    def _spy_noop(**kw):
        noop_calls.append(1)
        return orig_noop(**kw)

    monkeypatch.setattr(p15, "_run_genuine_donor_intervention", _spy_donor)
    monkeypatch.setattr(p15, "_run_noop_control", _spy_noop)

    rec = p15._evaluate_pair_on_host(
        pair=pair,
        text_backbone=tb,
        lm_head=tiny.lm_head,
        embed_layer=tiny.get_input_embeddings(),
        frontend=fe,
        tokenizer=tok,
        text_config=None,
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        gate_mode="frozen",
        run_greedy=True,
        max_greedy_tokens=4,
        amp_routing_mode="none",
    )
    assert donor_calls == ["same_truth_donor", "anti_truth_donor"]
    assert len(noop_calls) == 1
    assert rec["anti_truth_donor_metrics"]["reused_intact_F"] is False
    assert rec["anti_truth_greedy_reused_intact_F"] is False
    assert rec["anti_truth_donor_metrics"]["genuine_donor_forward_executed"] is True
    assert rec["noop_control"]["noop_max_abs_margin_drift"] <= 1e-5
    assert rec["noop_control"]["noop_dual_win"] == rec["cond_metrics"]["F"]["dual_win_first_div"]

    # Falsifiable negative mutant: corrupt donor_0 waveform to zeros ONLY during anti_truth_donor -> m_A must diverge from intact m_B!
    def _corrupt_anti_donor(**kw):
        if kw["intervention_kind"] == "anti_truth_donor":
            from dataclasses import replace as dc_replace
            kw["donor_0"] = dc_replace(kw["donor_0"], waveform=np.zeros_like(kw["donor_0"].waveform))
        return orig_donor(**kw)

    monkeypatch.setattr(p15, "_run_genuine_donor_intervention", _corrupt_anti_donor)
    rec_mut = p15._evaluate_pair_on_host(
        pair=pair,
        text_backbone=tb,
        lm_head=tiny.lm_head,
        embed_layer=tiny.get_input_embeddings(),
        frontend=fe,
        tokenizer=tok,
        text_config=None,
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        gate_mode="frozen",
        run_greedy=False,
        amp_routing_mode="none",
    )
    assert abs(rec_mut["anti_truth_donor_metrics"]["m_A"] - rec_mut["cond_metrics"]["F"]["m_B"]) > 1e-5


def test_unchanged_fact_genuine_pre_post_still_correct_vs_still_identical(monkeypatch: pytest.MonkeyPatch) -> None:
    torch.manual_seed(2028)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    tok = _TinyVocabTokenizer(vocab_size=512)
    pair = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev", num_pairs=4).pairs[0]

    def _run_regime(pre_texts: tuple[str, str], post_texts: tuple[str, str]) -> dict[str, Any]:
        def _fake_decode(*, session_p, **kw):
            rev = getattr(session_p, "adapter_revision", "")
            # Identify pre vs post anti-truth swap by adapter_revision!
            if "anti_truth_donor" in rev:
                idx = _fake_decode._post_i % 2
                _fake_decode._post_i += 1
                # First 2 calls on anti_truth_donor are swap_p0/1, next 2 are swap_u0/1
                if _fake_decode._post_i <= 2:
                    return {"text": "{}", "token_ids": [], "num_tokens": 1, "stop_reason": "eos"}
                return {"text": post_texts[idx], "token_ids": [10], "num_tokens": 1, "stop_reason": "eos"}
            if "same_truth_donor" in rev:
                return {"text": "{}", "token_ids": [], "num_tokens": 1, "stop_reason": "eos"}
            # Intact unchanged calls happen at idx 2, 3 of intact decodes (after raw_out_0, raw_out_1)
            c = _fake_decode._pre_i
            _fake_decode._pre_i += 1
            if c in (2, 3):
                return {"text": pre_texts[c - 2], "token_ids": [10], "num_tokens": 1, "stop_reason": "eos"}
            return {"text": "{}", "token_ids": [], "num_tokens": 1, "stop_reason": "eos"}

        _fake_decode._pre_i = 0
        _fake_decode._post_i = 0
        with monkeypatch.context() as mp:
            mp.setattr(p15, "run_short_greedy_decode_with_info", _fake_decode)
            return p15._evaluate_pair_on_host(
                pair=pair,
                text_backbone=tb,
                lm_head=tiny.lm_head,
                embed_layer=tiny.get_input_embeddings(),
                frontend=fe,
                tokenizer=tok,
                text_config=None,
                device=torch.device("cpu"),
                embed_dtype=torch.float32,
                gate_mode="frozen",
                run_greedy=True,
                max_greedy_tokens=4,
                amp_routing_mode="none",
            )

    gold_u0 = pair.member_0.unchanged_gold_json
    gold_u1 = pair.member_1.unchanged_gold_json
    wrong_u = '{"v":1,"items":[{"slot":"active_samples","kind":"count","value":1}],"evidence":[[0,64]]}'

    # Case A: True retention (pre=gold, post=gold)
    rec_a = _run_regime((gold_u0, gold_u1), (gold_u0, gold_u1))
    assert rec_a["unchanged_intact_both_correct"] is True
    assert rec_a["unchanged_after_swap_both_correct"] is True
    assert rec_a["unchanged_still_correct_both"] is True
    assert rec_a["unchanged_still_identical_both"] is True

    # Case B: Consistent collapse (pre=wrong, post=exact same wrong) -> still_identical=True, still_correct=False!
    rec_b = _run_regime((wrong_u, wrong_u), (wrong_u, wrong_u))
    assert rec_b["unchanged_still_identical_both"] is True
    assert rec_b["unchanged_still_correct_both"] is False
    assert rec_b["unchanged_after_swap_both_correct"] is False

    # Case C: Donor corrupts unchanged fact (pre=gold, post=wrong) -> after_swap != intact, still_identical=False!
    rec_c = _run_regime((gold_u0, gold_u1), (wrong_u, wrong_u))
    assert rec_c["unchanged_intact_both_correct"] is True
    assert rec_c["unchanged_after_swap_both_correct"] is False
    assert rec_c["unchanged_after_swap_both_correct"] != rec_c["unchanged_intact_both_correct"]
    assert rec_c["unchanged_still_correct_both"] is False
    assert rec_c["unchanged_still_identical_both"] is False


def test_zero_variance_pearson_returns_none_and_nonzero_returns_float() -> None:
    def _mk_state(dz_s: float, dz_t: float, tdiff: float) -> dict[str, Any]:
        vs = torch.zeros(8, dtype=torch.float32); vs[0] = dz_s
        vt = torch.zeros(8, dtype=torch.float32); vt[0] = dz_t
        z0 = torch.zeros(8, dtype=torch.float32)
        return {
            "target_diff": tdiff,
            "states_m0": {
                "S": {sp: vs for sp in p15.PHASE1_5_STATE_SPACES},
                "F": {
                    "P": {sp: vt for sp in p15.PHASE1_5_STATE_SPACES},
                    "A": {sp: vt for sp in p15.PHASE1_5_STATE_SPACES},
                },
            },
            "states_m1": {
                "S": {sp: z0 for sp in p15.PHASE1_5_STATE_SPACES},
                "F": {
                    "P": {sp: z0 for sp in p15.PHASE1_5_STATE_SPACES},
                    "A": {sp: z0 for sp in p15.PHASE1_5_STATE_SPACES},
                },
            },
        }

    dev_recs = [_mk_state(2.0, 2.0, 2.0), _mk_state(3.0, 3.0, 3.0)]
    probe = p15.fit_per_space_probe_directions(dev_recs, suffix_cond="F")

    # (a) Zero-variance target_diff (like amplitude_ordering ±1 pairs) -> None / "N/A"
    const_t = [_mk_state(2.0, 1.0, 2.0), _mk_state(3.0, 2.5, 2.0)]
    rt_a = p15.evaluate_per_space_rt(const_t, probe, suffix_conditions=("F",))
    a_cell = rt_a["resid"]["conditions"]["F"]["A"]
    assert a_cell["reread_pearson_r"] is None
    assert a_cell["reread_pearson_defined"] is False
    assert a_cell["reread_pearson_reason"] == "undefined_zero_variance_target_diff"
    assert '"reread_pearson_r": null' in json.dumps(a_cell)
    md = p15._build_markdown_report({"mode": "test", "per_space_rt": rt_a})
    assert "N/A" in md

    # (b) Constant projection -> None
    const_p = [_mk_state(2.0, 1.5, 1.0), _mk_state(3.0, 1.5, 3.0)]
    rt_b = p15.evaluate_per_space_rt(const_p, probe, suffix_conditions=("F",))
    assert rt_b["resid"]["conditions"]["F"]["A"]["reread_pearson_r"] is None
    assert rt_b["resid"]["conditions"]["F"]["A"]["reread_pearson_reason"] == "undefined_zero_variance_reread_proj"

    # (c) All near-zero denom -> R_t_* is None and coverage == 0.0
    zero_d = [_mk_state(1e-9, 1.0, 1.0), _mk_state(1e-9, 2.0, 2.0)]
    rt_c = p15.evaluate_per_space_rt(zero_d, probe, suffix_conditions=("F",))
    c_cell = rt_c["resid"]["conditions"]["F"]["A"]
    assert c_cell["n_valid_denom"] == 0
    assert c_cell["valid_denom_coverage"] == 0.0
    assert c_cell["R_t_median"] is None
    assert c_cell["R_t_mean"] is None

    # (d) Monotone varying target_diff & projection -> Pearson r ~ 1.0
    mono = [_mk_state(2.0, 1.0, 1.0), _mk_state(3.0, 2.0, 2.0), _mk_state(4.0, 3.0, 3.0)]
    rt_d = p15.evaluate_per_space_rt(mono, probe, suffix_conditions=("F",))
    d_cell = rt_d["resid"]["conditions"]["F"]["A"]
    assert d_cell["reread_pearson_defined"] is True
    assert isinstance(d_cell["reread_pearson_r"], float)
    assert abs(d_cell["reread_pearson_r"] - 1.0) < 1e-6


def test_nan_finite_guards_ce_and_budget_ledger_and_swap_naming() -> None:
    lm = torch.nn.Linear(8, 16, bias=False)
    with pytest.raises(ValueError):
        p15.compute_4span_ce_breakdown(lm, torch.full((1, 4, 8), float("nan")), [1, 2, 3, 4], ["template"] * 4)
    with pytest.raises(ValueError):
        p15.compute_4span_ce_breakdown(lm, torch.full((1, 4, 8), float("inf")), [1, 2, 3, 4], ["template"] * 4)

    ledger = p15.BudgetLedger()
    for bad in (float("nan"), float("inf"), float("-inf"), -1.0):
        with pytest.raises(ValueError):
            ledger.current_cost(bad)
        with pytest.raises(ValueError):
            ledger.can_start_batch("x", elapsed_s=bad, est_batch_s=10.0)
        with pytest.raises(ValueError):
            ledger.can_start_batch("x", elapsed_s=10.0, est_batch_s=bad)
        with pytest.raises(ValueError):
            ledger.to_dict(final_elapsed_s=bad)
    with pytest.raises(ValueError):
        ledger.can_start_batch("x", elapsed_s=0.0, est_batch_s=10.0, budget_cap_override_usd=float("nan"))

    # Verify p1_host_free naming fix (waveform_swap_recipient_acc vs waveform_swap_donor_truth_acc, no swap_donor_acc)
    dev_f = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev", num_pairs=4)
    seal_f = p15.generate_phase1_5_frequency_suite("phase1_5_v2_sealed", num_pairs=8)
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    p0_p1 = p15.evaluate_p0_and_host_free_p1(
        dev_panel=dev_f, sealed_panel=seal_f, frontend=fe, run_stress=False, probe_train_pairs=16, probe_epochs=2, dry_run_mode=True
    )
    hf = p0_p1["p1_host_free"]
    assert hf["probe_train_split"] == "phase1_5_v2_probe_train"
    assert "swap_donor_acc" not in hf
    assert "waveform_swap_recipient_acc" in hf
    assert "waveform_swap_donor_truth_acc" in hf


def test_phase1_5_clean_v2_21_split_disjointness_and_seal_guards(tmp_path: Path) -> None:
    audit_21 = p15.verify_phase1_5_all_split_disjointness()
    assert audit_21["passed"] is True
    assert audit_21["total_splits"] == 21
    assert audit_21["total_pair_checks"] == 210
    assert audit_21["namespace_pools_disjoint"] is True

    legacy_seal = p15.generate_phase1_5_frequency_suite("phase1_5_sealed")
    leg_pids = {p.pair_id for p in legacy_seal.pairs}
    leg_pgs = {m.parent_group_id for p in legacy_seal.pairs for m in (p.member_0, p.member_1)}
    leg_fs_fc = {(float(m.metadata.sample_rate_hz), float(m.metadata.center_freq_hz)) for p in legacy_seal.pairs for m in (p.member_0, p.member_1)}
    leg_nv = {int(m.n_valid) for p in legacy_seal.pairs for m in (p.member_0, p.member_1)}

    for v2_sp in ("phase1_5_v2_probe_train", "phase1_5_v2_dev", "phase1_5_v2_dev_micro", "phase1_5_v2_sealed"):
        v2_p = p15.generate_phase1_5_frequency_suite(v2_sp, num_pairs=8)
        assert not (leg_pids & {p.pair_id for p in v2_p.pairs})
        assert not (leg_pgs & {m.parent_group_id for p in v2_p.pairs for m in (p.member_0, p.member_1)})
        assert not (leg_fs_fc & {(float(m.metadata.sample_rate_hz), float(m.metadata.center_freq_hz)) for p in v2_p.pairs for m in (p.member_0, p.member_1)})
        assert not (leg_nv & {int(m.n_valid) for p in v2_p.pairs for m in (p.member_0, p.member_1)})

    # Hard-block legacy split & legacy results_phase1_5 under dev-micro and clean-rerun
    for m_name in ("dev-micro", "clean-rerun"):
        with pytest.raises(ValueError):
            p15.run_phase1_5_diagnostic(dry_run=True, output_dir=tmp_path / "out", mode=m_name, split_namespace="phase1_5_legacy_v1")
        with pytest.raises(ValueError):
            p15.run_phase1_5_diagnostic(dry_run=True, output_dir=tmp_path / "results_phase1_5", mode=m_name)

    for bad_ns in ("phase1_5_v2_sealed", "sealed", "SEALED_TEST", "phase1_5_sealed", "phase1_5_clean_v2"):
        with pytest.raises(ValueError):
            p15.run_phase1_5_diagnostic(dry_run=True, output_dir=tmp_path / "out_sealed", mode="dev-micro", split_namespace=bad_ns)


# ---------------------------------------------------------------------------
# Test 10: Remediation 3 — Falsifiable JSON/Unit/Evidence Scorer & 3-Tier Oracle
# ---------------------------------------------------------------------------


def test_scorer_falsifiable_gold_units_wrong_sign_unit_and_missing_evidence() -> None:
    dev_f = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev", num_pairs=8)
    for pair in dev_f.pairs:
        for m in (pair.member_0, pair.member_1):
            det_gold = p15.score_decoded_json_detailed(
                m.gold_json,
                required_slots=m.required_slots,
                targets=m.targets,
                gold_evidence=m.gold_evidence,
                window_total_samples=PAGE_SAMPLES,
                sample_rate_hz=m.metadata.sample_rate_hz,
            )
            assert det_gold["schema_valid"] is True
            assert det_gold["required_slots_match"] is True
            assert det_gold["gold_evidence_match"] is True
            assert det_gold["value_correct"] is True
            assert det_gold["correct"] is True

            # Cross-unit valid conversion (Hz <-> kHz, Hz -> MHz) -> 100% pass
            pay = json.loads(m.gold_json)
            val = float(pay["items"][0]["value"])
            if m.unit == "Hz":
                pay["items"][0]["value"] = val / 1000.0
                pay["items"][0]["unit"] = "kHz"
            else:
                pay["items"][0]["value"] = val * 1000.0
                pay["items"][0]["unit"] = "Hz"
            det_cu = p15.score_decoded_json_detailed(
                json.dumps(pay),
                required_slots=m.required_slots,
                targets=m.targets,
                gold_evidence=m.gold_evidence,
                window_total_samples=PAGE_SAMPLES,
                sample_rate_hz=m.metadata.sample_rate_hz,
            )
            assert det_cu["correct"] is True

    m_test = dev_f.pairs[0].member_0
    base_pay = json.loads(m_test.gold_json)

    # Wrong sign -> FAIL
    bad_sign = json.loads(m_test.gold_json)
    bad_sign["items"][0]["value"] = -float(bad_sign["items"][0]["value"])
    det_bs = p15.score_decoded_json_detailed(
        json.dumps(bad_sign), required_slots=m_test.required_slots, targets=m_test.targets,
        gold_evidence=m_test.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m_test.metadata.sample_rate_hz,
    )
    assert det_bs["schema_valid"] is True and det_bs["gold_evidence_match"] is True and det_bs["value_correct"] is False and det_bs["correct"] is False

    # Wrong unit -> FAIL
    for bad_u in ("dB", "samples", "bogus"):
        bu = json.loads(m_test.gold_json)
        bu["items"][0]["unit"] = bad_u
        det_bu = p15.score_decoded_json_detailed(
            json.dumps(bu), required_slots=m_test.required_slots, targets=m_test.targets,
            gold_evidence=m_test.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m_test.metadata.sample_rate_hz,
        )
        assert det_bu["value_correct"] is False and det_bu["correct"] is False

    # Missing / empty / wrong evidence -> FAIL
    empty_ev = dict(base_pay, evidence=[])
    det_ee = p15.score_decoded_json_detailed(
        json.dumps(empty_ev), required_slots=m_test.required_slots, targets=m_test.targets,
        gold_evidence=m_test.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m_test.metadata.sample_rate_hz,
    )
    assert det_ee["evidence_nonempty"] is False and det_ee["gold_evidence_match"] is False and det_ee["correct"] is False

    wrong_ev = dict(base_pay, evidence=[[0, 64]])
    det_we = p15.score_decoded_json_detailed(
        json.dumps(wrong_ev), required_slots=m_test.required_slots, targets=m_test.targets,
        gold_evidence=m_test.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m_test.metadata.sample_rate_hz,
    )
    assert det_we["evidence_exact_match"] is False and det_we["gold_evidence_match"] is False and det_we["correct"] is False

    # Slot mismatch -> FAIL
    bad_slot = json.loads(m_test.gold_json)
    bad_slot["items"][0]["slot"] = "wrong_slot"
    det_sl = p15.score_decoded_json_detailed(
        json.dumps(bad_slot), required_slots=m_test.required_slots, targets=m_test.targets,
        gold_evidence=m_test.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m_test.metadata.sample_rate_hz,
    )
    assert det_sl["required_slots_match"] is False and det_sl["correct"] is False


def test_oracle_non_short_circuit_per_member_recording(monkeypatch: pytest.MonkeyPatch) -> None:
    torch.manual_seed(2029)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    tok = _TinyVocabTokenizer(vocab_size=512)
    pair = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev", num_pairs=4).pairs[0]
    m0, m1 = pair.member_0, pair.member_1

    calls: list[str] = []

    def _mock_decode(*, session_p, max_new_tokens, **kw):
        # Differentiate Tier 2 vs Tier 3 via max_new_tokens (Tier 2 <= 16, Tier 3 == 64)
        if int(max_new_tokens) <= 16:
            return {"text": "A", "token_ids": [10], "num_tokens": 1, "stop_reason": "eos"}
        idx = len(calls)
        calls.append(f"m{idx}")
        if idx == 0:
            # Member 0 fails (invalid JSON + max_new_tokens truncation)
            return {"text": '{"v":1,"start_sample":0}', "token_ids": [10] * 64, "num_tokens": 64, "stop_reason": "max_new_tokens"}
        # Member 1 succeeds!
        return {"text": m1.gold_json, "token_ids": [10, 11], "num_tokens": 2, "stop_reason": "eos"}

    monkeypatch.setattr(p15, "run_short_greedy_decode_with_info", _mock_decode)
    ores = p15._eval_oracle_pair_3tier(
        m0=m0,
        m1=m1,
        text_backbone=tb,
        lm_head=tiny.lm_head,
        embed_layer=tiny.get_input_embeddings(),
        tokenizer=tok,
        text_config=None,
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        gate_mode="frozen",
        max_greedy_tokens=64,
    )
    assert calls == ["m0", "m1"]  # Non-short-circuit: m1 evaluated despite m0 failure!
    assert ores["oracle_m0"]["tier3"]["correct"] is False
    assert ores["oracle_m0"]["tier3"]["stop_reason"] == "max_new_tokens"
    assert ores["oracle_m1"]["tier3"]["correct"] is True
    assert ores["oracle_m1"]["tier3"]["stop_reason"] == "eos"
    assert ores["oracle_m1"]["tier3"]["required_slots_match"] is True
    assert ores["oracle_m1"]["tier3"]["gold_evidence_match"] is True
    assert ores["tier3_both_correct"] is False

    rec = {
        "pair_id": pair.pair_id,
        "freq_pair_type": pair.freq_pair_type,
        "oracle_m0": ores["oracle_m0"],
        "oracle_m1": ores["oracle_m1"],
    }
    agg = p15.aggregate_oracle_3tier_metrics([rec])
    assert agg["overall"]["tier3_member_acc"] == 0.5
    assert agg["overall"]["tier3_pair_both_correct_acc"] == 0.0
    assert agg["overall"]["tier3_max_new_tokens_trunc_rate"] == 0.5


def test_oracle_3tier_same_sign_cross_sign_and_bpe_disclosure() -> None:
    torch.manual_seed(2030)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    tok = _TinyVocabTokenizer(vocab_size=512)
    # _TinyVocabTokenizer has merge_digraphs=(":-", 'Hz"') -> triggers BPE cross-sign merge!
    dev_f = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev", num_pairs=4)
    same_p = next(p for p in dev_f.pairs if p.freq_pair_type == "same_sign")
    cross_p = next(p for p in dev_f.pairs if p.freq_pair_type == "cross_sign")

    # Constant "A"-biased LM head: Tier 1a fwd>0 but swp<0 -> swap_consistent_correct MUST be False!
    id_A = p15._tokenize_ids(tok, "A")[0]
    id_B = p15._tokenize_ids(tok, "B")[0]

    class _BiasALM(torch.nn.Module):
        def forward(self, h: torch.Tensor) -> torch.Tensor:
            out = torch.zeros((h.shape[0], h.shape[1], 512), dtype=torch.float32)
            out[:, :, id_A] = 3.0
            out[:, :, id_B] = -3.0
            return out

    recs = []
    for p in (same_p, cross_p):
        ores = p15._eval_oracle_pair_3tier(
            m0=p.member_0,
            m1=p.member_1,
            text_backbone=tb,
            lm_head=_BiasALM(),
            embed_layer=tiny.get_input_embeddings(),
            tokenizer=tok,
            text_config=None,
            device=torch.device("cpu"),
            embed_dtype=torch.float32,
            gate_mode="frozen",
            max_greedy_tokens=4,
        )
        assert ores["tier1a_both_correct"] is False
        recs.append({"pair_id": p.pair_id, "freq_pair_type": p.freq_pair_type, **ores})

    agg = p15.aggregate_oracle_3tier_metrics(recs)
    assert agg["subgroups"]["same_sign"]["n_pairs"] == 1
    assert agg["subgroups"]["cross_sign"]["n_pairs"] == 1
    assert agg["bpe_disclosure"]["bpe_cross_sign_merge_count"] == 0


# ---------------------------------------------------------------------------
# Test 11: Remediation 4 — --mode dev-micro & --mode clean-rerun CLI & Sync
# ---------------------------------------------------------------------------


def test_cli_modes_dev_micro_and_clean_rerun_guardrails_and_dry_run(tmp_path: Path) -> None:
    # 1. dev-micro validation rejections
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--mode", "dev-micro", "--timeout-s", "601", "--dry-run"])
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--mode", "dev-micro", "--delta-cap-usd", "0.41", "--dry-run"])
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--mode", "dev-micro", "--include-amp-secondary", "--dry-run"])
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--mode", "dev-micro", "--amp-secondary-auto", "--dry-run"])
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--mode", "dev-micro", "--out-dir", "research/stage14_open_signal/results_phase1_5", "--dry-run"])
    with pytest.raises(ValueError):
        launcher_p15.parse_and_validate_args(["--mode", "clean-rerun", "--out-dir", "research/stage14_open_signal/results_phase1_5", "--dry-run"])

    # 2. Valid dev-micro & clean-rerun arg parsing + wall_cap_s
    args_dm = launcher_p15.parse_and_validate_args(["--mode", "dev-micro", "--dry-run"])
    assert args_dm.timeout_s == 600
    assert args_dm.delta_cap_usd == 0.40
    assert Path(args_dm.out_dir).name == "results_phase1_5_dev_micro"
    argv_dm = launcher_p15._build_remote_spa_argv(args_dm)
    assert "--mode" in argv_dm and "dev-micro" in argv_dm
    assert "--max-wall-time-s" in argv_dm and "540.0" in argv_dm

    args_cr = launcher_p15.parse_and_validate_args(["--mode", "clean-rerun", "--dry-run"])
    assert args_cr.timeout_s == 4200
    assert args_cr.delta_cap_usd == 1.50
    assert Path(args_cr.out_dir).name == "results_phase1_5_v2"

    # 3. Launcher --dry-run exits 0 for all modes
    assert launcher_p15.main(["--mode", "dev-micro", "--dry-run"]) == 0
    assert launcher_p15.main(["--mode", "clean-rerun", "--dry-run"]) == 0
    assert launcher_p15.main(["--dry-run"]) == 0

    # 4. Parameterized _sync_outputs_from_volume
    class _MockModeVol:
        def __init__(self, files: dict[str, bytes]) -> None:
            self._files = files

        def listdir(self, prefix: str, recursive: bool = True):
            p_norm = prefix.strip("/") + "/"
            return [SimpleNamespace(path=k, size=len(v), type=1) for k, v in self._files.items() if k.startswith(p_norm)]

        def read_file_into_fileobj(self, rel: str, wf) -> None:
            wf.write(self._files[rel])

    vol = _MockModeVol(
        {
            "results_phase1_5_dev_micro/phase1_5_dev_micro_report.json": b'{"ok": true}\n',
            "results_phase1_5_dev_micro/phase1_5_dev_micro_report.md": b"# Micro\n",
            "results_phase1_5_v2/phase1_5_host_spa_report.json": b'{"v2": true}\n',
        }
    )
    dm_sync = tmp_path / "dm_sync"
    s_dm = launcher_p15._sync_outputs_from_volume(work_vol=vol, out_dir=dm_sync, remote_results_subdir="results_phase1_5_dev_micro")
    assert set(s_dm["downloaded_results"]) == {"phase1_5_dev_micro_report.json", "phase1_5_dev_micro_report.md"}

    # 5. phase1_5_host_spa --mode dev-micro & --mode clean-rerun --dry-run
    out_dm = tmp_path / "p15_dm"
    assert p15.main(["--mode", "dev-micro", "--dry-run", "--output-dir", str(out_dm)]) == 0
    assert (out_dm / "phase1_5_dev_micro_report.json").is_file()
    assert (out_dm / "phase1_5_dev_micro_report.md").is_file()
    dm_rep = json.loads((out_dm / "phase1_5_dev_micro_report.json").read_text(encoding="utf-8"))
    assert dm_rep["run_profile"] == "dev-micro" and dm_rep["sealed_split"] is None

    out_cr = tmp_path / "p15_cr"
    assert p15.main(["--mode", "clean-rerun", "--dry-run", "--output-dir", str(out_cr)]) == 0
    assert (out_cr / "phase1_5_host_spa_report.json").is_file()
    cr_rep = json.loads((out_cr / "phase1_5_host_spa_report.json").read_text(encoding="utf-8"))
    assert cr_rep["run_profile"] == "clean-rerun" and cr_rep["sealed_split"] == "phase1_5_v2_sealed"


# ---------------------------------------------------------------------------
# Test 12: DynamicCache Schema Variants, JSON-Safe Mismatch & Carry-Forward Polishes
# ---------------------------------------------------------------------------


def test_extract_and_compare_full_cache_snapshot_all_conv_kernel_size_schemas(tmp_path: Path) -> None:
    from research.stage14_open_signal.phase1_legibility_probe import write_phase1_sanitized_json

    def _build_cache(
        *,
        cks: Any,
        has_prev: Any = None,
        record_past: Any = False,
        include_record_past: bool = True,
        conv_states: Any = "default",
        rec_states: Any = "default",
        keys: Any = "default",
        values: Any = "default",
        seq_len: int = 6,
        conv_dim: int = 8,
        extra_attn: bool = False,
    ) -> Any:
        dn = SimpleNamespace()
        if conv_states == "default":
            dn.conv_states = {0: torch.ones((1, conv_dim, 3), dtype=torch.float32)}
        else:
            dn.conv_states = conv_states
        if rec_states == "default":
            dn.recurrent_states = {0: torch.ones((1, 2, 4, 4), dtype=torch.float32) * 0.5}
        else:
            dn.recurrent_states = rec_states
        dn.has_previous_state = {0: True} if has_prev is None else has_prev
        if include_record_past:
            dn.record_past = record_past
        dn.conv_kernel_size = cks

        attn = SimpleNamespace()
        attn.keys = torch.ones((1, 2, seq_len, 4), dtype=torch.float32) if keys == "default" else keys
        attn.values = torch.ones((1, 2, seq_len, 4), dtype=torch.float32) * 2.0 if values == "default" else values
        layers = [dn, attn]
        if extra_attn:
            attn2 = SimpleNamespace(
                keys=torch.ones((1, 2, seq_len, 4), dtype=torch.float32),
                values=torch.ones((1, 2, seq_len, 4), dtype=torch.float32),
            )
            layers.append(attn2)
        return SimpleNamespace(layers=layers, get_seq_length=lambda: seq_len)

    fa_layers = frozenset({1})

    # 1. All conv_kernel_size schema variants + lossless JSON round-trip
    schema_cases = [
        ({0: 4}, {"0": 4}),
        ({1: 3, 0: 4}, {"0": 4, "1": 3}),
        ({0: 4, 1: 3}, {"0": 4, "1": 3}),
        ({0: None}, {"0": None}),
        ({}, {}),
        ((4,), [4]),
        ([4], [4]),
        ((), []),
        ([], []),
        (4, 4),
        (torch.tensor(4), 4),
        (torch.tensor([4, 2]), [4, 2]),
        (None, None),
    ]
    snaps: list[dict[str, Any]] = []
    for raw_cks, expected_cks in schema_cases:
        c = _build_cache(cks=raw_cks)
        snap = p15.extract_full_cache_snapshot(c, full_attn_layers=fa_layers, sig_start=2, sig_end=4)
        got_cks = snap["deltanet"][0]["conv_kernel_size"]
        assert got_cks == expected_cks
        # Deterministic key order + lossless JSON round-trip
        assert json.loads(json.dumps(got_cks)) == got_cks
        if isinstance(got_cks, dict):
            assert list(got_cks.keys()) == list(expected_cks.keys())
        snaps.append(snap)

    # 2. has_previous_state & missing/None tensor/record_past defensive variants
    s_dict_t = p15.extract_full_cache_snapshot(_build_cache(cks={0: 4}, has_prev={0: True}), full_attn_layers=fa_layers)
    s_bool_t = p15.extract_full_cache_snapshot(_build_cache(cks={0: 4}, has_prev=True), full_attn_layers=fa_layers)
    s_list_t = p15.extract_full_cache_snapshot(_build_cache(cks={0: 4}, has_prev=[True]), full_attn_layers=fa_layers)
    s_call_t = p15.extract_full_cache_snapshot(_build_cache(cks={0: 4}, has_prev=lambda: True), full_attn_layers=fa_layers)
    s_call_arg = p15.extract_full_cache_snapshot(_build_cache(cks={0: 4}, has_prev=lambda idx: idx == 0), full_attn_layers=fa_layers)
    assert all(s["deltanet"][0]["has_previous_state"] is True for s in (s_dict_t, s_bool_t, s_list_t, s_call_t, s_call_arg))

    s_none = p15.extract_full_cache_snapshot(
        _build_cache(
            cks={0: None},
            has_prev={0: False},
            include_record_past=False,
            conv_states={0: None},
            rec_states={0: None},
            keys=None,
            values=None,
            seq_len=0,
        ),
        full_attn_layers=fa_layers,
    )
    assert s_none["deltanet"][0]["conv_state"] is None
    assert s_none["deltanet"][0]["recurrent_state"] is None
    assert s_none["deltanet"][0]["has_previous_state"] is False
    assert s_none["deltanet"][0]["record_past"] is False
    assert s_none["deltanet"][0]["conv_kernel_size"] == {"0": None}
    assert s_none["full_attn"][1]["keys"] is None

    # 3. Equality checks: {0:4} vs {0:4}, {1:3, 0:4} vs {0:4, 1:3}, (4,) vs [4]
    cmp_dict = p15.compare_full_cache_snapshots(snaps[0], p15.extract_full_cache_snapshot(_build_cache(cks={0: 4}), full_attn_layers=fa_layers))
    assert cmp_dict["full_cache_equal"] is True
    assert cmp_dict["deltanet_flags_equal"] is True
    assert cmp_dict["first_diverging_cache_layer"] is None

    cmp_perm = p15.compare_full_cache_snapshots(snaps[1], snaps[2])
    assert cmp_perm["full_cache_equal"] is True
    assert cmp_perm["deltanet_flags_equal"] is True

    cmp_seq = p15.compare_full_cache_snapshots(snaps[5], snaps[6])
    assert cmp_seq["full_cache_equal"] is True
    assert cmp_seq["deltanet_flags_equal"] is True

    # 4. Falsifiable mismatches: {0: 4} vs {0: 5}, {}, None, and has_previous_state False
    snap_5 = p15.extract_full_cache_snapshot(_build_cache(cks={0: 5}), full_attn_layers=fa_layers)
    for bad_snap in (snap_5, snaps[4], snaps[-1]):
        cmp_bad = p15.compare_full_cache_snapshots(snaps[0], bad_snap)
        assert cmp_bad["full_cache_equal"] is False
        assert cmp_bad["deltanet_flags_equal"] is False
        assert cmp_bad["first_diverging_cache_layer"] == 0

    snap_prev_f = p15.extract_full_cache_snapshot(_build_cache(cks={0: 4}, has_prev={0: False}), full_attn_layers=fa_layers)
    cmp_pf = p15.compare_full_cache_snapshots(s_dict_t, snap_prev_f)
    assert cmp_pf["full_cache_equal"] is False
    assert cmp_pf["deltanet_flags_equal"] is False

    # 5. Shape mismatch and missing layer key emit None (not inf) and serialize cleanly via write_phase1_sanitized_json
    snap_shape_diff = p15.extract_full_cache_snapshot(_build_cache(cks={0: 4}, seq_len=8, conv_dim=12), full_attn_layers=fa_layers, sig_start=2, sig_end=4)
    cmp_shape = p15.compare_full_cache_snapshots(snaps[0], snap_shape_diff)
    assert cmp_shape["full_cache_equal"] is False
    assert cmp_shape["deltanet_conv_equal"] is False
    assert cmp_shape["deltanet_conv_max_abs"] is None
    assert cmp_shape["full_kv_max_abs"] is None
    write_phase1_sanitized_json(tmp_path / "cmp_shape.json", cmp_shape)

    snap_extra_layer = p15.extract_full_cache_snapshot(_build_cache(cks={0: 4}, extra_attn=True), full_attn_layers=frozenset({1, 2}), sig_start=2, sig_end=4)
    cmp_layer = p15.compare_full_cache_snapshots(snaps[0], snap_extra_layer)
    assert cmp_layer["full_cache_equal"] is False
    assert cmp_layer["layers_equal"] is False
    assert cmp_layer["full_kv_max_abs"] is None
    assert cmp_layer["deltanet_conv_max_abs"] is None
    write_phase1_sanitized_json(tmp_path / "cmp_layer.json", cmp_layer)

    # 6. NaN and NaN+inf propagation across keys/values/conv_state/recurrent_state and multi-layer 0.0 follow-up
    snap_nan_ref = {
        "layout": "dynamic_cache",
        "seq_length": 8,
        "sig_start": 2,
        "sig_end": 5,
        "full_attn": {
            3: {
                "keys": torch.ones((1, 2, 8, 4), dtype=torch.float32),
                "values": torch.ones((1, 2, 8, 4), dtype=torch.float32),
            }
        },
        "deltanet": {
            0: {
                "conv_state": torch.zeros((1, 4, 3), dtype=torch.float32),
                "recurrent_state": torch.zeros((1, 2, 4, 4), dtype=torch.float32),
                "has_previous_state": True,
                "record_past": False,
                "conv_kernel_size": {"0": 4},
            }
        },
    }
    snap_nan_vals = {
        "layout": "dynamic_cache",
        "seq_length": 8,
        "sig_start": 2,
        "sig_end": 5,
        "full_attn": {
            3: {
                "keys": torch.ones((1, 2, 8, 4), dtype=torch.float32),
                "values": torch.full((1, 2, 8, 4), float("nan"), dtype=torch.float32),
            }
        },
        "deltanet": {
            0: {
                "conv_state": torch.zeros((1, 4, 3), dtype=torch.float32),
                "recurrent_state": torch.full((1, 2, 4, 4), float("nan"), dtype=torch.float32),
                "has_previous_state": True,
                "record_past": False,
                "conv_kernel_size": {"0": 4},
            }
        },
    }
    cmp_nan_vals = p15.compare_full_cache_snapshots(snap_nan_ref, snap_nan_vals)
    assert cmp_nan_vals["full_cache_equal"] is False
    assert cmp_nan_vals["full_kv_equal"] is False
    assert cmp_nan_vals["pre_signal_kv_equal"] is False
    assert cmp_nan_vals["old_signal_kv_equal"] is False
    assert cmp_nan_vals["new_text_kv_equal"] is False
    assert cmp_nan_vals["deltanet_conv_equal"] is True
    assert cmp_nan_vals["deltanet_rec_equal"] is False
    assert cmp_nan_vals["full_kv_max_abs"] is None
    assert cmp_nan_vals["pre_signal_kv_max_abs"] is None
    assert cmp_nan_vals["old_signal_kv_max_abs"] is None
    assert cmp_nan_vals["new_text_kv_max_abs"] is None
    assert cmp_nan_vals["deltanet_conv_max_abs"] == 0.0
    assert cmp_nan_vals["deltanet_rec_max_abs"] is None
    assert cmp_nan_vals["per_layer_max_abs"][3] is None
    assert cmp_nan_vals["per_layer_max_abs"][0] is None
    nan_vals_json = tmp_path / "cmp_nan_vals.json"
    write_phase1_sanitized_json(nan_vals_json, cmp_nan_vals)
    loaded_nan_vals = json.loads(nan_vals_json.read_text(encoding="utf-8"))
    assert loaded_nan_vals["per_layer_max_abs"]["3"] is None
    assert loaded_nan_vals["per_layer_max_abs"]["0"] is None

    snap_nan_inf = {
        "layout": "dynamic_cache",
        "seq_length": 8,
        "sig_start": 2,
        "sig_end": 5,
        "full_attn": {
            3: {
                "keys": torch.full((1, 2, 8, 4), float("nan"), dtype=torch.float32),
                "values": torch.full((1, 2, 8, 4), float("inf"), dtype=torch.float32),
            }
        },
        "deltanet": {
            0: {
                "conv_state": torch.full((1, 4, 3), float("nan"), dtype=torch.float32),
                "recurrent_state": torch.full((1, 2, 4, 4), float("-inf"), dtype=torch.float32),
                "has_previous_state": True,
                "record_past": False,
                "conv_kernel_size": {"0": 4},
            }
        },
    }
    cmp_nan_inf = p15.compare_full_cache_snapshots(snap_nan_ref, snap_nan_inf)
    assert cmp_nan_inf["full_cache_equal"] is False
    assert cmp_nan_inf["full_kv_max_abs"] is None
    assert cmp_nan_inf["pre_signal_kv_max_abs"] is None
    assert cmp_nan_inf["old_signal_kv_max_abs"] is None
    assert cmp_nan_inf["new_text_kv_max_abs"] is None
    assert cmp_nan_inf["deltanet_conv_max_abs"] is None
    assert cmp_nan_inf["deltanet_rec_max_abs"] is None
    assert cmp_nan_inf["per_layer_max_abs"][3] is None
    assert cmp_nan_inf["per_layer_max_abs"][0] is None
    write_phase1_sanitized_json(tmp_path / "cmp_nan_inf.json", cmp_nan_inf)

    # Layer-0 NaN followed by Layer-1 0.0 diff (must not swallow NaN on subsequent layer),
    # plus finite pre_signal/old_signal alongside NaN in new_text only.
    val_new_only_nan = torch.ones((1, 2, 8, 4), dtype=torch.float32)
    val_new_only_nan[:, :, 5:, :] = float("nan")
    snap_multi_ref = {
        "layout": "dynamic_cache",
        "seq_length": 8,
        "sig_start": 2,
        "sig_end": 5,
        "full_attn": {
            0: {
                "keys": torch.ones((1, 2, 8, 4), dtype=torch.float32),
                "values": torch.ones((1, 2, 8, 4), dtype=torch.float32),
            },
            1: {
                "keys": torch.ones((1, 2, 8, 4), dtype=torch.float32),
                "values": torch.ones((1, 2, 8, 4), dtype=torch.float32),
            },
        },
        "deltanet": {
            2: {
                "conv_state": torch.zeros((1, 4, 3), dtype=torch.float32),
                "recurrent_state": torch.zeros((1, 2, 4, 4), dtype=torch.float32),
                "has_previous_state": True,
                "record_past": False,
                "conv_kernel_size": {"0": 4},
            },
            3: {
                "conv_state": torch.zeros((1, 4, 3), dtype=torch.float32),
                "recurrent_state": torch.zeros((1, 2, 4, 4), dtype=torch.float32),
                "has_previous_state": True,
                "record_past": False,
                "conv_kernel_size": {"0": 4},
            },
        },
    }
    snap_multi_nan = {
        "layout": "dynamic_cache",
        "seq_length": 8,
        "sig_start": 2,
        "sig_end": 5,
        "full_attn": {
            0: {
                "keys": torch.ones((1, 2, 8, 4), dtype=torch.float32),
                "values": val_new_only_nan,
            },
            1: {
                "keys": torch.ones((1, 2, 8, 4), dtype=torch.float32),
                "values": torch.ones((1, 2, 8, 4), dtype=torch.float32),
            },
        },
        "deltanet": {
            2: {
                "conv_state": torch.full((1, 4, 3), float("nan"), dtype=torch.float32),
                "recurrent_state": torch.zeros((1, 2, 4, 4), dtype=torch.float32),
                "has_previous_state": True,
                "record_past": False,
                "conv_kernel_size": {"0": 4},
            },
            3: {
                "conv_state": torch.zeros((1, 4, 3), dtype=torch.float32),
                "recurrent_state": torch.zeros((1, 2, 4, 4), dtype=torch.float32),
                "has_previous_state": True,
                "record_past": False,
                "conv_kernel_size": {"0": 4},
            },
        },
    }
    cmp_multi = p15.compare_full_cache_snapshots(snap_multi_ref, snap_multi_nan)
    assert cmp_multi["full_cache_equal"] is False
    assert cmp_multi["pre_signal_kv_equal"] is True
    assert cmp_multi["pre_signal_kv_max_abs"] == 0.0
    assert cmp_multi["old_signal_kv_equal"] is True
    assert cmp_multi["old_signal_kv_max_abs"] == 0.0
    assert cmp_multi["new_text_kv_equal"] is False
    assert cmp_multi["new_text_kv_max_abs"] is None
    assert cmp_multi["full_kv_equal"] is False
    assert cmp_multi["full_kv_max_abs"] is None
    assert cmp_multi["deltanet_conv_equal"] is False
    assert cmp_multi["deltanet_conv_max_abs"] is None
    assert cmp_multi["deltanet_rec_equal"] is True
    assert cmp_multi["deltanet_rec_max_abs"] == 0.0
    assert cmp_multi["per_layer_max_abs"] == {0: None, 1: 0.0, 2: None, 3: 0.0}
    assert cmp_multi["first_diverging_cache_layer"] == 0
    write_phase1_sanitized_json(tmp_path / "cmp_multi_nan.json", cmp_multi)

    # 7. _coerce_slot0_bool edge cases (callable returning Mapping/list/Tensor, multi-element/empty Tensor)
    assert p15._coerce_slot0_bool(lambda: {0: False}) is False
    assert p15._coerce_slot0_bool(lambda: {"0": False}) is False
    assert p15._coerce_slot0_bool(lambda: {0: True}) is True
    assert p15._coerce_slot0_bool(lambda: [False]) is False
    assert p15._coerce_slot0_bool(torch.tensor([False, True])) is False
    assert p15._coerce_slot0_bool(torch.tensor([True, False])) is True
    assert p15._coerce_slot0_bool(torch.empty((0,), dtype=torch.bool)) is False
    assert p15._coerce_slot0_bool({0: torch.tensor([False, True])}) is False
    assert p15._coerce_slot0_bool(torch.tensor(False)) is False
    assert p15._coerce_slot0_bool({0: False}) is False
    assert p15._coerce_slot0_bool({"0": False}) is False
    assert p15._coerce_slot0_bool([False]) is False
    assert p15._coerce_slot0_bool(None) is False


def test_amp_secondary_unchanged_fact_evidence_and_dev_micro_contract_clean(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    torch.manual_seed(2031)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    tok = _TinyVocabTokenizer(vocab_size=512)

    amp_pair = p15.generate_phase1_5_amplitude_suite("phase1_5_v2_dev", num_pairs=4).pairs[0]
    m0, m1 = amp_pair.member_0, amp_pair.member_1
    # Confirm amp_secondary primary gold_evidence is two burst intervals, distinct from unchanged_fact [[0, n_valid]]
    assert m0.gold_evidence != ((0, int(m0.n_valid)),)
    assert m1.gold_evidence != ((0, int(m1.n_valid)),)

    def _run_amp_with_unchanged(unch_pair_texts: tuple[str, str]) -> dict[str, Any]:
        # Track intact (2 primary + 2 unch + 2 noop_primary + 2 noop_unch) vs donor interventions via adapter_revision
        counters = {"intact": 0, "same_truth_donor": 0, "anti_truth_donor": 0}

        def _fake_decode(*, session_p, **kw):
            rev = str(getattr(session_p, "adapter_revision", ""))
            if "anti_truth_donor" in rev:
                c = counters["anti_truth_donor"]
                counters["anti_truth_donor"] += 1
                if c < 2:
                    return {"text": "{}", "token_ids": [10], "num_tokens": 1, "stop_reason": "eos"}
                return {"text": unch_pair_texts[c - 2], "token_ids": [10], "num_tokens": 1, "stop_reason": "eos"}
            if "same_truth_donor" in rev:
                counters["same_truth_donor"] += 1
                return {"text": "{}", "token_ids": [10], "num_tokens": 1, "stop_reason": "eos"}
            c = counters["intact"]
            counters["intact"] += 1
            if c in (2, 3):
                return {"text": unch_pair_texts[c - 2], "token_ids": [10], "num_tokens": 1, "stop_reason": "eos"}
            if c in (6, 7):
                return {"text": unch_pair_texts[c - 6], "token_ids": [10], "num_tokens": 1, "stop_reason": "eos"}
            return {"text": "{}", "token_ids": [10], "num_tokens": 1, "stop_reason": "eos"}

        with monkeypatch.context() as mp:
            mp.setattr(p15, "run_short_greedy_decode_with_info", _fake_decode)
            return p15._evaluate_pair_on_host(
                pair=amp_pair,
                text_backbone=tb,
                lm_head=tiny.lm_head,
                embed_layer=tiny.get_input_embeddings(),
                frontend=fe,
                tokenizer=tok,
                text_config=None,
                device=torch.device("cpu"),
                embed_dtype=torch.float32,
                gate_mode="frozen",
                run_greedy=True,
                max_greedy_tokens=4,
                amp_routing_mode="none",
            )

    # Valid unchanged_gold_json (evidence [[0, n_valid]]) -> MUST PASS across intact, donor swap, and noop
    rec_ok = _run_amp_with_unchanged((m0.unchanged_gold_json, m1.unchanged_gold_json))
    assert rec_ok["unchanged_intact_both_correct"] is True
    assert rec_ok["unchanged_after_swap_both_correct"] is True
    assert rec_ok["unchanged_still_correct_both"] is True
    assert rec_ok["noop_control"]["noop_unchanged_both_correct"] is True

    # Falsifiable: replacing unchanged evidence with burst gold_evidence -> MUST FAIL
    bad_u0 = json.loads(m0.unchanged_gold_json)
    bad_u0["evidence"] = [[int(s), int(e)] for s, e in m0.gold_evidence]
    bad_u1 = json.loads(m1.unchanged_gold_json)
    bad_u1["evidence"] = [[int(s), int(e)] for s, e in m1.gold_evidence]
    rec_bad = _run_amp_with_unchanged((json.dumps(bad_u0), json.dumps(bad_u1)))
    assert rec_bad["unchanged_intact_both_correct"] is False
    assert rec_bad["unchanged_after_swap_both_correct"] is False
    assert rec_bad["unchanged_still_correct_both"] is False
    assert rec_bad["noop_control"]["noop_unchanged_both_correct"] is False

    # Verify dev-micro contract_clean rejects genuine_greedy_reused_count > 0
    fake_model = SimpleNamespace(
        eval=lambda: None,
        model=SimpleNamespace(language_model=tb),
        lm_head=tiny.lm_head,
        get_input_embeddings=lambda: tiny.get_input_embeddings(),
        config=SimpleNamespace(text_config=None),
    )
    fake_parity = {
        "ptrs_disjoint": True,
        "storages_disjoint": True,
        "root_invariant": True,
        "hidden_max_abs_diff": 0.0,
        "logits_max_abs_diff": 0.0,
        "decision_flips": 0,
        "same_segment_fork_parity": {
            "passed": True,
            "full_cache_equal": True,
            "required_cache_fields_present": True,
            "all_finite": True,
            "cache_position_observed": True,
            "layer_mask_and_offset_ok": True,
            "order_invariant": True,
            "hidden_max_abs_diff": 0.0,
            "pre_rmsnorm_max_abs_diff": 0.0,
            "logits_max_abs_diff": 0.0,
            "margin_max_abs_diff": 0.0,
            "full_ll_max_abs_diff": 0.0,
            "decision_flips": 0,
        },
        "full_vs_segmented_arithmetic": {"passed": True},
    }
    monkeypatch.setattr(p15.torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(p15, "resolve_stage14b_checkpoint", lambda **kw: tmp_path / "dummy.pt")
    monkeypatch.setattr(p15, "load_stage14b_frontend_checkpoint", lambda *a, **kw: (fe, {}))
    monkeypatch.setattr(p15, "_load_frozen_qwen35", lambda **kw: (fake_model, tok, {}))
    monkeypatch.setattr(p15, "_run_4way_parity_check_on_qwen", lambda **kw: dict(fake_parity))
    monkeypatch.setattr(p15, "_evaluate_pair_on_host", lambda **kw: {"kv_bit_identical_across_S_P_A": True})
    monkeypatch.setattr(p15, "fit_per_space_probe_directions", lambda *a, **kw: {})
    monkeypatch.setattr(
        p15,
        "evaluate_per_space_rt",
        lambda *a, **kw: {sp: {"conditions": {"F": {"A": {"reread_sign_acc": 0.0}}}} for sp in p15.PHASE1_5_STATE_SPACES},
    )
    monkeypatch.setattr(
        p15,
        "aggregate_donor_and_control_metrics",
        lambda *a, **kw: {
            "noop_max_abs_margin_drift": 0.0,
            "genuine_reused_intact_F_count": 0,
            "genuine_greedy_reused_count": 1,
            "oracle_3tier_summary": {"overall": {"tier1a_swap_consistent_pair_acc": 1.0}},
        },
    )
    rep_dm = p15.run_phase1_5_diagnostic(
        dry_run=False,
        output_dir=tmp_path / "dm_out",
        mode="dev-micro",
        ckpt_path=str(tmp_path / "dummy.pt"),
    )
    assert rep_dm["dev_micro_gates"]["contract_clean"] is False
    assert rep_dm["dev_micro_gates"]["genuine_donor_executed"] is False
    assert rep_dm["dev_micro_gates"]["ready_for_clean_rerun"] is False


# ---------------------------------------------------------------------------
# Test 13: Single-Load Zero-Mutation Host Restoration & Calibrated BudgetLedger
# ---------------------------------------------------------------------------


def test_single_load_host_restore_zero_mutation_and_preloaded_reuse(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from research.stage14_open_signal import launch_modal_stage15 as launcher_s15
    from research.stage14_open_signal.gated_lora import (
        PrefixLatchedLoRALinear,
        build_causal_gate_mask,
        inject_gated_lora_qwen35,
        modality_gate_context,
    )

    torch.manual_seed(2032)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    for p in tiny.parameters():
        p.requires_grad_(False)
    tiny.model.visual = None

    pre_params = {k: v.detach().clone() for k, v in tiny.named_parameters()}
    pre_buffers = {k: v.detach().clone() for k, v in tiny.named_buffers()}
    pre_module_types = {k: type(m) for k, m in tiny.named_modules()}
    pre_state_keys = list(tiny.state_dict().keys())

    # Apply the exact mutations executed inside _run_phase1_5_dispatch_and_bypass_probe
    inject_gated_lora_qwen35(tiny, rank=32, alpha=32.0, dropout=0.0, freeze_base=True)
    assert sum(1 for m in tiny.modules() if isinstance(m, PrefixLatchedLoRALinear)) > 0

    tiny.train()
    for ly in tiny.model.language_model.layers:
        ly.gradient_checkpointing = True
        ly._gradient_checkpointing_func = lambda fn, *a, **kw: fn(*a, **kw)

    hook_calls: list[int] = []
    h_handle = tiny.model.language_model.layers[0].register_forward_hook(lambda _m, _inp, _out: hook_calls.append(1))
    inp_ids = torch.randint(10, 500, (1, 16))
    smask = torch.zeros((1, 16), dtype=torch.bool)
    smask[:, 4:8] = True
    st_tr, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=16, signal_token_mask=smask)
    with modality_gate_context(st_tr):
        out = tiny(input_ids=inp_ids, use_cache=False)
        loss = out["logits"].float().pow(2).mean()
        loss.backward()
    assert len(hook_calls) == 1
    h_handle.remove()

    # Leave model in train() with non-zero LoRA grads to verify _restore_pristine_frozen_qwen35 cleans all state
    emb_stats = launcher_p15._restore_pristine_frozen_qwen35(tiny)

    assert list(tiny.state_dict().keys()) == pre_state_keys
    assert {k: type(m) for k, m in tiny.named_modules()} == pre_module_types
    assert sum(1 for m in tiny.modules() if isinstance(m, PrefixLatchedLoRALinear)) == 0
    assert tiny.training is False
    assert all(not m.training for m in tiny.modules())
    assert all((not p.requires_grad) and (p.grad is None) for p in tiny.parameters())
    for k, v in tiny.named_parameters():
        assert torch.equal(v, pre_params[k]), f"Parameter mutated: {k}"
    for k, v in tiny.named_buffers():
        assert torch.equal(v, pre_buffers[k]), f"Buffer mutated: {k}"
    for m in tiny.modules():
        assert getattr(m, "gradient_checkpointing", False) is False
        assert "_gradient_checkpointing_func" not in getattr(m, "__dict__", {})
        for hook_attr in ("_forward_hooks", "_forward_pre_hooks", "_backward_hooks", "_backward_pre_hooks"):
            assert not getattr(m, hook_attr, None)
    assert emb_stats["vocab_size"] == 512 and emb_stats["hidden_size"] == 320
    assert emb_stats["mean_l2_norm"] > 0.0 and emb_stats["median_l2_norm"] > 0.0

    # Falsifiable negative controls on preloaded_model validation
    tok = _TinyVocabTokenizer(vocab_size=512)
    with pytest.raises(ValueError, match="preloaded_tokenizer"):
        p15.run_phase1_5_diagnostic(dry_run=True, output_dir=tmp_path / "neg_notok", mode="dev-micro", preloaded_model=tiny)

    tiny_train = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).train()
    for p in tiny_train.parameters():
        p.requires_grad_(False)
    with pytest.raises((ValueError, RuntimeError)):
        p15.run_phase1_5_diagnostic(
            dry_run=True, output_dir=tmp_path / "neg_train", mode="dev-micro", preloaded_model=tiny_train, preloaded_tokenizer=tok
        )

    tiny_lora = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    inject_gated_lora_qwen35(tiny_lora, rank=4, alpha=4.0, freeze_base=True)
    for p in tiny_lora.parameters():
        p.requires_grad_(False)
    with pytest.raises((ValueError, RuntimeError)):
        p15.run_phase1_5_diagnostic(
            dry_run=True, output_dir=tmp_path / "neg_lora", mode="dev-micro", preloaded_model=tiny_lora, preloaded_tokenizer=tok
        )

    tiny_req = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    with pytest.raises((ValueError, RuntimeError)):
        p15.run_phase1_5_diagnostic(
            dry_run=True, output_dir=tmp_path / "neg_req", mode="dev-micro", preloaded_model=tiny_req, preloaded_tokenizer=tok
        )

    tiny_grad = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    for p in tiny_grad.parameters():
        p.requires_grad_(False)
    tiny_grad.lm_head.weight.grad = torch.zeros_like(tiny_grad.lm_head.weight)
    with pytest.raises((ValueError, RuntimeError)):
        p15.run_phase1_5_diagnostic(
            dry_run=True, output_dir=tmp_path / "neg_grad", mode="dev-micro", preloaded_model=tiny_grad, preloaded_tokenizer=tok
        )

    tiny_hook = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    for p in tiny_hook.parameters():
        p.requires_grad_(False)
    hk = tiny_hook.lm_head.register_forward_hook(lambda _m, _i, _o: None)
    try:
        with pytest.raises((ValueError, RuntimeError)):
            p15.run_phase1_5_diagnostic(
                dry_run=True, output_dir=tmp_path / "neg_hook", mode="dev-micro", preloaded_model=tiny_hook, preloaded_tokenizer=tok
            )
    finally:
        hk.remove()

    # Zero-duplicate-load proof: _load_frozen_qwen35 MUST NOT be called when preloaded_model is supplied
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    fake_parity = {
        "ptrs_disjoint": True,
        "storages_disjoint": True,
        "root_invariant": True,
        "hidden_max_abs_diff": 0.0,
        "logits_max_abs_diff": 0.0,
        "decision_flips": 0,
        "same_segment_fork_parity": {
            "passed": True,
            "full_cache_equal": True,
            "required_cache_fields_present": True,
            "all_finite": True,
            "cache_position_observed": True,
            "layer_mask_and_offset_ok": True,
            "order_invariant": True,
            "hidden_max_abs_diff": 0.0,
            "pre_rmsnorm_max_abs_diff": 0.0,
            "logits_max_abs_diff": 0.0,
            "margin_max_abs_diff": 0.0,
            "full_ll_max_abs_diff": 0.0,
            "decision_flips": 0,
        },
        "full_vs_segmented_arithmetic": {"passed": True},
    }
    monkeypatch.setattr(p15.torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(p15, "resolve_stage14b_checkpoint", lambda **kw: tmp_path / "dummy.pt")
    monkeypatch.setattr(p15, "load_stage14b_frontend_checkpoint", lambda *a, **kw: (fe, {"sha256": "stub"}))
    monkeypatch.setattr(
        p15,
        "_load_frozen_qwen35",
        lambda **kw: (_ for _ in ()).throw(AssertionError("duplicate _load_frozen_qwen35 call")),
    )
    monkeypatch.setattr(p15, "_run_4way_parity_check_on_qwen", lambda **kw: dict(fake_parity))
    monkeypatch.setattr(p15, "_evaluate_pair_on_host", lambda **kw: {"kv_bit_identical_across_S_P_A": True})
    monkeypatch.setattr(p15, "fit_per_space_probe_directions", lambda *a, **kw: {})
    monkeypatch.setattr(
        p15,
        "evaluate_per_space_rt",
        lambda *a, **kw: {sp: {"conditions": {"F": {"A": {"reread_sign_acc": 0.0}}}} for sp in p15.PHASE1_5_STATE_SPACES},
    )
    monkeypatch.setattr(
        p15,
        "aggregate_donor_and_control_metrics",
        lambda *a, **kw: {
            "noop_max_abs_margin_drift": 0.0,
            "genuine_reused_intact_F_count": 0,
            "genuine_greedy_reused_count": 0,
            "oracle_3tier_summary": {"overall": {"tier1a_swap_consistent_pair_acc": 1.0}},
        },
    )

    out_preloaded = tmp_path / "preloaded_dm"
    rc_pre = p15.main(
        ["--mode", "dev-micro", "--gpu-run", "--output-dir", str(out_preloaded), "--ckpt-path", str(tmp_path / "dummy.pt")],
        preloaded_model=tiny,
        preloaded_tokenizer=tok,
        preloaded_emb_stats=emb_stats,
    )
    assert rc_pre == 0
    rep_pre = json.loads((out_preloaded / "phase1_5_dev_micro_report.json").read_text(encoding="utf-8"))
    assert rep_pre["emb_stats"] == emb_stats
    assert (out_preloaded / "dev_micro_preflight_snapshot.json").is_file()

    # Remote launcher wiring forwards restored model/tokenizer/emb_stats once & preserves monkeypatch compat
    forwarded: dict[str, Any] = {}

    def _fake_p15_main(argv=None, *, preloaded_model=None, preloaded_tokenizer=None, preloaded_emb_stats=None):
        forwarded["argv"] = list(argv or [])
        forwarded["preloaded_model"] = preloaded_model
        forwarded["preloaded_tokenizer"] = preloaded_tokenizer
        forwarded["preloaded_emb_stats"] = preloaded_emb_stats
        return 0

    with monkeypatch.context() as mp:
        mp.setattr(launcher_p15, "_assert_container_l4_bf16_gpu", lambda **kw: {"gpu_name": "NVIDIA L4"})
        mp.setattr(p15, "main", _fake_p15_main)
        mp.setattr(
            launcher_p15,
            "_run_phase1_5_dispatch_and_bypass_probe",
            lambda *, reuse_host_out=None, **kw: (
                reuse_host_out.update({"model": tiny, "tokenizer": tok, "emb_stats": emb_stats}) if reuse_host_out is not None else None,
                {"dispatch_eval": {"passed": True}, "clean_bypass_parity": {"clean_bypass_max_abs_diff": 0.0}},
            )[1],
        )
        res_impl = launcher_p15._execute_remote_phase1_5_impl(
            {"remote_out_dir": str(tmp_path / "rem_out"), "action_tag": "dm_test", "spa_argv": ["--mode", "dev-micro"]},
            work_vol=None,
        )
        assert res_impl["overall_rc"] == 0
        assert forwarded["preloaded_model"] is tiny
        assert forwarded["preloaded_tokenizer"] is tok
        assert forwarded["preloaded_emb_stats"] == emb_stats

        # Backwards-compat: monkeypatching launch_modal_stage15._run_container_dispatch_and_bypass_probe (no reuse_host_out) still works
        forwarded.clear()
        s15_calls: list[str] = []
        mp.setattr(
            launcher_s15,
            "_run_container_dispatch_and_bypass_probe",
            lambda **kw: (
                s15_calls.append(kw["action_tag"]),
                {"dispatch_eval": {"passed": True}, "clean_bypass_parity": {"clean_bypass_max_abs_diff": 0.0}},
            )[1],
        )
        res_compat = launcher_p15._execute_remote_phase1_5_impl(
            {"remote_out_dir": str(tmp_path / "rem_compat"), "action_tag": "dm_compat", "spa_argv": ["--mode", "dev-micro"]},
            work_vol=None,
        )
        assert res_compat["overall_rc"] == 0 and s15_calls == ["dm_compat"]
        assert forwarded["preloaded_model"] is None

    # Standalone dry-run & preloaded_model=None paths remain unchanged
    out_dry = tmp_path / "standalone_dry"
    assert p15.main(["--mode", "dev-micro", "--dry-run", "--output-dir", str(out_dry)]) == 0
    assert (out_dry / "phase1_5_dev_micro_report.json").is_file()


def test_dev_micro_calibrated_budget_ledger_and_wall_cap_guardrails(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # 1. Wall cap formula: 540.0s at timeout_s=600 (dev-micro) and 4080.0s at timeout_s=4200 (legacy/clean-rerun)
    args_dm = launcher_p15.parse_and_validate_args(["--mode", "dev-micro", "--dry-run"])
    argv_dm = launcher_p15._build_remote_spa_argv(args_dm)
    assert argv_dm[argv_dm.index("--max-wall-time-s") + 1] == "540.0"

    for m_full in ("legacy", "clean-rerun"):
        args_full = launcher_p15.parse_and_validate_args(["--mode", m_full, "--dry-run"])
        argv_full = launcher_p15._build_remote_spa_argv(args_full)
        assert argv_full[argv_full.index("--max-wall-time-s") + 1] == "4080.0"

    # Shared tiny mocks with fake monotonic clock to exercise real calibration + Ledger logic deterministically
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    for p in tiny.parameters():
        p.requires_grad_(False)
    tok = _TinyVocabTokenizer(vocab_size=512)
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    fake_parity = {
        "ptrs_disjoint": True,
        "storages_disjoint": True,
        "root_invariant": True,
        "hidden_max_abs_diff": 0.0,
        "logits_max_abs_diff": 0.0,
        "decision_flips": 0,
        "same_segment_fork_parity": {
            "passed": True,
            "full_cache_equal": True,
            "required_cache_fields_present": True,
            "all_finite": True,
            "cache_position_observed": True,
            "layer_mask_and_offset_ok": True,
            "order_invariant": True,
            "hidden_max_abs_diff": 0.0,
            "pre_rmsnorm_max_abs_diff": 0.0,
            "logits_max_abs_diff": 0.0,
            "margin_max_abs_diff": 0.0,
            "full_ll_max_abs_diff": 0.0,
            "decision_flips": 0,
        },
        "full_vs_segmented_arithmetic": {"passed": True},
    }

    clock = {"t": 1000.0}
    eval_phase = {"idx": 0}
    cal_dt = {"per_pair": 22.0}
    eval_dt = {"per_pair": 27.5}

    def _fake_eval_pair(**kw):
        if kw.get("run_greedy"):
            clock["t"] += float(eval_dt["per_pair"])
        else:
            clock["t"] += float(cal_dt["per_pair"])
        eval_phase["idx"] += 1
        return {"kv_bit_identical_across_S_P_A": True}

    monkeypatch.setattr(p15.time, "monotonic", lambda: clock["t"])
    monkeypatch.setattr(p15.torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(p15, "resolve_stage14b_checkpoint", lambda **kw: tmp_path / "dummy.pt")
    monkeypatch.setattr(p15, "load_stage14b_frontend_checkpoint", lambda *a, **kw: (fe, {}))
    monkeypatch.setattr(p15, "_run_4way_parity_check_on_qwen", lambda **kw: dict(fake_parity))
    monkeypatch.setattr(p15, "_evaluate_pair_on_host", _fake_eval_pair)
    monkeypatch.setattr(p15, "fit_per_space_probe_directions", lambda *a, **kw: {})
    monkeypatch.setattr(
        p15,
        "evaluate_per_space_rt",
        lambda *a, **kw: {sp: {"conditions": {"F": {"A": {"reread_sign_acc": 0.0}}}} for sp in p15.PHASE1_5_STATE_SPACES},
    )
    monkeypatch.setattr(
        p15,
        "aggregate_donor_and_control_metrics",
        lambda *a, **kw: {
            "noop_max_abs_margin_drift": 0.0,
            "genuine_reused_intact_F_count": 0,
            "genuine_greedy_reused_count": 0,
            "oracle_3tier_summary": {"overall": {"tier1a_swap_consistent_pair_acc": 1.0}},
        },
    )

    # 2. Realistic single-load timing: prior=130s, cal=88s (22s/pair -> floor 45s/pair -> est_eval=180s <= 540s), eval=110s -> PASS
    clock["t"] = 1000.0
    cal_dt["per_pair"] = 22.0
    eval_dt["per_pair"] = 27.5
    out_ok = tmp_path / "dm_ok"
    rep_ok = p15.run_phase1_5_diagnostic(
        dry_run=False,
        output_dir=out_ok,
        mode="dev-micro",
        prior_elapsed_s=130.0,
        max_wall_time_s=540.0,
        max_budget_usd=0.40,
        ckpt_path=str(tmp_path / "dummy.pt"),
        preloaded_model=tiny,
        preloaded_tokenizer=tok,
    )
    snap_ok = json.loads((out_ok / "dev_micro_preflight_snapshot.json").read_text(encoding="utf-8"))
    assert snap_ok["cal_wall_s"] == 88.0
    assert snap_ok["est_eval_batch_s"] == 180.0
    assert snap_ok["eval_allowed"] is True
    assert rep_ok["dev_micro_gates"]["within_budget_and_wall"] is True
    for st in ("host_ready", "p0_micro", "4way_fork_parity", "dev_micro_cal", "probe_fit", "dev_micro_eval", "report_written"):
        assert st in rep_ok["stage_timings_s"]
    assert rep_ok["budget_ledger"]["events"][-1]["batch"] == "dev_micro_eval"
    assert rep_ok["budget_ledger"]["events"][-1]["allowed"] is True

    # 3. Slow cal_wall_s (120 s/pair -> 120*1.35*4 = 648s > 540s) -> fail-fast BEFORE eval & STILL emits preflight snapshot
    clock["t"] = 2000.0
    cal_dt["per_pair"] = 120.0
    out_slow = tmp_path / "dm_slow"
    with pytest.raises(RuntimeError, match="BudgetLedger aborted before dev_micro_eval batch"):
        p15.run_phase1_5_diagnostic(
            dry_run=False,
            output_dir=out_slow,
            mode="dev-micro",
            prior_elapsed_s=100.0,
            max_wall_time_s=540.0,
            max_budget_usd=0.40,
            ckpt_path=str(tmp_path / "dummy.pt"),
            preloaded_model=tiny,
            preloaded_tokenizer=tok,
        )
    snap_slow = json.loads((out_slow / "dev_micro_preflight_snapshot.json").read_text(encoding="utf-8"))
    assert snap_slow["cal_wall_s"] == 480.0
    assert snap_slow["est_eval_batch_s"] == pytest.approx(648.0, abs=1e-3)
    assert snap_slow["eval_allowed"] is False
    assert snap_slow["budget_ledger"]["events"][-1]["allowed"] is False

    # 4. Large prior_elapsed_s: 355s clears cal (355+180=535<=540) then +20s cal -> 375+180=555>540 aborts at eval + snapshot;
    #    and 370s aborts at cal + snapshot; and over-$0.24 budget aborts at eval + snapshot
    clock["t"] = 3000.0
    cal_dt["per_pair"] = 5.0
    out_prior_eval = tmp_path / "dm_prior_eval"
    with pytest.raises(RuntimeError, match="BudgetLedger aborted before dev_micro_eval batch"):
        p15.run_phase1_5_diagnostic(
            dry_run=False,
            output_dir=out_prior_eval,
            mode="dev-micro",
            prior_elapsed_s=355.0,
            max_wall_time_s=540.0,
            max_budget_usd=0.40,
            ckpt_path=str(tmp_path / "dummy.pt"),
            preloaded_model=tiny,
            preloaded_tokenizer=tok,
        )
    assert (out_prior_eval / "dev_micro_preflight_snapshot.json").is_file()

    clock["t"] = 3500.0
    out_prior_cal = tmp_path / "dm_prior_cal"
    with pytest.raises(RuntimeError, match="BudgetLedger aborted before dev_micro_cal batch"):
        p15.run_phase1_5_diagnostic(
            dry_run=False,
            output_dir=out_prior_cal,
            mode="dev-micro",
            prior_elapsed_s=370.0,
            max_wall_time_s=540.0,
            max_budget_usd=0.40,
            ckpt_path=str(tmp_path / "dummy.pt"),
            preloaded_model=tiny,
            preloaded_tokenizer=tok,
        )
    assert (out_prior_cal / "dev_micro_preflight_snapshot.json").is_file()

    clock["t"] = 3800.0
    cal_dt["per_pair"] = 25.0
    out_overbudget = tmp_path / "dm_overbudget"
    with pytest.raises(RuntimeError, match="BudgetLedger aborted before dev_micro_eval batch"):
        p15.run_phase1_5_diagnostic(
            dry_run=False,
            output_dir=out_overbudget,
            mode="dev-micro",
            prior_elapsed_s=100.0,
            max_wall_time_s=540.0,
            max_budget_usd=0.24,
            ckpt_path=str(tmp_path / "dummy.pt"),
            preloaded_model=tiny,
            preloaded_tokenizer=tok,
        )
    snap_ob = json.loads((out_overbudget / "dev_micro_preflight_snapshot.json").read_text(encoding="utf-8"))
    assert snap_ob["eval_allowed"] is False and snap_ob["eval_projected_usd"] > 0.24

    # 5. within_budget_and_wall MUST be False if final_elapsed_s > max_wall_time_s even when cost <= $0.40
    clock["t"] = 4000.0
    cal_dt["per_pair"] = 20.0
    eval_dt["per_pair"] = 90.0  # pre-eval 130+80=210; 210+140=350<=540 (allowed), but actual eval takes 360 -> 570>540!
    out_overwall = tmp_path / "dm_overwall"
    rep_ow = p15.run_phase1_5_diagnostic(
        dry_run=False,
        output_dir=out_overwall,
        mode="dev-micro",
        prior_elapsed_s=130.0,
        max_wall_time_s=540.0,
        max_budget_usd=0.40,
        ckpt_path=str(tmp_path / "dummy.pt"),
        preloaded_model=tiny,
        preloaded_tokenizer=tok,
    )
    assert rep_ow["budget_ledger"]["final_estimated_cost_usd"] <= 0.40
    assert rep_ow["budget_ledger"]["final_elapsed_s"] > 540.0
    assert rep_ow["dev_micro_gates"]["within_budget_and_wall"] is False


# ---------------------------------------------------------------------------
# Test 14: §3.1 Contract Split, Layer cache_position, & 6-Class Fault Injection
# ---------------------------------------------------------------------------


def test_contract_split_fork_integrity_vs_full_segment_and_layer_cache_position() -> None:
    torch.manual_seed(3101)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval().double()
    dyn_bb = _StatefulDynamicCacheBackbone(tiny).eval()
    embed = tiny.get_input_embeddings()
    lm_head = tiny.lm_head

    root_toks = torch.randint(10, 500, (1, 4 + TOTAL_PAGE_TOKENS))
    root_emb = embed(root_toks)
    root_smask = torch.zeros((1, 4 + TOTAL_PAGE_TOKENS), dtype=torch.bool)
    root_smask[:, 4:] = True
    suf_emb = embed(torch.randint(10, 500, (1, 8)))
    lcp_emb = embed(torch.randint(10, 500, (1, 4)))

    clean = p15.verify_4way_fork_parity_ladder(
        text_backbone=dyn_bb,
        lm_head=lm_head,
        root_embeds=root_emb,
        root_signal_mask=root_smask,
        suffix_embeds=suf_emb,
        lcp_embeds=lcp_emb,
        text_config=dyn_bb.text_config,
        gate_mode="frozen",
        matrix_cases=("multi_tok_cont",),
    )
    assert clean["fork_integrity_ok"] is True
    assert clean["full_segment_equivalence_ok"] is True
    assert clean["causal_contract_scope"] == "cross_path_equivalent"
    assert clean["cache_position_observed"] is True
    assert clean["layer_mask_and_offset_ok"] is True
    assert clean["required_cache_fields_present"] is True
    assert clean["all_finite"] is True
    assert p15.check_fork_integrity_ok(clean) is True
    assert p15.check_full_segment_equivalence_ok(clean) is True

    # Controlled cross-path-only perturbation (> 0.1 hidden on full path without flips):
    # fork_integrity_ok MUST remain True while full_segment_equivalence_ok MUST be False (never relaxed!)
    full_total = int(root_emb.shape[1] + suf_emb.shape[1] + lcp_emb.shape[1])

    def _fvs_hook(_mod, _args, kw, out):
        ie = kw.get("inputs_embeds")
        if kw.get("cache") is None or (torch.is_tensor(ie) and int(ie.shape[1]) == full_total):
            out = dict(out)
            h = out["last_hidden_state"].clone()
            h[:, :-1, :] = h[:, :-1, :] + 0.35
            out["last_hidden_state"] = h
        return out

    hd_fvs = dyn_bb.register_forward_hook(_fvs_hook, with_kwargs=True)
    try:
        scoped = p15.verify_4way_fork_parity_ladder(
            text_backbone=dyn_bb,
            lm_head=lm_head,
            root_embeds=root_emb,
            root_signal_mask=root_smask,
            suffix_embeds=suf_emb,
            lcp_embeds=lcp_emb,
            text_config=dyn_bb.text_config,
            gate_mode="frozen",
            matrix_cases=("multi_tok_cont",),
        )
    finally:
        hd_fvs.remove()
    assert scoped["fork_integrity_ok"] is True
    assert scoped["full_segment_equivalence_ok"] is False
    assert scoped["causal_contract_scope"] == "segmented_path_only"
    assert p15.check_fork_integrity_ok(scoped) is True
    assert p15.check_full_segment_equivalence_ok(scoped) is False
    assert p15.check_gpu_fork_parity_ok(scoped) is False

    # Hardening: check_fork_integrity_ok MUST reject tampered numeric diffs/flips/missing/NaN/Inf even if passed=True
    import copy

    assert p15.check_fork_integrity_ok(copy.deepcopy(clean)) is True
    for diff_key in (
        "hidden_max_abs_diff",
        "pre_rmsnorm_max_abs_diff",
        "logits_max_abs_diff",
        "margin_max_abs_diff",
        "full_ll_max_abs_diff",
    ):
        for bad_val in (1e-5 + 1e-6, 0.1001, -1e-6, float("nan"), float("inf"), True):
            tampered = copy.deepcopy(clean)
            tampered["same_segment_fork_parity"]["passed"] = True
            tampered["same_segment_fork_parity"][diff_key] = bad_val
            assert p15.check_fork_integrity_ok(tampered) is False, (diff_key, bad_val)
        missing_k = copy.deepcopy(clean)
        missing_k["same_segment_fork_parity"]["passed"] = True
        del missing_k["same_segment_fork_parity"][diff_key]
        assert p15.check_fork_integrity_ok(missing_k) is False, diff_key

    for bad_flips in (1, 0.5, True):
        tampered_fl = copy.deepcopy(clean)
        tampered_fl["same_segment_fork_parity"]["passed"] = True
        tampered_fl["same_segment_fork_parity"]["decision_flips"] = bad_flips
        assert p15.check_fork_integrity_ok(tampered_fl) is False, bad_flips

    tampered_fin = copy.deepcopy(clean)
    tampered_fin["same_segment_fork_parity"]["passed"] = True
    tampered_fin["same_segment_fork_parity"]["all_finite"] = False
    assert p15.check_fork_integrity_ok(tampered_fin) is False

    boundary_ok = copy.deepcopy(clean)
    for diff_key in (
        "hidden_max_abs_diff",
        "pre_rmsnorm_max_abs_diff",
        "logits_max_abs_diff",
        "margin_max_abs_diff",
        "full_ll_max_abs_diff",
    ):
        boundary_ok["same_segment_fork_parity"][diff_key] = 1e-5
    assert p15.check_fork_integrity_ok(boundary_ok) is True


def test_fault_injection_6_classes_all_detected(monkeypatch: pytest.MonkeyPatch) -> None:
    torch.manual_seed(3102)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval().double()
    dyn_bb = _StatefulDynamicCacheBackbone(tiny).eval()
    embed = tiny.get_input_embeddings()
    lm_head = tiny.lm_head

    root_emb = embed(torch.randint(10, 500, (1, 4 + TOTAL_PAGE_TOKENS)))
    root_smask = torch.zeros((1, 4 + TOTAL_PAGE_TOKENS), dtype=torch.bool)
    root_smask[:, 4:] = True
    suf_emb = embed(torch.randint(10, 500, (1, 8)))
    lcp_emb = embed(torch.randint(10, 500, (1, 4)))

    def _run_ladder():
        return p15.verify_4way_fork_parity_ladder(
            text_backbone=dyn_bb,
            lm_head=lm_head,
            root_embeds=root_emb,
            root_signal_mask=root_smask,
            suffix_embeds=suf_emb,
            lcp_embeds=lcp_emb,
            text_config=dyn_bb.text_config,
            gate_mode="frozen",
            matrix_cases=("multi_tok_cont",),
        )

    # (a) Mask/offset mismatch: shift cache_position at decoder layer[0] by +1 on continuation
    def _shift_cp_hook(_mod, _args, kw):
        cp = kw.get("cache_position")
        if torch.is_tensor(cp) and int(cp[0].item()) > 0:
            kw["cache_position"] = cp + 1

    h_a = dyn_bb.layers[0].register_forward_pre_hook(_shift_cp_hook, with_kwargs=True)
    try:
        res_a = _run_ladder()
        assert res_a["fork_integrity_ok"] is False
        assert res_a["layer_mask_and_offset_ok"] is False
        assert p15.check_fork_integrity_ok(res_a) is False
    finally:
        h_a.remove()

    # (b) Dropped / shallow-aliased conv & recurrent state during fork()
    orig_fork = p15.ConversationSignalSession.fork

    def _shallow_alias_fork(self, **kw):
        # Shallow-alias DeltaNet conv/recurrent tensors without .clone()!
        cl = orig_fork(self, **kw)
        cl.past_key_values.layers[0].conv_states[0] = self.past_key_values.layers[0].conv_states[0]
        cl.past_key_values.layers[0].recurrent_states[0] = self.past_key_values.layers[0].recurrent_states[0]
        return cl

    with monkeypatch.context() as mp:
        mp.setattr(p15.ConversationSignalSession, "fork", _shallow_alias_fork)
        res_b1 = _run_ladder()
        assert res_b1["ptrs_disjoint"] is False
        assert res_b1["fork_integrity_ok"] is False

    def _dropped_conv_fork(self, **kw):
        cl = orig_fork(self, **kw)
        cl.past_key_values.layers[0].conv_states[0] = None
        return cl

    with monkeypatch.context() as mp:
        mp.setattr(p15.ConversationSignalSession, "fork", _dropped_conv_fork)
        res_b2 = _run_ladder()
        assert res_b2["required_cache_fields_present"] is False
        assert res_b2["fork_integrity_ok"] is False

    # (c) Sibling / P-state & root mutation during fork
    def _polluting_fork(self, **kw):
        cl = orig_fork(self, **kw)
        # Share layer 0 DeltaNet state container with parent so sibling advance_continuation mutates parent in-place!
        cl.past_key_values.layers[0] = self.past_key_values.layers[0]
        return cl

    with monkeypatch.context() as mp:
        mp.setattr(p15.ConversationSignalSession, "fork", _polluting_fork)
        res_c = _run_ladder()
        assert res_c["root_invariant"] is False
        assert res_c["fork_integrity_ok"] is False

    # (d) NaN/Inf in hidden/cache/logits EVEN when identical Inf == Inf on p3 & p4
    def _inf_layer_hook(_mod, _inp, out):
        t, st = out
        t2 = t.clone()
        t2[:, -1, 0] = float("inf")
        return (t2, st)

    h_d = dyn_bb.layers[0].inner.register_forward_hook(_inf_layer_hook)
    try:
        res_d = _run_ladder()
        assert res_d["all_finite"] is False
        assert res_d["fork_integrity_ok"] is False
        assert p15.check_fork_integrity_ok(res_d) is False
    finally:
        h_d.remove()

    # Also direct cache snapshot Inf == Inf must fail all_caches_finite & full_cache_equal
    inf_snap = {
        "seq_length": 4,
        "sig_start": 0,
        "sig_end": 2,
        "full_attn": {3: {"keys": torch.full((1, 1, 4, 2), float("inf")), "values": torch.ones((1, 1, 4, 2))}},
        "deltanet": {0: {"conv_state": torch.ones((1, 4, 3)), "recurrent_state": torch.ones((1, 1, 2, 2))}},
    }
    cmp_inf = p15.compare_full_cache_snapshots(inf_snap, inf_snap)
    assert cmp_inf["all_caches_finite"] is False
    assert cmp_inf["full_cache_equal"] is False

    # (e) Missing required cache fields (None == None on both paths)
    none_snap = {
        "seq_length": 4,
        "sig_start": 0,
        "sig_end": 2,
        "full_attn": {3: {"keys": torch.ones((1, 1, 4, 2)), "values": None}},
        "deltanet": {0: {"conv_state": None, "recurrent_state": torch.ones((1, 1, 2, 2))}},
    }
    cmp_none = p15.compare_full_cache_snapshots(none_snap, none_snap)
    assert cmp_none["required_cache_fields_present"] is False
    assert cmp_none["full_cache_equal"] is False

    # (f) Reversed execution order F,C,N vs N,C,F on _evaluate_pair_on_host + cross-condition state leak detection
    tiny_f = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb_f = _MockTinyBackbone(tiny_f).eval()
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    tok = _TinyVocabTokenizer(vocab_size=512)
    pair0 = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev_micro", num_pairs=4).pairs[0]
    rec_fcn = p15._evaluate_pair_on_host(
        pair=pair0, text_backbone=tb_f, lm_head=tiny_f.lm_head, embed_layer=tiny_f.get_input_embeddings(),
        frontend=fe, tokenizer=tok, text_config=None, device=torch.device("cpu"), embed_dtype=torch.float32,
        run_greedy=False, amp_routing_mode="none", suffix_order=("F", "C", "N", "Null"),
    )
    rec_ncf = p15._evaluate_pair_on_host(
        pair=pair0, text_backbone=tb_f, lm_head=tiny_f.lm_head, embed_layer=tiny_f.get_input_embeddings(),
        frontend=fe, tokenizer=tok, text_config=None, device=torch.device("cpu"), embed_dtype=torch.float32,
        run_greedy=False, amp_routing_mode="none", suffix_order=("N", "C", "F", "Null"),
    )
    for c_k in ("F", "C", "N"):
        assert abs(rec_fcn["cond_metrics"][c_k]["m_A"] - rec_ncf["cond_metrics"][c_k]["m_A"]) == 0.0
        assert abs(rec_fcn["cond_metrics"][c_k]["m_B"] - rec_ncf["cond_metrics"][c_k]["m_B"]) == 0.0

    # Inject state-leak across 3_then_4 / 4_then_3 order flip -> repeatability MUST catch it!
    leak_state = {"calls": 0}

    def _order_leak_hook(_mod, _args, _kw, out):
        leak_state["calls"] += 1
        out = dict(out)
        if leak_state["calls"] >= 14:  # second ladder call (4_then_3)
            out["last_hidden_state"] = out["last_hidden_state"] + 0.05
        return out

    hd_leak = dyn_bb.register_forward_hook(_order_leak_hook, with_kwargs=True)
    try:
        res_f = _run_ladder()
        assert res_f["repeatability"]["order_invariant"] is False
        assert res_f["fork_integrity_ok"] is False
    finally:
        hd_leak.remove()


# ---------------------------------------------------------------------------
# Test 15: Provenance Freezing, Receipt Gating ($0.00 GPU), & No "000" Placeholder
# ---------------------------------------------------------------------------


def test_provenance_freezing_and_dispatch_pin_mismatch_fail_fast(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(p15.torch.backends.cuda.matmul, "allow_tf32", False)
    monkeypatch.setattr(p15.torch.backends.cudnn, "allow_tf32", False)
    tok = _TinyVocabTokenizer(vocab_size=512)
    dev_dm = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev_micro", num_pairs=4)
    disp_ok = {
        "dispatch_eval": {
            "passed": True,
            "fast_stack_status": "partial_fla_only",
            "active_fast_kernels": {
                "causal_conv1d_fn": False,
                "causal_conv1d_update": False,
                "torch_chunk_gated_delta_rule": True,
                "torch_recurrent_gated_delta_rule": True,
            },
        }
    }
    prov = p15.collect_phase1_5_provenance(
        tokenizer=tok,
        split_namespace="phase1_5_v2_dev_micro",
        dev_split="phase1_5_v2_dev_micro",
        panels=(dev_dm,),
        dispatch_summary=disp_ok,
        declared_backend_pin="partial_fla_only",
        enforce_runtime_pins=True,
    )
    assert set(prov["code_sha256"].keys()) == set(p15.PHASE1_5_PROVENANCE_FILES)
    assert len(prov["split_and_seed_manifest"]["pair_manifest_sha256"]) == 64
    assert prov["kernel_backend_config"]["causal_conv1d_fallback_active"] is True
    assert prov["kernel_backend_config"]["fast_stack_status"] == "partial_fla_only"

    # Unexpected backend/fallback mismatch fails fast
    disp_bad = {
        "dispatch_eval": {
            "passed": True,
            "fast_stack_status": "partial_fla_only",
            "active_fast_kernels": {
                "causal_conv1d_fn": True,  # mismatch vs partial_fla_only fallback invariant
                "causal_conv1d_update": False,
                "torch_chunk_gated_delta_rule": True,
                "torch_recurrent_gated_delta_rule": True,
            },
        }
    }
    with pytest.raises(RuntimeError, match="causal_conv1d"):
        p15.collect_phase1_5_provenance(
            tokenizer=tok,
            panels=(dev_dm,),
            dispatch_summary=disp_bad,
            declared_backend_pin="partial_fla_only",
            enforce_runtime_pins=True,
        )

    # TF32 enabled fails fast
    monkeypatch.setattr(p15.torch.backends.cuda.matmul, "allow_tf32", True)
    with pytest.raises(RuntimeError, match="TF32"):
        p15.collect_phase1_5_provenance(
            tokenizer=tok,
            panels=(dev_dm,),
            dispatch_summary=disp_ok,
            enforce_runtime_pins=True,
        )


def test_dev_micro_no_000_receipt_emission_and_clean_rerun_gating_zero_gpu(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    for p in tiny.parameters():
        p.requires_grad_(False)
    tok = _TinyVocabTokenizer(vocab_size=512)
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    orig_cuda_tf32 = bool(p15.torch.backends.cuda.matmul.allow_tf32)
    orig_cudnn_tf32 = bool(p15.torch.backends.cudnn.allow_tf32)
    monkeypatch.setattr(p15.torch.backends.cuda.matmul, "allow_tf32", orig_cuda_tf32)
    monkeypatch.setattr(p15.torch.backends.cudnn, "allow_tf32", orig_cudnn_tf32)

    fake_parity = {
        "ptrs_disjoint": True,
        "storages_disjoint": True,
        "root_invariant": True,
        "fork_p_invariant": True,
        "pre_clone_eq_post_clone": True,
        "fork_integrity_ok": True,
        "full_segment_equivalence_ok": False,
        "causal_contract_scope": "segmented_path_only",
        "hidden_max_abs_diff": 4.2,
        "logits_max_abs_diff": 2.1,
        "decision_flips": 0,
        "same_segment_fork_parity": {
            "passed": True,
            "full_cache_equal": True,
            "required_cache_fields_present": True,
            "all_finite": True,
            "cache_position_observed": True,
            "layer_mask_and_offset_ok": True,
            "order_invariant": True,
            "hidden_max_abs_diff": 0.0,
            "pre_rmsnorm_max_abs_diff": 0.0,
            "logits_max_abs_diff": 0.0,
            "margin_max_abs_diff": 0.0,
            "full_ll_max_abs_diff": 0.0,
            "decision_flips": 0,
        },
        "full_vs_segmented_arithmetic": {"passed": False, "all_finite": True, "resolved_positions_match": True, "hidden_max_abs_diff": 4.2, "logits_max_abs_diff": 2.1, "decision_flips": 0},
    }
    monkeypatch.setattr(p15.torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(p15, "resolve_stage14b_checkpoint", lambda **kw: tmp_path / "dummy.pt")
    monkeypatch.setattr(p15, "load_stage14b_frontend_checkpoint", lambda *a, **kw: (fe, {"sha256": p15.STAGE14B_EXPECTED_SHA256}))
    monkeypatch.setattr(p15, "_run_4way_parity_check_on_qwen", lambda **kw: dict(fake_parity))
    monkeypatch.setattr(p15, "_evaluate_pair_on_host", lambda **kw: {"kv_bit_identical_across_S_P_A": True})
    monkeypatch.setattr(p15, "fit_per_space_probe_directions", lambda *a, **kw: {})
    monkeypatch.setattr(
        p15,
        "evaluate_per_space_rt",
        lambda *a, **kw: {sp: {"conditions": {"F": {"A": {"reread_sign_acc": 0.0}}}} for sp in p15.PHASE1_5_STATE_SPACES},
    )
    monkeypatch.setattr(
        p15,
        "aggregate_donor_and_control_metrics",
        lambda *a, **kw: {
            "noop_max_abs_margin_drift": 0.0,
            "genuine_reused_intact_F_count": 0,
            "genuine_greedy_reused_count": 0,
            "dev_invariant_baseline_ok": True,
            "oracle_3tier_summary": {
                "n_pairs": 4,
                "overall": {
                    "tier1a_swap_consistent_pair_acc": 1.0,
                    "tier1b_signed_dual_order_pair_acc": 1.0,
                    "tier1b_mean_ll_pair_acc": 1.0,
                    "tier1b_full_ll_pair_acc": 1.0,
                    "tier3_schema_valid_rate": 1.0,
                    "tier3_pair_both_correct_acc": 1.0,
                },
                "bpe_disclosure": {"bpe_cross_sign_merge_count": 0, "signed_equal_token_length_pair_count": 4},
            },
        },
    )

    out_dm = tmp_path / "dm_ready"
    rep_dm = p15.run_phase1_5_diagnostic(
        dry_run=False,
        output_dir=out_dm,
        mode="dev-micro",
        ckpt_path=str(tmp_path / "dummy.pt"),
        preloaded_model=tiny,
        preloaded_tokenizer=tok,
    )
    # Must NOT emit "000" placeholder; must gate contract_clean on fork_integrity_ok even if fvs=False
    assert rep_dm["pru_decision"]["pru_code"] == "NOT_EVALUATED"
    assert rep_dm["pru_decision"]["pru_evaluated"] is False
    assert rep_dm["dev_micro_gates"]["contract_clean"] is True
    assert rep_dm["dev_micro_gates"]["fork_integrity_ok"] is True
    assert rep_dm["dev_micro_gates"]["full_segment_equivalence_ok"] is False
    assert rep_dm["dev_micro_gates"]["causal_contract_scope"] == "segmented_path_only"
    assert rep_dm["dev_micro_gates"]["ready_for_clean_rerun"] is True
    rcpt_p = out_dm / p15.PHASE1_5_DEFAULT_RECEIPT_FILENAME
    assert rcpt_p.is_file()

    # Refusal tests in BOTH phase1_5_host_spa.py AND launch_modal_phase1_5.py ($0.00 GPU spend)
    monkeypatch.setattr(launcher_p15, "_import_modal", lambda: (_ for _ in ()).throw(AssertionError("GPU launch forbidden")))
    # 1) Missing receipt
    missing_p = tmp_path / "does_not_exist.json"
    with pytest.raises(RuntimeError, match="clean-rerun blocked"):
        p15.run_phase1_5_diagnostic(dry_run=False, output_dir=tmp_path / "cr1", mode="clean-rerun", receipt_path=missing_p)
    with pytest.raises(RuntimeError, match="refused"):
        launcher_p15.main(["--mode", "clean-rerun", "--out-dir", str(tmp_path / "cr_m1"), "--receipt-path", str(missing_p)])

    # 2) Receipt with ready_for_clean_rerun=False
    bad_false_p = tmp_path / "bad_false_receipt.json"
    rcpt_obj = json.loads(rcpt_p.read_text(encoding="utf-8"))
    rcpt_obj["ready_for_clean_rerun"] = False
    bad_false_p.write_text(json.dumps(rcpt_obj), encoding="utf-8")
    with pytest.raises(RuntimeError, match="clean-rerun blocked"):
        p15.run_phase1_5_diagnostic(dry_run=False, output_dir=tmp_path / "cr2", mode="clean-rerun", receipt_path=bad_false_p)
    with pytest.raises(RuntimeError, match="refused"):
        launcher_p15.main(["--mode", "clean-rerun", "--out-dir", str(tmp_path / "cr_m2"), "--receipt-path", str(bad_false_p)])

    # 3) Stale provenance hash receipt
    stale_p = tmp_path / "stale_receipt.json"
    rcpt_stale = json.loads(rcpt_p.read_text(encoding="utf-8"))
    rcpt_stale["provenance"]["code_sha256"]["phase1_5_host_spa.py"] = "0" * 64
    stale_p.write_text(json.dumps(rcpt_stale), encoding="utf-8")
    with pytest.raises(RuntimeError, match="clean-rerun blocked"):
        p15.run_phase1_5_diagnostic(dry_run=False, output_dir=tmp_path / "cr3", mode="clean-rerun", receipt_path=stale_p)
    with pytest.raises(RuntimeError, match="refused"):
        launcher_p15.main(["--mode", "clean-rerun", "--out-dir", str(tmp_path / "cr_m3"), "--receipt-path", str(stale_p)])

    # 4) Valid receipt passes WITHOUT allow_tf32=False monkeypatching (e.g. Windows CPU default cudnn.allow_tf32=True)
    # Restore default/CPU TF32 flags via monkeypatch (since dev-micro above disabled TF32 globally in-process).
    monkeypatch.setattr(p15.torch.backends.cuda.matmul, "allow_tf32", orig_cuda_tf32)
    monkeypatch.setattr(p15.torch.backends.cudnn, "allow_tf32", True)

    cur_prov_cpu_default = p15.collect_phase1_5_provenance(
        split_namespace="phase1_5_clean_v2",
        dev_split="phase1_5_v2_dev",
        sealed_split="phase1_5_v2_sealed",
        probe_train_split="phase1_5_v2_probe_train",
        declared_backend_pin="partial_fla_only",
        enforce_runtime_pins=False,
    )
    assert cur_prov_cpu_default["provenance_ok"] is True
    assert cur_prov_cpu_default["kernel_backend_config"]["cudnn_allow_tf32"] is True
    gate_cpu_ok = p15.verify_clean_rerun_receipt(rcpt_p, current_provenance=cur_prov_cpu_default)
    assert gate_cpu_ok["passed"] is True, gate_cpu_ok

    with monkeypatch.context() as mc_cpu:
        mc_cpu.setattr(p15.torch.cuda, "is_available", lambda: False)
        dry_ok = p15.run_phase1_5_diagnostic(
            dry_run=True,
            output_dir=tmp_path / "cr_dry_ok",
            mode="clean-rerun",
            receipt_path=rcpt_p,
        )
        assert dry_ok["receipt_gate"]["passed"] is True

        _ = capsys.readouterr()
        assert (
            launcher_p15.main(
                ["--mode", "clean-rerun", "--dry-run", "--out-dir", str(tmp_path / "cr_m_dry_ok"), "--receipt-path", str(rcpt_p)]
            )
            == 0
        )
        lch_dry_plan = json.loads(capsys.readouterr().out)
        assert lch_dry_plan["receipt_gate"]["passed"] is True

    # Falsifiable TF32 receipt checks:
    # (a) Receipt recorded with cudnn_allow_tf32=True MUST be rejected by BOTH p15 and launcher_p15
    bad_tf32_p = tmp_path / "bad_tf32_receipt.json"
    rcpt_tf32 = json.loads(rcpt_p.read_text(encoding="utf-8"))
    rcpt_tf32["provenance"]["kernel_backend_config"]["cudnn_allow_tf32"] = True
    bad_tf32_p.write_text(json.dumps(rcpt_tf32), encoding="utf-8")
    with pytest.raises(RuntimeError, match="receipt_tf32_enabled"):
        p15.run_phase1_5_diagnostic(dry_run=False, output_dir=tmp_path / "cr_tf32_1", mode="clean-rerun", receipt_path=bad_tf32_p)
    with pytest.raises(RuntimeError, match="receipt_tf32_enabled"):
        launcher_p15.main(["--mode", "clean-rerun", "--out-dir", str(tmp_path / "cr_tf32_2"), "--receipt-path", str(bad_tf32_p)])

    # (b) check_current_tf32=True MUST reject current_tf32_enabled when live runtime still has TF32 enabled
    gate_cur_tf32 = p15.verify_clean_rerun_receipt(rcpt_p, current_provenance=cur_prov_cpu_default, check_current_tf32=True)
    assert gate_cur_tf32["passed"] is False
    assert "current_tf32_enabled" in gate_cur_tf32["mismatches"]

    # (c) split_namespace / dev_split / sealed_split mismatches MUST be rejected across p15 and launcher_p15
    ns_cases = [
        ("legacy_v1", {"split_namespace": "phase1_5_legacy_v1"}, "split_namespace"),
        ("bogus_ns", {"split_namespace": "mismatched_bogus_ns"}, "split_namespace"),
        ("wrong_dev_split", {"split_namespace": "phase1_5_v2_dev_micro", "dev_split": "phase1_5_v2_dev"}, "dev_split"),
        (
            "non_null_sealed_split",
            {"split_namespace": "phase1_5_v2_dev_micro", "dev_split": "phase1_5_v2_dev_micro", "sealed_split": "phase1_5_v2_sealed"},
            "sealed_split",
        ),
    ]
    for case_tag, ss_updates, exp_mismatch in ns_cases:
        bad_ns_p = tmp_path / f"bad_ns_{case_tag}.json"
        rcpt_ns = json.loads(rcpt_p.read_text(encoding="utf-8"))
        rcpt_ns["provenance"]["split_and_seed_manifest"].update(ss_updates)
        bad_ns_p.write_text(json.dumps(rcpt_ns), encoding="utf-8")

        gate_bad_ns = p15.verify_clean_rerun_receipt(bad_ns_p, current_provenance=cur_prov_cpu_default)
        assert gate_bad_ns["passed"] is False, (case_tag, gate_bad_ns)
        assert exp_mismatch in gate_bad_ns["mismatches"], (case_tag, gate_bad_ns)

        with pytest.raises(RuntimeError, match=exp_mismatch):
            p15.run_phase1_5_diagnostic(
                dry_run=False,
                output_dir=tmp_path / f"cr_ns_{case_tag}",
                mode="clean-rerun",
                receipt_path=bad_ns_p,
            )
        with pytest.raises(RuntimeError, match=exp_mismatch):
            launcher_p15.main(
                ["--mode", "clean-rerun", "--out-dir", str(tmp_path / f"cr_m_ns_{case_tag}"), "--receipt-path", str(bad_ns_p)]
            )
        with monkeypatch.context() as mc_cpu:
            mc_cpu.setattr(p15.torch.cuda, "is_available", lambda: False)
            _ = capsys.readouterr()
            assert (
                launcher_p15.main(
                    ["--mode", "clean-rerun", "--dry-run", "--out-dir", str(tmp_path / f"cr_m_dry_ns_{case_tag}"), "--receipt-path", str(bad_ns_p)]
                )
                == 0
            )
            dry_ns_plan = json.loads(capsys.readouterr().out)
            assert dry_ns_plan["receipt_gate"]["passed"] is False
            assert exp_mismatch in dry_ns_plan["receipt_gate"]["mismatches"]

    # (d) expected_receipt_split_namespace works with and without current_provenance
    custom_ns_p = tmp_path / "custom_ns_receipt.json"
    rcpt_custom = json.loads(rcpt_p.read_text(encoding="utf-8"))
    rcpt_custom["provenance"]["split_and_seed_manifest"]["split_namespace"] = "custom_dev_ns"
    custom_ns_p.write_text(json.dumps(rcpt_custom), encoding="utf-8")
    assert (
        p15.verify_clean_rerun_receipt(custom_ns_p, expected_receipt_split_namespace="custom_dev_ns")["passed"]
        is True
    )
    gate_exp_fail = p15.verify_clean_rerun_receipt(rcpt_p, expected_receipt_split_namespace="custom_dev_ns")
    assert gate_exp_fail["passed"] is False
    assert "split_namespace" in gate_exp_fail["mismatches"]
    cur_prov_custom = json.loads(json.dumps(cur_prov_cpu_default))
    cur_prov_custom["split_and_seed_manifest"]["dev_split"] = "phase1_5_v2_dev_micro"
    assert (
        p15.verify_clean_rerun_receipt(
            custom_ns_p,
            current_provenance=cur_prov_custom,
            expected_receipt_split_namespace="custom_dev_ns",
        )["passed"]
        is True
    )
    gate_exp_cur_fail = p15.verify_clean_rerun_receipt(
        rcpt_p,
        current_provenance=cur_prov_custom,
        expected_receipt_split_namespace="custom_dev_ns",
    )
    assert gate_exp_cur_fail["passed"] is False
    assert "split_namespace" in gate_exp_cur_fail["mismatches"]

    # 5) Live-mocked valid receipt passes gate (live run disables TF32 before check_current_tf32=True),
    #    and TF-only fallback emits PARTIAL_SEALED_NO_GREEDY (never silent 0xx)
    monkeypatch.setattr(
        p15,
        "evaluate_p0_and_host_free_p1",
        lambda **kw: {
            "raw_dsp_passed": True,
            "bf16_inv_passed": True,
            "p0_passed": True,
            "p1_host_free": {"p_bit": True, "lcb90": 0.9, "lead_vs_meta_lcb90": 0.5, "lead_vs_swap_lcb90": 0.5},
        },
    )
    monkeypatch.setattr(
        p15,
        "evaluate_per_space_rt",
        lambda *a, **kw: {sp: {"conditions": {"F": {"A": {"reread_sign_acc": 0.9}}, "C": {"A": {"reread_sign_acc": 0.9}}, "N": {"A": {"reread_sign_acc": 0.5}}}} for sp in p15.PHASE1_5_STATE_SPACES},
    )
    monkeypatch.setattr(
        p15,
        "_evaluate_pair_on_host",
        lambda **kw: {
            "pair_id": kw["pair"].pair_id,
            "stratum_id": kw["pair"].stratum_id,
            "kv_bit_identical_across_S_P_A": True,
            "fcn_audit": {"equal_length_verified": True, "role_end_aligned": True},
            "cond_metrics": {c: {"dual_win_first_div": True, "full_ll_both_pos": True, "val_span_nll_mean_0": 0.1, "val_span_nll_mean_1": 0.1, "is_physical_first_div": True} for c in ("F", "C", "N")},
            "anti_truth_donor_metrics": {"dual_win_first_div": True, "m_A": 1.0, "m_B": 1.0, "reused_intact_F": False},
            "anti_truth_greedy_reused_intact_F": False,
            "same_truth_donor_metrics": {"dual_win_first_div": True, "m_A": 1.0, "m_B": 1.0},
            "noop_control": {"noop_max_abs_margin_drift": 0.0},
            "self_donor_max_drift": 0.0,
            "empty_dual_win": False,
            "shuffled_dual_win": False,
            "mismatched_meta_dual_win": False,
            "anti_truth_donor_truth_both_correct": False,
            "unchanged_after_swap_both_correct": False,
            "unchanged_still_correct_both": False,
        },
    )
    orig_can_start = p15.BudgetLedger.can_start_batch
    monkeypatch.setattr(
        p15.BudgetLedger,
        "can_start_batch",
        lambda self, batch, **kw: (False, 1.50) if batch == "sealed_greedy" else orig_can_start(self, batch, **kw),
    )
    rep_part = p15.run_phase1_5_diagnostic(
        dry_run=False,
        output_dir=tmp_path / "cr_partial",
        mode="clean-rerun",
        ckpt_path=str(tmp_path / "dummy.pt"),
        receipt_path=rcpt_p,
        preloaded_model=tiny,
        preloaded_tokenizer=tok,
    )
    assert rep_part["receipt_gate"]["passed"] is True
    assert rep_part["pru_decision"]["pru_code"] == "PARTIAL_SEALED_NO_GREEDY"
    assert rep_part["pru_decision"]["U"] is None
    assert rep_part["pru_decision"]["sealed_greedy_evaluated"] is False


# ---------------------------------------------------------------------------
# Test 16: §3.2 Oracle Prompts, BPE Parity, Metric Separation & 5-Way Scoring
# ---------------------------------------------------------------------------


def test_oracle_prompt_bpe_parity_metric_separation_and_5way_scoring_fixtures() -> None:
    tok = _TinyVocabTokenizer(vocab_size=512)
    dev_dm = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev_micro", num_pairs=4)

    for pair in dev_dm.pairs:
        for m in (pair.member_0, pair.member_1):
            # 1) Exact JSON example present & no ":-" BPE merge trigger
            assert "Example valid JSON:" in m.prompt_F
            assert "Example valid JSON:" in m.text_only_oracle_prompt
            assert ":-" not in m.gold_json
            assert ":-" not in m.unchanged_gold_json
            # 2) build_fcn_null_suffixes keeps equal length & role-end alignment with new prompt
            fcn = p15.build_fcn_null_suffixes(tok, prompt_F=m.prompt_F, prompt_C=m.prompt_C)
            assert fcn["equal_length_verified"] is True
            assert fcn["role_end_aligned"] is True
        # 3) Equal character/digit length on same_sign pairs & fixed-width signed parity on all pairs
        c0 = p15._format_fixed_width_signed_candidate(pair.member_0)
        c1 = p15._format_fixed_width_signed_candidate(pair.member_1)
        assert len(c0) == len(c1)

    # Tier 1a/1b/2/3 execution & metric namespace separation
    torch.manual_seed(3201)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    recs = []
    for p in dev_dm.pairs[:2]:
        ores = p15._eval_oracle_pair_3tier(
            m0=p.member_0, m1=p.member_1, text_backbone=tb, lm_head=tiny.lm_head,
            embed_layer=tiny.get_input_embeddings(), tokenizer=tok, text_config=None,
            device=torch.device("cpu"), embed_dtype=torch.float32, gate_mode="frozen", max_greedy_tokens=6,
        )
        for mk in ("oracle_m0", "oracle_m1"):
            assert ores[mk]["tier1a"]["equal_token_length"] is True
            assert ores[mk]["tier1b"]["bpe_cross_sign_merge"] is False
            assert ores[mk]["tier1b"]["signed_equal_token_length"] is True
        recs.append({"pair_id": p.pair_id, "freq_pair_type": p.freq_pair_type, **ores})

    agg = p15.aggregate_oracle_3tier_metrics(recs)
    assert agg["constrained_choice"]["metric_class"] == "constrained_choice"
    assert agg["posthoc_deterministic"]["metric_class"] == "posthoc_deterministic_non_native"
    assert agg["native_free_gen"]["metric_class"] == "native_free_gen_strict_json_v1"
    assert agg["bpe_disclosure"]["bpe_cross_sign_merge_count"] == 0
    assert "bpe_whitespace_sign_prefix_count" in agg["bpe_disclosure"]
    assert agg["bpe_disclosure"]["signed_equal_token_length_pair_count"] == 2

    # Bidirectional parse/unit/range/evidence fixture tests from dev-micro failures
    t_khz = (p15.AtomicSlotTarget(slot="freq_offset", kind="scalar", value=470.7, unit="kHz", quantity="signed_freq_offset", tol_abs=200.0, require_sign=True),)
    ev_g = ((0, 6272),)
    # 1. Valid 470700 Hz <-> 470.7 kHz conversion passes all 5
    d_conv = p15.score_decoded_json_detailed(
        '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": 470700, "unit": "Hz"}], "evidence": [[0, 6272]]}',
        required_slots=("freq_offset",), targets=t_khz, gold_evidence=ev_g, window_total_samples=8192, sample_rate_hz=1_000_000.0,
    )
    assert d_conv["schema_valid"] is True and d_conv["slot_keys_ok"] is True and d_conv["unit_ok"] is True
    assert d_conv["value_ok"] is True and d_conv["evidence_ok"] is True and d_conv["correct"] is True

    # 2. Slot-name-as-key failure {"freq_offset": 470.7, ...} -> isolates value_ok=True while schema_valid=False, slot_keys_ok=False
    d_slotkey = p15.score_decoded_json_detailed(
        '{"freq_offset": 470.7, "unit": "kHz", "evidence": [[0, 6272]]}',
        required_slots=("freq_offset",), targets=t_khz, gold_evidence=ev_g, window_total_samples=8192, sample_rate_hz=1_000_000.0,
    )
    assert d_slotkey["schema_valid"] is False and d_slotkey["slot_keys_ok"] is False
    assert d_slotkey["unit_ok"] is True and d_slotkey["value_ok"] is True and d_slotkey["evidence_ok"] is True and d_slotkey["correct"] is False

    # 3. Evidence bracket typo [0,6272)] -> isolates slot_keys_ok/unit_ok/value_ok=True while schema_valid=False, evidence_ok=False
    d_bracket = p15.score_decoded_json_detailed(
        '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": 470.7, "unit": "kHz"}], "evidence": [[0,6272)]}',
        required_slots=("freq_offset",), targets=t_khz, gold_evidence=ev_g, window_total_samples=8192, sample_rate_hz=1_000_000.0,
    )
    assert d_bracket["schema_valid"] is False and d_bracket["slot_keys_ok"] is True
    assert d_bracket["unit_ok"] is True and d_bracket["value_ok"] is True and d_bracket["evidence_ok"] is False and d_bracket["correct"] is False

    # 4. Wrong unit "MHz" & invalid unit "dB" & wrong sign & out-of-range evidence
    d_mhz = p15.score_decoded_json_detailed(
        '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": 470.7, "unit": "MHz"}], "evidence": [[0, 6272]]}',
        required_slots=("freq_offset",), targets=t_khz, gold_evidence=ev_g, window_total_samples=8192, sample_rate_hz=1_000_000.0,
    )
    assert d_mhz["value_ok"] is False and d_mhz["unit_exact_match"] is False and d_mhz["correct"] is False

    d_db = p15.score_decoded_json_detailed(
        '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": 470.7, "unit": "dB"}], "evidence": [[0, 6272]]}',
        required_slots=("freq_offset",), targets=t_khz, gold_evidence=ev_g, window_total_samples=8192, sample_rate_hz=1_000_000.0,
    )
    assert d_db["unit_ok"] is False and d_db["value_ok"] is False and d_db["correct"] is False

    d_neg = p15.score_decoded_json_detailed(
        '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": -470.7, "unit": "kHz"}], "evidence": [[0, 6272]]}',
        required_slots=("freq_offset",), targets=t_khz, gold_evidence=ev_g, window_total_samples=8192, sample_rate_hz=1_000_000.0,
    )
    assert d_neg["value_ok"] is False and d_neg["correct"] is False

    d_oor = p15.score_decoded_json_detailed(
        '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": 470.7, "unit": "kHz"}], "evidence": [[0, 999999]]}',
        required_slots=("freq_offset",), targets=t_khz, gold_evidence=ev_g, window_total_samples=8192, sample_rate_hz=1_000_000.0,
    )
    assert d_oor["schema_valid"] is False and d_oor["value_ok"] is True and d_oor["evidence_ok"] is False and d_oor["correct"] is False

    # Reject non-integer float / bool evidence bounds in diagnostic _extract_ev_list as well
    for bad_ev_json in (
        '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": 470.7, "unit": "kHz"}], "evidence": [[0.5, 6272]]}',
        '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": 470.7, "unit": "kHz"}], "evidence": [{"start_sample": 0.5, "end_sample": 6272}]}',
        '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": 470.7, "unit": "kHz"}], "evidence": [{"start_sample": false, "end_sample": 6272}]}',
    ):
        d_bad_ev = p15.score_decoded_json_detailed(
            bad_ev_json,
            required_slots=("freq_offset",), targets=t_khz, gold_evidence=ev_g, window_total_samples=8192, sample_rate_hz=1_000_000.0,
        )
        assert d_bad_ev["schema_valid"] is False
        assert d_bad_ev["evidence_ok"] is False
        assert d_bad_ev["evidence_spans"] == []
        assert d_bad_ev["correct"] is False

    # 5. Valid JSON with wrong numeric value -> schema_valid=True, value_ok=False, correct=False
    d_wrong_val = p15.score_decoded_json_detailed(
        '{"v": 1, "items": [{"slot": "freq_offset", "kind": "scalar", "value": 999999, "unit": "Hz"}], "evidence": [[0, 6272]]}',
        required_slots=("freq_offset",), targets=t_khz, gold_evidence=ev_g, window_total_samples=8192, sample_rate_hz=1_000_000.0,
    )
    assert d_wrong_val["schema_valid"] is True and d_wrong_val["value_ok"] is False and d_wrong_val["correct"] is False

    # 6. Regression across ALL 8 real Attempt 3 tier3.raw_output strings (items[0][slot_name] + pair 00002 [[0,6272)])
    attempt3_fixtures = [
        ("p15v2_devmicro_pair_freq_00000", "oracle_m0", '{"v":1,"items":[{"freq_offset":28716,"kind":"scalar","unit":"Hz"}],"evidence":[[0,3200]]}', 28716.0, "Hz", 500.0, (0, 3200), True),
        ("p15v2_devmicro_pair_freq_00000", "oracle_m1", '{"v":1,"items":[{"freq_offset":12958,"kind":"scalar","unit":"Hz"}],"evidence":[[0,3200]]}', 12958.0, "Hz", 500.0, (0, 3200), True),
        ("p15v2_devmicro_pair_freq_00001", "oracle_m0", '{"v":1,"items":[{"freq_offset":-470.7,"kind":"scalar","unit":"kHz"}],"evidence":[[0,4736]]}', -470.7, "kHz", 0.5, (0, 4736), True),
        ("p15v2_devmicro_pair_freq_00001", "oracle_m1", '{"v":1,"items":[{"freq_offset":470.7,"kind":"scalar","unit":"kHz"}],"evidence":[[0,4736]]}', 470.7, "kHz", 0.5, (0, 4736), True),
        ("p15v2_devmicro_pair_freq_00002", "oracle_m0", '{"v":1,"items":[{"freq_offset":49243,"kind":"scalar","unit":"Hz"}],"evidence":[[0,6272)]}', 49243.0, "Hz", 500.0, (0, 6272), False),
        ("p15v2_devmicro_pair_freq_00002", "oracle_m1", '{"v":1,"items":[{"freq_offset":9360,"kind":"scalar","unit":"Hz"}],"evidence":[[0,6272)]}', 9360.0, "Hz", 500.0, (0, 6272), False),
        ("p15v2_devmicro_pair_freq_00003", "oracle_m0", '{"v":1,"items":[{"freq_offset":-643.8,"kind":"scalar","unit":"kHz"}],"evidence":[[0,7808]]}', -643.8, "kHz", 0.5, (0, 7808), True),
        ("p15v2_devmicro_pair_freq_00003", "oracle_m1", '{"v":1,"items":[{"freq_offset":643.8,"kind":"scalar","unit":"kHz"}],"evidence":[[0,7808]]}', 643.8, "kHz", 0.5, (0, 7808), True),
    ]
    rep_att3_p = Path(__file__).resolve().parents[1] / "results_phase1_5_dev_micro" / "phase1_5_dev_micro_report.json"
    if rep_att3_p.is_file():
        rep_att3 = json.loads(rep_att3_p.read_text(encoding="utf-8"))
        by_key = {
            (rec["pair_id"], mk): rec[mk]["tier3"]["raw_output"]
            for rec in rep_att3["micro_pair_records"]
            for mk in ("oracle_m0", "oracle_m1")
        }
        for pid, mk, raw_exp, *_ in attempt3_fixtures:
            assert by_key[(pid, mk)] == raw_exp

    ev_ok_cnt = 0
    for _pid, _mk, raw_out, tval, tunit, ttol, tev, exp_ev_ok in attempt3_fixtures:
        t_obj = (p15.AtomicSlotTarget(slot="freq_offset", kind="scalar", value=tval, unit=tunit, quantity="signed_freq_offset", tol_abs=ttol, require_sign=True),)
        sc = p15.score_decoded_json_detailed(
            raw_out,
            required_slots=("freq_offset",),
            targets=t_obj,
            gold_evidence=(tev,),
            window_total_samples=8192,
            sample_rate_hz=1_000_000.0,
        )
        assert sc["schema_valid"] is False
        assert sc["slot_keys_ok"] is False
        assert sc["unit_ok"] is True
        assert sc["value_ok"] is True
        assert sc["evidence_ok"] is exp_ev_ok
        assert sc["correct"] is False
        if sc["evidence_ok"]:
            ev_ok_cnt += 1
    assert ev_ok_cnt == 6


def test_dev_invariant_baseline_controls_and_main_fallback(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    torch.manual_seed(3202)
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    tb = _MockTinyBackbone(tiny).eval()
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    tok = _TinyVocabTokenizer(vocab_size=512)

    dev_dm = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev_micro", num_pairs=4)
    p0 = dev_dm.pairs[0]
    ta_ids = p15._tokenize_ids(tok, p0.member_0.text_anchor_gold_json) + [int(tok.eos_token_id)]
    # Tiny forced-token mock LM head that emits text_anchor_gold_json sequence deterministically
    idx_box = {"i": 0}

    class _AnchorLM(torch.nn.Module):
        def forward(self, h: torch.Tensor) -> torch.Tensor:
            out = torch.full((h.shape[0], h.shape[1], 512), -5.0, dtype=torch.float32)
            tok_id = ta_ids[idx_box["i"] % len(ta_ids)]
            out[:, :, tok_id] = 5.0
            idx_box["i"] += 1
            return out

    orig_run_short = p15.run_short_greedy_decode_with_info

    def _anchored_decode(**kw):
        idx_box["i"] = 0
        # Return exact deterministic anchor JSON when generating from text_anchor branch (otherwise raw short decode)
        return orig_run_short(**kw)

    monkeypatch.setattr(p15, "run_short_greedy_decode_with_info", _anchored_decode)
    rec = p15._evaluate_pair_on_host(
        pair=p0,
        text_backbone=tb,
        lm_head=_AnchorLM(),
        embed_layer=tiny.get_input_embeddings(),
        frontend=fe,
        tokenizer=tok,
        text_config=None,
        device=torch.device("cpu"),
        embed_dtype=torch.float32,
        gate_mode="frozen",
        run_greedy=True,
        max_greedy_tokens=len(ta_ids),
        amp_routing_mode="none",
    )
    assert rec["unchanged_text_pre_m0_correct"] is True
    assert rec["unchanged_text_post_m0_correct"] is True
    assert rec["unchanged_text_still_identical_both"] is True
    assert rec["nan_inf_waveform_rejected"] is True
    for k in ("clipped_dual_win", "pure_noise_dual_win", "wrong_order_dual_win"):
        assert k in rec

    agg = p15.aggregate_donor_and_control_metrics([rec])
    assert agg["unchanged_text_pre_correct_n"] == 2
    assert agg["dev_invariant_baseline_ok"] is True
    assert agg["nan_inf_rejected_rate"] == 1.0
    assert agg["donor_truth_m0_from_m1_acc"] is not None

    # __main__ fallback execution for BOTH scripts (without touching repo results_*)
    assert launcher_p15._modal_gpu_entry.__module__ == "research.stage14_open_signal.launch_modal_phase1_5"
    repo_root = Path(__file__).resolve().parents[3]
    p_spa_direct = subprocess.run(
        [sys.executable, str(repo_root / "research" / "stage14_open_signal" / "phase1_5_host_spa.py"), "--mode", "dev-micro", "--dry-run", "--output-dir", str(tmp_path / "direct_spa")],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert p_spa_direct.returncode == 0, p_spa_direct.stderr
    assert (tmp_path / "direct_spa" / "phase1_5_dev_micro_report.json").is_file()

    p_lch_direct = subprocess.run(
        [sys.executable, str(repo_root / "research" / "stage14_open_signal" / "launch_modal_phase1_5.py"), "--mode", "dev-micro", "--dry-run"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert p_lch_direct.returncode == 0, p_lch_direct.stderr
    assert '"schema": "phase1_5_modal_dry_run_v1"' in p_lch_direct.stdout


# ---------------------------------------------------------------------------
# Test 18: Formatter Carry/Precision, tier1b_ok Strictness, Float -inf Mask & Dispatch Guard
# ---------------------------------------------------------------------------


def test_fixed_width_formatter_precision_and_carry_across_v2_splits() -> None:
    import dataclasses

    base_mem = p15.generate_phase1_5_frequency_suite("phase1_5_v2_dev_micro", num_pairs=4).pairs[0].member_0

    def _mk_mem(val: float, unit: str, tol_abs: float) -> p15.Phase1_5Member:
        tgt = p15.AtomicSlotTarget(
            slot="freq_offset", kind="scalar", value=val, unit=unit, quantity="signed_freq_offset", tol_abs=tol_abs, require_sign=True
        )
        return dataclasses.replace(
            base_mem,
            polarity=(1 if val >= 0 else -1),
            target_value=val,
            unit=unit,
            tol_abs=tol_abs,
            targets=(tgt,),
        )

    assert p15._format_fixed_width_signed_candidate(_mk_mem(-193.95655555166826, "kHz", 88.08)) == "-00193.957 kHz"
    assert p15._format_fixed_width_signed_candidate(_mk_mem(-193.9999, "kHz", 88.08)) == "-00194.000 kHz"

    for split_name in ("phase1_5_v2_dev_micro", "phase1_5_v2_dev", "phase1_5_v2_sealed"):
        panel = p15.generate_phase1_5_frequency_suite(split_name)
        for pair in panel.pairs:
            c0 = p15._format_fixed_width_signed_candidate(pair.member_0)
            c1 = p15._format_fixed_width_signed_candidate(pair.member_1)
            assert len(c0) == len(c1), (split_name, pair.pair_id, c0, c1)
            for mem, cs in ((pair.member_0, c0), (pair.member_1, c1)):
                num_str, u_str = cs.split(" ")
                scale = 1000.0 if u_str == "kHz" else 1.0
                err_hz = abs(float(num_str) * scale - float(mem.targets[0].value) * scale)
                assert err_hz <= 0.1 * float(mem.tol_abs), (split_name, pair.pair_id, cs, err_hz, mem.tol_abs)
                assert err_hz <= float(mem.tol_abs)


def test_tier1b_strict_dual_order_float_inf_mask_and_dispatch_observation_guards(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # 1) tier1b_signed_dual_order_pair_acc == 0.0 MUST fail tier1b_ok even when full_ll == 1.0
    tiny = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    for p in tiny.parameters():
        p.requires_grad_(False)
    tok = _TinyVocabTokenizer(vocab_size=512)
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    orig_cuda_tf32 = bool(p15.torch.backends.cuda.matmul.allow_tf32)
    orig_cudnn_tf32 = bool(p15.torch.backends.cudnn.allow_tf32)
    monkeypatch.setattr(p15.torch.backends.cuda.matmul, "allow_tf32", orig_cuda_tf32)
    monkeypatch.setattr(p15.torch.backends.cudnn, "allow_tf32", orig_cudnn_tf32)

    fake_parity = {
        "ptrs_disjoint": True,
        "storages_disjoint": True,
        "root_invariant": True,
        "fork_p_invariant": True,
        "pre_clone_eq_post_clone": True,
        "fork_integrity_ok": True,
        "full_segment_equivalence_ok": False,
        "causal_contract_scope": "segmented_path_only",
        "hidden_max_abs_diff": 0.0,
        "logits_max_abs_diff": 0.0,
        "decision_flips": 0,
        "same_segment_fork_parity": {
            "passed": True,
            "full_cache_equal": True,
            "required_cache_fields_present": True,
            "all_finite": True,
            "cache_position_observed": True,
            "layer_mask_and_offset_ok": True,
            "order_invariant": True,
            "hidden_max_abs_diff": 0.0,
            "pre_rmsnorm_max_abs_diff": 0.0,
            "logits_max_abs_diff": 0.0,
            "margin_max_abs_diff": 0.0,
            "full_ll_max_abs_diff": 0.0,
            "decision_flips": 0,
        },
        "full_vs_segmented_arithmetic": {"passed": False, "all_finite": True, "resolved_positions_match": True, "hidden_max_abs_diff": 0.0, "logits_max_abs_diff": 0.0, "decision_flips": 0},
    }
    monkeypatch.setattr(p15.torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(p15, "resolve_stage14b_checkpoint", lambda **kw: tmp_path / "dummy.pt")
    monkeypatch.setattr(p15, "load_stage14b_frontend_checkpoint", lambda *a, **kw: (fe, {"sha256": p15.STAGE14B_EXPECTED_SHA256}))
    monkeypatch.setattr(p15, "_run_4way_parity_check_on_qwen", lambda **kw: dict(fake_parity))
    monkeypatch.setattr(p15, "_evaluate_pair_on_host", lambda **kw: {"kv_bit_identical_across_S_P_A": True})
    monkeypatch.setattr(p15, "fit_per_space_probe_directions", lambda *a, **kw: {})
    monkeypatch.setattr(
        p15,
        "evaluate_per_space_rt",
        lambda *a, **kw: {sp: {"conditions": {"F": {"A": {"reread_sign_acc": 0.0}}}} for sp in p15.PHASE1_5_STATE_SPACES},
    )
    monkeypatch.setattr(
        p15,
        "aggregate_donor_and_control_metrics",
        lambda *a, **kw: {
            "noop_max_abs_margin_drift": 0.0,
            "genuine_reused_intact_F_count": 0,
            "genuine_greedy_reused_count": 0,
            "dev_invariant_baseline_ok": True,
            "oracle_3tier_summary": {
                "n_pairs": 4,
                "overall": {
                    "tier1a_swap_consistent_pair_acc": 1.0,
                    "tier1b_signed_dual_order_pair_acc": 0.0,
                    "tier1b_mean_ll_pair_acc": 1.0,
                    "tier1b_full_ll_pair_acc": 1.0,
                    "tier3_schema_valid_rate": 1.0,
                    "tier3_pair_both_correct_acc": 1.0,
                },
                "bpe_disclosure": {"bpe_cross_sign_merge_count": 0, "signed_equal_token_length_pair_count": 4},
            },
        },
    )
    rep_t1b_fail = p15.run_phase1_5_diagnostic(
        dry_run=False,
        output_dir=tmp_path / "dm_t1b_fail",
        mode="dev-micro",
        ckpt_path=str(tmp_path / "dummy.pt"),
        preloaded_model=tiny,
        preloaded_tokenizer=tok,
    )
    assert rep_t1b_fail["dev_micro_gates"]["tier1b_oracle_passed"] is False
    assert rep_t1b_fail["dev_micro_gates"]["ready_for_clean_rerun"] is False

    # 2) Float -inf attention_mask in _bb_pre_hook / _lpre must NOT raise OverflowError
    class _InfLayer(torch.nn.Module):
        def forward(self, hidden_states, attention_mask=None, position_ids=None, cache_position=None):
            return hidden_states

    class _InfBackbone(torch.nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.layers = torch.nn.ModuleList([_InfLayer()])
            self.norm = torch.nn.LayerNorm(16)

        def forward(self, *, inputs_embeds, attention_mask=None, position_ids=None, cache_position=None, past_key_values=None, use_cache=True):
            b, s, _ = inputs_embeds.shape
            inf_mask = torch.full((1, 1, s, s), float("-inf"), dtype=torch.float32)
            inf_mask = torch.triu(inf_mask, diagonal=1)
            h = self.layers[0](
                inputs_embeds,
                attention_mask=inf_mask,
                position_ids=position_ids,
                cache_position=cache_position,
            )
            h = self.norm(h)
            return {"last_hidden_state": h, "past_key_values": [(torch.zeros(1, 1, s, 4), torch.zeros(1, 1, s, 4))]}

    inf_res = p15._run_4way_single_case(
        case_name="inf_mask",
        text_backbone=_InfBackbone().eval(),
        lm_head=torch.nn.Linear(16, 32).eval(),
        root_embeds=torch.zeros(1, 4, 16),
        root_signal_mask=torch.tensor([[False, True, True, False]]),
        suffix_embeds=torch.zeros(1, 3, 16),
        lcp_embeds=None,
        text_config=None,
        gate_mode="frozen",
        order="p2_first",
        tok_a=None,
        tok_b=None,
        ans_ids_0=None,
        ans_ids_1=None,
        embed_layer=None,
    )
    assert inf_res["same_segment_fork_parity"]["all_finite"] is True
    assert p15._safe_mask_sum(torch.tensor([0.0, float("-inf")])) is None

    # 3) collect_phase1_5_provenance emits provenance_ok=True and rejects missing dispatch when required
    monkeypatch.setattr(p15.torch.backends.cuda.matmul, "allow_tf32", False)
    monkeypatch.setattr(p15.torch.backends.cudnn, "allow_tf32", False)
    prov_ok = p15.collect_phase1_5_provenance(enforce_runtime_pins=False)
    assert prov_ok["provenance_ok"] is True
    with pytest.raises(RuntimeError, match="dispatch_observed=False"):
        p15.collect_phase1_5_provenance(
            declared_backend_pin="partial_fla_only",
            dispatch_summary=None,
            dispatch_assertion_path=None,
            enforce_runtime_pins=True,
            require_dispatch_observation=True,
        )
