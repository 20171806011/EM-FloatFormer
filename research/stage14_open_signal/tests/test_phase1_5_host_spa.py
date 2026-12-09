"""CPU Unit Tests ($0 GPU) for Phase 1.5 (Option B(i)) Frozen-Host S/P/A Diagnostic."""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import numpy as np  # noqa: E402
import json  # noqa: E402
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
        super().__init__(merge_digraphs=(":-", 'Hz"'))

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
