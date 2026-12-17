"""Unit tests for Stage 13 Iteration 4 Structural Blueprint (PromptCarrierRead, P2 quartets, worst-margin erased trie, and neural-only eval)."""
from __future__ import annotations

from collections import Counter
from pathlib import Path

import pytest
import torch

from research.stage13_pilot import bridge_v13 as b13
from research.stage13_pilot import challenge_set_v13 as cs13
from research.stage13_pilot import data_loader_v13 as dl
from research.stage13_pilot import eval_v13 as ev13
from research.stage13_pilot import run_stage13_pilot as runner
from research.stage13_pilot import train_v13 as tr13
from research.stage13_pilot.tests.conftest import instantiate_tiny_mock


def test_prompt_carrier_read_zero_init_equivalence_and_budget(
    train_rows: list[dict], train_stats: dict
) -> None:
    # 1. Exact param budget at D=2560, rank=8: 5 * 8 * 2560 = 102,400, zero bias, FP32
    lm_2560, tok_2560 = b13.build_bridge_2560_stub()
    b_2560 = b13.Stage13Bridge(
        lm_2560,
        tok_2560,
        train_stats,
        arm="O",
        active_layers=(2, 6, 10, 14, 18, 22),
        rf_layers=(14, 22),
        format_layers=(26, 30),
        format_rank=16,
        reader_layer_idx=23,
        reader_rank=8,
    )
    for p in b_2560.R_E.parameters():
        p.requires_grad_(True)
    for p in b_2560.carrier_reader.parameters():
        p.requires_grad_(True)
    for p in list(b_2560.format_adapter.parameters()) + list(b_2560.R_F.parameters()) + [b_2560.w_rf_gate]:
        p.requires_grad_(False)
    wl = b_2560.verify_whitelist(stage="joint")
    assert wl["backbone_trainable_params"] == 0
    assert wl["carrier_reader_params"] == 102_400
    assert wl["reader_layer_idx"] == 23
    assert wl["reader_rank"] == 8

    # 2. Zero-init equivalence on TinyMockCausalLM (U=0 => bitwise identical to reader_layer_idx=None)
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    b_base = b13.Stage13Bridge(
        lm, tok, train_stats, arm="O", active_layers=(2, 6, 10, 14, 18, 22), rf_layers=(14, 22), reader_layer_idx=None
    )
    b_read = b13.Stage13Bridge(
        lm, tok, train_stats, arm="O", active_layers=(2, 6, 10, 14, 18, 22), rf_layers=(14, 22), reader_layer_idx=23, reader_rank=8
    )
    prompts = [dl.format_physical_prompt(r["prompt"]) for r in train_rows[:3]]
    pkts = [r["packet_hex"] for r in train_rows[:3]]
    oracle = torch.full((3, 2, 8), 1.0 / 8.0)

    out_base, lg_base = b_base.greedy_generate_batch(
        prompts, pkts, mode="normal", oracle_p=oracle, primitive_ids=[0, 1, 2], use_cache=False, max_new_tokens=4, return_first_step_logits=True
    )
    out_read, lg_read = b_read.greedy_generate_batch(
        prompts, pkts, mode="normal", oracle_p=oracle, primitive_ids=[0, 1, 2], use_cache=False, max_new_tokens=4, return_first_step_logits=True
    )
    for i in range(3):
        assert out_base[i]["token_ids"] == out_read[i]["token_ids"]
        assert torch.equal(lg_base[i], lg_read[i])


def test_prompt_carrier_read_use_cache_parity_and_ckpt_roundtrip(
    train_rows: list[dict], train_stats: dict, tmp_path: Path
) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    b_read = b13.Stage13Bridge(
        lm,
        tok,
        train_stats,
        arm="O",
        active_layers=(2, 6, 10, 14, 18, 22),
        rf_layers=(14, 22),
        format_layers=(26, 30),
        format_rank=16,
        reader_layer_idx=23,
        reader_rank=8,
    )
    with torch.no_grad():
        b_read.carrier_reader.U.weight.normal_(0.0, 0.08)
        for adp in b_read.format_adapter.adapters.values():
            adp.F_up.normal_(0.0, 0.03)

    prompts = [dl.format_physical_prompt(r["prompt"]) for r in train_rows[:3]]
    pkts = [r["packet_hex"] for r in train_rows[:3]]
    oracle = torch.full((3, 2, 8), 1.0 / 8.0)

    out_nc, lg_nc = b_read.greedy_generate_batch(
        prompts, pkts, mode="normal", oracle_p=oracle, primitive_ids=[0, 1, 2], use_cache=False, max_new_tokens=5, return_first_step_logits=True
    )
    out_wc, lg_wc = b_read.greedy_generate_batch(
        prompts, pkts, mode="normal", oracle_p=oracle, primitive_ids=[0, 1, 2], use_cache=True, max_new_tokens=5, return_first_step_logits=True
    )
    for i in range(3):
        assert out_nc[i]["token_ids"] == out_wc[i]["token_ids"]
        torch.testing.assert_close(lg_nc[i], lg_wc[i], atol=1e-5, rtol=1e-5)

    # Gate 0 zero-hook check even with non-zero reader weights
    ids = torch.tensor([[5, 6, 7, 8]], dtype=torch.long)
    assert torch.equal(lm(input_ids=ids, use_cache=False).logits, b_read.forward_pure_text(input_ids=ids, use_cache=False).logits)

    # Export v2 ckpt and load into default bridge (reader_layer_idx=None) -> restores reader & logits
    for p in b_read.parameters():
        p.requires_grad_(False)
    ckpt_v2 = tmp_path / "reader_v2.pt"
    b_read.export_checkpoint(ckpt_v2)

    b_reload = b13.Stage13Bridge(
        lm, tok, train_stats, arm="O", active_layers=(2, 6, 10, 14, 18, 22), rf_layers=(14, 22), reader_layer_idx=None
    )
    b_reload.load_checkpoint(ckpt_v2)
    assert b_reload.reader_layer_idx == 23
    assert b_reload.carrier_reader is not None
    out_rl, lg_rl = b_reload.greedy_generate_batch(
        prompts, pkts, mode="normal", oracle_p=oracle, primitive_ids=[0, 1, 2], use_cache=True, max_new_tokens=5, return_first_step_logits=True
    )
    for i in range(3):
        assert out_nc[i]["token_ids"] == out_rl[i]["token_ids"]
        torch.testing.assert_close(lg_nc[i], lg_rl[i], atol=1e-5, rtol=1e-5)

    # Backward compatibility: loading v1 ckpt disables reader
    b_v1 = b13.Stage13Bridge(
        lm, tok, train_stats, arm="O", active_layers=(2, 6, 10, 14, 18, 22), rf_layers=(14, 22), reader_layer_idx=None
    )
    for p in b_v1.parameters():
        p.requires_grad_(False)
    ckpt_v1 = tmp_path / "legacy_v1.pt"
    b_v1.export_checkpoint(ckpt_v1)
    b_reload.load_checkpoint(ckpt_v1)
    assert b_reload.reader_layer_idx is None
    assert b_reload.carrier_reader is None


def test_l23_grad_ckpt_exclusion_and_joint_alternating_training(
    train_rows: list[dict], train_stats: dict, tmp_path: Path
) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    sub_rows = train_rows[:64]
    fmt_s, rf_s, rf_g = tr13.train_shared_warmups(
        lm,
        tok,
        sub_rows,
        train_stats,
        seed=12001,
        active_layers=(2, 6, 10, 14, 18, 22),
        rf_layers=(14, 22),
        format_layers=(26, 30),
        format_rank=16,
        format_steps=2,
        rf_steps=2,
        batch_size=8,
        use_grad_ckpt=False,
    )

    interv = cs13.generate_train_interventions(sub_rows, seed=12002)
    div = cs13.generate_train_diverse_format_rows(sub_rows, seed=12002, n_rows=24)
    t_pairs = cs13.generate_crossed_threshold_pairs(sub_rows, seed=12002, n_pairs=16)
    d_quartets = cs13.generate_p2_direction_quartets(sub_rows, seed=12002, n_quartets=16)

    # use_grad_ckpt=True specifically exercises L23 exclusion from grad_ckpt replay
    res = tr13.train_arm(
        lm,
        tok,
        "O",
        sub_rows,
        interv,
        train_stats,
        fmt_s,
        rf_s,
        rf_g,
        seed=12001,
        active_layers=(2, 6, 10, 14, 18, 22),
        rf_layers=(14, 22),
        format_layers=(26, 30),
        format_rank=16,
        reader_layer_idx=23,
        reader_rank=8,
        joint_steps=4,
        adapter_steps=2,
        alternating=True,
        alternating_schedule=(("E", 2), ("A", 2), ("E", 2)),
        batch_size=16,
        micro_batch_size=4,
        beta_init=1.1547,
        learn_beta=False,
        use_grad_ckpt=True,
        save_path=tmp_path / "reader_alt.pt",
        crossed_thresh_pairs=t_pairs,
        p2_dir_quartets=d_quartets,
        diverse_format_rows=div,
    )
    bridge = res["bridge"]
    bridge.verify_whitelist(stage="frozen")
    assert float(bridge.carrier_reader.U.weight.abs().max().item()) > 0.0
    assert any(r.get("res_norm_reader", 0.0) > 0.0 for r in res["step_history"] if r["block_kind"] == "E")


def test_matched_p2_quartets_and_stream_integration(train_rows: list[dict]) -> None:
    quartets = cs13.generate_p2_direction_quartets(train_rows, seed=12002, n_quartets=64)
    assert len(quartets) >= 48

    opp_cnt = 0
    old_s_targets: Counter[str] = Counter()
    for q_os, q_ow, q_ss, q_sw in quartets:
        rids = {q_os["record_id"], q_ow["record_id"], q_ss["record_id"], q_sw["record_id"]}
        assert len(rids) == 1
        pkts = {q_os["packet_hex"], q_ow["packet_hex"], q_ss["packet_hex"], q_sw["packet_hex"]}
        assert len(pkts) == 1
        assert q_os["active_window"] == "old" and q_os["direction"] == "stronger"
        assert q_ow["active_window"] == "old" and q_ow["direction"] == "weaker"
        assert q_ss["active_window"] == "safe" and q_ss["direction"] == "stronger"
        assert q_sw["active_window"] == "safe" and q_sw["direction"] == "weaker"
        assert q_os["target"] != q_ow["target"]
        assert q_ss["target"] != q_sw["target"]
        for row in (q_os, q_ow, q_ss, q_sw):
            ev_q = cs13.evaluate_quantized_atomic(row["prompt"], row["packet_hex"])
            ev_e = cs13._effective_gated_eval(row["prompt"], row["packet_hex"])
            assert ev_q["target"] == row["target"]
            assert ev_e["target"] == row["target"]
        opp_cnt += int(bool(q_os["opp_window_answer"]))
        old_s_targets[q_os["target"]] += 1

    assert opp_cnt / len(quartets) >= 0.50
    assert abs(old_s_targets["S1:A ANS:A"] - old_s_targets["S1:B ANS:B"]) <= 2

    interv = cs13.generate_train_interventions(train_rows, seed=12002)
    div = cs13.generate_train_diverse_format_rows(train_rows, seed=12002, n_rows=64)
    t_pairs = cs13.generate_crossed_threshold_pairs(train_rows, seed=12002, n_pairs=32)
    stream, pflags = tr13._build_paired_joint_stream(
        train_rows,
        interv,
        joint_steps=4,
        batch_size=16,
        seed=12001,
        crossed_thresh_pairs=t_pairs,
        p2_dir_quartets=quartets,
        diverse_format_rows=div,
    )
    assert len(stream) == 64
    assert pflags is not None and len(pflags) == 32
    ptypes = {pf["pair_type"] for pf in pflags}
    assert "dir_pair" in ptypes and "win_flip" in ptypes and "preserve_para" in ptypes


def test_full_prefix_worst_margin_erased_trie_loss_catches_colon_merge_and_worst_branch() -> None:
    # Simulate BPE logits with colon token=25 and colon-merged illegal=100
    vocab = 128
    colon_tok = 25
    merged_no = 100
    tok_old = 40
    tok_safe = 41
    tok_lo = 42

    logits = torch.full((4, vocab), -5.0, dtype=torch.float32, requires_grad=True)
    # Position 0: deterministic 'S' (tok=10), strong
    # Position 1: deterministic ':', colon logit=2.0, merged ':NO' logit=1.5 (margin 0.5 < 1.5!)
    # Position 2: multi-branch [OLD=40, SAFE=41], SAFE=8.0, OLD=0.0, LO=2.0 -> mean=4.0 > 3.0, but worst OLD=0.0 < 3.0!
    # Position 3: deterministic '\n' (tok=3), strong
    with torch.no_grad():
        init_vals = logits.detach().clone()
        init_vals[0, 10] = 6.0
        init_vals[1, colon_tok] = 2.0
        init_vals[1, merged_no] = 1.5
        init_vals[2, tok_safe] = 8.0
        init_vals[2, tok_old] = 0.0
        init_vals[2, tok_lo] = 2.0
        init_vals[3, 3] = 6.0
    logits = init_vals.clone().detach().requires_grad_(True)
    targets = torch.tensor([10, colon_tok, tok_safe, 3], dtype=torch.long)
    ce_toks = torch.nn.functional.cross_entropy(logits, targets, reduction="none")
    allowed = [[10], [colon_tok], [tok_old, tok_safe], [3]]

    loss = tr13._erased_trie_grammar_loss_for_row(
        logits,
        ce_toks,
        allowed,
        colon_tok_id=colon_tok,
        colon_merged_toks=[merged_no],
    )
    loss.backward()
    assert float(loss.item()) > 1.0
    # Gradient must push UP on worst branch tok_old (negative dL/dz) and push DOWN on illegal tok_lo & merged_no
    assert float(logits.grad[2, tok_old].item()) < -0.1
    assert float(logits.grad[2, tok_lo].item()) > 0.1
    assert float(logits.grad[1, colon_tok].item()) < -0.1
    assert float(logits.grad[1, merged_no].item()) > 0.1


def test_neural_eval_primitive_ids_none_routing_and_runner_mock(
    repo_root: Path, train_rows: list[dict], train_stats: dict, tmp_path: Path
) -> None:
    # 1. Verify greedy_generate_batch(primitive_ids=None) uses w_rf_gate authentically
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    bridge = b13.Stage13Bridge(lm, tok, train_stats, arm="O", active_layers=(14, 22))
    prompts = [dl.format_physical_prompt(train_rows[0]["prompt"])]
    pkts = [train_rows[0]["packet_hex"]]
    oracle = torch.full((1, 2, 8), 1.0 / 8.0)

    with torch.no_grad():
        bridge.w_rf_gate.fill_(1.0)
    out_pos = bridge.greedy_generate_batch(
        prompts, pkts, mode="normal", oracle_p=oracle, primitive_ids=None, max_new_tokens=2
    )
    with torch.no_grad():
        bridge.w_rf_gate.fill_(-1.0)
    out_neg = bridge.greedy_generate_batch(
        prompts, pkts, mode="normal", oracle_p=oracle, primitive_ids=None, max_new_tokens=2
    )
    assert out_pos[0]["rf_gate"] != out_neg[0]["rf_gate"]

    # 2. Verify runner with reader_layer_idx=23 in mock_tiny records neural routing & panel diagnostics
    rep = runner.run_stage13_pilot(
        repo_root=repo_root,
        out_dir=tmp_path / "mock_r4",
        phase=1,
        mock_tiny=True,
        seed=12001,
        reader_layer_idx=23,
        reader_rank=8,
        run_ablations=False,
    )
    am = rep["arms"]["O_sqrtE_iso"]
    assert am["eval_routing_path"] == "neural_w_rf_gate_primitive_ids_None"
    assert am["reader_layer_idx"] == 23
    assert "cs_rf_gate_audit" in am
    assert "neural_eval_flag_writes" in am
    assert "neural_gate" in am["w0_final"]
    assert "neural_gate" in am["g0_audits"]["two_sided_erased_check"]
    assert "neural_gate" in am["g0_audits"]["ndr_eq_keep_flags"]
