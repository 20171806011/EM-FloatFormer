"""Unit tests for Stage 13 Iteration 3 / Run 7 prescription."""
from __future__ import annotations

import random
from collections import Counter
from pathlib import Path

import pytest
import torch

from research.stage13_pilot import bridge_v13 as b13
from research.stage13_pilot import challenge_set_v13 as cs13
from research.stage13_pilot import data_loader_v13 as dl
from research.stage13_pilot import train_v13 as tr13
from research.stage13_pilot.tests.conftest import instantiate_tiny_mock


def test_stage1_warmup_target_shuffling_eliminates_source_shortcut(train_rows: list[dict]) -> None:
    rng = random.Random(12001)
    by_prim: dict[str, list[dict]] = {"P1": [], "P2": [], "P3": []}
    for r in train_rows:
        by_prim[r["primitive"]].append(r)

    extra_by_prim = {
        pr: [dict(r, example_id=f"extra_{r['example_id']}") for r in lst]
        for pr, lst in by_prim.items()
    }
    rows, targets = tr13._build_stage1_warmup_stream(by_prim, extra_by_prim, 160 * 16, rng)
    assert len(rows) == 160 * 16 and len(targets) == 160 * 16

    counts: dict[tuple[str, str], Counter[str]] = {
        (pr, src): Counter() for pr in ("P1", "P2", "P3") for src in ("orig", "extra")
    }
    for r, t in zip(rows, targets):
        src = "extra" if str(r["example_id"]).startswith("extra_") else "orig"
        counts[(r["primitive"], src)][t] += 1

    # Every (prim, source) cell must cover ALL legal targets nearly identically (<=1 diff from partial last cycle)
    for pr, pairs in tr13.VALID_PAIRS_BY_PRIM.items():
        expected_labels = [f"S1:{s1} ANS:{ans}" for s1, ans in pairs]
        for src in ("orig", "extra"):
            c = counts[(pr, src)]
            vals = [c[lbl] for lbl in expected_labels]
            assert min(vals) > 50, f"Skewed warmup cell ({pr}, {src}): {dict(c)}"
            assert max(vals) - min(vals) <= 1, f"Imbalanced cycle in ({pr}, {src}): {dict(c)}"


def test_w_donor_filtering_has_zero_effective_gating_mismatches(train_rows: list[dict]) -> None:
    interventions = cs13.generate_train_interventions(train_rows, seed=12002)
    w_rows = [r for r in interventions if r["intervention_type"] in ("w_flip", "w_preserve")]
    assert len(w_rows) > 100
    for r in w_rows:
        ev_raw = cs13.evaluate_quantized_atomic(r["prompt"], r["packet_hex"])
        ev_eff = cs13._effective_gated_eval(r["prompt"], r["packet_hex"])
        assert ev_eff["target"] == r["target"], f"Gating target mismatch on {r['example_id']}"
        assert ev_eff["target"] == ev_raw["target"], f"Raw vs gated mismatch on {r['example_id']}"
        assert ev_eff["margin"] >= 0.08


def test_wording_matched_crossed_and_p2_pairs_and_thresh_dir_restoration(train_rows: list[dict]) -> None:
    t_pairs = cs13.generate_crossed_threshold_pairs(train_rows, seed=12002, n_pairs=240)
    d_pairs = cs13.generate_p2_direction_pairs(train_rows, seed=12002, n_pairs=240)
    assert len(t_pairs) >= 200 and len(d_pairs) >= 200

    # Check outer fixed-prompt packet controls + ~75% wording-matched middle pairs
    outer_cnt = sum(1 for a, _ in t_pairs if a.get("group_role") == "outer_packet_ctrl")
    assert outer_cnt >= 30
    mid_pairs = [(a, b) for a, b in t_pairs if a.get("group_role") == "middle_thresh"]
    matched_t = sum(
        1
        for a, b in mid_pairs
        if cs13._replace_last_threshold(a["prompt"], "TAU") == cs13._replace_last_threshold(b["prompt"], "TAU")
    )
    assert matched_t / len(mid_pairs) >= 0.65

    # Check P2 direction pairs: 50% opp=1 and ~75% same assignment + wording twin
    opp_cnt = sum(1 for a, _ in d_pairs if a.get("opp_window_answer", False))
    assert 0.35 <= opp_cnt / len(d_pairs) <= 0.65
    matched_d = sum(
        1
        for a, b in d_pairs
        if cs13._extract_assign_spans(a["prompt"])["A"][2] == cs13._extract_assign_spans(b["prompt"])["A"][2]
        and cs13._extract_assign_spans(a["prompt"])["B"][2] == cs13._extract_assign_spans(b["prompt"])["B"][2]
    )
    assert matched_d / len(d_pairs) >= 0.70

    # Verify thresh_dir_flip interventions are restored into _build_paired_joint_stream
    interv = cs13.generate_train_interventions(train_rows, seed=12002)
    td_ids = {r["example_id"] for r in interv if r["intervention_type"] == "thresh_dir_flip"}
    assert len(td_ids) > 500
    stream, pflags = tr13._build_paired_joint_stream(
        train_rows,
        interv,
        joint_steps=160,
        batch_size=16,
        seed=12001,
        crossed_thresh_pairs=t_pairs[:16],
        p2_dir_pairs=d_pairs[:16],
    )
    seen_ids = {r["example_id"] for r in stream}
    assert len(seen_ids & td_ids) > 100
    assert pflags is not None and len(pflags) == len(stream) // 2


def test_multilayer_format_adapter_budget_coincident_and_ckpt_roundtrip(
    train_rows: list[dict], train_stats: dict, tmp_path: Path
) -> None:
    # 1. Exact param budget check at D=2560: (26x16 + 30x16) == 163,840, zero biases, FP32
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
    )
    for p in b_2560.parameters():
        p.requires_grad_(False)
    wl = b_2560.verify_whitelist(stage="frozen")
    assert wl["format_adapter_params"] == 163_840
    assert wl["format_layers"] == [26, 30]
    assert wl["format_ranks"] == [16, 16]

    # 2. Mock tiny coincident-layer & use_cache check + ckpt load into default bridge
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    b_multi = b13.Stage13Bridge(
        lm,
        tok,
        train_stats,
        arm="O",
        active_layers=(2, 6, 10, 14, 18, 22),
        rf_layers=(14, 22),
        format_layers=(22, 26, 30),
        format_rank=(8, 8, 16),
    )
    with torch.no_grad():
        for k, adp in b_multi.format_adapter.adapters.items():
            adp.F_up.fill_(0.04)

    p = [dl.format_physical_prompt(train_rows[0]["prompt"])]
    pkt = [train_rows[0]["packet_hex"]]
    oracle = torch.full((1, 2, 8), 1.0 / 8.0)

    g_nc = b_multi.greedy_generate_batch(
        p, pkt, mode="normal", oracle_p=oracle, primitive_ids=[0], use_cache=False, max_new_tokens=4, return_first_step_logits=True
    )
    g_wc = b_multi.greedy_generate_batch(
        p, pkt, mode="normal", oracle_p=oracle, primitive_ids=[0], use_cache=True, max_new_tokens=4, return_first_step_logits=True
    )
    assert g_nc[0][0]["token_ids"] == g_wc[0][0]["token_ids"]

    # Gate 0 zero-hook check
    ids = torch.tensor([[5, 6, 7, 8]], dtype=torch.long)
    assert torch.equal(lm(input_ids=ids, use_cache=False).logits, b_multi.forward_pure_text(input_ids=ids, use_cache=False).logits)

    # Save multilayer checkpoint and load into default single-layer constructed bridge
    ckpt_p = tmp_path / "multi_fmt.pt"
    for pm in b_multi.parameters():
        pm.requires_grad_(False)
    b_multi.export_checkpoint(ckpt_p)

    b_default = b13.Stage13Bridge(
        lm, tok, train_stats, arm="O", active_layers=(2, 6, 10, 14, 18, 22), rf_layers=(14, 22)
    )
    assert not b_default.is_multilayer_format_adapter
    b_default.load_checkpoint(ckpt_p)
    assert b_default.is_multilayer_format_adapter
    assert b_default.format_layers == (22, 26, 30)
    assert b_default.format_ranks == (8, 8, 16)
    g_reloaded = b_default.greedy_generate_batch(
        p, pkt, mode="normal", oracle_p=oracle, primitive_ids=[0], use_cache=False, max_new_tokens=4, return_first_step_logits=True
    )
    torch.testing.assert_close(g_nc[1][0], g_reloaded[1][0], atol=1e-6, rtol=1e-6)


def test_alternating_joint_fmt_calib_whitelists_and_erased_trie_gold_invariance(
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
        active_layers=(14, 22),
        rf_layers=(14, 22),
        format_layers=(26, 30),
        format_rank=16,
        format_steps=2,
        rf_steps=2,
        batch_size=8,
        use_grad_ckpt=False,
    )
    assert "adapters.L26.F_up" in fmt_s and "adapters.L30.F_up" in fmt_s

    interv = cs13.generate_train_interventions(sub_rows, seed=12002)
    div = cs13.generate_train_diverse_format_rows(sub_rows, seed=12002, n_rows=24)
    t_pairs = cs13.generate_crossed_threshold_pairs(sub_rows, seed=12002, n_pairs=16)
    d_pairs = cs13.generate_p2_direction_pairs(sub_rows, seed=12002, n_pairs=16)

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
        active_layers=(14, 22),
        rf_layers=(14, 22),
        format_layers=(26, 30),
        format_rank=16,
        joint_steps=4,
        adapter_steps=2,
        alternating=True,
        alternating_schedule=(("E", 2), ("A", 2), ("E", 2)),
        batch_size=8,
        micro_batch_size=4,
        beta_init=1.1547,
        learn_beta=False,
        use_grad_ckpt=False,
        save_path=tmp_path / "alt.pt",
        crossed_thresh_pairs=t_pairs,
        p2_dir_pairs=d_pairs,
        diverse_format_rows=div,
    )
    assert [r["block_kind"] for r in res["step_history"]] == ["E", "E", "A", "A", "E", "E"]
    bridge = res["bridge"]
    bridge.verify_whitelist(stage="frozen")
    # Both L26 and L30 F_up must have received updates (nonzero)
    assert float(bridge.format_adapter.adapters["L26"].F_up.abs().max().item()) > 0.0
    assert float(bridge.format_adapter.adapters["L30"].F_up.abs().max().item()) > 0.0

    # Gold-independent erased trie invariance test: swapping target and packet_hex must NOT change grad or loss
    er_a, tgt_a = tr13.build_erased_grammar_stream(sub_rows, n_steps=1, per_prim=2, seed=12001)
    flipped_rows = []
    for r in sub_rows:
        r2 = dict(r)
        if r2["primitive"] == "P1":
            r2["target"] = "S1:LO ANS:NO" if "YES" in r2["target"] else "S1:HI ANS:YES"
        elif r2["primitive"] == "P2":
            r2["target"] = "S1:B ANS:B" if "A" in r2["target"] else "S1:A ANS:A"
        else:
            r2["target"] = "S1:OLD ANS:NO" if "YES" in r2["target"] else "S1:SAFE ANS:YES"
        r2["packet_hex"] = b13.ERASED_PACKET_HEX
        flipped_rows.append(r2)
    er_b, tgt_b = tr13.build_erased_grammar_stream(flipped_rows, n_steps=1, per_prim=2, seed=12001)
    assert tgt_a == tgt_b

    for p in bridge.format_adapter.parameters():
        p.requires_grad_(True)
    ca = tr13._build_cached_sequences_v13(bridge, er_a, override_targets=tgt_a)
    cb = tr13._build_cached_sequences_v13(bridge, er_b, override_targets=tgt_b)
    bridge.zero_grad()
    ma = tr13._run_cached_step_accum(
        bridge, ca, packet_hexes=[b13.ERASED_PACKET_HEX] * len(ca), mode="erased",
        use_format_adapter=True, use_grad_ckpt=False, equal_prim_weight=True, erased_trie_grammar=True,
    )
    ga = [p.grad.detach().clone() for p in bridge.format_adapter.parameters()]
    bridge.zero_grad()
    mb = tr13._run_cached_step_accum(
        bridge, cb, packet_hexes=[b13.ERASED_PACKET_HEX] * len(cb), mode="erased",
        use_format_adapter=True, use_grad_ckpt=False, equal_prim_weight=True, erased_trie_grammar=True,
    )
    gb = [p.grad.detach().clone() for p in bridge.format_adapter.parameters()]
    assert ma["erased_trie_loss"] == pytest.approx(mb["erased_trie_loss"], abs=1e-7)
    for g1, g2 in zip(ga, gb):
        torch.testing.assert_close(g1, g2, atol=1e-7, rtol=1e-7)


def test_window_flip_pairs_and_192a_schedule(train_rows: list[dict]) -> None:
    w_pairs = cs13.generate_window_flip_pairs(train_rows, seed=12002, n_pairs=64)
    assert len(w_pairs) >= 48
    for a, b in w_pairs:
        assert a["primitive"] == b["primitive"]
        assert a["packet_hex"] == b["packet_hex"]
        assert a["target"] != b["target"]
    sched = tr13._resolve_alternating_schedule(768, 192, None)
    assert sched == [("E", 96), ("A", 48), ("E", 168), ("A", 48), ("E", 168), ("A", 48), ("E", 168), ("A", 48), ("E", 168)]
    assert sum(n for k, n in sched if k == "E") == 768
    assert sum(n for k, n in sched if k == "A") == 192
