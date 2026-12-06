"""Unit tests for Stage 13 Iteration 5: FactoredMulti XOR, S-gating, rf_gate_threshold, quartet rotation, and split/merge runner."""
from __future__ import annotations

import json
import math
import random
from collections import Counter
from itertools import product
from pathlib import Path

import numpy as np
import pytest
import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage13_pilot import bridge_v13 as b13
from research.stage13_pilot import challenge_set_v13 as cs13
from research.stage13_pilot import data_loader_v13 as dl
from research.stage13_pilot import eval_v13 as ev13
from research.stage13_pilot import mock_backbone as mb
from research.stage13_pilot import run_stage13_pilot as runner
from research.stage13_pilot import train_v13 as tr13
from research.stage13_pilot.tests.conftest import instantiate_tiny_mock


class _LegacyPromptCarrierRead(nn.Module):
    """Negative control matching Iteration 4 linear-G_c + T(c) reader."""

    def __init__(self, hidden_size: int, rank: int = 8, seed: int = 12001) -> None:
        super().__init__()
        self.G_c = nn.Linear(hidden_size, rank, bias=False, dtype=torch.float32)
        self.G_m = nn.Linear(hidden_size, rank, bias=False, dtype=torch.float32)
        self.T = nn.Linear(hidden_size, rank, bias=False, dtype=torch.float32)
        self.V_m = nn.Linear(hidden_size, rank, bias=False, dtype=torch.float32)
        self.V_d = nn.Linear(hidden_size, rank, bias=False, dtype=torch.float32)
        self.U = nn.Linear(rank, hidden_size, bias=False, dtype=torch.float32)
        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        std = 1.0 / math.sqrt(float(hidden_size))
        with torch.no_grad():
            for proj in (self.G_c, self.G_m, self.T, self.V_m, self.V_d):
                proj.weight.normal_(0.0, std, generator=gen)
            self.U.weight.zero_()

    def forward(self, h_slice: torch.Tensor, a_idx: int) -> torch.Tensor:
        c = mb.rms_norm_zero(h_slice[:, a_idx - 1, :])
        x_a = mb.rms_norm_zero(h_slice[:, a_idx : a_idx + 4, :]).mean(dim=1)
        x_b = mb.rms_norm_zero(h_slice[:, a_idx + 4 : a_idx + 8, :]).mean(dim=1)
        m = 0.5 * (x_a + x_b)
        d = 0.5 * (x_a - x_b)
        g = torch.tanh(self.G_c(c) + self.G_m(m))
        return self.U(self.T(c) + g * (self.V_m(m) + self.V_d(d)))


def _make_xor_fixture(
    *,
    mode: str,
    n_phases: int,
    seed: int,
    dim: int = 32,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    rng = random.Random(int(seed))
    rows = []
    for _ in range(n_phases):
        th = rng.uniform(-math.pi, math.pi)
        for w, t, old, safe in product((1, -1), repeat=4):
            rows.append((th, w, t, old, safe))

    h = torch.zeros((len(rows), 9, dim), dtype=torch.float32)
    for i, (th, w, t, old, safe) in enumerate(rows):
        if mode == "centered_antipodal":
            h[i, 0, [0, 1, 4, 5]] = torch.tensor([float(w), float(t), 0.1 * w * math.cos(th), 0.1 * t * math.sin(th)])
            h[i, 1:5, 6] = float(old)
            h[i, 1:5, 7] = float(safe)
            h[i, 5:9, :] = -h[i, 1:5, :]
        else:
            # Offset template bias + asymmetric carrier token baseline
            w_idx = 10 if w == 1 else 11
            t_idx = 12 if t == 1 else 13
            h[i, 0, w_idx] = 1.0
            h[i, 0, t_idx] = 1.0
            h[i, 0, 14] = 0.5
            h[i, 0, 4] = 0.15 * math.cos(th)
            h[i, 0, 5] = 0.15 * math.sin(th)
            h[i, 1:5, 6] = float(old)
            h[i, 1:5, 7] = float(safe)
            h[i, 1:5, 15] = 0.25
            h[i, 5:9, 6] = -float(old)
            h[i, 5:9, 7] = -float(safe)
            h[i, 5:9, 16] = 0.25

    y = torch.tensor([float(t * (o if w == 1 else s)) for _, w, t, o, s in rows], dtype=torch.float32)
    opp = torch.tensor([o != s for _, w, t, o, s in rows], dtype=torch.bool)
    sg = torch.ones((len(rows),), dtype=torch.float32)
    return h, y, opp, sg


def test_iter5_factored_multi_xor_5_seeds_and_legacy_negative_control() -> None:
    dim = 32
    h_tr_c, y_tr_c, opp_tr_c, sg_tr = _make_xor_fixture(mode="centered_antipodal", n_phases=16, seed=12001, dim=dim)
    h_te_c, y_te_c, opp_te_c, sg_te = _make_xor_fixture(mode="centered_antipodal", n_phases=32, seed=12002, dim=dim)
    h_tr_o, y_tr_o, _, _ = _make_xor_fixture(mode="offset_template_bias", n_phases=16, seed=12001, dim=dim)
    h_te_o, y_te_o, opp_te_o, _ = _make_xor_fixture(mode="offset_template_bias", n_phases=32, seed=12002, dim=dim)

    # 1. Negative control: legacy linear-G_c reader cannot solve centered_antipodal XOR (>50% opp)
    legacy = _LegacyPromptCarrierRead(dim, rank=8, seed=12001)
    opt_leg = torch.optim.AdamW(legacy.parameters(), lr=5e-3, weight_decay=0.0)
    for _ in range(300):
        opt_leg.zero_grad()
        out_leg = legacy(h_tr_c, 1)[:, 9]
        loss_leg = F.softplus(-y_tr_c * out_leg).mean()
        loss_leg.backward()
        opt_leg.step()
    with torch.no_grad():
        m_leg = y_te_c * legacy(h_te_c, 1)[:, 9]
        assert float((m_leg[opp_te_c] > 0.0).float().mean().item()) <= 0.50 + 1e-6

    # 2. Positive gate: FactoredMulti (r=8, out_cap=1.6) hits 1.00 across all 5 seeds on both fixtures
    for seed in (12001, 12002, 12003, 12004, 12005):
        for fx_name, (h_tr, y_tr, h_te, y_te, opp_te) in (
            ("centered_antipodal", (h_tr_c, y_tr_c, h_te_c, y_te_c, opp_te_c)),
            ("offset_template_bias", (h_tr_o, y_tr_o, h_te_o, y_te_o, opp_te_o)),
        ):
            reader = mb.FactoredMulti(hidden_size=dim, rank=8, seed=seed, out_cap=1.6)
            opt = torch.optim.AdamW(reader.parameters(), lr=5e-3, weight_decay=0.0)
            for _ in range(300):
                opt.zero_grad()
                delta = reader(h_tr, 1, support_gate=sg_tr)
                logits = 4.0 * delta[:, 9]
                loss = F.softplus(-y_tr * logits).mean()
                loss.backward()
                opt.step()

            with torch.no_grad():
                delta_te = reader(h_te, 1, support_gate=sg_te)
                score_te = 4.0 * delta_te[:, 9]
                margins = y_te * score_te
                all_acc = float((margins > 0.0).float().mean().item())
                aln_acc = float((margins[~opp_te] > 0.0).float().mean().item())
                opp_acc = float((margins[opp_te] > 0.0).float().mean().item())
                min_opp_m = float(margins[opp_te].min().item())
                max_norm = float(delta_te.norm(dim=-1).max().item())

                assert all_acc == 1.0, f"seed={seed} {fx_name} all_acc={all_acc}"
                assert aln_acc == 1.0, f"seed={seed} {fx_name} aln_acc={aln_acc}"
                assert opp_acc == 1.0, f"seed={seed} {fx_name} opp_acc={opp_acc}"
                assert min_opp_m > 2.0, f"seed={seed} {fx_name} min_opp_m={min_opp_m}"
                assert max_norm <= 1.6 + 1e-5, f"seed={seed} {fx_name} max_norm={max_norm}"

                # Erased exact zero: support_gate=0 AND d=0
                er_sg = reader(h_te, 1, support_gate=torch.zeros_like(sg_te))
                assert float(er_sg.abs().max().item()) == 0.0
                h_d0 = h_te.clone()
                h_d0[:, 1:5, :] = h_d0[:, 5:9, :]
                er_d0 = reader(h_d0, 1, support_gate=sg_te)
                assert float(er_d0.abs().max().item()) == 0.0


def test_iter5_bridge_s_gating_and_rf_gate_threshold_roundtrip(
    train_rows: list[dict], train_stats: dict, tmp_path: Path
) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    bridge = b13.Stage13Bridge(
        lm,
        tok,
        train_stats,
        arm="O",
        active_layers=(2, 6, 10, 14, 18, 22),
        rf_layers=(14, 22),
        reader_layer_idx=23,
        reader_rank=8,
    )
    with torch.no_grad():
        bridge.carrier_reader.U.weight.normal_(0.0, 0.25)

    p1_row = next(r for r in train_rows if r["primitive"] == "P1")
    p2_row = next(r for r in train_rows if r["primitive"] == "P2")
    p3_row = next(r for r in train_rows if r["primitive"] == "P3")

    # Verify S=0 on P1, P3, erased, erased_keep_flags, ndr; S=1 on P2 with distinct A/B support
    for prim_row, pid, expect_zero in ((p1_row, 0, True), (p3_row, 2, True), (p2_row, 1, False)):
        pkt_b = b13.decode_packet_batch_v13([prim_row["packet_hex"]], train_stats)
        p_txt = dl.format_physical_prompt(prim_row["prompt"])
        p_ids = tok.encode(p_txt, add_special_tokens=False)
        full_ids = p_ids + bridge.carrier_token_ids
        inp = torch.tensor([full_ids], dtype=torch.long)
        am = torch.ones_like(inp)
        p1_q, p2_q = dl.extract_true_queries_from_prompt(prim_row["prompt"], prim_row["primitive"])
        oracle = torch.from_numpy(np.stack([p1_q, p2_q], axis=0)).unsqueeze(0).float()

        for mode in ("normal", "erased", "erased_keep_flags", "ndr"):
            sess = b13.PhysicalSessionV13(
                packet=pkt_b,
                rf_start=torch.tensor([len(p_ids)], dtype=torch.long),
                left_pad=torch.tensor([0], dtype=torch.long),
                mode=mode,
                oracle_p=None if mode != "normal" else oracle,
                primitive_ids=torch.tensor([pid], dtype=torch.long),
            )
            with bridge.physical_session(sess):
                _ = bridge.lm(input_ids=inp, attention_mask=am, use_cache=False)
            if expect_zero or mode != "normal":
                assert sess.reader_s_vals == [0.0], f"{prim_row['primitive']} {mode} S={sess.reader_s_vals}"
                assert sess.res_norm_reader_vals == [0.0]
            else:
                assert sess.reader_s_vals == [1.0]
                assert sess.res_norm_reader_vals[0] > 0.0

    # Verify rf_gate_threshold shifts routing & audit_neural_rf_gate & survives v2 checkpoint roundtrip
    with torch.no_grad():
        bridge.w_rf_gate.fill_(0.0)
        bridge.w_rf_gate[0] = 1.0
        h_probe = torch.zeros((2, 128), dtype=torch.float32)
        h_probe[0, 0] = 1.0
        h_probe[1, 0] = 1.0
        # raw logit = sqrt(128) ~ 11.3137
        bridge.rf_gate_threshold.fill_(15.0)
    comp_below = bridge.compute_energies_and_phi(
        h_probe, [p1_row["packet_hex"], p3_row["packet_hex"]], oracle_p=torch.full((2, 2, 8), 1.0 / 8.0)
    )
    assert comp_below["rf_gate"].tolist() == [0.0, 0.0]

    with torch.no_grad():
        bridge.rf_gate_threshold.fill_(5.0)
    comp_above = bridge.compute_energies_and_phi(
        h_probe, [p1_row["packet_hex"], p3_row["packet_hex"]], oracle_p=torch.full((2, 2, 8), 1.0 / 8.0)
    )
    assert comp_above["rf_gate"].tolist() == [1.0, 1.0]

    # Audit uses threshold too
    aud = ev13.audit_neural_rf_gate(bridge, [p1_row, p3_row], max_bucket_bs=2)
    assert aud["rf_gate_threshold"] == pytest.approx(5.0)

    # Checkpoint roundtrip preserves rf_gate_threshold
    for p in bridge.parameters():
        p.requires_grad_(False)
    ckpt_p = tmp_path / "v2_tau.pt"
    bridge.export_checkpoint(ckpt_p)

    bridge2 = b13.Stage13Bridge(
        lm, tok, train_stats, arm="O", active_layers=(2, 6, 10, 14, 18, 22), rf_layers=(14, 22), reader_layer_idx=None
    )
    bridge2.load_checkpoint(ckpt_p)
    assert float(bridge2.rf_gate_threshold.item()) == pytest.approx(5.0)


def test_iter5_quartet_rotation_balance_and_zero_ood_leakage(
    repo_root: Path, train_rows: list[dict]
) -> None:
    quartets = cs13.generate_p2_direction_quartets(train_rows, seed=12002, n_quartets=512)
    assert len(quartets) >= 480

    twin_counts: Counter[str] = Counter()
    cell_twin_counts: dict[tuple[str, bool], Counter[str]] = {}
    for q in quartets:
        q_os = q[0]
        assert q_os.get("source_id")
        assert q_os.get("quartet_id")
        assert q_os.get("family_id")
        fam = str(q_os["family_id"])
        if fam.startswith("twin_"):
            twin_counts[fam] += 1
            cell_key = ("A" if q_os["target"] == "S1:A ANS:A" else "B", bool(q_os["opp_window_answer"]))
            cell_twin_counts.setdefault(cell_key, Counter())[fam] += 1

    assert len(twin_counts) == len(cs13.P2_MATCHED_DIR_TWIN_TEMPLATES)
    assert min(twin_counts.values()) >= 16
    assert max(twin_counts.values()) - min(twin_counts.values()) <= 16

    # Check 0 OOD phrase overlap between all training templates and manifest.json["templates"]["ood"]
    manifest = json.loads(
        (repo_root / "research" / "stage12_pilot" / "locked_challenge_set" / "manifest.json").read_text(encoding="utf-8")
    )
    ood_templates = [t for lst in manifest["templates"]["ood"].values() for t in lst]
    ood_phrases = (
        "channel-window diagnostic",
        "amplitude screening",
        "diagnostic probe readout",
        "contrast normalized output power",
        "duel",
        "power ranking on",
        "trust-gated amplitude audit",
        "safety-gate verification",
        "conditional channel audit",
        "designate the dominant probe",
        "designate the weaker probe",
        "yielding maximum normalized power",
        "yielding minimum normalized power",
        "identify the stronger candidate",
        "identify the lower candidate",
    )
    train_templates = (
        list(cs13.P1_TRAIN_DIVERSE_TEMPLATES)
        + list(cs13.P2_STRONGER_TRAIN_TEMPLATES)
        + list(cs13.P2_WEAKER_DIR_FLIP_TEMPLATES)
        + [t for pair in cs13.P2_MATCHED_DIR_TWIN_TEMPLATES for t in pair]
        + list(cs13.P3_TRAIN_DIVERSE_TEMPLATES)
        + [t for lst in cs13.TRAIN_INTERVENTION_PARAPHRASES.values() for t in lst]
    )
    assert set(train_templates).isdisjoint(set(ood_templates))
    for tpl in train_templates:
        low = tpl.lower()
        for phrase in ood_phrases:
            assert phrase not in low, f"OOD phrase {phrase!r} leaked into training template: {tpl!r}"

    # Verify 8-pair quota balance & [E96,A20]*4,E304,A16,E80 schedule (80 trailing E steps)
    sched = tr13._resolve_alternating_schedule(768, 96, None)
    assert sched == [("E", 96), ("A", 20)] * 4 + [("E", 304), ("A", 16), ("E", 80)]
    assert sum(n for k, n in sched if k == "E") == 768
    assert sum(n for k, n in sched if k == "A") == 96

    interv = cs13.generate_train_interventions(train_rows, seed=12002)
    div = cs13.generate_train_diverse_format_rows(train_rows, seed=12002, n_rows=128)
    t_pairs = cs13.generate_crossed_threshold_pairs(train_rows, seed=12002, n_pairs=64)
    d_pairs = cs13.generate_p2_direction_pairs(train_rows, seed=12002, n_pairs=64)
    stream, pflags = tr13._build_paired_joint_stream(
        train_rows,
        interv,
        joint_steps=12,
        batch_size=16,
        seed=12001,
        crossed_thresh_pairs=t_pairs,
        p2_dir_pairs=d_pairs,
        p2_dir_quartets=quartets[:48],
        diverse_format_rows=div,
    )
    assert pflags is not None and len(pflags) == 96
    # Every batch of 8 pairs must contain a P2 coeff_flip, and P1 preserve_para must not be starved
    p2_cf_batches = 0
    p1_pres_cnt = 0
    for b in range(12):
        has_p2_cf = False
        for j in range(8):
            pf = pflags[b * 8 + j]
            ra = stream[(b * 8 + j) * 2]
            if pf["pair_type"] == "coeff_flip" and ra["primitive"] == "P2":
                has_p2_cf = True
            if pf["pair_type"] == "preserve_para" and ra["primitive"] == "P1":
                p1_pres_cnt += 1
        p2_cf_batches += int(has_p2_cf)
    assert p2_cf_batches == 12
    assert p1_pres_cnt >= 2


def test_iter5_variants_and_merge_phase1_reports_mock_tiny(repo_root: Path, tmp_path: Path) -> None:
    d1 = tmp_path / "r1"
    d2 = tmp_path / "r2"
    d3 = tmp_path / "r3"
    merged_dir = tmp_path / "merged"

    rep1 = runner.run_stage13_pilot(
        repo_root=repo_root, out_dir=d1, phase=1, mock_tiny=True, seed=12001, variants="O_sqrtE_iso"
    )
    rep2 = runner.run_stage13_pilot(
        repo_root=repo_root, out_dir=d2, phase=1, mock_tiny=True, seed=12001, variants="O_zE_iso,O_L14_22_30"
    )
    rep3 = runner.run_stage13_pilot(
        repo_root=repo_root, out_dir=d3, phase=1, mock_tiny=True, seed=12001, variants="O_L0_14_22"
    )
    assert set(rep1["arms"].keys()) == {"O", "O_sqrtE_iso"}
    assert set(rep2["arms"].keys()) == {"O", "O_zE_iso", "O_L14_22_30"}
    assert set(rep3["arms"].keys()) == {"O", "O_L0_14_22"}

    merged = runner.merge_phase1_reports(
        [d1 / "stage13_report.json", d2 / "stage13_report.json", d3 / "stage13_report.json"],
        merged_dir,
    )
    assert set(["O", "O_sqrtE_iso", "O_zE_iso", "O_L14_22_30", "O_L0_14_22"]).issubset(merged["arms"].keys())
    assert (merged_dir / "stage13_report.json").is_file()
    assert (merged_dir / "stage13_summary.md").is_file()
    assert (merged_dir / "predictions" / "O_sqrtE_iso_challenge_set.jsonl").is_file()
    assert (merged_dir / "predictions" / "O_L0_14_22_challenge_set.jsonl").is_file()
