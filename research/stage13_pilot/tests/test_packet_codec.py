"""Unit tests for packet_codec.py and data_loader_v13.py."""
from __future__ import annotations

import math
from pathlib import Path

import numpy as np
import pytest
import torch

from research.stage10.common import contracts
from research.stage13_pilot import challenge_set_v13 as cs13
from research.stage13_pilot import data_loader_v13 as dl
from research.stage13_pilot import packet_codec as pc


def test_u3_native_re_im_preserves_slot_order_no_slot0_reanchoring(repo_root: Path) -> None:
    locked = cs13.load_locked_stage12_challenge_set(repo_root)
    perm_rows = [r for r in locked["rows"] if r["condition"] == "7_symm_perm"]
    assert len(perm_rows) == 96

    # Verify a permuted packet where anchor 1.0+0j moved off slot 0 is decoded verbatim without re-anchoring
    sample = perm_rows[0]
    unp_c = contracts.unpack_record_packet(bytes.fromhex(sample["packet_hex"]))
    unp_v13 = pc.unpack_u3_packets([sample["packet_hex"]])

    assert unp_v13["anchor_slot_preserved"] is True
    assert unp_v13["re"].shape == (1, 2, 8)
    assert unp_v13["im"].shape == (1, 2, 8)
    assert unp_v13["power"].shape == (1, 2, 8)

    np.testing.assert_allclose(unp_v13["re"][0, 0].numpy(), unp_c["q_old"].real, atol=1e-6)
    np.testing.assert_allclose(unp_v13["im"][0, 0].numpy(), unp_c["q_old"].imag, atol=1e-6)
    np.testing.assert_allclose(unp_v13["re"][0, 1].numpy(), unp_c["q_safe"].real, atol=1e-6)
    np.testing.assert_allclose(unp_v13["im"][0, 1].numpy(), unp_c["q_safe"].imag, atol=1e-6)

    # Confirm at least one permuted packet has slot 0 != 1.0+0j and is NOT re-anchored to 1.0
    non_unit_slot0 = [
        pc.unpack_u3_packets([r["packet_hex"]])
        for r in perm_rows
        if abs(float(pc.unpack_u3_packets([r["packet_hex"]])["re"][0, 0, 0].item()) - 1.0) > 0.05
    ]
    assert len(non_unit_slot0) > 10


def test_per_window_validity_gating_flags(train_rows: list[dict]) -> None:
    # Locate 0x61 fallback rows (valid_old=True, valid_new=False, fallback_used=True, low_anchor_flag=True)
    fb_rows = [r for r in train_rows if bytes.fromhex(r["packet_hex"])[32] == 0x61]
    assert len(fb_rows) > 0

    unp = pc.unpack_u3_packets([fb_rows[0]["packet_hex"]])
    assert bool(unp["valid_old"][0].item()) is True
    assert bool(unp["valid_new"][0].item()) is False
    assert bool(unp["fallback_used"][0].item()) is True
    assert bool(unp["low_anchor_flag"][0].item()) is True

    e_old = torch.tensor([[2.5]], dtype=torch.float32)
    e_safe = torch.tensor([[9.9]], dtype=torch.float32)
    eo_eff, es_eff = pc.apply_per_window_gating(e_old, e_safe, unp)
    # Low anchor NEVER discards valid_old; fallback routes invalid safe to valid_old
    assert float(eo_eff.item()) == pytest.approx(2.5)
    assert float(es_eff.item()) == pytest.approx(2.5)

    # When valid_old=False and valid_new=False, both zero-gate
    zero_pkt = pc.unpack_u3_packets([pc.ERASED_PACKET_HEX])
    eo_z, es_z = pc.apply_per_window_gating(e_old, e_safe, zero_pkt)
    assert float(eo_z.item()) == 0.0 and float(es_z.item()) == 0.0


def test_phi_constant_norm_isometry_and_step_margins() -> None:
    knots = torch.linspace(0.20, 2.60, 32, dtype=torch.float64)
    c = 1.0
    energies = torch.tensor([0.0, 0.15, 0.20, 1.23, 2.55, 4.50], dtype=torch.float64)
    phi = pc.encode_phi_constant_norm(energies, knots, scale_c=c, dtype=torch.float64)
    assert phi.shape == (6, 33)
    norms = torch.linalg.norm(phi, dim=-1)
    torch.testing.assert_close(norms, torch.full((6,), c, dtype=torch.float64), atol=1e-12, rtol=1e-12)

    # Check skew-bilinear order exactness (C1_audit.md:164)
    k = 32
    v_k = torch.ones((k, 1), dtype=torch.float64) / math.sqrt(k)
    T = torch.zeros((k + 1, k + 1), dtype=torch.float64)
    T[0:1, 1:] = -v_k.T
    T[1:, 0:1] = v_k
    for i in range(len(energies)):
        for j in range(len(energies)):
            n_i = int((energies[i] >= knots).sum().item())
            n_j = int((energies[j] >= knots).sum().item())
            got = float((phi[i] @ T @ phi[j]).item())
            exp = (c * c / k) * (n_i - n_j)
            assert got == pytest.approx(exp, abs=1e-12)


def test_isometric_window_write_orthogonality_and_kappa2_eq_1() -> None:
    D = 128
    K_plus_1 = 33
    mod = pc.IsometricWindowWrite(D=D, K_plus_1=K_plus_1, beta=1.5, learn_beta=True, seed=42)
    diag = mod.geometry_diagnostics()
    assert diag["orth_err"] < 1e-5
    assert diag["cross_err"] < 1e-5
    assert diag["isometry_err"] < 1e-5
    assert abs(diag["kappa2_G"] - 1.0) < 1e-5
    assert diag["beta"] == pytest.approx(1.5, rel=1e-5)

    # Check finite autograd & Stiefel retraction
    opt = torch.optim.AdamW(mod.parameters(), lr=1e-2)
    phi_o = torch.randn(4, K_plus_1)
    phi_s = torch.randn(4, K_plus_1)
    for _ in range(5):
        opt.zero_grad()
        out = mod(phi_o, phi_s)
        loss = (out - 0.5).pow(2).mean()
        loss.backward()
        assert torch.isfinite(mod.M_E.grad).all()
        opt.step()
        mod.retract_stiefel_()
    diag_after = mod.geometry_diagnostics()
    assert abs(diag_after["kappa2_G"] - 1.0) < 1e-5
    assert diag_after["cross_err"] < 1e-5

    # Reject D < 2 * K_plus_1
    with pytest.raises(ValueError):
        pc.IsometricWindowWrite(D=64, K_plus_1=33)


def test_data_loader_v13_sha256_symlink_and_sanitization(
    repo_root: Path, train_rows: list[dict], train_stats: dict, tmp_path: Path
) -> None:
    assert len(train_rows) == 2048
    assert train_stats["num_knots"] == 32
    assert len(train_stats["knots_sqrt_E"]) == 32
    assert train_stats["knots_sqrt_E"][0] == pytest.approx(0.20)
    assert train_stats["knots_sqrt_E"][-1] == pytest.approx(2.60)

    # Disallow unknown filenames / traversal
    with pytest.raises(ValueError):
        dl.load_allowed_jsonl("nonexistent.jsonl", repo_root=repo_root)
    with pytest.raises(PermissionError):
        dl.load_allowed_jsonl(tmp_path / "train_atomic.jsonl", repo_root=repo_root)

    # Positive allowlist projection
    sanitized = dl.sanitize_rows_for_neural_worker(train_rows[:5])
    assert len(sanitized) == 5
    for row in sanitized:
        assert set(row.keys()) == {"example_id", "prompt", "packet_hex"}
