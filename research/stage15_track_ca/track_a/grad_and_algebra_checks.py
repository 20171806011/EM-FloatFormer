"""Track A · Exact Comparator Gradient & Algebraic Obstruction Verification.

Self-contained CPU-only verification of the five mathematical/optimization facts
established in the V42–V50 joint postmortem (zero private data, zero training):
  1. Analytic Jacobian vs PyTorch autograd for Comparator49 & Comparator50
     (exact 59,569-parameter equations; V50 masked bias grad == 0; 0.13^2
     quadratic cold-start attention logit scaling).
  2. Exact directional derivatives of `CE18 + 0.5 * worst_hinge` along the
     balanced constant-offset ray L = (c, c, 0), certifying c = 0 as the 1D
     minimum.
  3. Algebraic counterexample 1 (Global C4 phase vs per-block independent
     folding): sequences [0,1,2,3] vs [0,1,3,0] have per-block edit sum 0 but
     global C4 edit distance 2; plus exact linear infeasibility proof for
     2-block per-block scalar folding over {(0,0),(1,1)} vs {(0,1),(1,0)}.
  4. Algebraic counterexample 2 (0.13*tanh multi-clock mixture collision and
     naive 2D plane rotation non-commutativity, plus single-active exact left
     inverse).
  5. Algebraic counterexample 3 (Global aperiodic autocorrelation collision):
     x = (1, 1, i, -1) and y = (1, i, -1, -1) have identical full aperiodic
     autocorrelation lags yet C4-invariant Hamming distance 2.
"""
from __future__ import annotations

from itertools import product
import math
from typing import Any
import numpy as np
import torch as t
from torch import nn
from torch.nn import functional as F

FEATURE_WIDTH = 896
HISTORY_ROWS = 24
REFERENCE_ROWS = 12
LATENT_WIDTH = 32
PARAMETER_COUNT = 59569


class _ReferenceComparator(nn.Module):
    """Exact published V49/V50 59,569-parameter CPU FP32 comparator formula."""

    def __init__(self, seed: int = 4901) -> None:
        super().__init__()
        d = LATENT_WIDTH
        self.W_H = nn.Parameter(t.empty(FEATURE_WIDTH, d, dtype=t.float32))
        self.W_R = nn.Parameter(t.empty(FEATURE_WIDTH, d, dtype=t.float32))
        self.B = nn.Parameter(t.empty(d, 2 * d, dtype=t.float32))
        self.b = nn.Parameter(t.empty(d, dtype=t.float32))
        self.w = nn.Parameter(t.empty(d, dtype=t.float32))
        self.c = nn.Parameter(t.empty(1, dtype=t.float32))
        self.q = nn.Parameter(t.empty(2, d, dtype=t.float32))
        self.b_si = nn.Parameter(t.empty(2, HISTORY_ROWS, dtype=t.float32))
        rng = t.Generator(device="cpu").manual_seed(seed)
        with t.no_grad():
            nn.init.xavier_uniform_(self.W_H, generator=rng)
            nn.init.xavier_uniform_(self.W_R, generator=rng)
            nn.init.xavier_uniform_(self.B, generator=rng)
            nn.init.uniform_(self.w, -1.0 / math.sqrt(d), 1.0 / math.sqrt(d), generator=rng)
            nn.init.normal_(self.q, mean=0.0, std=1.0 / math.sqrt(d), generator=rng)
            self.b.zero_()
            self.c.zero_()
            self.b_si.zero_()
        assert sum(p.numel() for p in self.parameters()) == PARAMETER_COUNT

    def forward(self, H: t.Tensor, R: t.Tensor, slot_mask: t.Tensor) -> t.Tensor:
        K = H @ self.W_H
        V = R @ self.W_R
        gate = (K @ self.q.T).transpose(-2, -1) + self.b_si[None, ...]
        weights = t.softmax(gate.masked_fill(~slot_mask, -t.inf), dim=-1)
        att = t.softmax((K @ V.transpose(-2, -1)) / math.sqrt(LATENT_WIDTH), dim=-1)
        matched = att @ V
        joined = t.cat(((K - matched).abs(), K * matched), dim=-1)
        u = F.gelu(F.linear(joined, self.B, self.b), approximate="none") @ self.w + self.c
        ell = (weights @ u.unsqueeze(-1)).squeeze(-1)
        return t.cat((ell, t.zeros_like(ell[..., :1])), dim=-1)


def _paired_ce_worst_margin(logits: t.Tensor, y: t.Tensor) -> tuple[t.Tensor, dict[str, t.Tensor]]:
    ce = F.cross_entropy(logits.reshape(-1, 3), y.reshape(-1), reduction="none").reshape(logits.shape[0], 18).mean(-1)
    chosen = logits.gather(-1, y[..., None]).squeeze(-1)
    other = logits.masked_fill(F.one_hot(y, num_classes=3).bool(), -float("inf")).amax(-1)
    worst = (1.0 - chosen + other).clamp_min(0.0).amax(-1)
    total = ce + 0.5 * worst
    return total.mean(), {"root_ce": ce, "root_worst_hinge": worst, "root_loss": total}


def _max_abs(a: t.Tensor, b: t.Tensor) -> float:
    return float((a - b).abs().max().detach().item())


def check_comparator_jacobians(v50: bool) -> dict[str, Any]:
    """Compare explicit hand-derived gradients against PyTorch autograd."""
    t.set_num_threads(1)
    rng = t.Generator().manual_seed(921)
    m = _ReferenceComparator(4901)
    H = (t.randn(3, HISTORY_ROWS, FEATURE_WIDTH, generator=rng) * 0.091).requires_grad_()
    R = (t.randn(3, REFERENCE_ROWS, FEATURE_WIDTH, generator=rng) * 0.071).requires_grad_()
    slot_mask = t.ones((3, 2, HISTORY_ROWS), dtype=t.bool)
    if v50:
        slot_mask[:, 0, 12:] = False
        slot_mask[:, 1, :12] = False

    y = m(H, R, slot_mask)
    names = dict(m.named_parameters())
    g = t.tensor([[0.2, -0.7, 9.0], [0.315, 0.51, 3.0], [-0.1, 0.98, -14.0]], dtype=t.float32)
    native = t.autograd.grad((y * g).sum(), list(names.values()) + [H, R])
    scale = math.sqrt(LATENT_WIDTH)

    with t.no_grad():
        K = H @ m.W_H
        V = R @ m.W_R
        G = (K @ m.q.T).transpose(-2, -1) + m.b_si[None, ...]
        A = t.softmax(G.masked_fill(~slot_mask, -t.inf), dim=-1)
        E = (K @ V.transpose(-2, -1)) / scale
        S = t.softmax(E, dim=-1)
        vs = S @ V
        Z = t.cat(((K - vs).abs(), K * vs), dim=-1)
        B = F.linear(Z, m.B, m.b)
        gel = F.gelu(B, approximate="none")
        u = gel @ m.w + m.c
        ell = (A @ u.unsqueeze(-1)).squeeze(-1)

        qgrad = g[:, :2]
        ea = qgrad[:, :, None] * A * (u[:, None, :] - ell[:, :, None])
        gu = (qgrad[:, :, None] * A).sum(dim=1)
        phi = t.exp(-0.5 * B.square()) / math.sqrt(2.0 * math.pi)
        Phi = 0.5 * (1.0 + t.erf(B / math.sqrt(2.0)))
        Gb = gu[..., None] * m.w * (Phi + B * phi)
        J = Gb @ m.B
        da, dp = J.split(LATENT_WIDTH, dim=-1)
        absdiff = (K - vs).sign()
        directK = da * absdiff + dp * vs
        matchedGrad = -da * absdiff + dp * K
        Fatt = S * ((matchedGrad @ V.transpose(-2, -1)) - (matchedGrad * vs).sum(-1, keepdim=True))
        GK = directK + Fatt @ V / scale + ea.transpose(-2, -1) @ m.q
        GV = S.transpose(-2, -1) @ matchedGrad + Fatt.transpose(-2, -1) @ K / scale
        explicit = {
            "W_H": H.flatten(0, 1).T @ GK.flatten(0, 1),
            "W_R": R.flatten(0, 1).T @ GV.flatten(0, 1),
            "B": Gb.flatten(0, 1).T @ Z.flatten(0, 1),
            "b": Gb.sum((0, 1)),
            "w": (gel * gu[..., None]).sum((0, 1)),
            "c": qgrad.sum().view(1),
            "q": t.einsum("bsi,bid->sd", ea, K),
            "b_si": ea.sum(0),
            "H": GK @ m.W_H.T,
            "R": GV @ m.W_R.T,
        }
        residuals = {k: _max_abs(explicit[k], v) for k, v in zip([*names, "H", "R"], native)}
        assert max(residuals.values()) < 2e-6
        masked_zero = None
        if v50:
            invalid = ~slot_mask.any(0)
            masked_zero = bool(native[list(names).index("b_si")][invalid].count_nonzero().item() == 0)
            assert masked_zero
        e_scaled = ((0.13 * H) @ m.W_H) @ ((0.13 * R) @ m.W_R).transpose(-2, -1) / scale
        quad_err = _max_abs(e_scaled, (0.13**2) * E)
        assert quad_err < 1e-7
        return {
            "variant": "V50_masked" if v50 else "V49_unmasked",
            "parameter_count": PARAMETER_COUNT,
            "max_gradient_residual": float(max(residuals.values())),
            "masked_bias_grad_exact_zero": masked_zero,
            "alpha_0p13_quadratic_logit_scaling_err": quad_err,
        }


def check_balanced_hinge_origin() -> dict[str, Any]:
    """Verify c = 0 is the exact minimum of CE18 + 0.5*worst_hinge along L = (c, c, 0)."""
    y = (t.arange(18) % 3)[None, :]
    rows = []
    for z in (-0.001, 0.0, 0.001):
        c = t.tensor(z, dtype=t.float32, requires_grad=True)
        L = t.stack((c.repeat(18), c.repeat(18), t.zeros(18)), -1)[None, ...]
        both, diag = _paired_ce_worst_margin(L, y)
        dce = float(t.autograd.grad(diag["root_ce"].mean(), c, retain_graph=True)[0].item())
        dh = float(t.autograd.grad(0.5 * diag["root_worst_hinge"].mean(), c, retain_graph=True)[0].item())
        dt = float(t.autograd.grad(both, c)[0].item())
        assert abs((dce + dh) - dt) < 1e-6
        rows.append({"c": z, "ce_deriv": dce, "half_hinge_deriv": dh, "total_deriv": dt})
    assert rows[0]["total_deriv"] < 0.0 and rows[2]["total_deriv"] > 0.0
    return {"balanced_ray_L_c_c_0": rows, "origin_c0_is_1d_minimum": True}


def check_algebraic_obstructions() -> dict[str, Any]:
    """Verify the three sharp algebraic counterexamples from the postmortem."""
    # 1. Global C4 phase vs per-block independent phase folding
    a = np.array([0, 1, 2, 3])
    b = np.array([0, 1, 3, 0])
    # Per-block (blocks [0:2], [2:4]) minimal edit sum allowing independent C4 shift per block
    block0_min = min(int(np.sum((a[:2] - (b[:2] + k)) % 4 != 0)) for k in range(4))
    block1_min = min(int(np.sum((a[2:] - (b[2:] + k)) % 4 != 0)) for k in range(4))
    global_min = min(int(np.sum((a - (b + k)) % 4 != 0)) for k in range(4))
    assert block0_min == 0 and block1_min == 0 and global_min == 2

    # 2-block scalar-folding XOR contradiction: if s(x1,x2) = f1(x1) + f2(x2) satisfies
    # s(0,0) > tau, s(1,1) > tau, s(0,1) < tau, s(1,0) < tau -> adding inequalities yields
    # f1(0)+f2(0)+f1(1)+f2(1) > 2*tau and < 2*tau simultaneously (exact contradiction).
    xor_infeasible = True
    for f1_0, f1_1, f2_0, f2_1 in product((-1, 0, 1), repeat=4):
        s00, s11, s01, s10 = f1_0 + f2_0, f1_1 + f2_1, f1_0 + f2_1, f1_1 + f2_0
        if min(s00, s11) > max(s01, s10):
            xor_infeasible = False
    assert xor_infeasible

    # 2. 0.13*tanh single-active left inverse, naive rotation non-commutativity, symmetric mixture collision
    rng = t.Generator().manual_seed(49)
    W = t.randn(896, 83, generator=rng) * 0.03
    bias = t.randn(896, generator=rng) * 0.02
    x = t.randn(83, generator=rng) * 0.22
    pinv = t.linalg.pinv(W.double())
    y = 0.13 * t.tanh(W @ x + bias)
    xhat = pinv @ (t.atanh(y.double() / float(t.tensor(0.13))) - bias.double())
    inv_err = _max_abs(x.double(), xhat)
    assert inv_err < 2e-7
    x_rot = x.clone()
    x_rot[:2] = t.stack((-x[1], x[0]))
    y_actual_rot = 0.13 * t.tanh(W @ x_rot + bias)
    y_naive_rot = y.clone()
    y_naive_rot[:2] = t.stack((-y[1], y[0]))
    rot_commutator = _max_abs(y_actual_rot, y_naive_rot)
    assert rot_commutator > 1e-6
    ymix = 0.13 * (0.5 * t.tanh(W @ x) + 0.5 * t.tanh(W @ (-x)))
    yzero = 0.13 * t.tanh(W @ t.zeros_like(x))
    assert t.equal(ymix, yzero)

    # 3. Global aperiodic autocorrelation collision across distinct C4 orbits
    sx = np.array([1.0, 1.0, 1.0j, -1.0], dtype=np.complex128)
    sy = np.array([1.0, 1.0j, -1.0, -1.0], dtype=np.complex128)
    ac_x = np.correlate(sx, sx, mode="full")
    ac_y = np.correlate(sy, sy, mode="full")
    ac_max_diff = float(np.max(np.abs(ac_x - ac_y)))
    c4_dist_xy = min(int(np.sum(sx != ph * sy)) for ph in (1.0, 1.0j, -1.0, -1.0j))
    assert ac_max_diff < 1e-12 and c4_dist_xy == 2

    return {
        "global_vs_per_block_c4": {
            "a_phase_idx": a.tolist(),
            "b_phase_idx": b.tolist(),
            "per_block_min_edit_sum": block0_min + block1_min,
            "global_c4_min_edit": global_min,
            "two_block_scalar_folding_xor_infeasible": xor_infeasible,
        },
        "tanh_projection_algebra": {
            "single_active_left_inverse_max_err": inv_err,
            "naive_plane_rotation_commutator": rot_commutator,
            "symmetric_mixture_zero_collision_exact": True,
        },
        "aperiodic_autocorrelation_collision": {
            "max_abs_autocorr_diff": ac_max_diff,
            "c4_orbit_min_hamming_dist": c4_dist_xy,
        },
    }


def run_all_grad_and_algebra_checks() -> dict[str, Any]:
    return {
        "V49_jacobian": check_comparator_jacobians(v50=False),
        "V50_jacobian": check_comparator_jacobians(v50=True),
        "balanced_loss_origin": check_balanced_hinge_origin(),
        "algebraic_obstructions": check_algebraic_obstructions(),
    }
