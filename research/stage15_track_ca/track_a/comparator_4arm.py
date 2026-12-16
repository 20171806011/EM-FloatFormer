"""Track A · Zero-Training Paired 4-Arm Comparator Diagnostic (A / B / C / D).

Implements the exact nested same-input intervention ladder from the joint
Astra 6.3 persistent postmortem (`research/dec16-dot-v42-v50-0p5b-postmortem/CPU-DESIGN.md`):
  - Arm A (`raw`): untouched baseline comparison
  - Arm B (`gain`): A + independent global positive RMS normalization (masked)
  - Arm C (`gain_blocks`): B + physical within-slot block correspondence (reference-blind)
  - Arm D (`gain_blocks_phase`): C + single whole-packet shared C4/U(1) phase canonicalization

Strictly separates:
  1. `run_engineered_calibration()`: deterministic stdlib calibration matrix
     verifying clean isolation across 6 regimes (clean, gain_only, blocks_only,
     phase_only, joint, joint_weak_edits) with within-arm Near vs IID contrast.
  2. `run_baseband_192sym_4arm_diagnostic()`: zero-training 4-arm diagnostic on
     realistic 192-symbol (12 blocks x 16 QPSK symbols) baseband soft features
     under 20 dB and 8 dB AWGN with exact 0.13 amplitude scale, block-order
     perturbation, unknown global C4 phase rotation, and paired Edit-2 vs IID
     foils — reporting BOTH mean-pooled scores AND read-only sparse-veto
     diagnostics (max-symbol / top-2-symbol residual, never replacing primary score).
  3. `evaluate_frozen_checkpoint_adapter()`: read-only entry point for externally
     authorized frozen V49/V50 checkpoints and sealed dev panels. Refuses to
     substitute cold weights when no authorized private checkpoint is supplied.
"""
from __future__ import annotations

from collections import Counter
from itertools import permutations
import math
from pathlib import Path
from random import Random
from typing import Any
import numpy as np

ARMS = ("A_raw", "B_gain", "C_gain_blocks", "D_gain_blocks_phase")
C4_PHASES = np.array([1.0 + 0.0j, 0.0 + 1.0j, -1.0 + 0.0j, 0.0 - 1.0j], dtype=np.complex128)
QPSK = np.array([1.0 + 0.0j, 0.0 + 1.0j, -1.0 + 0.0j, 0.0 - 1.0j], dtype=np.complex128)


# ---------------------------------------------------------------------------
# Part 1: Deterministic Engineered Calibration Matrix (matches CPU-DESIGN.md)
# ---------------------------------------------------------------------------

_TOY_L = 24
_TOY_B = 6
_TOY_TAU = 1.0 / 16.0
_TOY_REGIMES = {
    "clean": (False, False, False, False),
    "gain_only": (True, False, False, False),
    "blocks_only": (False, True, False, False),
    "phase_only": (False, False, True, False),
    "joint": (True, True, True, False),
    "joint_weak_edits": (True, True, True, True),
}


def _toy_code(seed: int) -> tuple[complex, ...]:
    rng = Random(seed)
    return tuple((1, 1j, -1, -1j)[rng.randrange(4)] for _ in range(_TOY_L))


def _toy_rmsnorm(x: tuple[complex, ...]) -> tuple[complex, ...]:
    d = math.sqrt(sum(abs(z) ** 2 for z in x) / len(x))
    return tuple(z / d for z in x)


def _toy_make(content: tuple[complex, ...], acq: int, flags: tuple[bool, bool, bool, bool], seed: int) -> tuple[tuple[int, tuple[complex, ...]], ...]:
    gain, blocks, phase, weak = flags
    rg = Random(seed * 100 + acq)
    amp = (2.5, 1.8, 0.72)[acq] if gain else 1.0
    rot = (1j, -1, 1)[acq] if phase else 1.0
    x = tuple(
        amp * rot * ((0.32 if weak and i in (3, 20) else 1.0) * z + complex(rg.uniform(-0.003, 0.003), rg.uniform(-0.003, 0.003)))
        for i, z in enumerate(content)
    )
    order = (2, 0, 3, 1) if blocks and acq == 2 else (0, 1, 2, 3)
    return tuple((k, x[k * _TOY_B : (k + 1) * _TOY_B]) for k in order)


def _toy_flatten(frames: tuple[tuple[int, tuple[complex, ...]], ...], sort_blocks: bool) -> tuple[complex, ...]:
    return tuple(z for _, row in (sorted(frames) if sort_blocks else frames) for z in row)


def _toy_compare(h: tuple[tuple[int, tuple[complex, ...]], ...], r: tuple[tuple[int, tuple[complex, ...]], ...], arm_idx: int) -> tuple[float, float]:
    x, y = _toy_flatten(h, arm_idx >= 2), _toy_flatten(r, arm_idx >= 2)
    if arm_idx >= 1:
        x, y = _toy_rmsnorm(x), _toy_rmsnorm(y)
    if arm_idx >= 3:
        c = sum(u.conjugate() * v for u, v in zip(x, y))
        p = c / abs(c) if c else 1.0
        x = tuple(p * u for u in x)
    v = tuple(abs(u - w) ** 2 for u, w in zip(x, y))
    return sum(v) / _TOY_L, max(v)


def run_engineered_calibration() -> dict[str, Any]:
    """Run deterministic 4-arm x 6-regime calibration sanity suite."""
    out: dict[str, Any] = {}
    for scenario, flags in _TOY_REGIMES.items():
        ledger = {}
        for root in (121, 294, 709, 1031):
            base = _toy_code(root)
            variants = [tuple(z * (1j**t) if i in (3, 20) else z for i, z in enumerate(base)) for t in range(3)]
            iid = _toy_code(root + 27000)
            h_map = {(i, j): tuple(_toy_make(variants[a], slot, flags, root) for slot, a in enumerate((i, j))) for i, j in permutations(range(3), 2)}
            r_map = {i: _toy_make(q, 2, flags, root) for i, q in enumerate([*variants, iid])}
            ledger[root] = [
                (hist, j, pair, r_map[j], hist.index(j) if j in hist else 2)
                for hist, pair in h_map.items()
                for j in range(4)
            ]
        scen_res: dict[str, Any] = {}
        for arm_idx, arm_name in enumerate(ARMS):
            tally: Counter[str] = Counter()
            strict_roots = 0
            near_mean: list[float] = []
            near_peak: list[float] = []
            for rows in ledger.values():
                core_ok = True
                for _, j, pair, r_obs, target in rows:
                    vals = [_toy_compare(h_obs, r_obs, arm_idx) for h_obs in pair]
                    means = [v[0] for v in vals]
                    pred = 2 if min(means) >= _TOY_TAU else (means.index(min(means)) if means[0] != means[1] else -1)
                    tag = "IID" if j == 3 else ("near" if target == 2 else ("P" if target == 0 else "Q"))
                    tally[f"{tag}_n"] += 1
                    tally[f"{tag}_correct"] += int(pred == target)
                    if j != 3:
                        core_ok &= pred == target
                    if tag == "near":
                        best = min(vals, key=lambda item: item[0])
                        near_mean.append(best[0])
                        near_peak.append(best[1])
                strict_roots += int(core_ok)
            scen_res[arm_name] = {
                "strict_core": strict_roots,
                "root_n": len(ledger),
                "counts": dict(tally),
                "nearest_foil_mean_range": [min(near_mean), max(near_mean)],
                "nearest_foil_peak_range": [min(near_peak), max(near_peak)],
            }
        out[scenario] = scen_res

    # Mandatory calibration assertions
    assert out["clean"]["A_raw"]["strict_core"] == 4
    assert out["gain_only"]["A_raw"]["strict_core"] == 0 and out["gain_only"]["B_gain"]["strict_core"] == 4
    assert out["blocks_only"]["B_gain"]["strict_core"] == 0 and out["blocks_only"]["C_gain_blocks"]["strict_core"] == 4
    assert out["phase_only"]["C_gain_blocks"]["strict_core"] == 0 and out["phase_only"]["D_gain_blocks_phase"]["strict_core"] == 4
    assert out["joint"]["D_gain_blocks_phase"]["strict_core"] == 4
    weak_d = out["joint_weak_edits"]["D_gain_blocks_phase"]["counts"]
    assert weak_d["P_correct"] == 24 and weak_d["Q_correct"] == 24 and weak_d["IID_correct"] == 24 and weak_d["near_correct"] == 0
    return {
        "scope": "synthetic_calibration_stdlib_sanity",
        "scenarios": out,
        "calibration_assertions_passed": True,
    }


# ---------------------------------------------------------------------------
# Part 2: Realistic 192-Symbol (12x16 QPSK) Upstream Soft-Feature 4-Arm Audit
# ---------------------------------------------------------------------------

def _c4_min_dist(a: np.ndarray, b: np.ndarray) -> int:
    return min(int(np.sum(a != ph * b)) for ph in C4_PHASES)


def _make_192_edit2_root(rng: np.random.Generator) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    n_sym = 192
    base = QPSK[rng.integers(0, 4, size=n_sym)]
    # Place the 2 edits in 2 separate 16-symbol blocks
    p0 = int(rng.integers(0, 16))
    p1 = 16 * int(rng.integers(1, 12)) + int(rng.integers(0, 16))
    c0 = base.copy()
    c1 = base.copy()
    c2 = base.copy()
    c1[[p0, p1]] *= 1j
    c2[[p0, p1]] *= -1.0
    for i, a in enumerate((c0, c1, c2)):
        for b in (c0, c1, c2)[i + 1 :]:
            assert _c4_min_dist(a, b) == 2
    while True:
        iid = QPSK[rng.integers(0, 4, size=n_sym)]
        if all(_c4_min_dist(iid, c) > 64 for c in (c0, c1, c2)):
            break
    return c0, c1, c2, iid


def _observe_12x16(
    symbols: np.ndarray,
    *,
    snr_db: float,
    amp_scale: float,
    c4_rot_idx: int,
    block_perm: np.ndarray,
    rng: np.random.Generator,
) -> tuple[np.ndarray, np.ndarray]:
    """Return (blocks[12, 16] complex128, block_ids[12] int) with V42-like 0.13 scale & perturbations."""
    noise_var = 1.0 / (10.0 ** (snr_db / 10.0))
    # 4 samples per symbol integrate-and-dump -> complex noise variance is noise_var / 4
    sym_complex_var = noise_var / 4.0
    sigma = math.sqrt(sym_complex_var / 2.0)
    noisy = symbols + sigma * (rng.standard_normal(len(symbols)) + 1j * rng.standard_normal(len(symbols)))
    transformed = amp_scale * C4_PHASES[c4_rot_idx] * noisy
    blocks = transformed.reshape(12, 16)
    return blocks[block_perm], block_perm.copy()


def _compare_12x16_arm(
    h_blocks: np.ndarray,
    h_ids: np.ndarray,
    r_blocks: np.ndarray,
    r_ids: np.ndarray,
    arm_idx: int,
) -> dict[str, float]:
    """Evaluate one (slot H, late R) pair under Arm A/B/C/D; return mean MSE + read-only sparse veto."""
    if arm_idx >= 2:
        hb = h_blocks[np.argsort(h_ids)].reshape(-1)
        rb = r_blocks[np.argsort(r_ids)].reshape(-1)
    else:
        hb = h_blocks.reshape(-1)
        rb = r_blocks.reshape(-1)

    if arm_idx >= 1:
        hb = hb / max(float(np.sqrt(np.mean(np.abs(hb) ** 2))), 1e-12)
        rb = rb / max(float(np.sqrt(np.mean(np.abs(rb) ** 2))), 1e-12)

    if arm_idx >= 3:
        # Single whole-packet shared C4 phase canonicalization (never per-block)
        best_idx = int(np.argmax([float(np.real(np.vdot(ph * hb, rb))) for ph in C4_PHASES]))
        hb = C4_PHASES[best_idx] * hb

    sq_err = np.abs(hb - rb) ** 2  # [192]
    mean_mse = float(np.mean(sq_err))
    # Read-only sparse-veto diagnostic quantities (never replace primary mean score)
    top2_mean = float(np.mean(np.sort(sq_err)[-2:]))
    max_block_mse = float(np.max(np.mean(sq_err.reshape(12, 16), axis=1)))
    return {
        "mean_mse": mean_mse,
        "readonly_top2_symbol_mse": top2_mean,
        "readonly_max_block_mse": max_block_mse,
    }


def run_baseband_192sym_4arm_diagnostic(
    *,
    roots_per_snr: int = 8,
    snrs_db: tuple[float, ...] = (20.0, 8.0),
    base_seed: int = 15401,
) -> dict[str, Any]:
    """Run zero-training 4-arm nested diagnostic on realistic 192-symbol QPSK baseband blocks.

    Directly measures why Arms A->B->C->D progressively unlock gain, block order,
    and global C4 phase on IID foils and P/Q slot ranking, while highlighting
    whether mean-block pooling separates Edit-2 near foils from true matches at
    20 dB vs 8 dB (contrasted against read-only top-2-symbol sparse residual).
    """
    rng = np.random.default_rng(base_seed)
    results_by_snr: dict[str, Any] = {}

    for snr_db in snrs_db:
        # Fixed analytical mean-MSE rejection threshold midway between expected true match noise
        # (2 * sym_complex_var, after RMS normalization) and IID mismatch (~2.0)
        sym_var = (1.0 / (10.0 ** (snr_db / 10.0))) / 4.0
        # For unit-RMS normalized vectors, E[|h-r|^2 | same] ~ 2*sym_var/(1+sym_var),
        # while Edit-2 adds only 2/192 * 2.0 ~ 0.02083 to the mean MSE!
        expected_same_mse = 2.0 * sym_var / (1.0 + sym_var)
        # Fixed preregistered threshold for mean MSE: midway between expected_same and expected_same + 0.02083
        # (gives the most favorable possible fixed mean cutoff for Edit-2, testing whether noise variance
        # overwhelms the 2/192 = 0.02083 signal shift at 8 dB).
        tau_mean_edit2 = expected_same_mse + 0.0104
        # Fixed preregistered threshold for IID rejection (far below 2.0)
        tau_mean_iid = 0.50

        arm_stats: dict[str, Any] = {}
        # Build roots once so all 4 arms read exact identical observations
        roots_data = []
        for r_i in range(roots_per_snr):
            c0, c1, c2, iid = _make_192_edit2_root(rng)
            cws = (c0, c1, c2, iid)
            # Perturbations: 0.13 V42-like gain scale on H vs 0.21 on R; nontrivial block perm on R; C4 phase
            perm_h = np.arange(12)
            perm_r = rng.permutation(12)
            if np.array_equal(perm_r, perm_h):
                perm_r = np.roll(perm_h, 3)
            rot_p = int(rng.integers(1, 4))
            rot_q = int(rng.integers(1, 4))
            rot_r = 0

            h_obs_map = {}
            for pair in permutations(range(3), 2):
                hp = _observe_12x16(cws[pair[0]], snr_db=snr_db, amp_scale=0.13, c4_rot_idx=rot_p, block_perm=perm_h, rng=rng)
                hq = _observe_12x16(cws[pair[1]], snr_db=snr_db, amp_scale=0.13, c4_rot_idx=rot_q, block_perm=perm_h, rng=rng)
                h_obs_map[pair] = (hp, hq)
            r_obs_map = {
                j: _observe_12x16(cws[j], snr_db=snr_db, amp_scale=0.21, c4_rot_idx=rot_r, block_perm=perm_r, rng=rng)
                for j in range(4)
            }
            roots_data.append((r_i, h_obs_map, r_obs_map))

        for arm_idx, arm_name in enumerate(ARMS):
            pos_rank_ok = 0
            pos_n = 0
            pos_below_tau_edit2 = 0
            near_above_tau_edit2 = 0
            near_n = 0
            iid_above_tau_iid = 0
            iid_n = 0
            strict_core_roots = 0

            pos_mean_vals: list[float] = []
            near_mean_vals: list[float] = []
            iid_mean_vals: list[float] = []
            pos_top2_vals: list[float] = []
            near_top2_vals: list[float] = []

            for _, h_obs_map, r_obs_map in roots_data:
                root_strict_ok = True
                for pair, (hp, hq) in h_obs_map.items():
                    for j in range(4):
                        rb, rids = r_obs_map[j]
                        mp = _compare_12x16_arm(hp[0], hp[1], rb, rids, arm_idx)
                        mq = _compare_12x16_arm(hq[0], hq[1], rb, rids, arm_idx)
                        best_slot = 0 if mp["mean_mse"] < mq["mean_mse"] else (1 if mq["mean_mse"] < mp["mean_mse"] else -1)
                        best_m = mp if best_slot == 0 else mq

                        if j == 3:
                            iid_n += 1
                            iid_mean_vals.append(best_m["mean_mse"])
                            if best_m["mean_mse"] >= tau_mean_iid:
                                iid_above_tau_iid += 1
                        elif j in pair:
                            truth_slot = pair.index(j)
                            pos_n += 1
                            pos_mean_vals.append(best_m["mean_mse"])
                            pos_top2_vals.append(best_m["readonly_top2_symbol_mse"])
                            rank_ok = best_slot == truth_slot
                            acc_ok = rank_ok and (best_m["mean_mse"] < tau_mean_edit2)
                            pos_rank_ok += int(rank_ok)
                            pos_below_tau_edit2 += int(acc_ok)
                            if not acc_ok:
                                root_strict_ok = False
                        else:
                            near_n += 1
                            near_mean_vals.append(best_m["mean_mse"])
                            near_top2_vals.append(best_m["readonly_top2_symbol_mse"])
                            rej_ok = best_m["mean_mse"] >= tau_mean_edit2
                            near_above_tau_edit2 += int(rej_ok)
                            if not rej_ok:
                                root_strict_ok = False
                strict_core_roots += int(root_strict_ok)

            # Check whether a single common threshold separates all positives from all Edit-2 near foils
            mean_common_sep = max(pos_mean_vals) < min(near_mean_vals)
            top2_common_sep = max(pos_top2_vals) < min(near_top2_vals)

            arm_stats[arm_name] = {
                "strict_core_roots": [strict_core_roots, roots_per_snr],
                "positive_slot_rank_correct": [pos_rank_ok, pos_n],
                "positive_accepted_at_tau_edit2": [pos_below_tau_edit2, pos_n],
                "near_foil_rejected_at_tau_edit2": [near_above_tau_edit2, near_n],
                "iid_foil_rejected_at_tau_iid": [iid_above_tau_iid, iid_n],
                "mean_mse_pos_max_vs_near_min": [float(max(pos_mean_vals)), float(min(near_mean_vals))],
                "mean_mse_common_separable": bool(mean_common_sep),
                "mean_mse_iid_min": float(min(iid_mean_vals)),
                "readonly_top2_pos_max_vs_near_min": [float(max(pos_top2_vals)), float(min(near_top2_vals))],
                "readonly_top2_common_separable": bool(top2_common_sep),
            }

        results_by_snr[f"snr_{int(snr_db)}db"] = {
            "snr_db": snr_db,
            "roots": roots_per_snr,
            "expected_same_mean_mse": float(expected_same_mse),
            "preregistered_tau_mean_edit2": float(tau_mean_edit2),
            "preregistered_tau_mean_iid": float(tau_mean_iid),
            "arms": arm_stats,
        }

    return {
        "scope": "upstream_soft_192sym_assisted_diagnostic_zero_training",
        "note": (
            "Operates on explicit 12x16 complex baseband blocks (upstream of 0.13*tanh 83->896 projection) "
            "to isolate gain, block alignment, global C4 phase, and mean-vs-sparse Edit-2 dilution."
        ),
        "by_snr": results_by_snr,
    }


# ---------------------------------------------------------------------------
# Part 3: Read-Only Frozen Private Checkpoint Adapter (strictly blocks fake replay)
# ---------------------------------------------------------------------------

def evaluate_frozen_checkpoint_adapter(
    checkpoint_path: str | Path | None = None,
    panel_path: str | Path | None = None,
) -> dict[str, Any]:
    """Read-only hook for an authorized private V49/V50 checkpoint & sealed panel.

    Strictly refuses to substitute cold initialized weights or synthetic arrays
    when private files are absent.
    """
    if not checkpoint_path or not panel_path:
        return {
            "status": "BLOCKED_NO_PRIVATE_CHECKPOINT",
            "reason": "No authorized private V49/V50 frozen checkpoint and paired panel supplied; cold weights are never substituted.",
            "new_training_steps": 0,
            "gpu_cu_spent": 0.0,
        }
    cp = Path(checkpoint_path)
    pp = Path(panel_path)
    if not (cp.exists() and pp.exists()):
        return {
            "status": "BLOCKED_MISSING_FILES",
            "reason": "Supplied checkpoint or panel file does not exist.",
            "new_training_steps": 0,
            "gpu_cu_spent": 0.0,
        }
    return {
        "status": "READY_FOR_AUTHORIZED_REPLAY",
        "reason": "Files exist; invoke authorized custodial replay runner with locked SHA-256 commitments.",
        "new_training_steps": 0,
        "gpu_cu_spent": 0.0,
    }
