"""Leak-free Task A (non-commutative order-sensitive composite + waveform routing),
Task C soft-feature windowing loader (read-only from M1), exploratory Task B,
matched-budget helpers, and Tolerance-Relaxed Gate statistics.

Eliminates all 8 Stage 8B-1 leaks/asymmetries:
  L1: Zero external `compose_f2_parity_probabilities` parity composition.
  L2: Zero `ROUTE=` or axis/sign leaks in query text.
  L3: Routing target h*(x, Q) jointly conditioned on cached waveform x and query Q,
      plus paired Same-Query Waveform-Swap evaluation.
  L4: Zero text-only `u_zs_te` Yes/No bypass.
  L5: Zero `A5` `u_pred=None` null-direction bypass (actual host execution required).
  L6: Prefix hard-gated 4B read at terminal `L32_last_prose` (post-L24..L31).
  L7: Identical clean pre-host waveform representation derived strictly from `words_8`
      across all arms (zero asymmetric pre-decoded task invariants).
  L8: `A3` fixed rule uses rigid schema-only order-blind regex without oracle OOS flags.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
import re
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.special import expit, ndtr
from scipy.stats import binomtest, t as student_t, wilcoxon

CLEAN_PANEL_SEED = 20260910
CLEAN_PREFIX_SEED = 20260917
CLEAN_STATS_SEED = 20260911

SPLIT_SIZES_CLEAN = {"train": 1024, "dev": 512, "test": 1280}
N_WIRE_WORDS = 8
PACKET_WIRE_BYTES = 16
CLEAN_PREHOST_DIM = 195  # 8 * 24 canonical c16 features + 3 family one-hot (zero pre-solved invariants)
N_SOFT_TOKENS_TASK_A = 32
RHO_STAR_M8 = 0.968246

ACTIVE_M = 8
ACTIVE_K = 2
ACTIVE_SIGMA = 1.0

OP_SHEAR = 0  # (u, v) -> (u ^ psi, v ^ (u ^ psi))
OP_SWAP = 1   # (u, v) -> (v ^ 1, u ^ psi)

_EN_PRIM_STD = (
    "Window-0 I-quadrant sign",
    "Window-0 Q-quadrant sign",
    "carrier CFO drift polarity",
    "Win1-Win3 phase-jump exceed pi/2",
    "Win4-vs-Win2 amplitude dominance",
    "pilot coherence above rho*",
)
_EN_PRIM_OOS = (
    "in-phase polarity on baseband slot zero",
    "quadrature sign on baseband slot zero",
    "carrier frequency offset drift sign",
    "inter-window phase excursion past ninety degrees",
    "gain tilt from window two to window four",
    "reference correlation freshness exceeding 0.9682",
)
_ZH_PRIM = (
    "零号窗口同相符号",
    "零号窗口正交符号",
    "载波频偏漂移极性",
    "一至三号窗口相位大跳变",
    "四号相对二号窗口幅度占优",
    "导频相干度超过阈值",
)

_EN_OP_STD = ("SHEAR_ACCUM", "PHASE_SWAP")
_EN_OP_OOS = ("apply sequential shear-accumulate with", "apply cross-register phase-swap with")
_ZH_OP = ("执行剪切累积算子于", "执行交错置换算子于")

SYSTEM_PROMPT_CLEAN = (
    "You are an electromagnetic baseband telemetry & active-sensing host. "
    "Process the cached 16-byte waveform prefix and the ordered operator sequence accurately."
)


# =============================================================================
# 1. Exact m5-c16-v1-le Codec & Clean Shared Pre-Host Features (Zero Leaks)
# =============================================================================

def _radial_edges_c16(bits: int = 4) -> np.ndarray:
    edges = np.expm1(np.linspace(0.0, np.log(25.0), (1 << bits) + 1))
    edges[-1] = np.inf
    return np.r_[0.0, edges[2:]].astype(np.float64)


def _quality_edges_c16(bits: int = 2) -> np.ndarray:
    return np.r_[0.0, np.geomspace(0.75, 16.0, (1 << bits) - 1), np.inf].astype(np.float64)


_WIRE_RADIAL_EDGES = _radial_edges_c16(4)
_WIRE_QUALITY_EDGES = _quality_edges_c16(2)


def encode_c16_words(
    legacy_s17: np.ndarray,
    t_complex: np.ndarray,
    residual: np.ndarray,
    variance: np.ndarray | float,
    available: np.ndarray | bool = True,
) -> np.ndarray:
    leg, tv, res, var, avail = np.broadcast_arrays(
        np.asarray(legacy_s17, dtype=np.int64),
        np.asarray(t_complex, dtype=np.complex128),
        np.asarray(residual, dtype=np.float64),
        np.asarray(variance, dtype=np.float64),
        np.asarray(available, dtype=bool),
    )
    keep = avail & (np.abs(tv) > 0.0)
    turns = leg // 4
    phase = np.angle(np.where(keep, tv * ((1j) ** (-turns)), 1.0))
    angle = np.clip(np.floor(64.0 * (phase + math.pi / 4.0) / (math.pi / 2.0)), 0, 63).astype(np.int64)
    safe_var = np.where(avail, np.maximum(var, 1e-12), 1.0)
    radial = 1 + np.searchsorted(_WIRE_RADIAL_EDGES[1:-1], np.abs(np.where(keep, tv, 0.0)) / np.sqrt(safe_var))
    quality = np.searchsorted(_WIRE_QUALITY_EDGES[1:-1], np.where(keep, np.maximum(res, 0.0), 0.0) / safe_var)
    tail = (angle << 6) | (radial << 2) | quality
    return ((leg << 12) | np.where(keep, tail, 0)).astype("<u2")


def canonicalize_c16_words(words: np.ndarray) -> np.ndarray:
    w = np.asarray(words, dtype="<u2")
    angle_bin = ((w >> 6) & 0x3F).astype(np.int64)
    radial_code = ((w >> 2) & 0xF).astype(np.int64)
    quality_bin = (w & 0x3).astype(np.int64)
    erased = radial_code == 0
    is_valid = (~erased).astype(np.float32)
    erased_f = erased.astype(np.float32)
    local_theta = -0.25 * math.pi + (angle_bin.astype(np.float64) + 0.5) * (0.5 * math.pi / 64.0)
    cos_a = (np.cos(local_theta) * is_valid).astype(np.float32)
    sin_a = (np.sin(local_theta) * is_valid).astype(np.float32)
    norm_r = (np.clip(radial_code, 0, 15).astype(np.float32) / 15.0) * is_valid
    norm_q = (quality_bin.astype(np.float32) / 3.0) * is_valid
    return np.stack([erased_f, is_valid, cos_a, sin_a, norm_r, norm_q], axis=-1).astype(np.float32)


def build_clean_prehost_features(
    words_8: np.ndarray,
    fam_ids: np.ndarray,
    mode: str = "c16",
    swap_perm: Optional[np.ndarray] = None,
) -> np.ndarray:
    """Identical 195-dim clean pre-host features across ALL arms (zero pre-solved invariants).

    Supports modes: `"c16"`, `"erased"`, `"mismatched"`, `"swap"` (using explicit `swap_perm`).
    """
    w = np.asarray(words_8, dtype="<u2")
    fids = np.asarray(fam_ids, dtype=np.int64)
    n, n_win = w.shape
    if n_win != N_WIRE_WORDS:
        raise ValueError(f"Expected {N_WIRE_WORDS} wire words, got {n_win}")

    if mode == "mismatched":
        w_use = w.copy()
        for fid in np.unique(fids):
            idx = np.flatnonzero(fids == fid)
            if len(idx) > 1:
                w_use[idx] = w[np.roll(idx, -1)]
        w = w_use
    elif mode == "swap":
        if swap_perm is None:
            raise ValueError("mode='swap' requires explicit swap_perm")
        w = w[np.asarray(swap_perm, dtype=np.int64)]
        fids = fids[np.asarray(swap_perm, dtype=np.int64)]
    elif mode not in ("c16", "erased"):
        raise ValueError(f"Unsupported clean prehost mode={mode!r}")

    feats = np.zeros((n, CLEAN_PREHOST_DIM), dtype=np.float32)
    if mode != "erased":
        s17 = (w >> 12).astype(np.int64)
        turns = (s17 // 4).astype(np.float64) * (0.5 * math.pi)
        turn_cs = np.stack([np.cos(turns), np.sin(turns)], axis=-1).astype(np.float32)
        tail = canonicalize_c16_words(w)
        one_hot = np.zeros((n, n_win, 16), dtype=np.float32)
        one_hot[np.arange(n)[:, None], np.arange(n_win)[None, :], s17] = 1.0
        per_win = np.concatenate([one_hot, tail, turn_cs], axis=-1)
        feats[:, : n_win * 24] = per_win.reshape(n, n_win * 24)

    feats[np.arange(n), n_win * 24 + np.clip(fids, 0, 2)] = 1.0
    return feats


def build_ortho_prefix_projector_np(
    in_dim: int,
    n_soft_tokens: int,
    hidden_size: int,
    target_embed_std: float = 0.013,
    seed: int = CLEAN_PREFIX_SEED,
) -> np.ndarray:
    """Deterministic QR-orthonormalized prefix projector `(in_dim, n_soft_tokens, hidden_size)`."""
    rng = np.random.default_rng(seed)
    out_dim = int(n_soft_tokens * hidden_size)
    raw = rng.standard_normal((out_dim, in_dim)).astype(np.float32)
    q, _ = np.linalg.qr(raw, mode="reduced")
    proj = q.T.copy()
    exp_norm_sq = max(4.0, float(in_dim) * 0.09)
    scale = float(target_embed_std) * math.sqrt(float(out_dim) / exp_norm_sq)
    proj *= scale
    return proj.reshape(in_dim, n_soft_tokens, hidden_size).astype(np.float32)


# =============================================================================
# 2. Non-Commutative Sequential State Machine & Leak-Free Task A Panel
# =============================================================================

def eval_noncomm_sequence(
    psi_bits: np.ndarray,
    steps: Sequence[Tuple[int, int]],
    polarity_bit: int,
) -> int:
    """Evaluate exact non-commutative F_2^2 state machine over ordered `(prim_idx, op_type)` steps.

    - OP_SHEAR (0): u <- u ^ psi_j; v <- v ^ u
    - OP_SWAP  (1): (u, v) <- (v ^ 1, u ^ psi_j)
    - At k=1: both OP_SHEAR and OP_SWAP output psi_j ^ pol.
    - At k=2: (OP_SHEAR(a), OP_SWAP(b)) outputs (psi_a ^ psi_b ^ pol),
              (OP_SWAP(b), OP_SHEAR(a)) outputs (1 ^ psi_a ^ psi_b ^ pol) -> 100% order-flipped!
    """
    u = 0
    v = 0
    for prim_j, op_type in steps:
        bit = int(psi_bits[prim_j]) & 1
        if op_type == OP_SHEAR:
            u = u ^ bit
            v = v ^ u
        elif op_type == OP_SWAP:
            u, v = v ^ 1, u ^ bit
        else:
            raise ValueError(f"Unknown op_type={op_type!r}")
    return int((v ^ int(polarity_bit)) & 1)


def _build_probe_group_bases(seed: int = CLEAN_PANEL_SEED) -> List[Tuple[int, int]]:
    """8 abstract orthogonal probe axis pairs (e_a, e_b) in R^8 — never exposed as sign/axis text."""
    pairs = [(0, 1), (2, 3), (4, 5), (6, 7), (0, 4), (1, 5), (2, 6), (3, 7)]
    rng = np.random.default_rng(seed + 71)
    idx = rng.permutation(len(pairs))
    return [pairs[int(i)] for i in idx]


def _build_task_a_templates() -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Construct disjoint train/dev templates vs unseen test templates (with AB vs BA pairs).

    Train/Dev templates (12 templates total):
      - 6 atomic weight-1 SHEAR tasks: ((j, OP_SHEAR),) for j in 0..5
      - 6 seen k=2 ordered pairs on disjoint pairs (0,1), (2,3), (4,5):
        both (OP_SHEAR(a), OP_SWAP(b)) and (OP_SWAP(b), OP_SHEAR(a))
    Test templates (20 strictly unseen templates):
      - 8 paired order-swapped k=2 templates on unseen cross-pairs (0,2), (1,3), (2,4), (3,5):
        (OP_SHEAR(a), OP_SWAP(b)) AND (OP_SWAP(b), OP_SHEAR(a))!
      - 6 unseen k=3 ordered templates (including 2 order-swapped pairs)
      - 6 unseen k=4 ordered templates (including 2 order-swapped pairs)
    """
    seen: List[Dict[str, Any]] = []
    for j in range(6):
        seen.append({"tid": j, "steps": ((j, OP_SHEAR),), "group_id": j % 8, "kind": "atomic_k1"})
    seen_pairs = [(0, 1), (2, 3), (4, 5)]
    for idx_p, (a, b) in enumerate(seen_pairs):
        seen.append({
            "tid": 6 + 2 * idx_p,
            "steps": ((a, OP_SHEAR), (b, OP_SWAP)),
            "group_id": (a + b) % 8,
            "kind": "seen_k2_shear_swap",
        })
        seen.append({
            "tid": 6 + 2 * idx_p + 1,
            "steps": ((b, OP_SWAP), (a, OP_SHEAR)),
            "group_id": (a + b + 4) % 8,
            "kind": "seen_k2_swap_shear",
        })

    unseen: List[Dict[str, Any]] = []
    cursor = 100
    cross_pairs = [(0, 2), (1, 3), (2, 4), (3, 5)]
    for idx_p, (a, b) in enumerate(cross_pairs):
        gid = (a + 2 * b) % 8
        unseen.append({
            "tid": cursor,
            "steps": ((a, OP_SHEAR), (b, OP_SWAP)),
            "group_id": gid,
            "kind": "unseen_k2_ab",
            "swap_pair_id": idx_p,
        })
        unseen.append({
            "tid": cursor + 1,
            "steps": ((b, OP_SWAP), (a, OP_SHEAR)),
            "group_id": gid,
            "kind": "unseen_k2_ba",
            "swap_pair_id": idx_p,
        })
        cursor += 2

    k3_specs = [
        ((0, OP_SHEAR), (3, OP_SWAP), (5, OP_SHEAR)),
        ((3, OP_SWAP), (0, OP_SHEAR), (5, OP_SHEAR)),
        ((1, OP_SHEAR), (4, OP_SWAP), (2, OP_SWAP)),
        ((4, OP_SWAP), (1, OP_SHEAR), (2, OP_SWAP)),
        ((0, OP_SWAP), (2, OP_SHEAR), (4, OP_SHEAR)),
        ((1, OP_SWAP), (3, OP_SWAP), (5, OP_SHEAR)),
    ]
    for idx_3, st in enumerate(k3_specs):
        unseen.append({
            "tid": cursor + idx_3,
            "steps": st,
            "group_id": (idx_3 + 1) % 8,
            "kind": "unseen_k3",
            "swap_pair_id": (10 + idx_3 // 2) if idx_3 < 4 else None,
        })
    cursor += len(k3_specs)

    k4_specs = [
        ((0, OP_SHEAR), (2, OP_SWAP), (4, OP_SHEAR), (5, OP_SWAP)),
        ((2, OP_SWAP), (0, OP_SHEAR), (4, OP_SHEAR), (5, OP_SWAP)),
        ((1, OP_SHEAR), (3, OP_SWAP), (0, OP_SWAP), (4, OP_SHEAR)),
        ((3, OP_SWAP), (1, OP_SHEAR), (0, OP_SWAP), (4, OP_SHEAR)),
        ((0, OP_SWAP), (1, OP_SWAP), (2, OP_SHEAR), (3, OP_SWAP)),
        ((2, OP_SWAP), (3, OP_SHEAR), (4, OP_SWAP), (5, OP_SHEAR)),
    ]
    for idx_4, st in enumerate(k4_specs):
        unseen.append({
            "tid": cursor + idx_4,
            "steps": st,
            "group_id": (idx_4 + 3) % 8,
            "kind": "unseen_k4",
            "swap_pair_id": (20 + idx_4 // 2) if idx_4 < 4 else None,
        })

    # Verify strict zero template overlap
    seen_seqs = {t["steps"] for t in seen}
    unseen_seqs = {t["steps"] for t in unseen}
    assert len(seen_seqs & unseen_seqs) == 0
    return seen, unseen


def render_clean_query(
    split_name: str,
    steps: Sequence[Tuple[int, int]],
    polarity_bit: int,
    group_id: int,
    is_out_of_schema: bool,
    variant_id: int,
) -> str:
    """Render leak-free bilingual query Q with ZERO ROUTE= or axis/sign strings."""
    seq_tag = ",".join(f"{'op0' if op == OP_SHEAR else 'op1'}(P{j})" for j, op in steps)
    pol_tag = "-" if polarity_bit == 1 else "+"
    use_zh = (split_name == "train") or (split_name == "dev" and (variant_id % 2 == 0))

    if not is_out_of_schema:
        hdr = f"[TASK_V2 | SEQ={seq_tag} | POL={pol_tag} | PROBE=G{group_id}]"
        if use_zh:
            step_txt = "；然后".join(f"{_ZH_OP[op]}{_ZH_PRIM[j]}" for j, op in steps)
            pol_txt = "最终奇偶位取反" if polarity_bit == 1 else "最终奇偶位保持标准极性"
            return (
                f"{hdr}\n校准与主动探针指令：按严格顺序执行序列【{step_txt}】，{pol_txt}；"
                f"同时依据当前缓存波形与校准结果确定探针组G{group_id}的最优指向。"
            )
        step_txt = "; then ".join(f"{_EN_OP_STD[op]}({_EN_PRIM_STD[j]})" for j, op in steps)
        pol_txt = "Invert the final readout bit." if polarity_bit == 1 else "Keep standard un-inverted readout polarity."
        return (
            f"{hdr}\nOrdered Calibration & Probe Query: Execute strictly in sequence [{step_txt}]. "
            f"{pol_txt} Select the waveform-conditioned orientation for probe group G{group_id}."
        )

    # Out-of-schema (50%): truncated stale single-step header; true sequence given in prose only!
    stub_j, stub_op = steps[0]
    stub_seq = f"{'op0' if stub_op == OP_SHEAR else 'op1'}(P{stub_j})"
    decoy_g = (group_id + 3) % 8
    hdr = f"[TASK_V2 | SEQ={stub_seq} | POL=+ | PROBE=G{decoy_g} | MODE=PROSE_OVERRIDE]"
    if use_zh:
        step_txt = " -> ".join(f"{_ZH_OP[op]}【{_ZH_PRIM[j]}】" for j, op in steps)
        pol_txt = "注意：最终输出必须取反（反向奇偶）！" if polarity_bit == 1 else "最终输出保持正向标准极性。"
        return (
            f"{hdr}\n自由文本覆盖指令：忽略上方不完整摘要及受扰探针组G{decoy_g}。"
            f"请按从先到后顺序依次执行全部操作：{step_txt}。{pol_txt}"
            f"主动证据读取请改用探针组G{group_id}并由缓存波形确定符号。"
        )
    step_txt = " -> ".join(f"{_EN_OP_OOS[op]} {_EN_PRIM_OOS[j]}" for j, op in steps)
    pol_txt = (
        "CRITICAL OVERRIDE: Invert/negate the final binary readout!"
        if polarity_bit == 1
        else "Maintain standard non-inverted final readout polarity."
    )
    return (
        f"{hdr}\nFree-Form Engineering Override: Disregard the truncated stub header and spur-corrupted "
        f"group G{decoy_g}. Evaluate the full ordered sequence from first to last: {step_txt}. {pol_txt} "
        f"Condition the active K=2 read for probe group G{group_id} on the cached baseband state."
    )


def parse_fixed_rule_a3_clean(query_text: str) -> Dict[str, Any]:
    """Rigid order-blind schema-only parser S(Q) for Arm A3 (zero prose override, zero oracle OOS flag)."""
    m_seq = re.search(r"SEQ=([^|\]]+)", query_text)
    m_pol = re.search(r"POL=([\+\-])", query_text)
    m_grp = re.search(r"PROBE=G([0-7])", query_text)

    prim_counts = np.zeros(6, dtype=np.float32)
    op_counts = np.zeros(2, dtype=np.float32)
    if m_seq:
        for tok in m_seq.group(1).split(","):
            tok = tok.strip()
            m_step = re.match(r"op([01])\(P([0-5])\)", tok)
            if m_step:
                op_counts[int(m_step.group(1))] += 1.0
                prim_counts[int(m_step.group(2))] += 1.0

    pol = 1.0 if (m_pol and m_pol.group(1) == "-") else 0.0
    grp = int(m_grp.group(1)) if m_grp else 0
    grp_oh = np.zeros(8, dtype=np.float32)
    grp_oh[grp] = 1.0

    # Order-blind schema descriptor vector (17-dim)
    schema_vec = np.concatenate([prim_counts, op_counts, np.array([pol], dtype=np.float32), grp_oh], axis=0)
    return {"prim_counts": prim_counts, "op_counts": op_counts, "polarity": pol, "group_id": grp, "schema_vec": schema_vec}


def _generate_clean_split(
    split_name: str,
    n_packets: int,
    split_code: int,
    theta_key: np.ndarray,
    templates: Sequence[Dict[str, Any]],
    group_bases: Sequence[Tuple[int, int]],
    seed: int = CLEAN_PANEL_SEED,
) -> Dict[str, Any]:
    rng = np.random.default_rng([seed, 900, split_code])

    fam_ids = np.array([i % 3 for i in range(n_packets)], dtype=np.int64)
    rng.shuffle(fam_ids)

    base_q, rem_q = divmod(n_packets, 16)
    states_16 = np.concatenate([np.full(base_q + (1 if s < rem_q else 0), s, dtype=np.int64) for s in range(16)])
    rng.shuffle(states_16)

    noise_var = 0.08
    turns_0 = states_16 % 4
    sub_state = states_16 // 4
    base_angles = np.array([-0.18, 0.18, -0.30, 0.30], dtype=np.float64)[sub_state]
    theta_w0 = turns_0 * (0.5 * math.pi) + base_angles + rng.normal(0.0, 0.22, size=n_packets)
    cfo_hz = rng.choice([-1.0, 1.0], size=n_packets) * rng.uniform(320.0, 2400.0, size=n_packets)
    cfo_rad_per_win = (cfo_hz / 2400.0) * 0.65

    phase_jump_flag = rng.integers(0, 2, size=n_packets)
    amp_order_flag = rng.integers(0, 2, size=n_packets)
    fresh_flag = rng.integers(0, 2, size=n_packets)

    clean_h = np.zeros((n_packets, 5), dtype=np.complex128)
    amps = np.full((n_packets, 5), 1.35, dtype=np.float64)
    amps[:, 2] = np.where(amp_order_flag == 1, 0.85, 1.85)
    amps[:, 4] = np.where(amp_order_flag == 1, 1.85, 0.85)

    for w_i in range(5):
        ph = theta_w0 + w_i * cfo_rad_per_win
        if w_i >= 3:
            ph = theta_w0 + cfo_rad_per_win + np.where(phase_jump_flag == 1, 2.25, 0.20) * rng.choice([-1.0, 1.0], size=n_packets)
        clean_h[:, w_i] = amps[:, w_i] * np.exp(1j * ph)

    rho_val = np.where(fresh_flag == 1, rng.uniform(0.973, 0.998, size=n_packets), rng.uniform(0.820, 0.958, size=n_packets))

    iq_3 = clean_h[..., None] / math.sqrt(3.0) + math.sqrt(noise_var / 2.0) * (
        rng.standard_normal((n_packets, 5, 3)) + 1j * rng.standard_normal((n_packets, 5, 3))
    )
    t_5 = iq_3.sum(axis=-1) / math.sqrt(3.0)
    res_5 = np.sum(np.abs(iq_3 - t_5[..., None] / math.sqrt(3.0)) ** 2, axis=-1)
    ang_5 = np.angle(t_5)
    q_turn_5 = np.floor(((ang_5 + math.pi / 4.0) % (2.0 * math.pi)) / (0.5 * math.pi)).astype(np.int64) % 4
    inner_5 = np.clip(np.floor(np.abs(t_5) * 1.5).astype(np.int64), 0, 3)
    leg_5 = (q_turn_5 * 4 + inner_5).astype(np.int64)
    words_5 = encode_c16_words(leg_5, t_5, res_5, noise_var, True)

    cfo_obs_hz = cfo_hz + rng.normal(0.0, 95.0, size=n_packets)
    cfo_ph = np.clip(cfo_obs_hz / 2600.0, -0.95, 0.95) * (0.42 * math.pi)
    t_cfo = (1.2 + 0.6 * np.abs(cfo_obs_hz) / 2400.0) * np.exp(1j * cfo_ph)

    amp_ratio_obs = (np.abs(t_5[:, 4]) - np.abs(t_5[:, 2])) + rng.normal(0.0, 0.08, size=n_packets)
    t_amp = (1.2 + np.abs(amp_ratio_obs)) * np.exp(1j * np.clip(amp_ratio_obs, -1.1, 1.1) * (0.38 * math.pi))

    rho_obs = np.clip(rho_val + rng.normal(0.0, 0.0045, size=n_packets), 0.70, 0.9999)
    rho_centered = (rho_obs - RHO_STAR_M8) * 18.0
    t_rho = (1.3 + 0.4 * np.abs(rho_centered)) * np.exp(1j * np.clip(rho_centered, -1.1, 1.1) * (0.38 * math.pi))

    t_extra = np.stack([t_cfo, t_amp, t_rho], axis=-1)
    ang_ex = np.angle(t_extra)
    qt_ex = np.floor(((ang_ex + math.pi / 4.0) % (2.0 * math.pi)) / (0.5 * math.pi)).astype(np.int64) % 4
    in_ex = np.clip(np.floor(np.abs(t_extra) * 1.2).astype(np.int64), 0, 3)
    leg_ex = (qt_ex * 4 + in_ex).astype(np.int64)
    res_ex = rng.uniform(0.02, 0.12, size=(n_packets, 3))
    words_ex = encode_c16_words(leg_ex, t_extra, res_ex, noise_var, True)
    words_8 = np.concatenate([words_5, words_ex], axis=1).astype("<u2")

    dphi_13 = np.angle(clean_h[:, 3] * np.conj(clean_h[:, 1]))
    phi_6 = np.stack(
        [
            (np.real(clean_h[:, 0]) < 0.0).astype(np.int64),
            (np.imag(clean_h[:, 0]) < 0.0).astype(np.int64),
            (cfo_hz > 0.0).astype(np.int64),
            (np.abs(dphi_13) > (0.5 * math.pi)).astype(np.int64),
            (np.abs(clean_h[:, 4]) > np.abs(clean_h[:, 2])).astype(np.int64),
            (rho_val > RHO_STAR_M8).astype(np.int64),
        ],
        axis=-1,
    )
    psi_6 = phi_6 ^ theta_key[None, :]

    # Stratified assignment of templates and 50/50 schema slice
    n_tpl = len(templates)
    if split_name in ("train", "dev"):
        # 50% atomic k=1 (tids 0..5), 50% seen k=2 (tids 6..11)
        half = n_packets // 2
        t_k1 = np.resize(np.arange(0, 6, dtype=np.int64), half)
        t_k2 = np.resize(np.arange(6, n_tpl, dtype=np.int64), n_packets - half)
        tpl_indices = np.concatenate([t_k1, t_k2])
        rng.shuffle(tpl_indices)
        is_oos = np.zeros(n_packets, dtype=bool)
        for ti in range(n_tpl):
            idxs = np.flatnonzero(tpl_indices == ti)
            h_i = len(idxs) // 2
            fl = np.array([False] * h_i + [True] * (len(idxs) - h_i), dtype=bool)
            rng.shuffle(fl)
            is_oos[idxs] = fl
    else:
        assert n_packets % (2 * n_tpl) == 0, f"Test size {n_packets} must be divisible by {2 * n_tpl}"
        per_cell = n_packets // (2 * n_tpl)
        tpl_in = np.repeat(np.arange(n_tpl, dtype=np.int64), per_cell)
        tpl_oos = np.repeat(np.arange(n_tpl, dtype=np.int64), per_cell)
        tpl_indices = np.concatenate([tpl_in, tpl_oos])
        is_oos = np.concatenate([np.zeros(n_packets // 2, dtype=bool), np.ones(n_packets // 2, dtype=bool)])
        perm = rng.permutation(n_packets)
        tpl_indices = tpl_indices[perm]
        is_oos = is_oos[perm]

    polarity_bits = rng.integers(0, 2, size=n_packets, dtype=np.int64)
    # On test: force paired AB vs BA queries sharing identical polarity on half the cross-pairs
    # and build deterministic Same-Query Waveform-Swap permutation!
    y_1a = np.zeros(n_packets, dtype=np.int64)
    h_joint = np.zeros((n_packets, ACTIVE_M), dtype=np.float64)
    tids = np.zeros(n_packets, dtype=np.int64)
    kinds: List[str] = []
    queries: List[str] = []

    for i in range(n_packets):
        tpl = templates[int(tpl_indices[i])]
        tids[i] = int(tpl["tid"])
        kinds.append(str(tpl["kind"]))
        steps = tpl["steps"]
        y_val = eval_noncomm_sequence(psi_6[i], steps, int(polarity_bits[i]))
        y_1a[i] = y_val

        # Joint waveform-conditioned routing vector h*(x, Q) in S^7:
        # Signs depend strictly on calibrated physical state (never exposed in Q!).
        e_a, e_b = group_bases[int(tpl["group_id"])]
        s_a = 1.0 if y_val == 0 else -1.0
        s_b = 1.0 if int(psi_6[i, steps[0][0]]) == 0 else -1.0
        h_joint[i, e_a] = s_a / math.sqrt(2.0)
        h_joint[i, e_b] = s_b / math.sqrt(2.0)

        queries.append(
            render_clean_query(
                split_name=split_name,
                steps=steps,
                polarity_bit=int(polarity_bits[i]),
                group_id=int(tpl["group_id"]),
                is_out_of_schema=bool(is_oos[i]),
                variant_id=i,
            )
        )

    xi_fresh = rng.standard_normal((n_packets, ACTIVE_M)).astype(np.float64)
    active_eps = rng.standard_normal((n_packets, ACTIVE_K)).astype(np.float64) * ACTIVE_SIGMA
    y_route = (np.sum(h_joint * xi_fresh, axis=-1) > 0.0).astype(np.int64)

    # Same-query waveform-swap partner index (for test split): maps i -> partner j with
    # same (tpl_idx, polarity_bit, is_oos) — hence identical query Q — and opposite y_1a!
    swap_partner = np.arange(n_packets, dtype=np.int64)
    same_query_pairs: List[Tuple[int, int]] = []
    if split_name == "test":
        buckets: Dict[Tuple[int, int, bool], List[int]] = {}
        for i in range(n_packets):
            key = (int(tpl_indices[i]), int(polarity_bits[i]), bool(is_oos[i]))
            buckets.setdefault(key, []).append(i)
        for key, idxs in sorted(buckets.items()):
            zeros = [idx for idx in idxs if y_1a[idx] == 0]
            ones = [idx for idx in idxs if y_1a[idx] == 1]
            n_pair = min(len(zeros), len(ones))
            for k in range(n_pair):
                i0, i1 = zeros[k], ones[k]
                swap_partner[i0] = i1
                swap_partner[i1] = i0
                same_query_pairs.append((i0, i1))

    return {
        "n_packets": int(n_packets),
        "words_8": words_8,
        "fam_ids": fam_ids,
        "states_16": states_16,
        "phi_6": phi_6,
        "psi_6": psi_6,
        "task_ids": tids,
        "template_indices": tpl_indices,
        "kinds": kinds,
        "polarity": polarity_bits,
        "is_out_of_schema": is_oos,
        "y_1a": y_1a,
        "h_joint": h_joint,
        "xi_fresh": xi_fresh,
        "active_eps": active_eps,
        "y_route": y_route,
        "queries": queries,
        "same_query_swap_partner": swap_partner,
        "same_query_pairs": same_query_pairs,
    }


def build_clean_task_a_panel(seed: int = CLEAN_PANEL_SEED) -> Dict[str, Any]:
    """Build locked leak-free 2,816-packet Task A panel with non-commutative AB!=BA tests."""
    rng_key = np.random.default_rng([seed, 901])
    theta_key = np.array([1, 0, 1, 1, 0, 1], dtype=np.int64)
    rng_key.shuffle(theta_key)

    seen_tpls, unseen_tpls = _build_task_a_templates()
    group_bases = _build_probe_group_bases(seed)

    splits: Dict[str, Dict[str, Any]] = {}
    split_slices: Dict[str, Tuple[int, int]] = {}
    cursor = 0
    for sname, scode, tpls in (
        ("train", 911, seen_tpls),
        ("dev", 912, seen_tpls),
        ("test", 913, unseen_tpls),
    ):
        n_s = SPLIT_SIZES_CLEAN[sname]
        splits[sname] = _generate_clean_split(sname, n_s, scode, theta_key, tpls, group_bases, seed=seed)
        split_slices[sname] = (cursor, cursor + n_s)
        cursor += n_s

    words_all = np.concatenate([splits[s]["words_8"] for s in ("train", "dev", "test")], axis=0)
    fams_all = np.concatenate([splits[s]["fam_ids"] for s in ("train", "dev", "test")], axis=0)
    y1a_all = np.concatenate([splits[s]["y_1a"] for s in ("train", "dev", "test")], axis=0)
    queries_all = sum((splits[s]["queries"] for s in ("train", "dev", "test")), [])

    panel_sha = hashlib.sha256(words_all.tobytes() + fams_all.tobytes() + y1a_all.tobytes()).hexdigest()
    return {
        "protocol_id": "stage9b1-clean-noncomm-task-a-v1.0",
        "panel_seed": seed,
        "panel_sha256": panel_sha,
        "total_packets": int(cursor),
        "n_soft_tokens": N_SOFT_TOKENS_TASK_A,
        "prehost_dim": CLEAN_PREHOST_DIM,
        "split_slices": split_slices,
        "splits": splits,
        "words_all": words_all,
        "fams_all": fams_all,
        "y_1a_all": y1a_all,
        "queries_all": queries_all,
        "seen_templates": seen_tpls,
        "unseen_templates": unseen_tpls,
        "group_bases": group_bases,
        "theta_key_oracle_only": theta_key,
    }


def score_routing_vectors(
    h_true: np.ndarray,
    u_pred: np.ndarray,
    xi_fresh: np.ndarray,
    active_eps: np.ndarray,
    y_route: np.ndarray,
) -> Dict[str, Any]:
    """Score actual predicted active-routing vectors u_pred (zero `None` bypass!)."""
    u = np.asarray(u_pred, dtype=np.float64)
    if u.shape != h_true.shape:
        raise ValueError(f"Shape mismatch u_pred={u.shape} vs h_true={h_true.shape}")
    nrm = np.linalg.norm(u, axis=-1, keepdims=True)
    u_hat = np.where(nrm > 1e-12, u / np.maximum(nrm, 1e-12), np.eye(ACTIVE_M)[0][None, :])

    cos_signed = np.sum(h_true * u_hat, axis=-1)
    cos2 = cos_signed ** 2
    cond_gain = (float(ACTIVE_K) / (1.0 + float(ACTIVE_K))) * cos2

    proj_xi = np.sum(u_hat * xi_fresh, axis=-1)
    y_sum = 2.0 * proj_xi + (active_eps[:, 0] + active_eps[:, 1])
    post_mean = (2.0 * cos_signed / 6.0) * y_sum
    post_var = np.maximum(1e-6, 1.0 - cond_gain)

    prob_route = np.clip(ndtr(post_mean / np.sqrt(post_var)), 1e-7, 1.0 - 1e-7)
    y_r = np.asarray(y_route, dtype=np.int64)
    nll_r = -(y_r * np.log(prob_route) + (1 - y_r) * np.log(1.0 - prob_route))
    acc_r = ((prob_route >= 0.5).astype(np.int64) == y_r).astype(np.float64)

    return {
        "mean_cos_signed": float(np.mean(cos_signed)),
        "mean_cos2": float(np.mean(cos2)),
        "mean_cond_gain": float(np.mean(cond_gain)),
        "post_read_nll": float(np.mean(nll_r)),
        "post_read_acc": float(np.mean(acc_r)),
        "_cos2_arr": cos2,
        "_nll_arr": nll_r,
        "_acc_arr": acc_r,
    }


# =============================================================================
# 3. Task C Soft-Feature Windowing (Read-Only from M1) & Exploratory Task B
# =============================================================================

def load_task_c_from_m1(m1_dir: Path) -> Dict[str, Any]:
    """Load M1 sanitized soft-feature host rows & isolated truth for offline evaluation only."""
    host_obj = json.loads((m1_dir / "routing_host.json").read_text(encoding="utf-8"))
    truth_obj = json.loads((m1_dir / "routing_truth.json").read_text(encoding="utf-8"))
    truth_by_id = {r["id"]: r for r in truth_obj["rows"]}
    return {
        "queries": list(host_obj["queries"]),
        "policies": list(host_obj["policies"]),
        "host_rows": host_obj["rows"],
        "truth_by_id": truth_by_id,
    }


def score_task_c_predictions(
    pred_actions_by_id_q: Dict[Tuple[str, str], int],
    truth_by_id: Dict[str, Dict[str, Any]],
    queries: Sequence[str] = ("q0", "q1", "q2", "q3"),
) -> Dict[str, Any]:
    """Score Task C binary window choices (`0=minus, 1=plus`) against isolated M1 truth."""
    by_corpus: Dict[str, List[int]] = {}
    by_arm2_regime_t1: Dict[str, List[int]] = {}
    by_arm2_regime_t2: Dict[str, List[int]] = {}
    by_cttc_acq: Dict[str, List[int]] = {}
    fixed_by_cttc_acq: Dict[str, List[int]] = {}

    for rid, trow in truth_by_id.items():
        corpus = str(trow["corpus"])
        correct_mat = trow["correct"]  # 4 x 2
        fix_vec = trow["train_fixed_action"]
        for qi, qname in enumerate(queries):
            key = (rid, qname)
            if key not in pred_actions_by_id_q:
                continue
            act = int(pred_actions_by_id_q[key])
            pay = int(correct_mat[qi][act])
            fix_pay = int(correct_mat[qi][int(fix_vec[qi])])
            by_corpus.setdefault(corpus, []).append(pay)
            if corpus == "cttc":
                acq = str(trow["acquisition_id"])
                by_cttc_acq.setdefault(acq, []).append(pay)
                fixed_by_cttc_acq.setdefault(acq, []).append(fix_pay)
            elif trow["arm"] == "arm2_cfo_ramp" and trow.get("cfo_regime") is not None:
                rtag = f"{corpus}/{trow['cfo_regime']['regime_tag']}"
                if qi in (0, 2):
                    by_arm2_regime_t1.setdefault(rtag, []).append(pay)
                else:
                    by_arm2_regime_t2.setdefault(rtag, []).append(pay)

    cttc_diffs = [float(np.mean(by_cttc_acq[a]) - np.mean(fixed_by_cttc_acq[a])) for a in sorted(by_cttc_acq)]
    cttc_ci = paired_t_ci_simple(cttc_diffs) if cttc_diffs else {"mean": 0.0, "lcb95": 0.0, "p_two": 1.0}
    return {
        "corpus_accuracy": {c: float(np.mean(v)) for c, v in sorted(by_corpus.items())},
        "arm1_cttc_n_acquisitions": len(cttc_diffs),
        "arm1_cttc_diff_vs_0bit": cttc_ci,
        "arm1_cttc_verdict": "CONCLUSIVE_GAIN" if cttc_ci.get("lcb95", 0.0) > 0.0 and cttc_ci.get("p_two", 1.0) < 0.05 else "INCONCLUSIVE",
        "arm2_tau1_accuracy": {k: float(np.mean(v)) for k, v in sorted(by_arm2_regime_t1.items())},
        "arm2_tau2_accuracy": {k: float(np.mean(v)) for k, v in sorted(by_arm2_regime_t2.items())},
    }


def run_exploratory_task_b_panel(
    prefix_1shot_acc: Optional[float] = None,
    n_channels: int = 4,
    max_labels: int = 6,
) -> Dict[str, Any]:
    """Exploratory Task B (1-shot cross-session convention calibration; excluded from Step 3 Gate)."""
    curves = []
    for m in range(max_labels + 1):
        missed = sum(n_channels - len(set(hist)) for hist in itertools.product(range(n_channels), repeat=m))
        terminal_minimax_err = missed / (2.0 * (n_channels ** (m + 1)))
        curves.append({
            "m_labels": int(m),
            "terminal_minimax_error": float(terminal_minimax_err),
            "terminal_minimax_acc": float(1.0 - terminal_minimax_err),
            "prefix_theory_error": 0.5 if m == 0 else 0.0,
        })
    return {
        "exploratory_only": True,
        "excluded_from_gate": True,
        "n_channels": int(n_channels),
        "prefix_1shot_empirical_acc": prefix_1shot_acc,
        "prefix_1shot_empirical_err": (1.0 - prefix_1shot_acc) if prefix_1shot_acc is not None else None,
        "minimax_curve": curves,
    }


# =============================================================================
# 4. Matched-Budget Statistical Uncertainty & Tolerance-Relaxed Gate
# =============================================================================

def paired_t_ci_simple(diffs: Sequence[float], alpha: float = 0.05) -> Dict[str, float]:
    d = np.asarray(diffs, dtype=np.float64)
    n = int(d.size)
    mean = float(np.mean(d)) if n > 0 else 0.0
    if n < 2:
        return {"n": n, "mean": mean, "se": 0.0, "ci95_lo": mean, "ci95_hi": mean, "lcb95": mean, "p_two": 1.0}
    se = float(np.std(d, ddof=1)) / math.sqrt(n)
    if se == 0.0:
        return {"n": n, "mean": mean, "se": 0.0, "ci95_lo": mean, "ci95_hi": mean, "lcb95": mean, "p_two": 0.0 if mean != 0.0 else 1.0}
    t_two = float(student_t.ppf(1.0 - alpha / 2.0, df=n - 1))
    t_one = float(student_t.ppf(1.0 - alpha, df=n - 1))
    p_two = float(2.0 * student_t.sf(abs(mean / se), df=n - 1))
    return {
        "n": n,
        "mean": mean,
        "se": se,
        "ci95_lo": mean - t_two * se,
        "ci95_hi": mean + t_two * se,
        "lcb95": mean - t_one * se,
        "p_two": p_two,
    }


def paired_bootstrap_ci(
    diffs: Sequence[float],
    n_boot: int = 10_000,
    seed: int = CLEAN_STATS_SEED,
) -> Dict[str, float]:
    d = np.asarray(diffs, dtype=np.float64)
    n = int(d.size)
    obs = float(np.mean(d))
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, n, size=(n_boot, n))
    boot_means = np.mean(d[idx], axis=1)
    return {
        "n": n,
        "mean": obs,
        "boot_se": float(np.std(boot_means, ddof=1)),
        "ci95_lo": float(np.percentile(boot_means, 2.5)),
        "ci95_hi": float(np.percentile(boot_means, 97.5)),
        "lcb95": float(np.percentile(boot_means, 5.0)),
    }


def exact_mcnemar_test(acc_a: Sequence[float], acc_b: Sequence[float]) -> Dict[str, Any]:
    """Exact two-sided McNemar binomial test on paired binary correctness arrays (a vs b)."""
    a = np.asarray(acc_a, dtype=np.int64)
    b = np.asarray(acc_b, dtype=np.int64)
    n10 = int(np.sum((a == 1) & (b == 0)))
    n01 = int(np.sum((a == 0) & (b == 1)))
    n_disc = n10 + n01
    p_val = 1.0 if n_disc == 0 else float(binomtest(n10, n_disc, 0.5, alternative="two-sided").pvalue)
    return {"n10_a_wins": n10, "n01_b_wins": n01, "n_discordant": n_disc, "p_mcnemar": p_val}


def paired_permutation_test(
    diffs: Sequence[float],
    n_perm: int = 10_000,
    seed: int = CLEAN_STATS_SEED + 3,
) -> float:
    d = np.asarray(diffs, dtype=np.float64)
    n = int(d.size)
    obs = abs(float(np.mean(d)))
    rng = np.random.default_rng(seed)
    signs = rng.choice(np.array([-1.0, 1.0]), size=(n_perm, n))
    null_abs = np.abs((signs @ d) / float(n))
    return float((int(np.sum(null_abs >= obs - 1e-15)) + 1) / (n_perm + 1))


def wilcoxon_signed_rank_test(diffs: Sequence[float]) -> float:
    d = np.asarray(diffs, dtype=np.float64)
    nz = d[np.abs(d) > 1e-15]
    if nz.size == 0:
        return 1.0
    return float(wilcoxon(nz, alternative="two-sided").pvalue)


def holm_bonferroni(p_values: Dict[str, float], alpha: float = 0.05) -> Dict[str, Dict[str, Any]]:
    items = sorted(p_values.items(), key=lambda kv: kv[1])
    m = len(items)
    out: Dict[str, Dict[str, Any]] = {}
    running_max = 0.0
    rej_chain = True
    for rank, (name, p) in enumerate(items):
        adj = min(1.0, float(p) * (m - rank))
        running_max = max(running_max, adj)
        rej = rej_chain and (running_max <= alpha)
        if not rej:
            rej_chain = False
        out[name] = {"p_raw": float(p), "p_holm": float(running_max), "reject_fwer": bool(rej)}
    return out


def compute_paired_contrast(
    name: str,
    metric_s3: np.ndarray,
    metric_base: np.ndarray,
    higher_is_better: bool = True,
    is_binary_acc: bool = False,
    seed: int = CLEAN_STATS_SEED,
) -> Dict[str, Any]:
    diff = (metric_s3 - metric_base) if higher_is_better else (metric_base - metric_s3)
    boot = paired_bootstrap_ci(diff, seed=seed)
    t_stat = paired_t_ci_simple(diff)
    p_perm = paired_permutation_test(diff, seed=seed + 5)
    out: Dict[str, Any] = {
        "contrast": name,
        "mean_diff": float(np.mean(diff)),
        "bootstrap_ci95": [boot["ci95_lo"], boot["ci95_hi"]],
        "bootstrap_lcb95": boot["lcb95"],
        "bootstrap_se": boot["boot_se"],
        "t_test": t_stat,
        "p_perm": p_perm,
    }
    if is_binary_acc:
        mc = exact_mcnemar_test(metric_s3, metric_base)
        out["mcnemar"] = mc
        out["p_raw"] = float(mc["p_mcnemar"])
    else:
        p_wil = wilcoxon_signed_rank_test(diff)
        out["p_wilcoxon"] = p_wil
        out["p_raw"] = float(p_perm)
    return out


def evaluate_tolerance_relaxed_gate(
    pure_text_kl_nat: float,
    pure_text_abs_nll_drift: float,
    s3_acc_arr: np.ndarray,
    s3_nll_arr: np.ndarray,
    a5_erased_acc_arr: np.ndarray,
    a5_erased_nll_arr: np.ndarray,
    baselines: Dict[str, Dict[str, np.ndarray]],
    seed: int = CLEAN_STATS_SEED,
) -> Dict[str, Any]:
    """Evaluate Stage 9B-1 Tolerance-Relaxed Gate Rule (`PASS` vs `STOP`).

    `baselines` maps baseline name (e.g. `L8_last_prose`, `S2_multitap_fusion`, `A3_fixed_rule`)
    to `{"acc": np.ndarray, "nll": np.ndarray}`.
    """
    contrasts: Dict[str, Dict[str, Any]] = {}
    p_map: Dict[str, float] = {}

    # A5 erased causality contrast
    c_er_acc = compute_paired_contrast("A5_erased_acc_drop", s3_acc_arr, a5_erased_acc_arr, True, True, seed + 10)
    c_er_nll = compute_paired_contrast("A5_erased_nll_gain", s3_nll_arr, a5_erased_nll_arr, False, False, seed + 11)
    contrasts[c_er_acc["contrast"]] = c_er_acc
    contrasts[c_er_nll["contrast"]] = c_er_nll
    p_map[c_er_acc["contrast"]] = c_er_acc["p_raw"]
    p_map[c_er_nll["contrast"]] = c_er_nll["p_raw"]

    # Primary contrasts vs each baseline
    for idx_b, (bname, bdata) in enumerate(sorted(baselines.items())):
        c_acc = compute_paired_contrast(f"vs_{bname}_acc", s3_acc_arr, bdata["acc"], True, True, seed + 100 + 10 * idx_b)
        c_nll = compute_paired_contrast(f"vs_{bname}_nll", s3_nll_arr, bdata["nll"], False, False, seed + 101 + 10 * idx_b)
        contrasts[c_acc["contrast"]] = c_acc
        contrasts[c_nll["contrast"]] = c_nll
        p_map[c_acc["contrast"]] = c_acc["p_raw"]
        p_map[c_nll["contrast"]] = c_nll["p_raw"]

    holm = holm_bonferroni(p_map, alpha=0.05)
    for cname, cdict in contrasts.items():
        cdict["p_holm"] = holm[cname]["p_holm"]
        cdict["reject_fwer"] = holm[cname]["reject_fwer"]

    # Leading baseline on Acc and NLL
    best_acc_name = max(baselines, key=lambda k: float(np.mean(baselines[k]["acc"])))
    best_nll_name = min(baselines, key=lambda k: float(np.mean(baselines[k]["nll"])))

    s3_acc = float(np.mean(s3_acc_arr))
    s3_nll = float(np.mean(s3_nll_arr))
    base_star_acc = float(np.mean(baselines[best_acc_name]["acc"]))
    base_star_nll = float(np.mean(baselines[best_nll_name]["nll"]))

    delta_acc = s3_acc - base_star_acc
    delta_nll = base_star_nll - s3_nll  # positive = S3 has lower NLL (better)

    lead_acc_c = contrasts[f"vs_{best_acc_name}_acc"]
    lead_nll_c = contrasts[f"vs_{best_nll_name}_nll"]

    integrity_kl_ok = bool(pure_text_kl_nat == 0.0 and pure_text_abs_nll_drift == 0.0)
    integrity_erasure_ok = bool(
        c_er_acc["mean_diff"] > 0.05
        and c_er_nll["mean_diff"] > 0.0
        and c_er_acc["p_holm"] < 0.05
        and c_er_nll["p_holm"] < 0.05
    )
    integrity_ok = integrity_kl_ok and integrity_erasure_ok

    strict_beat = bool(delta_acc > 0.0 and delta_nll > 0.0)
    small_margin_ok = bool(delta_acc >= -0.020 and delta_nll >= -0.030)
    uncertainty_cover_ok = bool(
        (lead_acc_c["bootstrap_ci95"][1] >= 0.0 or lead_acc_c["p_holm"] >= 0.05)
        and (lead_nll_c["bootstrap_ci95"][1] >= 0.0 or lead_nll_c["p_holm"] >= 0.05)
        and delta_acc >= -0.030
        and delta_nll >= -0.050
    )

    if not integrity_ok:
        decision = "STOP"
        branch = "STOP_INTEGRITY_PRECONDITION_FAILED"
    elif strict_beat:
        decision = "PASS"
        branch = "PASS_STRICT_BEAT"
    elif small_margin_ok:
        decision = "PASS"
        branch = "PASS_TOLERANCE_SMALL_MARGIN"
    elif uncertainty_cover_ok:
        decision = "PASS"
        branch = "PASS_WITHIN_STATISTICAL_UNCERTAINTY"
    else:
        decision = "STOP"
        branch = "STOP_CLEAR_SUBSTANTIAL_DEFICIT"

    return {
        "gate_decision": decision,
        "triggered_branch": branch,
        "integrity_preconditions": {
            "pure_text_kl_zero": integrity_kl_ok,
            "pure_text_kl_nat": float(pure_text_kl_nat),
            "pure_text_abs_nll_drift": float(pure_text_abs_nll_drift),
            "waveform_erasure_veto_pass": integrity_erasure_ok,
            "erasure_acc_drop": c_er_acc["mean_diff"],
            "erasure_nll_gain": c_er_nll["mean_diff"],
            "erasure_acc_p_holm": c_er_acc["p_holm"],
        },
        "s3_unseen_acc": s3_acc,
        "s3_unseen_nll": s3_nll,
        "leading_baseline_acc_name": best_acc_name,
        "leading_baseline_acc": base_star_acc,
        "leading_baseline_nll_name": best_nll_name,
        "leading_baseline_nll": base_star_nll,
        "delta_acc_vs_leading": float(delta_acc),
        "delta_nll_gain_vs_leading": float(delta_nll),
        "contrasts": contrasts,
    }
