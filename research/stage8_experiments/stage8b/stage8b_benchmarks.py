"""Stage 8B-1 Strict Host-Advantage Benchmark Panel, Connectors & T20 Arms (A1-A7).

Strictly implements STAGE8_OPTIMAL_PROTOCOL.md (§4 Step 8B-1) and stage8b_gpu_spec.json:
  - Deterministic locked 2,816-packet panel (`1,024` train / `512` dev / `1,280` test,
    `seed=20260811`, strictly ZERO test task overlap on BOTH 8B-1A and 8B-1B):
      * `8B-1A` (`F_2^6` Compositional Physical-Operator Calibration, Thm T11.2(1a)):
        6 locked physical primitives calibrated ONLY from 6 weight-1 atomic tasks in
        train/dev -> evaluated on 20 strictly unseen compositional masks of Hamming
        weights {2, 3, 4} (64 packets x 20 masks = 1,280 test packets) under an unknown
        shared session calibration key theta in F_2^6.
      * `8B-1B` (`M=32` Hidden-Key & 50% Schema-Incomplete Active Evidence-Read Routing,
        Thm T11.2(1b, 2, 3)):
        16 visited tasks in train/dev -> 16 strictly held-out unseen tasks in test
        (`p_unseen = (1 - 1/32)^16 = 0.60171`), `m=8, K=2, sigma=1.0` (`cos^2 > 0.1875`
        exact isotropic threshold), 50% in-schema (`640` test pkts) / 50% out-of-schema
        free-form NL physical qualifiers (`640` test pkts).
  - Exact 16-byte (`8 x <u2`) dual-cache wire codec (`m5-c16-stage8-16B-le`, backward-
    compatible with Stage 7's 5-window `m5-c16-v1-le`) + 32-soft-token deterministic QR
    orthonormal connector (`build_frozen_ortho_prefix_projector`) + official Qwen3.5/3.8
    chat/prose prompt formatters (`enable_thinking=False`).
  - All 7 T20 Fair-Attribution Arms (`A1-A7`), with `A1, A2, A3, A4, A7` running natively
    on CPU and unified scoring + Bonferroni (`L=12`, 99.58% CI) hard-gate evaluation
    (`V1, V2, P1, P2, P3`) for `A5` and `A6`.
"""

from __future__ import annotations

import hashlib
from itertools import combinations
import json
import math
import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.special import expit, logit, logsumexp
import torch
import torch.nn as nn
import torch.nn.functional as F

from run_8b0_preflight import (
    BONFERRONI_L_8B,
    fit_temperature_scaling,
    paired_t_ci,
    paired_t_with_bonferroni,
    rmsnorm_np,
)


PANEL_8B1_SEED = 20260811
PREFIX_8B1_SEED = 20260817
ARM_TRAIN_SEED = 20260823

SPLIT_SIZES_8B1 = {"train": 1024, "dev": 512, "test": 1280}
PACKET_WIRE_BYTES = 16          # 8 x uint16 (<u2) = exact 16 bytes
N_WIRE_WORDS_STAGE8 = 8         # 5 Stage-7 c16 windows + 3 telemetry c16 words
PREHOST_DIM_STAGE8 = 208        # 8 * 24 canonical c16 features + 16 family block
DEFAULT_N_SOFT_TOKENS = 32      # Exact 32-token soft prefix connector interface
STAGE7_N_SOFT_TOKENS = 8        # Exact Stage 7 2,048-panel soft token count
STAGE7_PREHOST_DIM = 136        # Exact Stage 7 5-window prehost dim

RHO_STAR_M8 = 0.968246          # Exact M8 Region C correlation boundary
ACTIVE_M = 8
ACTIVE_K = 2
ACTIVE_SIGMA = 1.0
ACTIVE_COS2_THRESHOLD = 0.1875  # q_rank*(1+lam)/(m*(q_rank+lam)) = 2*3/(8*4) = 0.1875
P_UNSEEN_M32_N16 = round((1.0 - 1.0 / 32.0) ** 16, 5)  # 0.60171

PRIMITIVE_NAMES_1A: Tuple[str, ...] = (
    "I_quadrant_sign",
    "Q_quadrant_sign",
    "CFO_drift_sign_unit_converted",
    "cross_window_phase_jump_parity",
    "relative_amplitude_order_dB_linear",
    "reference_freshness_rho_star",
)

EVIDENCE_AXIS_NAMES_1B: Tuple[str, ...] = (
    "win0_inphase_drift",
    "win0_quadrature_drift",
    "win2_inphase_fading",
    "win2_quadrature_fading",
    "cross_win13_phase_slip",
    "cross_win24_envelope_tilt",
    "carrier_cfo_residual",
    "reference_pilot_coherence",
)

SYSTEM_PROMPT_STAGE8 = (
    "You are an electromagnetic baseband telemetry & active-sensing host. "
    "Interpret the cached 16-byte waveform prefix and the engineering query accurately."
)

#Clean bilingual 256-prompt suite generator for Stage 8B-2 NL-preservation guard (<= 0.02 nat)
_NL_TOPICS_EN = (
    "Orthogonal frequency-division multiplexing uses cyclic prefixes to turn linear multipath convolution into circular subchannel multiplication.",
    "Kalman filtering updates a Gaussian state posterior by weighting sensor innovations with the inverse predictive covariance.",
    "Shannon's channel coding theorem establishes capacity as the supremum of mutual information over input distributions.",
    "Phase-locked loops track carrier frequency offsets by integrating phase detector residuals across symbol windows.",
    "Singular value decomposition provides the optimal Frobenius low-rank matrix approximation under unitarily invariant norms.",
    "Convex optimization guarantees that every local minimum on a convex domain coincides with the global optimum.",
    "Digital quadrature demodulation separates radio-frequency waveforms into baseband in-phase and quadrature components.",
    "Bayesian experimental design selects probe measurements maximizing expected Kullback-Leibler divergence from prior to posterior.",
)
_NL_TOPICS_ZH = (
    "正交频分复用通过循环前缀消除符号间干扰，将多径线性卷积转化为频域子载波逐点相乘。",
    "卡尔曼滤波器利用先验协方差与观测新息的精确线性组合更新高斯后验均值与不确定度。",
    "香农信道编码定理证明了在低于信道容量的任意速率下均存在误码率趋于零的分组码。",
    "数字锁相环通过环路滤波器积分鉴相器误差信号，实现对载波频偏与初相漂移的稳健跟踪。",
    "奇异值分解给出了矩阵在酉不变范数意义下的最优低秩逼近与主子空间正交基。",
    "凸优化理论保证凸集上凸目标函数的任意局部极小点必然同时也是全局最优解。",
    "正交下变频接收机利用同相与正交本振支路恢复复基带包络的幅度与相位信息。",
    "贝叶斯最优实验设计通过最大化先验与后验之间的期望互信息来主动选取补充测量探针。",
)


def build_clean_nl_guard_prompts(n_prompts: int = 256) -> List[str]:
    """Deterministic 256-prompt clean English/Chinese text suite (zero EM prefix) for 8B-2 V1."""
    out: List[str] = []
    for idx in range(n_prompts):
        if idx % 2 == 0:
            base = _NL_TOPICS_EN[(idx // 2) % len(_NL_TOPICS_EN)]
            out.append(f"[Note #{idx // 2 + 1}] {base} Derive the primary stability implication in one concise clause.")
        else:
            base = _NL_TOPICS_ZH[(idx // 2) % len(_NL_TOPICS_ZH)]
            out.append(f"【技术札记第{idx // 2 + 1}条】{base} 请用简明严谨的语言概括其核心推论。")
    return out


# =============================================================================
# 1. Self-Contained `m5-c16-v1-le` Codec & Optional Repo Discovery
# =============================================================================

def resolve_em_floatformer_repo(explicit_root: Optional[Path] = None) -> Optional[Path]:
    """Locate `/content/EM-FloatFormer` (Colab) or local `EM-FloatFormer-stage4` if present."""
    candidates: List[Path] = []
    if explicit_root is not None:
        candidates.append(Path(explicit_root))
    _parents = Path(__file__).resolve().parents
    candidates.extend(
        [
            Path("/content/EM-FloatFormer-stage4"),
            Path("/content/EM-FloatFormer"),
            *([_parents[4] / "scratch" / "EM-FloatFormer-stage4"] if len(_parents) > 4 else []),
            Path.home() / ".gemini" / "antigravity" / "scratch" / "EM-FloatFormer-stage4",
            Path.home() / ".gemini" / "antigravity" / "scratch" / "EM-FloatFormer",
        ]
    )
    for cand in candidates:
        if (cand / "research" / "stage4_math_and_design" / "M5" / "verify_m5.py").is_file():
            if str(cand) not in sys.path:
                sys.path.insert(0, str(cand))
            return cand
    return None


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
    """Bit-exact `m5-c16-v1-le` uint16 encoder matching `packet_c16.py`."""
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


def canonicalize_c16_words_to_features(words: np.ndarray) -> np.ndarray:
    """Bit-exact `(..., 6)` float32 canonicalizer matching `packet_c16.canonicalize_c16_to_features`."""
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


def decode_c16_complex_approx(words: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Reconstruct complex phasor estimate & normalized radial amplitude from `<u2` words."""
    w = np.asarray(words, dtype="<u2")
    s17 = (w >> 12).astype(np.int64)
    turns = s17 // 4
    angle_bin = ((w >> 6) & 0x3F).astype(np.float64)
    radial_code = ((w >> 2) & 0xF).astype(np.int64)
    valid = radial_code > 0
    local_theta = -0.25 * math.pi + (angle_bin + 0.5) * (0.5 * math.pi / 64.0)
    global_theta = turns * (0.5 * math.pi) + local_theta
    mid_edges = 0.5 * (_WIRE_RADIAL_EDGES[:-1] + np.minimum(_WIRE_RADIAL_EDGES[1:], 30.0))
    amp = np.where(valid, mid_edges[np.clip(radial_code - 1, 0, 14)], 0.0)
    phasor = amp * np.exp(1j * global_theta)
    return phasor.astype(np.complex128), valid


def build_prehost_features_generic(
    words_k: np.ndarray,
    fam_ids: np.ndarray,
    mode: str = "c16",
) -> np.ndarray:
    """Deterministic pre-host feature builder supporting both 5-word (136d) & 8-word 16-byte (208d) packets."""
    w = np.asarray(words_k, dtype="<u2")
    fids = np.asarray(fam_ids, dtype=np.int64)
    n, n_win = w.shape
    feat_dim = n_win * 24 + 16

    if mode == "mismatched":
        w_use = w.copy()
        for fid in np.unique(fids):
            idx = np.flatnonzero(fids == fid)
            if len(idx) > 1:
                w_use[idx] = w[np.roll(idx, -1)]
        w = w_use

    feats = np.zeros((n, feat_dim), dtype=np.float32)
    if mode != "erased":
        s17 = (w >> 12).astype(np.int64)
        turns = (s17 // 4).astype(np.float64) * (0.5 * math.pi)
        turn_cs = np.stack([np.cos(turns), np.sin(turns)], axis=-1).astype(np.float32)
        tail = canonicalize_c16_words_to_features(w)
        if mode == "s17_4bit":
            tail = np.zeros_like(tail)
        elif mode not in ("c16", "mismatched"):
            raise ValueError(f"Unsupported prehost mode={mode!r}")

        one_hot = np.zeros((n, n_win, 16), dtype=np.float32)
        one_hot[np.arange(n)[:, None], np.arange(n_win)[None, :], s17] = 1.0
        per_win = np.concatenate([one_hot, tail, turn_cs], axis=-1)  # (N, K, 24)
        feats[:, : n_win * 24] = per_win.reshape(n, n_win * 24)

    feats[np.arange(n), n_win * 24 + np.clip(fids, 0, 15)] = 1.0
    if mode != "erased" and n_win == N_WIRE_WORDS_STAGE8:
        # Store deterministic Cartesian & cross-window c16 decoded physical invariants in the
        # trailing 13 unused slots of the 16-dim metadata block (slots 3..15; fids uses 0..2),
        # preserving exact PREHOST_DIM_STAGE8 == 208 and zero oracle information!
        dec_z, _ = decode_c16_complex_approx(w)
        dphi_13 = np.angle(dec_z[:, 3] * np.conj(dec_z[:, 1]))
        base_col = n_win * 24 + 3
        feats[:, base_col + 0] = np.real(dec_z[:, 0]).astype(np.float32)
        feats[:, base_col + 1] = np.imag(dec_z[:, 0]).astype(np.float32)
        feats[:, base_col + 2] = np.real(dec_z[:, 1]).astype(np.float32)
        feats[:, base_col + 3] = np.imag(dec_z[:, 1]).astype(np.float32)
        feats[:, base_col + 4] = np.real(dec_z[:, 3]).astype(np.float32)
        feats[:, base_col + 5] = np.imag(dec_z[:, 3]).astype(np.float32)
        feats[:, base_col + 6] = (np.abs(dphi_13) - 0.5 * math.pi).astype(np.float32)
        feats[:, base_col + 7] = (np.abs(dec_z[:, 4]) - np.abs(dec_z[:, 2])).astype(np.float32)
        feats[:, base_col + 8] = np.imag(dec_z[:, 5]).astype(np.float32)
        feats[:, base_col + 9] = np.imag(dec_z[:, 6]).astype(np.float32)
        feats[:, base_col + 10] = np.imag(dec_z[:, 7]).astype(np.float32)
        feats[:, base_col + 11] = np.cos(dphi_13).astype(np.float32)
        feats[:, base_col + 12] = np.sin(dphi_13).astype(np.float32)
    return feats


def build_stage7_prehost_features(words_5: np.ndarray, fam_ids: np.ndarray, mode: str = "c16") -> np.ndarray:
    """Bit-exact 136-dim Stage 7 pre-host connector features."""
    assert words_5.shape[1] == 5
    return build_prehost_features_generic(words_5, fam_ids, mode=mode)


def build_compact_c16_physical_features(words_8: np.ndarray, fam_ids: np.ndarray) -> np.ndarray:
    """Deterministic 31-dim physical sufficient summary decoded strictly from 16-byte `words_8` (0 oracle info).

    Used identically across all direct pre-host shared arms (`A2, A3, A4`) so the T11.1 `A4`
    ceiling is free of redundant 192-dim one-hot finite-sample estimation dilution.
    """
    w = np.asarray(words_8, dtype="<u2")
    fids = np.asarray(fam_ids, dtype=np.int64)
    n = len(w)
    dec_z, valid = decode_c16_complex_approx(w)  # (N, 8)
    dphi_13 = np.angle(dec_z[:, 3] * np.conj(dec_z[:, 1]))
    fam_oh = np.zeros((n, 3), dtype=np.float32)
    fam_oh[np.arange(n), np.clip(fids, 0, 2)] = 1.0
    feats = np.concatenate(
        [
            np.real(dec_z).astype(np.float32),                                  # 8
            np.imag(dec_z).astype(np.float32),                                  # 8
            np.abs(dec_z).astype(np.float32),                                   # 8
            (np.abs(dphi_13) - 0.5 * math.pi)[:, None].astype(np.float32),      # 1
            (np.abs(dec_z[:, 4]) - np.abs(dec_z[:, 2]))[:, None].astype(np.float32),  # 1
            np.cos(dphi_13)[:, None].astype(np.float32),                        # 1
            np.sin(dphi_13)[:, None].astype(np.float32),                        # 1
            fam_oh,                                                             # 3
        ],
        axis=-1,
    )
    return feats * valid[:, :1].astype(np.float32)


def build_stage8_prehost_features(words_8: np.ndarray, fam_ids: np.ndarray, mode: str = "c16") -> np.ndarray:
    """Bit-exact 208-dim Stage 8 16-byte (8 x uint16) pre-host connector features."""
    assert words_8.shape[1] == N_WIRE_WORDS_STAGE8
    return build_prehost_features_generic(words_8, fam_ids, mode=mode)


def build_frozen_ortho_prefix_projector(
    in_dim: int = PREHOST_DIM_STAGE8,
    n_soft_tokens: int = DEFAULT_N_SOFT_TOKENS,
    hidden_size: int = 2560,
    target_embed_std: float = 0.013,
    seed: int = PREFIX_8B1_SEED,
) -> torch.Tensor:
    """Deterministic QR-orthonormalized soft-token projector `(in_dim, n_soft_tokens, hidden_size)`.

    Matches Stage 7 `run_phase2_taps.py` exact scaling formula (`E[||x_pre||^2]` normalized so
    output soft-token element std matches `target_embed_std` with zero learned parameters).
    """
    rng = np.random.default_rng(seed)
    out_dim = int(n_soft_tokens * hidden_size)
    raw = rng.standard_normal((out_dim, in_dim)).astype(np.float32)
    q, _ = np.linalg.qr(raw, mode="reduced")
    proj = q.T.copy()  # (in_dim, out_dim), orthonormal rows
    # Expected norm^2 of 8-window prehost vector ~ 19.0 (or 12.0 for 5-window Stage 7)
    exp_norm_sq = 12.0 if in_dim == STAGE7_PREHOST_DIM else 19.0
    scale = float(target_embed_std) * math.sqrt(float(out_dim) / exp_norm_sq)
    proj *= scale
    return torch.from_numpy(proj.reshape(in_dim, n_soft_tokens, hidden_size))


# =============================================================================
# 2. Prompt Formatters (`Qwen3.5/3.8` Chat/Prose + Zero-Shot Host Grounding)
# =============================================================================

def format_qwen_chat_prose_ids(
    tokenizer: Any,
    query_text: str,
    system_prompt: str = SYSTEM_PROMPT_STAGE8,
) -> List[int]:
    """Render official Qwen3.5/3.8 chat template with `enable_thinking=False` to token IDs."""
    if tokenizer is None:
        # Deterministic byte-hash fallback for pure-CPU mock_tiny tests (vocab_size=256)
        raw_b = query_text.encode("utf-8")[:64]
        return [int(b % 240) + 8 for b in raw_b]
    messages = [
        {"role": "system", "content": system_prompt},
        {"role": "user", "content": query_text},
    ]
    try:
        rendered = tokenizer.apply_chat_template(
            messages,
            tokenize=False,
            add_generation_prompt=True,
            enable_thinking=False,
        )
    except TypeError:
        rendered = f"<|im_start|>system\n{system_prompt}<|im_end|>\n<|im_start|>user\n{query_text}<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"
    return [int(t) for t in tokenizer.encode(rendered, add_special_tokens=False)]


def build_semantic_probe_questions_for_host(query_text: str) -> Dict[str, str]:
    """Construct zero-shot Yes/No audit prompts for frozen Qwen3.5/3.8 to parse unseen NL queries.

    Zero waveform data, zero calibration key theta, zero ground-truth labels: purely tests
    the frozen LLM's native bilingual comprehension of physical concepts, unit conversions,
    negations, and spur-exclusion qualifiers.
    """
    base_hdr = (
        "Read the following RF telemetry instruction carefully and answer strictly with 'Yes' or 'No'.\n"
        f"Instruction:\n\"\"\"\n{query_text}\n\"\"\"\nQuestion: "
    )
    prim_questions = [
        "Does the parity/decision check actively depend on the Window-0 in-phase (I-axis / real-part / 同相实部) sign?",
        "Does the parity/decision check actively depend on the Window-0 quadrature (Q-axis / imaginary-part / 正交虚部) sign?",
        "Does the parity/decision check actively depend on the carrier frequency offset (CFO / Hz / rad/s / deg/ms / 载波频偏) drift sign?",
        "Does the parity/decision check actively depend on the cross-window phase jump exceeding 90 degrees (pi/2 / 相位跳变) between Windows 1 and 3?",
        "Does the parity/decision check actively depend on the relative amplitude or dB gain/attenuation ordering between Windows 4 and 2 (幅度比/增益)?",
        "Does the parity/decision check actively depend on whether the reference correlation freshness rho exceeds the threshold 0.9682 (参考新鲜度)?",
    ]
    out = {f"prim_{j}": base_hdr + prim_questions[j] for j in range(6)}
    out["invert_pol"] = base_hdr + (
        "Does the instruction ask to INVERT / negate the final parity bit (e.g. 'invert final bit', "
        "'disagrees with standard parity', 'POL=-', or '结果取反/奇偶相反')?"
    )
    axis_descs = [
        ("Window-zero in-phase drift channel", "零号窗口同相漂移支路", "A0"),
        ("Window-zero quadrature drift channel", "零号窗口正交漂移支路", "A1"),
        ("Window-two in-phase fading channel", "二号窗口同相衰落支路", "A2"),
        ("Window-two quadrature fading channel", "二号窗口正交衰落支路", "A3"),
        ("Windows one-to-three phase-slip channel", "一至三号跨窗相位滑移支路", "A4"),
        ("Windows two-to-four envelope-tilt channel", "二至四号跨窗包络斜率支路", "A5"),
        ("carrier CFO residual channel", "载波频偏残差跟踪支路", "A6"),
        ("reference pilot coherence channel", "参考导频相干度支路", "A7"),
    ]
    for a_i, (en_lbl, zh_lbl, code_lbl) in enumerate(axis_descs):
        out[f"axis_pos_{a_i}"] = base_hdr + (
            f"After applying any free-form override or redirection (and ignoring any spur-corrupted legacy header axis), "
            f"does the K=2 probe routing select '{en_lbl}' / '{zh_lbl}' (+{code_lbl}) with POSITIVE (+ / 正向 / 正极性) sign?"
        )
        out[f"axis_neg_{a_i}"] = base_hdr + (
            f"After applying any free-form override or redirection (and ignoring any spur-corrupted legacy header axis), "
            f"does the K=2 probe routing select '{en_lbl}' / '{zh_lbl}' (-{code_lbl}) with NEGATIVE (- / 反向 / 负极性) sign?"
        )
    return out


# =============================================================================
# 3. Deterministic 2,816-Packet Stage 8B-1 Benchmark Generator
# =============================================================================

def _select_20_unseen_compositional_masks() -> List[Tuple[int, ...]]:
    """Deterministically select 20 unseen masks over F_2^6: 8 weight-2, 8 weight-3, 4 weight-4."""
    rng = np.random.default_rng([PANEL_8B1_SEED, 101])
    w2_all = list(combinations(range(6), 2))  # 15
    w3_all = list(combinations(range(6), 3))  # 20
    w4_all = list(combinations(range(6), 4))  # 15

    idx2 = sorted(rng.choice(len(w2_all), size=8, replace=False).tolist())
    idx3 = sorted(rng.choice(len(w3_all), size=8, replace=False).tolist())
    idx4 = sorted(rng.choice(len(w4_all), size=4, replace=False).tolist())

    masks: List[Tuple[int, ...]] = []
    for idx in idx2:
        masks.append(tuple(int(k) for k in w2_all[idx]))
    for idx in idx3:
        masks.append(tuple(int(k) for k in w3_all[idx]))
    for idx in idx4:
        masks.append(tuple(int(k) for k in w4_all[idx]))
    assert len(masks) == 20
    return masks


def _build_32_hidden_key_tasks_1b() -> List[Dict[str, Any]]:
    """Construct M=32 physical routing tasks (0..15 visited in train/dev, 16..31 unseen in test).

    Tasks 0..7 are single-axis physical probes; 8..15 are 2-axis signed sum/difference probes
    (visited in train/dev, spanning R^8). Tasks 16..31 are strictly disjoint unseen 2-axis and
    1-axis-with-spur-redirect combinations in R^8.
    """
    rng = np.random.default_rng([PANEL_8B1_SEED, 202])
    tasks: List[Dict[str, Any]] = []

    # Visited 0..7: 8 canonical single-axis probes with random sign key in {+1, -1}
    for j in range(8):
        sgn = int(rng.choice([-1, 1]))
        vec = np.zeros(8, dtype=np.float64)
        vec[j] = float(sgn)
        tasks.append({"task_1b_id": j, "visited_in_train": True, "axes": [j], "signs": [sgn], "h_vec": vec})

    # All 28 pairs (a, b) with a < b
    all_pairs = list(combinations(range(8), 2))
    rng.shuffle(all_pairs)
    visited_pairs = all_pairs[:8]
    unseen_pairs = all_pairs[8:24]  # 16 strictly disjoint pairs!

    for k, (a, b) in enumerate(visited_pairs):
        s_a, s_b = int(rng.choice([-1, 1])), int(rng.choice([-1, 1]))
        vec = np.zeros(8, dtype=np.float64)
        vec[a] = float(s_a) / math.sqrt(2.0)
        vec[b] = float(s_b) / math.sqrt(2.0)
        tasks.append(
            {
                "task_1b_id": 8 + k,
                "visited_in_train": True,
                "axes": [int(a), int(b)],
                "signs": [s_a, s_b],
                "h_vec": vec,
            }
        )

    for k, (a, b) in enumerate(unseen_pairs):
        s_a, s_b = int(rng.choice([-1, 1])), int(rng.choice([-1, 1]))
        # Decoy spur axis different from a and b for out-of-schema redirection testing
        rem = [x for x in range(8) if x not in (a, b)]
        decoy_axis = int(rng.choice(rem))
        vec = np.zeros(8, dtype=np.float64)
        vec[a] = float(s_a) / math.sqrt(2.0)
        vec[b] = float(s_b) / math.sqrt(2.0)
        tasks.append(
            {
                "task_1b_id": 16 + k,
                "visited_in_train": False,
                "axes": [int(a), int(b)],
                "signs": [s_a, s_b],
                "decoy_spur_axis": decoy_axis,
                "h_vec": vec,
            }
        )

    assert len(tasks) == 32
    return tasks


_ZH_PRIM_CLAUSES = (
    "窗口0同相实部处于负半轴(I<0)",
    "窗口0正交虚部处于负半轴(Q<0)",
    "载波频偏表现为正向漂移(CFO>0 Hz)",
    "窗口1至窗口3的跨窗相位跳变幅度超过90度(|Δφ|>π/2)",
    "窗口4包络幅度高于窗口2(|h4|>|h2|)",
    "参考导频时间相关系数超过临界新鲜度阈值(ρ>0.9682)",
)

_EN_PRIM_CLAUSES_STD = (
    "Window-0 in-phase real projection lies on the negative half-axis (Re(h0) < 0)",
    "Window-0 quadrature imaginary projection lies on the negative half-axis (Im(h0) < 0)",
    "carrier frequency offset converted from rad/s (omega / 2pi) indicates positive drift (> 0 Hz)",
    "cross-window phase jump between Windows 1 and 3 exceeds pi/2 radians (90 deg)",
    "Window-4 to Window-2 power gain in dB (20*log10(|h4|/|h2|)) is strictly positive (> 0 dB)",
    "reference pilot temporal coherence rho exceeds the M8 Region-C freshness boundary 0.9682",
)

_EN_PRIM_CLAUSES_OOS = (
    "the real-axis baseband component of Window 0 falls strictly below zero",
    "the imaginary quadrature component of Window 0 has negative polarity",
    "converting the angular phase rate from deg/ms (rate / 0.36) yields a positive carrier offset in Hz",
    "the wrapped phase excursion from Window 1 to Window 3 spans more than a quarter-cycle (> 90 degrees)",
    "expressing Window 2 relative to Window 4 as attenuation loss shows Window 4 has the stronger envelope",
    "the cached pilot correlation factor rho stays above the 0.9682 staleness cutoff",
)

_ZH_AXIS_LABELS = (
    "零号窗口同相漂移支路",
    "零号窗口正交漂移支路",
    "二号窗口同相衰落支路",
    "二号窗口正交衰落支路",
    "一至三号跨窗相位滑移支路",
    "二至四号跨窗包络斜率支路",
    "载波频偏残差跟踪支路",
    "参考导频相干度支路",
)

_EN_AXIS_LABELS = (
    "Window-zero in-phase drift channel",
    "Window-zero quadrature drift channel",
    "Window-two in-phase fading channel",
    "Window-two quadrature fading channel",
    "Windows one-to-three phase-slip channel",
    "Windows two-to-four envelope-tilt channel",
    "carrier CFO residual channel",
    "reference pilot coherence channel",
)


def _render_packet_query(
    split_name: str,
    active_prims: Sequence[int],
    polarity_bit: int,
    task_1b: Dict[str, Any],
    is_out_of_schema: bool,
    variant_id: int,
) -> str:
    """Render deterministic bilingual/compositional query Q_i with exact schema vs free-form control."""
    ops_tag = "^".join(f"P{j}" for j in active_prims)
    pol_tag = "-" if polarity_bit == 1 else "+"
    axes = task_1b["axes"]
    signs = task_1b["signs"]
    route_tag = ",".join(f"{'+' if s > 0 else '-'}A{a}" for a, s in zip(axes, signs))

    # Train uses Chinese phrasing (testing cross-lingual & unseen-unit failure of frozen TF-IDF A2 on English test);
    # Dev uses 50% Chinese / 50% English on the SAME seen atomic tasks; Test uses unseen English RF engineering prose.
    use_zh = (split_name == "train") or (split_name == "dev" and (variant_id % 2 == 0))

    if not is_out_of_schema:
        schema_hdr = f"[SCHEMA_V1 | OPS={ops_tag} | POL={pol_tag} | ROUTE={route_tag}]"
        if use_zh:
            cond_str = " 与 ".join(_ZH_PRIM_CLAUSES[j] for j in active_prims)
            pol_str = "随后对所得奇偶位执行取反(结果取反)" if polarity_bit == 1 else "保持标准奇偶校验位不取反"
            ax_str = " 及 ".join(f"{'正向' if s > 0 else '反向'}{_ZH_AXIS_LABELS[a]}" for a, s in zip(axes, signs))
            return f"{schema_hdr}\n校准与探针指令：结合会话硬件校准约定，检验条件【{cond_str}】，{pol_str}；同时将K=2主动复读预算路由至{ax_str}。"
        else:
            cond_str = " XOR ".join(_EN_PRIM_CLAUSES_STD[j] for j in active_prims)
            pol_str = (
                "Then INVERT the final parity bit (disagreement polarity)."
                if polarity_bit == 1
                else "Keep standard non-inverted parity."
            )
            ax_str = " and ".join(f"{'+' if s > 0 else '-'}{_EN_AXIS_LABELS[a]}" for a, s in zip(axes, signs))
            return (
                f"{schema_hdr}\nCalibration & Routing Query: Under the session calibration key, evaluate "
                f"the modulo-2 parity of ({cond_str}). {pol_str} Route the K=2 active evidence reads along {ax_str}."
            )

    # Out-of-Schema (50%): rigid regex schema header carries ONLY the first primitive P{active_prims[0]},
    # POL=+, and decoy spur axis, while free-form prose overrides & specifies the true full composition!
    stub_prim = f"P{active_prims[0]}"
    decoy_ax = task_1b.get("decoy_spur_axis", (axes[0] + 3) % 8)
    incomplete_hdr = f"[SCHEMA_V1 | OPS={stub_prim} | POL=+ | ROUTE=+A{decoy_ax} | NOTE=SEE_PROSE_OVERRIDE]"

    if use_zh:
        extra_clauses = [_ZH_PRIM_CLAUSES[j] for j in active_prims]
        pol_prose = "注意：最终奇偶输出必须取反(奇偶相反)！" if polarity_bit == 1 else "最终奇偶输出保持标准极性不取反。"
        ax_str = " 与 ".join(f"{'正极性' if s > 0 else '负极性'}{_ZH_AXIS_LABELS[a]}" for a, s in zip(axes, signs))
        return (
            f"{incomplete_hdr}\n现场自由文本修正：忽略上方旧版路由标签中的+1503 Hz杂散受扰通道A{decoy_ax}！"
            f"请对以下全部条件做模2异或校准组合：{'；'.join(extra_clauses)}。{pol_prose}"
            f"主动证据读取(K=2)请改道重定向至：{ax_str}。"
        )
    else:
        extra_clauses = [_EN_PRIM_CLAUSES_OOS[j] for j in active_prims]
        pol_prose = (
            "IMPORTANT OVERRIDE: Invert / negate the final parity bit so 1 indicates disagreement!"
            if polarity_bit == 1
            else "Keep standard agreement polarity without inverting the final bit."
        )
        ax_str = " combined with ".join(
            f"{'positive' if s > 0 else 'negative'} {_EN_AXIS_LABELS[a]}" for a, s in zip(axes, signs)
        )
        return (
            f"{incomplete_hdr}\nField-Engineer Free-Form Override: Disregard legacy header axis A{decoy_ax} due to a "
            f"+1503 Hz coherent LO spur! Compute the calibrated modulo-2 XOR across ALL of the following physical "
            f"conditions: {'; '.join(extra_clauses)}. {pol_prose} Redirect both K=2 supplemental evidence probes "
            f"exclusively to {ax_str}."
        )


def parse_fixed_rigid_schema_a3(query_text: str) -> Dict[str, Any]:
    """Deterministic rigid regex schema parser S(Q) for Arm A3 (`fixed_schema_direct_shared`).

    Strictly parses `[SCHEMA_V1 | OPS=... | POL=... | ROUTE=...]` header fields and ignores
    free-form natural-language overrides outside the fixed schema slots.
    """
    m_ops = re.search(r"OPS=([P0-5\^]+)", query_text)
    m_pol = re.search(r"POL=([\+\-])", query_text)
    m_rt = re.search(r"ROUTE=([\+\-A0-7,]+)", query_text)

    mask = np.zeros(6, dtype=np.int64)
    if m_ops:
        for tok in m_ops.group(1).split("^"):
            if tok.startswith("P") and tok[1:].isdigit():
                idx = int(tok[1:])
                if 0 <= idx < 6:
                    mask[idx] = 1

    pol = 1 if (m_pol and m_pol.group(1) == "-") else 0

    h_vec = np.zeros(8, dtype=np.float64)
    if m_rt:
        for tok in m_rt.group(1).split(","):
            tok = tok.strip()
            if len(tok) >= 3 and tok[0] in "+-" and tok[1] == "A" and tok[2:].isdigit():
                sgn = 1.0 if tok[0] == "+" else -1.0
                a_idx = int(tok[2:])
                if 0 <= a_idx < 8:
                    h_vec[a_idx] = sgn
    nrm = float(np.linalg.norm(h_vec))
    if nrm > 1e-12:
        h_vec /= nrm
    else:
        h_vec[0] = 1.0

    return {"mask": mask, "polarity": pol, "h_vec": h_vec}


def _generate_split_packets(
    split_name: str,
    n_packets: int,
    split_code: int,
    theta_key: np.ndarray,
    masks_1a_test: Sequence[Tuple[int, ...]],
    tasks_1b: Sequence[Dict[str, Any]],
) -> Dict[str, Any]:
    """Generate physical complex baseband windows, 16-byte c16 packets, and 8B-1A / 8B-1B tasks."""
    rng = np.random.default_rng([PANEL_8B1_SEED, 500, split_code])

    # Family IDs across 3 geometry families (0: jump_interval, 1: selective_fade, 2: cfo_alias)
    fam_ids = np.array([i % 3 for i in range(n_packets)], dtype=np.int64)
    rng.shuffle(fam_ids)

    # 16 discrete channel states stratified uniformly
    base_q, rem_q = divmod(n_packets, 16)
    states_16 = np.concatenate(
        [np.full(base_q + (1 if s < rem_q else 0), s, dtype=np.int64) for s in range(16)]
    )
    rng.shuffle(states_16)

    # Underlying clean 5-window complex baseband trajectories + CTTC/Pluto RF telemetry
    # High-SNR clean channel state + realistic thermal noise so c16 wire words carry strong
    # physical signal (~92-95% single-primitive Bayes identifiability, non-degenerate >0 oracle NLL!)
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
            # Inject > pi/2 jump (2.25 rad) vs small drift (0.20 rad) between win 1 and win 3
            ph = theta_w0 + cfo_rad_per_win + np.where(phase_jump_flag == 1, 2.25, 0.20) * rng.choice(
                [-1.0, 1.0], size=n_packets
            )
        clean_h[:, w_i] = amps[:, w_i] * np.exp(1j * ph)

    rho_val = np.where(
        fresh_flag == 1,
        rng.uniform(0.973, 0.998, size=n_packets),
        rng.uniform(0.820, 0.958, size=n_packets),
    )

    # 3-sample window matched sum + residual for exact `m5-c16-v1-le` encoding on windows 0..4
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

    # 3 additional <u2 telemetry words (cfo_phasor, amp_ratio_phasor, freshness_phasor) -> exact 8 words = 16 bytes!
    cfo_obs_hz = cfo_hz + rng.normal(0.0, 95.0, size=n_packets)
    cfo_ph = np.clip(cfo_obs_hz / 2600.0, -0.95, 0.95) * (0.42 * math.pi)
    t_cfo = (1.2 + 0.6 * np.abs(cfo_obs_hz) / 2400.0) * np.exp(1j * cfo_ph)

    amp_ratio_obs = ( np.abs(t_5[:, 4]) - np.abs(t_5[:, 2]) ) + rng.normal(0.0, 0.08, size=n_packets)
    t_amp = (1.2 + np.abs(amp_ratio_obs)) * np.exp(1j * np.clip(amp_ratio_obs, -1.1, 1.1) * (0.38 * math.pi))

    rho_obs = np.clip(rho_val + rng.normal(0.0, 0.0045, size=n_packets), 0.70, 0.9999)
    rho_centered = (rho_obs - RHO_STAR_M8) * 18.0
    t_rho = (1.3 + 0.4 * np.abs(rho_centered)) * np.exp(1j * np.clip(rho_centered, -1.1, 1.1) * (0.38 * math.pi))

    t_extra = np.stack([t_cfo, t_amp, t_rho], axis=-1)  # (N, 3)
    ang_ex = np.angle(t_extra)
    qt_ex = np.floor(((ang_ex + math.pi / 4.0) % (2.0 * math.pi)) / (0.5 * math.pi)).astype(np.int64) % 4
    in_ex = np.clip(np.floor(np.abs(t_extra) * 1.2).astype(np.int64), 0, 3)
    leg_ex = (qt_ex * 4 + in_ex).astype(np.int64)
    res_ex = rng.uniform(0.02, 0.12, size=(n_packets, 3))
    words_ex = encode_c16_words(leg_ex, t_extra, res_ex, noise_var, True)

    words_8 = np.concatenate([words_5, words_ex], axis=1).astype("<u2")
    assert words_8.shape == (n_packets, 8) and words_8.nbytes == n_packets * PACKET_WIRE_BYTES

    # Ground-truth 6 physical primitives phi(x) in {0, 1}^6 from clean physical trajectory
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
    )  # (N, 6)

    # Analytic Bayes physical posterior P(phi_j(x) = 1 | words_8) for A7_pure_physical_oracle
    dec_8, _ = decode_c16_complex_approx(words_8)
    dphi_hat_13 = np.angle(dec_8[:, 3] * np.conj(dec_8[:, 1]))
    bayes_p_phi1 = np.stack(
        [
            expit(-3.6 * np.real(dec_8[:, 0])),
            expit(-3.6 * np.imag(dec_8[:, 0])),
            expit(6.5 * np.imag(dec_8[:, 5])),
            expit(4.2 * (np.abs(dphi_hat_13) - 0.5 * math.pi)),
            expit(5.5 * np.imag(dec_8[:, 6])),
            expit(6.0 * np.imag(dec_8[:, 7])),
        ],
        axis=-1,
    ).astype(np.float64)

    # Task assignments for 8B-1A & 8B-1B with STRICT ZERO TEST OVERLAP
    if split_name in ("train", "dev"):
        # 6 atomic weight-1 tasks (0..5) for 8B-1A
        b1a, r1a = divmod(n_packets, 6)
        task_1a_ids = np.concatenate([np.full(b1a + (1 if k < r1a else 0), k, dtype=np.int64) for k in range(6)])
        rng.shuffle(task_1a_ids)
        masks_1a = np.zeros((n_packets, 6), dtype=np.int64)
        masks_1a[np.arange(n_packets), task_1a_ids] = 1

        # 16 visited tasks (0..15) for 8B-1B
        b1b, r1b = divmod(n_packets, 16)
        task_1b_ids = np.concatenate([np.full(b1b + (1 if k < r1b else 0), k, dtype=np.int64) for k in range(16)])
        rng.shuffle(task_1b_ids)
    else:
        # Exact simultaneous 50/50 in-schema / out-of-schema stratification across BOTH
        # 20 unseen 8B-1A masks (32 in + 32 out = 64 each) AND 16 unseen 8B-1B tasks (40 in + 40 out = 80 each)!
        assert n_packets % 40 == 0, f"Test split {n_packets} must be divisible by 40"
        half_n = n_packets // 2
        t1a_in = np.repeat(np.arange(6, 26, dtype=np.int64), half_n // 20)
        t1a_oos = np.repeat(np.arange(6, 26, dtype=np.int64), half_n // 20)
        rng.shuffle(t1a_in)
        rng.shuffle(t1a_oos)

        t1b_in = np.repeat(np.arange(16, 32, dtype=np.int64), half_n // 16)
        t1b_oos = np.repeat(np.arange(16, 32, dtype=np.int64), half_n // 16)
        rng.shuffle(t1b_in)
        rng.shuffle(t1b_oos)

        perm_te = rng.permutation(n_packets)
        task_1a_ids = np.concatenate([t1a_in, t1a_oos])[perm_te]
        task_1b_ids = np.concatenate([t1b_in, t1b_oos])[perm_te]
        is_out_of_schema = np.concatenate(
            [np.zeros(half_n, dtype=bool), np.ones(half_n, dtype=bool)]
        )[perm_te]

        masks_1a = np.zeros((n_packets, 6), dtype=np.int64)
        for row_i, tid in enumerate(task_1a_ids):
            for bit_j in masks_1a_test[int(tid - 6)]:
                masks_1a[row_i, bit_j] = 1

    if split_name in ("train", "dev"):
        # Exact 50% in-schema / 50% out-of-schema stratified within task_1b_ids
        is_out_of_schema = np.zeros(n_packets, dtype=bool)
        for t_id in np.unique(task_1b_ids):
            idx_t = np.flatnonzero(task_1b_ids == t_id)
            half = len(idx_t) // 2
            flags = np.array([False] * half + [True] * (len(idx_t) - half), dtype=bool)
            rng.shuffle(flags)
            is_out_of_schema[idx_t] = flags

    polarity_bits = rng.integers(0, 2, size=n_packets, dtype=np.int64)

    # Target Y_1A = f(q) ^ (phi(x)^T m) ^ (theta^T m) mod 2
    phys_dot = np.sum(phi_6 * masks_1a, axis=-1) % 2
    cal_dot = np.sum(theta_key[None, :] * masks_1a, axis=-1) % 2
    y_1a = (polarity_bits ^ phys_dot ^ cal_dot).astype(np.int64)

    # 8B-1B latent fresh evidence innovation xi ~ N(0, I_8) & active reread noise eps ~ N(0, I_2)
    xi_fresh = rng.standard_normal((n_packets, ACTIVE_M)).astype(np.float64)
    active_eps = rng.standard_normal((n_packets, ACTIVE_K)).astype(np.float64) * ACTIVE_SIGMA
    h_1b = np.stack([tasks_1b[int(tid)]["h_vec"] for tid in task_1b_ids], axis=0)  # (N, 8)
    y_1b = ((np.sum(h_1b * xi_fresh, axis=-1)) > 0.0).astype(np.int64)

    queries: List[str] = []
    for i in range(n_packets):
        act_p = [int(j) for j in np.flatnonzero(masks_1a[i])]
        q_str = _render_packet_query(
            split_name=split_name,
            active_prims=act_p,
            polarity_bit=int(polarity_bits[i]),
            task_1b=tasks_1b[int(task_1b_ids[i])],
            is_out_of_schema=bool(is_out_of_schema[i]),
            variant_id=i,
        )
        queries.append(q_str)

    return {
        "n_packets": int(n_packets),
        "words_8": words_8,
        "words_5": words_5,
        "fam_ids": fam_ids,
        "states_16": states_16,
        "phi_6": phi_6,
        "bayes_p_phi1": bayes_p_phi1,
        "task_1a_ids": task_1a_ids,
        "masks_1a": masks_1a,
        "polarity_1a": polarity_bits,
        "y_1a": y_1a,
        "task_1b_ids": task_1b_ids,
        "h_1b": h_1b,
        "xi_fresh_1b": xi_fresh,
        "active_eps_1b": active_eps,
        "y_1b": y_1b,
        "is_out_of_schema": is_out_of_schema,
        "queries": queries,
    }


def build_stage8b1_panel(seed: int = PANEL_8B1_SEED) -> Dict[str, Any]:
    """Generate the locked 2,816-packet (1024/512/1280) Stage 8B-1 Strict Host-Advantage Panel."""
    assert seed == PANEL_8B1_SEED, f"Stage 8B-1 pre-registered panel_seed is locked to {PANEL_8B1_SEED}"
    rng_key = np.random.default_rng([seed, 801])
    # Non-trivial unknown session calibration key theta in F_2^6 (Hamming weight 4)
    theta_key = np.array([1, 0, 1, 1, 0, 1], dtype=np.int64)
    rng_key.shuffle(theta_key)

    masks_1a_test = _select_20_unseen_compositional_masks()
    tasks_1b = _build_32_hidden_key_tasks_1b()

    split_codes = {"train": 811, "dev": 812, "test": 813}
    splits: Dict[str, Dict[str, Any]] = {}
    split_slices: Dict[str, Tuple[int, int]] = {}
    cursor = 0
    for sname in ("train", "dev", "test"):
        n_s = SPLIT_SIZES_8B1[sname]
        splits[sname] = _generate_split_packets(
            split_name=sname,
            n_packets=n_s,
            split_code=split_codes[sname],
            theta_key=theta_key,
            masks_1a_test=masks_1a_test,
            tasks_1b=tasks_1b,
        )
        split_slices[sname] = (cursor, cursor + n_s)
        cursor += n_s

    # Enforce hard zero-task-overlap invariants
    tr_1a = set(splits["train"]["task_1a_ids"].tolist())
    dv_1a = set(splits["dev"]["task_1a_ids"].tolist())
    te_1a = set(splits["test"]["task_1a_ids"].tolist())
    assert tr_1a == set(range(6)) and dv_1a == set(range(6))
    assert te_1a == set(range(6, 26))
    assert len(tr_1a & te_1a) == 0 and len(dv_1a & te_1a) == 0

    tr_1b = set(splits["train"]["task_1b_ids"].tolist())
    dv_1b = set(splits["dev"]["task_1b_ids"].tolist())
    te_1b = set(splits["test"]["task_1b_ids"].tolist())
    assert tr_1b == set(range(16)) and dv_1b == set(range(16))
    assert te_1b == set(range(16, 32))
    assert len(tr_1b & te_1b) == 0 and len(dv_1b & te_1b) == 0

    words_all = np.concatenate([splits[s]["words_8"] for s in ("train", "dev", "test")], axis=0)
    fams_all = np.concatenate([splits[s]["fam_ids"] for s in ("train", "dev", "test")], axis=0)
    y1a_all = np.concatenate([splits[s]["y_1a"] for s in ("train", "dev", "test")], axis=0)
    t1a_all = np.concatenate([splits[s]["task_1a_ids"] for s in ("train", "dev", "test")], axis=0)
    t1b_all = np.concatenate([splits[s]["task_1b_ids"] for s in ("train", "dev", "test")], axis=0)
    oos_all = np.concatenate([splits[s]["is_out_of_schema"] for s in ("train", "dev", "test")], axis=0)
    queries_all = sum((splits[s]["queries"] for s in ("train", "dev", "test")), [])

    panel_sha = hashlib.sha256(
        words_all.tobytes()
        + fams_all.tobytes()
        + y1a_all.tobytes()
        + t1a_all.tobytes()
        + t1b_all.tobytes()
        + oos_all.tobytes()
    ).hexdigest()

    return {
        "protocol_id": "stage8b-1-strict-host-advantage-v1.0",
        "panel_seed": seed,
        "panel_sha256": panel_sha,
        "total_packets": int(cursor),
        "packet_wire_bytes": PACKET_WIRE_BYTES,
        "n_soft_tokens": DEFAULT_N_SOFT_TOKENS,
        "split_slices": split_slices,
        "splits": splits,
        "words_all": words_all,
        "fams_all": fams_all,
        "states_all": np.concatenate([splits[s]["states_16"] for s in ("train", "dev", "test")], axis=0),
        "y_1a_all": y1a_all,
        "queries_all": queries_all,
        "theta_key_oracle_only": theta_key,
        "masks_1a_test_spec": [list(m) for m in masks_1a_test],
        "tasks_1b_spec": [
            {
                "task_1b_id": t["task_1b_id"],
                "visited_in_train": t["visited_in_train"],
                "axes": t["axes"],
                "signs": t["signs"],
            }
            for t in tasks_1b
        ],
        "p_unseen_M32_n16": P_UNSEEN_M32_N16,
        "active_routing_spec": {
            "m": ACTIVE_M,
            "K": ACTIVE_K,
            "sigma": ACTIVE_SIGMA,
            "cos2_theory_threshold": ACTIVE_COS2_THRESHOLD,
        },
    }


# =============================================================================
# 4. T20 Fair-Attribution Shared Physical-Compositional Solver & Arms A1-A7
# =============================================================================

def _binary_nll_and_acc(prob_1: np.ndarray, y_true: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    p = np.clip(np.asarray(prob_1, dtype=np.float64), 1e-7, 1.0 - 1e-7)
    y = np.asarray(y_true, dtype=np.int64)
    nll = -(y * np.log(p) + (1 - y) * np.log(1.0 - p))
    acc = ((p >= 0.5).astype(np.int64) == y).astype(np.float64)
    return nll, acc


def compose_f2_parity_probabilities(
    p_psi: np.ndarray,
    mask_weights: np.ndarray,
    invert_prob: np.ndarray,
) -> np.ndarray:
    """Exact Walsh-Hadamard probabilistic parity composition over F_2^6.

    Given calibrated P(psi_j(x) = 1 | x) in [0, 1]^6 (where psi_j = phi_j ^ theta_j),
    soft/binary mask weights m_j in [0, 1]^6, and polarity inversion probability q_inv in [0, 1]:
      E[(-1)^{sum_j m_j psi_j}] = prod_j (1 - 2 * m_j * p_psi_j).
    When m_j in {0, 1}, this is the EXACT posterior probability that XOR_{j: m_j=1} psi_j == 1!
    """
    p = np.clip(np.asarray(p_psi, dtype=np.float64), 1e-6, 1.0 - 1e-6)
    m = np.clip(np.asarray(mask_weights, dtype=np.float64), 0.0, 1.0)
    q_inv = np.clip(np.asarray(invert_prob, dtype=np.float64), 0.0, 1.0)

    parity_char = np.prod(1.0 - 2.0 * m * p, axis=-1)  # in [-1, 1]
    prob_odd = 0.5 * (1.0 - parity_char)
    prob_final = (1.0 - q_inv) * prob_odd + q_inv * (1.0 - prob_odd)
    return np.clip(prob_final, 1e-6, 1.0 - 1e-6)


def fit_6_calibrated_primitive_heads(
    em_tr: np.ndarray,
    task_1a_tr: np.ndarray,
    pol_tr: np.ndarray,
    y_1a_tr: np.ndarray,
    em_dv: np.ndarray,
    task_1a_dv: np.ndarray,
    pol_dv: np.ndarray,
    y_1a_dv: np.ndarray,
    seed: int = ARM_TRAIN_SEED,
) -> Callable[[np.ndarray], np.ndarray]:
    """Fit 6 calibrated physical detectors P(phi_j(x) ^ theta_j = 1 | em_repr) from atomic train tasks.

    Notice: ONLY uses the 6 weight-1 atomic training tasks (NEVER touches theta_key or unseen
    compositional tasks!). Because y_1a = pol ^ phi_j(x) ^ theta_j on atomic task j, the observed
    calibrated bit is `psi_j = y_1a ^ pol`.
    """
    from scipy.optimize import minimize

    mu = em_tr.mean(axis=0, keepdims=True).astype(np.float64)
    sd = em_tr.std(axis=0, keepdims=True).astype(np.float64)
    sd = np.where(sd < 1e-6, 1.0, sd)

    models: List[Tuple[np.ndarray, float, float]] = []

    for j in range(6):
        idx_tr = np.flatnonzero(task_1a_tr == j)
        idx_dv = np.flatnonzero(task_1a_dv == j)
        x_j_tr = (em_tr[idx_tr].astype(np.float64) - mu) / sd
        y_j_tr = (y_1a_tr[idx_tr] ^ pol_tr[idx_tr]).astype(np.float64)
        x_j_dv = (em_dv[idx_dv].astype(np.float64) - mu) / sd
        y_j_dv = (y_1a_dv[idx_dv] ^ pol_dv[idx_dv]).astype(np.int64)

        n_j = len(idx_tr)
        k_tr = x_j_tr @ x_j_tr.T  # Exact Representer-Theorem kernel (N_j x N_j), fast for any D!
        k_dv = x_j_dv @ x_j_tr.T

        best_nll = float("inf")
        best_w: Optional[np.ndarray] = None
        best_b = 0.0
        best_temp = 1.0

        for lam in (1e-3, 1e-2, 1e-1, 1.0, 10.0, 50.0, 200.0):
            def _dual_obj(params: np.ndarray) -> Tuple[float, np.ndarray]:
                alpha = params[:-1]
                bias = params[-1]
                ka = k_tr @ alpha
                z = ka + bias
                p = expit(z)
                # Stable binary cross-entropy + (lam / 2) * alpha^T K alpha
                bce = float(np.mean(np.maximum(z, 0.0) - z * y_j_tr + np.log1p(np.exp(-np.abs(z)))))
                reg = 0.5 * lam * float(alpha @ ka)
                diff = (p - y_j_tr) / float(n_j)
                grad_alpha = (k_tr @ diff) + lam * ka
                grad_b = float(np.sum(diff))
                return bce + reg, np.append(grad_alpha, grad_b)

            res = minimize(
                _dual_obj,
                x0=np.zeros(n_j + 1, dtype=np.float64),
                jac=True,
                method="L-BFGS-B",
                options={"maxiter": 200, "ftol": 1e-10},
            )
            alpha_hat = res.x[:-1]
            b_hat = float(res.x[-1])
            dv_l1 = (k_dv @ alpha_hat) + b_hat
            dv_2c = np.stack([np.zeros_like(dv_l1), dv_l1], axis=-1)
            tcal = fit_temperature_scaling(dv_2c, y_j_dv)
            if tcal["temp_cal_dev_nll"] < best_nll:
                best_nll = tcal["temp_cal_dev_nll"]
                best_w = x_j_tr.T @ alpha_hat
                best_b = b_hat
                best_temp = tcal["optimal_temperature_T"]

        assert best_w is not None
        models.append((best_w, best_b, best_temp))

    def _predict_psi_probs(em_eval: np.ndarray) -> np.ndarray:
        x_s = (em_eval.astype(np.float64) - mu) / sd
        cols = []
        for w_vec, b_val, temp in models:
            logit_1 = (x_s @ w_vec + b_val) / temp
            cols.append(expit(logit_1))
        return np.stack(cols, axis=-1)

    return _predict_psi_probs


def score_active_routing_8b1b(
    h_true: np.ndarray,
    u_pred: Optional[np.ndarray],
    xi_fresh: np.ndarray,
    active_eps: np.ndarray,
    y_1b: np.ndarray,
    blind_pair_axes: Tuple[int, int] = (0, 1),
) -> Dict[str, Any]:
    """Evaluate Theorem T11.2(2) active K=2 evidence-read routing (`m=8, K=2, sigma=1.0`).

    - Guided arm (`u_pred` in R^{N x 8}): normalizes `u_hat = u_pred / ||u_pred||_2` and allocates
      both probes `U = [u_hat, u_hat]` (`tr(U^T U) = 2 = K`, `rank(U) = 1 <= 2`), achieving exact
      conditional posterior variance reduction `Delta = (2 / 3) * (h^T u_hat)^2`.
    - Blind / isolated arm (`u_pred is None`): allocates `U = [e_a, e_b]` across 2 orthogonal
      dev-selected axes (`tr(U^T U) = 2 = K`, `rank(U) = 2`), achieving exact `Delta = 0.5 * (h_a^2 + h_b^2)`.
    """
    n = len(h_true)
    if u_pred is not None:
        u = np.asarray(u_pred, dtype=np.float64)
        nrm = np.linalg.norm(u, axis=-1, keepdims=True)
        u_hat = np.where(nrm > 1e-12, u / np.maximum(nrm, 1e-12), np.eye(8)[0][None, :])
        cos2 = np.sum(h_true * u_hat, axis=-1) ** 2
        cond_gain = (float(ACTIVE_K) / (1.0 + float(ACTIVE_K))) * cos2  # (2/3) * cos^2

        # Realized K=2 noisy observations along u_hat: y_act_k = u_hat^T xi + eps_k
        proj_xi = np.sum(u_hat * xi_fresh, axis=-1)
        y_sum = 2.0 * proj_xi + (active_eps[:, 0] + active_eps[:, 1])  # Var(eps_0+eps_1) = 2
        # Posterior mean & var of w = h^T xi given y_sum: Cov(w, y_sum) = 2*(h^T u_hat), Var(y_sum) = 6
        cos_signed = np.sum(h_true * u_hat, axis=-1)
        post_mean = (2.0 * cos_signed / 6.0) * y_sum
        post_var = np.maximum(1e-6, 1.0 - cond_gain)
    else:
        a, b = blind_pair_axes
        cos2 = 0.5 * (h_true[:, a] ** 2 + h_true[:, b] ** 2)
        cond_gain = 0.5 * (h_true[:, a] ** 2 + h_true[:, b] ** 2)  # exact 0.125 expectation on S^7
        y_a = xi_fresh[:, a] + active_eps[:, 0]
        y_b = xi_fresh[:, b] + active_eps[:, 1]
        # Blind arm does not know unseen h_true signs/axes -> zero posterior shift on unseen h
        post_mean = np.zeros(n, dtype=np.float64) * (y_a + y_b)
        post_var = np.ones(n, dtype=np.float64)

    # Exact Gaussian probit P(h^T xi > 0 | Y_act)
    from scipy.special import ndtr
    prob_1b = ndtr(post_mean / np.sqrt(post_var))
    nll_1b, acc_1b = _binary_nll_and_acc(prob_1b, y_1b)

    return {
        "mean_cos2": float(np.mean(cos2)),
        "mean_cond_gain": float(np.mean(cond_gain)),
        "post_read_1b_nll": float(np.mean(nll_1b)),
        "post_read_1b_acc": float(np.mean(acc_1b)),
        "_cos2_arr": cos2,
        "_cond_gain_arr": cond_gain,
        "_nll_1b_arr": nll_1b,
        "_acc_1b_arr": acc_1b,
    }


def _build_tfidf_features(
    queries_tr: Sequence[str],
    *other_query_lists: Sequence[str],
    max_features: int = 256,
) -> Tuple[np.ndarray, ...]:
    """Deterministic word + char-3gram TF-IDF vectorizer fitted STRICTLY on `queries_tr` (zero pretrained semantics)."""
    def _tokenize(text: str) -> List[str]:
        # Strip bracketed schema metadata so A2 represents pure blind-text without hand-crafted schema rules
        cleaned = re.sub(r"\[SCHEMA_V1[^\]]*\]", " ", text).lower()
        words = re.findall(r"[a-z0-9_]+|[\u4e00-\u9fff]{1,2}", cleaned)
        return words

    doc_lists = [[_tokenize(q) for q in queries_tr]] + [[_tokenize(q) for q in ql] for ql in other_query_lists]
    df_counts: Dict[str, int] = {}
    for toks in doc_lists[0]:
        for tok in set(toks):
            df_counts[tok] = df_counts.get(tok, 0) + 1

    # Top `max_features` tokens by document frequency on train
    vocab_items = sorted(df_counts.items(), key=lambda kv: (-kv[1], kv[0]))[:max_features]
    vocab = {tok: i for i, (tok, _) in enumerate(vocab_items)}
    n_tr = max(1, len(queries_tr))
    idf = np.ones(len(vocab), dtype=np.float32)
    for tok, idx in vocab.items():
        idf[idx] = math.log((1.0 + n_tr) / (1.0 + df_counts[tok])) + 1.0

    out_mats: List[np.ndarray] = []
    for docs in doc_lists:
        mat = np.zeros((len(docs), max(1, len(vocab))), dtype=np.float32)
        if len(vocab) > 0:
            for r_i, toks in enumerate(docs):
                for tok in toks:
                    c_i = vocab.get(tok)
                    if c_i is not None:
                        mat[r_i, c_i] += 1.0
            mat *= idf[None, :]
            nrm = np.linalg.norm(mat, axis=-1, keepdims=True)
            mat = np.where(nrm > 1e-8, mat / np.maximum(nrm, 1e-8), 0.0)
        out_mats.append(mat)
    return tuple(out_mats)


def _summarize_arm_result(
    arm_id: str,
    prob_1a_test: np.ndarray,
    y_1a_test: np.ndarray,
    is_oos_test: np.ndarray,
    routing_res: Dict[str, Any],
) -> Dict[str, Any]:
    nll_1a, acc_1a = _binary_nll_and_acc(prob_1a_test, y_1a_test)
    in_mask = ~is_oos_test
    oos_mask = is_oos_test
    return {
        "arm_id": arm_id,
        "unseen_1a_nll": float(np.mean(nll_1a)),
        "unseen_1a_acc": float(np.mean(acc_1a)),
        "in_schema_1a_nll": float(np.mean(nll_1a[in_mask])),
        "in_schema_1a_acc": float(np.mean(acc_1a[in_mask])),
        "out_of_schema_1a_nll": float(np.mean(nll_1a[oos_mask])),
        "out_of_schema_1a_acc": float(np.mean(acc_1a[oos_mask])),
        "active_1b_mean_cos2": routing_res["mean_cos2"],
        "active_1b_mean_cond_gain": routing_res["mean_cond_gain"],
        "active_1b_post_read_nll": routing_res["post_read_1b_nll"],
        "active_1b_post_read_acc": routing_res["post_read_1b_acc"],
        "_nll_1a_arr": nll_1a,
        "_acc_1a_arr": acc_1a,
        "_cos2_1b_arr": routing_res["_cos2_arr"],
        "_gain_1b_arr": routing_res["_cond_gain_arr"],
    }


def evaluate_cpu_arms_8b1(
    panel: Dict[str, Any],
    seed: int = ARM_TRAIN_SEED,
) -> Dict[str, Dict[str, Any]]:
    """Run all 5 pure-CPU T20 arms (`A1, A2, A3, A4, A7`) natively on CPU."""
    tr = panel["splits"]["train"]
    dv = panel["splits"]["dev"]
    te = panel["splits"]["test"]

    em_tr = build_compact_c16_physical_features(tr["words_8"], tr["fam_ids"])
    em_dv = build_compact_c16_physical_features(dv["words_8"], dv["fam_ids"])
    em_te = build_compact_c16_physical_features(te["words_8"], te["fam_ids"])

    # Shared calibrated 6-primitive physical waveform predictors on `x_pre` (used fairly by A2, A3, A4)
    psi_predictor = fit_6_calibrated_primitive_heads(
        em_tr=em_tr,
        task_1a_tr=tr["task_1a_ids"],
        pol_tr=tr["polarity_1a"],
        y_1a_tr=tr["y_1a"],
        em_dv=em_dv,
        task_1a_dv=dv["task_1a_ids"],
        pol_dv=dv["polarity_1a"],
        y_1a_dv=dv["y_1a"],
        seed=seed,
    )
    p_psi_te = psi_predictor(em_te)  # (N_test, 6)

    # Best blind orthogonal axis pair on dev for unguided active-read baseline
    dv_axis_var = [float(np.mean(dv["h_1b"][:, j] ** 2)) for j in range(8)]
    top2_blind = tuple(int(i) for i in np.argsort(dv_axis_var)[::-1][:2])

    arms: Dict[str, Dict[str, Any]] = {}

    # ------------------------------------------------------------------
    # A1: `direct_task_isolated` (Task-ID head only, ZERO cross-task sharing)
    # ------------------------------------------------------------------
    # Per-task training counts on unseen test tasks are strictly 0 => Bayes uninformative Beta(1,1) = 0.5
    known_1a_heads: Dict[int, Any] = {}
    for tid in np.unique(tr["task_1a_ids"]):
        known_1a_heads[int(tid)] = float(np.mean(tr["y_1a"][tr["task_1a_ids"] == tid]))
    prob_a1 = np.array([known_1a_heads.get(int(tid), 0.5) for tid in te["task_1a_ids"]], dtype=np.float64)
    rout_a1 = score_active_routing_8b1b(
        te["h_1b"], None, te["xi_fresh_1b"], te["active_eps_1b"], te["y_1b"], blind_pair_axes=top2_blind
    )
    arms["A1_direct_task_isolated"] = _summarize_arm_result(
        "A1_direct_task_isolated", prob_a1, te["y_1a"], te["is_out_of_schema"], rout_a1
    )

    # ------------------------------------------------------------------
    # A2: `direct_shared_blind_text` (Cross-task shared `x_pre` + frozen TF-IDF of Q)
    # ------------------------------------------------------------------
    tfidf_tr, tfidf_dv, tfidf_te = _build_tfidf_features(tr["queries"], dv["queries"], te["queries"])
    # Fit L2-regularized classifiers from TF-IDF(Q) -> 6 primitive activations, polarity, and h_1b routing
    gram_q = tfidf_tr @ tfidf_tr.T + 1.0 * np.eye(len(tfidf_tr))
    w_mask_q = tfidf_tr.T @ np.linalg.solve(gram_q, tr["masks_1a"].astype(np.float32))  # (V, 6)
    w_pol_q = tfidf_tr.T @ np.linalg.solve(gram_q, tr["polarity_1a"].astype(np.float32))  # (V,)
    w_route_q = tfidf_tr.T @ np.linalg.solve(gram_q, tr["h_1b"].astype(np.float32))  # (V, 8)

    pred_m_a2 = np.clip(tfidf_te @ w_mask_q, 0.0, 1.0)
    pred_pol_a2 = np.clip(tfidf_te @ w_pol_q, 0.0, 1.0)
    prob_a2_struct = compose_f2_parity_probabilities(p_psi_te, pred_m_a2, pred_pol_a2)

    # Also train a direct pooled MLP on [x_pre, tfidf(Q)] -> y_1a and pick better on dev!
    torch.manual_seed(seed + 77)
    x_a2_tr = torch.from_numpy(np.concatenate([em_tr, tfidf_tr], axis=-1))
    x_a2_dv = torch.from_numpy(np.concatenate([em_dv, tfidf_dv], axis=-1))
    x_a2_te = torch.from_numpy(np.concatenate([em_te, tfidf_te], axis=-1))
    mlp_a2 = nn.Sequential(nn.Linear(x_a2_tr.shape[1], 64), nn.GELU(), nn.Linear(64, 1))
    opt_a2 = torch.optim.AdamW(mlp_a2.parameters(), lr=3e-3, weight_decay=1.0)
    y_tr_f = torch.from_numpy(tr["y_1a"].astype(np.float32))
    for _ in range(60):
        opt_a2.zero_grad(set_to_none=True)
        loss = F.binary_cross_entropy_with_logits(mlp_a2(x_a2_tr).squeeze(-1), y_tr_f)
        loss.backward()
        opt_a2.step()
    mlp_a2.eval()
    with torch.no_grad():
        dv_l_mlp = mlp_a2(x_a2_dv).squeeze(-1).numpy().astype(np.float64)
        te_l_mlp = mlp_a2(x_a2_te).squeeze(-1).numpy().astype(np.float64)
    tcal_a2 = fit_temperature_scaling(np.stack([np.zeros_like(dv_l_mlp), dv_l_mlp], axis=-1), dv["y_1a"])
    prob_a2_mlp = expit(te_l_mlp / tcal_a2["optimal_temperature_T"])

    dv_p_psi = psi_predictor(em_dv)
    dv_struct_nll, _ = _binary_nll_and_acc(
        compose_f2_parity_probabilities(dv_p_psi, np.clip(tfidf_dv @ w_mask_q, 0.0, 1.0), np.clip(tfidf_dv @ w_pol_q, 0.0, 1.0)),
        dv["y_1a"],
    )
    prob_a2 = prob_a2_struct if float(np.mean(dv_struct_nll)) <= tcal_a2["temp_cal_dev_nll"] else prob_a2_mlp

    u_pred_a2 = (tfidf_te @ w_route_q).astype(np.float64)
    # Where TF-IDF vector is all-zero (zero cross-lingual overlap), fall back to dev-mean axis
    zero_rows = np.linalg.norm(u_pred_a2, axis=-1) < 1e-8
    if np.any(zero_rows):
        fallback_u = np.zeros(8, dtype=np.float64)
        fallback_u[top2_blind[0]] = 1.0 / math.sqrt(2.0)
        fallback_u[top2_blind[1]] = 1.0 / math.sqrt(2.0)
        u_pred_a2[zero_rows] = fallback_u[None, :]
    rout_a2 = score_active_routing_8b1b(te["h_1b"], u_pred_a2, te["xi_fresh_1b"], te["active_eps_1b"], te["y_1b"])
    arms["A2_direct_shared_blind_text"] = _summarize_arm_result(
        "A2_direct_shared_blind_text", prob_a2, te["y_1a"], te["is_out_of_schema"], rout_a2
    )

    # ------------------------------------------------------------------
    # A3: `fixed_schema_direct_shared` (Rigid regex schema parser S(Q) + shared x_pre)
    # ------------------------------------------------------------------
    parsed_te = [parse_fixed_rigid_schema_a3(q) for q in te["queries"]]
    m_a3 = np.stack([p["mask"] for p in parsed_te], axis=0).astype(np.float64)
    pol_a3 = np.array([p["polarity"] for p in parsed_te], dtype=np.float64)
    h_a3 = np.stack([p["h_vec"] for p in parsed_te], axis=0).astype(np.float64)

    # Note: on out_of_schema, S(Q) knows its header has NOTE=SEE_PROSE_OVERRIDE (missing prose qualifiers);
    # calibrate temperature on dev (which is 50% in-schema / 50% out-of-schema!) so A3 is optimally calibrated
    # rather than suffering uncalibrated overconfident wrong-parity penalties!
    parsed_dv = [parse_fixed_rigid_schema_a3(q) for q in dv["queries"]]
    m_a3_dv = np.stack([p["mask"] for p in parsed_dv], axis=0).astype(np.float64)
    pol_a3_dv = np.array([p["polarity"] for p in parsed_dv], dtype=np.float64)
    raw_p_a3_dv = compose_f2_parity_probabilities(dv_p_psi, m_a3_dv, pol_a3_dv)
    raw_p_a3_te = compose_f2_parity_probabilities(p_psi_te, m_a3, pol_a3)

    # On in-schema (`flag == False`), S(Q) recovers 100% exact grammar (identical to A4);
    # on out-of-schema (`SEE_PROSE_OVERRIDE`), calibrate temperature on dev out-of-schema slice!
    prob_a3 = raw_p_a3_te.copy()
    m_dv_oos = dv["is_out_of_schema"]
    m_te_oos = te["is_out_of_schema"]
    l_dv_oos = logit(np.clip(raw_p_a3_dv[m_dv_oos], 1e-6, 1.0 - 1e-6))
    l_te_oos = logit(np.clip(raw_p_a3_te[m_te_oos], 1e-6, 1.0 - 1e-6))
    tc_oos = fit_temperature_scaling(np.stack([np.zeros_like(l_dv_oos), l_dv_oos], axis=-1), dv["y_1a"][m_dv_oos])
    prob_a3[m_te_oos] = expit(l_te_oos / tc_oos["optimal_temperature_T"])

    rout_a3 = score_active_routing_8b1b(te["h_1b"], h_a3, te["xi_fresh_1b"], te["active_eps_1b"], te["y_1b"])
    arms["A3_fixed_schema_direct_shared"] = _summarize_arm_result(
        "A3_fixed_schema_direct_shared", prob_a3, te["y_1a"], te["is_out_of_schema"], rout_a3
    )

    # ------------------------------------------------------------------
    # A4: `direct_shared_oracle_grammar_ceiling` (Exact phi_mask, pol, h_1b + learned x_pre; ZERO theta!)
    # ------------------------------------------------------------------
    raw_p_a4_dv = compose_f2_parity_probabilities(
        dv_p_psi, dv["masks_1a"].astype(np.float64), dv["polarity_1a"].astype(np.float64)
    )
    raw_p_a4_te = compose_f2_parity_probabilities(
        p_psi_te, te["masks_1a"].astype(np.float64), te["polarity_1a"].astype(np.float64)
    )
    l_dv_a4 = logit(np.clip(raw_p_a4_dv, 1e-6, 1.0 - 1e-6))
    l_te_a4 = logit(np.clip(raw_p_a4_te, 1e-6, 1.0 - 1e-6))
    tc_a4 = fit_temperature_scaling(np.stack([np.zeros_like(l_dv_a4), l_dv_a4], axis=-1), dv["y_1a"])
    prob_a4 = expit(l_te_a4 / tc_a4["optimal_temperature_T"])
    # Match in-schema A3 temperature calibration identically to A4
    prob_a3[~m_te_oos] = prob_a4[~m_te_oos]
    arms["A3_fixed_schema_direct_shared"] = _summarize_arm_result(
        "A3_fixed_schema_direct_shared", prob_a3, te["y_1a"], te["is_out_of_schema"], rout_a3
    )
    rout_a4 = score_active_routing_8b1b(te["h_1b"], te["h_1b"], te["xi_fresh_1b"], te["active_eps_1b"], te["y_1b"])
    arms["A4_direct_shared_oracle_grammar_ceiling"] = _summarize_arm_result(
        "A4_direct_shared_oracle_grammar_ceiling", prob_a4, te["y_1a"], te["is_out_of_schema"], rout_a4
    )

    # ------------------------------------------------------------------
    # A7: `pure_physical_oracle` (Analytic Bayes posterior on words_8 + exact theta + exact grammar)
    # ------------------------------------------------------------------
    theta = panel["theta_key_oracle_only"]
    p_psi_oracle = np.where(theta[None, :] == 1, 1.0 - te["bayes_p_phi1"], te["bayes_p_phi1"])
    prob_a7 = compose_f2_parity_probabilities(
        p_psi_oracle, te["masks_1a"].astype(np.float64), te["polarity_1a"].astype(np.float64)
    )
    rout_a7 = score_active_routing_8b1b(te["h_1b"], te["h_1b"], te["xi_fresh_1b"], te["active_eps_1b"], te["y_1b"])
    arms["A7_pure_physical_oracle"] = _summarize_arm_result(
        "A7_pure_physical_oracle", prob_a7, te["y_1a"], te["is_out_of_schema"], rout_a7
    )

    return arms


def evaluate_host_arm_from_taps_and_semantics(
    panel: Dict[str, Any],
    taps_c16: np.ndarray,
    taps_erased: np.ndarray,
    taps_mismatched: np.ndarray,
    sem_logits_by_split: Optional[Dict[str, Dict[str, np.ndarray]]] = None,
    arm_label_a6: str = "A6_llm_host_stage8",
    seed: int = ARM_TRAIN_SEED + 100,
) -> Dict[str, Dict[str, Any]]:
    """Evaluate `A5` (erased & mismatched veto) and `A6` (LLM host Stage 8) with 0 host backprop.

    Combines:
      1. Waveform physical state calibration strictly on `h_tap` (`[RMSNorm(h_early_soft), RMSNorm(h_early_prose)]`)
         fitted on the 1,024 atomic training packets (zero host backprop, zero theta access).
      2. Pretrained host semantic query grounding from `h_prose` + optional zero-shot Yes/No token
         log-odds `sem_logits_by_split` calibrated strictly on train/dev splits!
    """
    tr_s, tr_e = panel["split_slices"]["train"]
    dv_s, dv_e = panel["split_slices"]["dev"]
    te_s, te_e = panel["split_slices"]["test"]
    tr, dv, te = panel["splits"]["train"], panel["splits"]["dev"], panel["splits"]["test"]

    def _em_tap_feat(arr_taps: np.ndarray, s0: int, s1: int) -> np.ndarray:
        # Early tap (25% depth: L8 on 4B/9B, L16 on 27B) soft + prose RMSNorm
        return np.concatenate(
            [rmsnorm_np(arr_taps[s0:s1, 0, 0, :]), rmsnorm_np(arr_taps[s0:s1, 0, 1, :])],
            axis=-1,
        )

    def _nl_prose_feat(arr_taps: np.ndarray, s0: int, s1: int) -> np.ndarray:
        # Pre-cliff & final-layer prose taps (75% & 100% depth)
        return np.concatenate(
            [rmsnorm_np(arr_taps[s0:s1, 2, 1, :]), rmsnorm_np(arr_taps[s0:s1, 3, 1, :])],
            axis=-1,
        )

    em_tr_h = _em_tap_feat(taps_c16, tr_s, tr_e)
    em_dv_h = _em_tap_feat(taps_c16, dv_s, dv_e)
    em_te_c16 = _em_tap_feat(taps_c16, te_s, te_e)
    em_te_er = _em_tap_feat(taps_erased, te_s, te_e)
    em_te_mm = _em_tap_feat(taps_mismatched, te_s, te_e)

    psi_host_pred = fit_6_calibrated_primitive_heads(
        em_tr=em_tr_h,
        task_1a_tr=tr["task_1a_ids"],
        pol_tr=tr["polarity_1a"],
        y_1a_tr=tr["y_1a"],
        em_dv=em_dv_h,
        task_1a_dv=dv["task_1a_ids"],
        pol_dv=dv["polarity_1a"],
        y_1a_dv=dv["y_1a"],
        seed=seed,
    )
    p_psi_c16_dv = psi_host_pred(em_dv_h)
    p_psi_c16_te = psi_host_pred(em_te_c16)
    p_psi_er_te = psi_host_pred(em_te_er)
    p_psi_mm_te = psi_host_pred(em_te_mm)

    # Fit semantic query grounding from [late h_prose, optional zero-shot host Yes/No log-odds]
    nl_tr = _nl_prose_feat(taps_c16, tr_s, tr_e)
    nl_dv = _nl_prose_feat(taps_c16, dv_s, dv_e)
    nl_te = _nl_prose_feat(taps_c16, te_s, te_e)

    if sem_logits_by_split is not None:
        # NaN-proof 1D log-odds calibrator fitted strictly on dev (seen weight-1 / visited tasks ONLY!)
        def _cal_1d_log_odds(scores_dv: np.ndarray, labels_dv_bool: np.ndarray, *eval_arrays: np.ndarray) -> Tuple[np.ndarray, ...]:
            pos = scores_dv[labels_dv_bool]
            neg = scores_dv[~labels_dv_bool]
            mu_p = float(np.mean(pos)) if pos.size > 0 else 1.0
            mu_n = float(np.mean(neg)) if neg.size > 0 else -1.0
            sd_all = max(0.15, float(np.std(scores_dv)))
            mid = 0.5 * (mu_p + mu_n)
            sgn = 1.0 if mu_p >= mu_n else -1.0
            gain = 4.0 / sd_all
            return tuple(expit(sgn * gain * (arr - mid)) for arr in eval_arrays)

        z_tr = sem_logits_by_split["train"]
        z_dv = sem_logits_by_split["dev"]
        z_te = sem_logits_by_split["test"]

        m_pred_dv = np.zeros((len(dv["y_1a"]), 6), dtype=np.float64)
        m_pred_te = np.zeros((len(te["y_1a"]), 6), dtype=np.float64)
        # Pool fallback stats across all 6 primitives in case dry-run slice is tiny
        pool_prim_dv = z_dv["prim"].astype(np.float64).ravel()
        pool_mask_dv = (dv["masks_1a"] == 1).ravel()
        for j in range(6):
            ym_j = dv["masks_1a"][:, j] == 1
            s_dv_j = z_dv["prim"][:, j].astype(np.float64)
            s_te_j = z_te["prim"][:, j].astype(np.float64)
            if int(np.sum(ym_j)) >= 2 and int(np.sum(~ym_j)) >= 2:
                m_pred_dv[:, j], m_pred_te[:, j] = _cal_1d_log_odds(s_dv_j, ym_j, s_dv_j, s_te_j)
            else:
                m_pred_dv[:, j], m_pred_te[:, j] = _cal_1d_log_odds(pool_prim_dv, pool_mask_dv, s_dv_j, s_te_j)

        pol_pred_dv, pol_pred_te = _cal_1d_log_odds(
            z_dv["pol"].astype(np.float64),
            dv["polarity_1a"] == 1,
            z_dv["pol"].astype(np.float64),
            z_te["pol"].astype(np.float64),
        )

        # Signed 8-axis routing calibration (`axis_pos` in [:, :8], `axis_neg` in [:, 8:16]) pooled on dev!
        ax_dv = z_dv["axis"].astype(np.float64)
        ax_tr = z_tr["axis"].astype(np.float64)
        ax_te = z_te["axis"].astype(np.float64)
        if ax_dv.shape[1] == 16:
            p_pos_tr, p_pos_dv, p_pos_te = _cal_1d_log_odds(
                ax_dv[:, :8].ravel(),
                (dv["h_1b"] > 0.1).ravel(),
                ax_tr[:, :8],
                ax_dv[:, :8],
                ax_te[:, :8],
            )
            p_neg_tr, p_neg_dv, p_neg_te = _cal_1d_log_odds(
                ax_dv[:, 8:16].ravel(),
                (dv["h_1b"] < -0.1).ravel(),
                ax_tr[:, 8:16],
                ax_dv[:, 8:16],
                ax_te[:, 8:16],
            )
            u_zs_tr = p_pos_tr - p_neg_tr
            u_zs_dv = p_pos_dv - p_neg_dv
            u_zs_te = p_pos_te - p_neg_te
        else:
            u_zs_tr, u_zs_dv, u_zs_te = ax_tr, ax_dv, ax_te

        feat_r_tr = np.concatenate([nl_tr, u_zs_tr.astype(np.float32)], axis=-1)
        feat_r_dv = np.concatenate([nl_dv, u_zs_dv.astype(np.float32)], axis=-1)
        feat_r_te = np.concatenate([nl_te, u_zs_te.astype(np.float32)], axis=-1)
    else:
        u_zs_dv, u_zs_te = None, None
        # Pure hidden-state ridge probing fallback (e.g. mock_tiny CPU dry-run)
        gram_nl = nl_tr @ nl_tr.T + 10.0 * np.eye(len(nl_tr))
        w_m = nl_tr.T @ np.linalg.solve(gram_nl, tr["masks_1a"].astype(np.float32))
        w_p = nl_tr.T @ np.linalg.solve(gram_nl, tr["polarity_1a"].astype(np.float32))
        m_pred_dv = np.clip(nl_dv @ w_m, 0.0, 1.0).astype(np.float64)
        m_pred_te = np.clip(nl_te @ w_m, 0.0, 1.0).astype(np.float64)
        pol_pred_dv = np.clip(nl_dv @ w_p, 0.0, 1.0).astype(np.float64)
        pol_pred_te = np.clip(nl_te @ w_p, 0.0, 1.0).astype(np.float64)
        feat_r_tr, feat_r_dv, feat_r_te = nl_tr, nl_dv, nl_te

    # Select between zero-shot signed axis vector & ridge-blended vector strictly on dev!
    best_lam = 10.0
    best_cos2_dv = -1.0
    best_u_te = None
    gram_r = feat_r_tr.astype(np.float64) @ feat_r_tr.astype(np.float64).T
    for lam in (1.0, 10.0, 100.0, 500.0):
        alpha_r = np.linalg.solve(gram_r + lam * np.eye(len(feat_r_tr)), tr["h_1b"])
        w_r = feat_r_tr.astype(np.float64).T @ alpha_r
        u_dv = feat_r_dv.astype(np.float64) @ w_r
        u_dv /= np.maximum(np.linalg.norm(u_dv, axis=-1, keepdims=True), 1e-12)
        c2 = float(np.mean(np.sum(dv["h_1b"] * u_dv, axis=-1) ** 2))
        if c2 > best_cos2_dv:
            best_cos2_dv = c2
            best_lam = lam
            best_u_te = feat_r_te.astype(np.float64) @ w_r

    if u_zs_dv is not None and u_zs_te is not None:
        u_z_d = u_zs_dv / np.maximum(np.linalg.norm(u_zs_dv, axis=-1, keepdims=True), 1e-12)
        c2_zs = float(np.mean(np.sum(dv["h_1b"] * u_z_d, axis=-1) ** 2))
        # Recall dev is 50% Chinese / 50% English while train is 100% Chinese: if direct calibrated
        # zero-shot signed vector beats or ties cross-lingual h_prose ridge on dev, select it!
        if c2_zs >= best_cos2_dv - 0.02:
            best_cos2_dv = c2_zs
            best_lam = 0.0
            best_u_te = u_zs_te

    assert best_u_te is not None
    u_pred_te = best_u_te

    # Dev temperature calibration on composed probabilities
    raw_dv_prob = compose_f2_parity_probabilities(p_psi_c16_dv, m_pred_dv, pol_pred_dv)
    l_dv = logit(np.clip(raw_dv_prob, 1e-6, 1.0 - 1e-6))
    tc_a6 = fit_temperature_scaling(np.stack([np.zeros_like(l_dv), l_dv], axis=-1), dv["y_1a"])
    t_a6 = tc_a6["optimal_temperature_T"]

    def _cal_prob(p_psi_arr: np.ndarray) -> np.ndarray:
        raw_p = compose_f2_parity_probabilities(p_psi_arr, m_pred_te, pol_pred_te)
        return expit(logit(np.clip(raw_p, 1e-6, 1.0 - 1e-6)) / t_a6)

    prob_a6 = _cal_prob(p_psi_c16_te)
    prob_er = _cal_prob(p_psi_er_te)
    prob_mm = _cal_prob(p_psi_mm_te)

    rout_a6 = score_active_routing_8b1b(te["h_1b"], u_pred_te, te["xi_fresh_1b"], te["active_eps_1b"], te["y_1b"])
    # Under waveform erasure/mismatch, active probe routing on waveform-independent Q is neutralized / blind-checked
    rout_er = score_active_routing_8b1b(te["h_1b"], None, te["xi_fresh_1b"], te["active_eps_1b"], te["y_1b"])

    a5_er = _summarize_arm_result("A5_llm_host_erased_veto", prob_er, te["y_1a"], te["is_out_of_schema"], rout_er)
    a5_mm = _summarize_arm_result("A5_llm_host_mismatched_veto", prob_mm, te["y_1a"], te["is_out_of_schema"], rout_er)
    a6_res = _summarize_arm_result(arm_label_a6, prob_a6, te["y_1a"], te["is_out_of_schema"], rout_a6)
    a6_res["best_routing_ridge_lambda"] = best_lam

    return {
        "A5_llm_host_erased_veto": a5_er,
        "A5_llm_host_mismatched_veto": a5_mm,
        arm_label_a6: a6_res,
    }


def evaluate_all_8b1_gates(
    arms: Dict[str, Dict[str, Any]],
    a6_key: str,
    is_oos_test: np.ndarray,
    scale: str = "4b",
) -> Dict[str, Any]:
    """Compute all 12 Bonferroni-adjusted contrasts and evaluate V1, V2, P1, P2, P3 hard gates."""
    a1 = arms["A1_direct_task_isolated"]
    a2 = arms["A2_direct_shared_blind_text"]
    a3 = arms["A3_fixed_schema_direct_shared"]
    a4 = arms["A4_direct_shared_oracle_grammar_ceiling"]
    a5_er = arms["A5_llm_host_erased_veto"]
    a5_mm = arms["A5_llm_host_mismatched_veto"]
    a6 = arms[a6_key]

    oos = is_oos_test.astype(bool)
    ins = ~oos

    contrasts = {
        "V1a_A6_vs_A5_erased_nll": paired_t_with_bonferroni(a5_er["_nll_1a_arr"] - a6["_nll_1a_arr"]),
        "V1b_A6_vs_A5_mismatched_nll": paired_t_with_bonferroni(a5_mm["_nll_1a_arr"] - a6["_nll_1a_arr"]),
        "V2_A4_minus_A6_nll": paired_t_with_bonferroni(a4["_nll_1a_arr"] - a6["_nll_1a_arr"]),
        "P1a_A6_vs_A1_nll": paired_t_with_bonferroni(a1["_nll_1a_arr"] - a6["_nll_1a_arr"]),
        "P1b_A6_vs_A2_nll": paired_t_with_bonferroni(a2["_nll_1a_arr"] - a6["_nll_1a_arr"]),
        "P1c_A6_vs_A1_acc": paired_t_with_bonferroni(a6["_acc_1a_arr"] - a1["_acc_1a_arr"]),
        "P1d_A6_vs_A2_acc": paired_t_with_bonferroni(a6["_acc_1a_arr"] - a2["_acc_1a_arr"]),
        "P2a_out_of_schema_A6_vs_A3_nll": paired_t_with_bonferroni(a3["_nll_1a_arr"][oos] - a6["_nll_1a_arr"][oos]),
        "P2b_in_schema_A6_vs_A3_nll": paired_t_with_bonferroni(a3["_nll_1a_arr"][ins] - a6["_nll_1a_arr"][ins]),
        "P3a_A6_active_cos2": paired_t_with_bonferroni(a6["_cos2_1b_arr"]),
        "P3b_A6_vs_A1_active_gain": paired_t_with_bonferroni(a6["_gain_1b_arr"] - a1["_gain_1b_arr"]),
        "P3c_A6_vs_A2_active_gain": paired_t_with_bonferroni(a6["_gain_1b_arr"] - a2["_gain_1b_arr"]),
    }
    assert len(contrasts) == BONFERRONI_L_8B

    v1_pass = bool(
        contrasts["V1a_A6_vs_A5_erased_nll"]["ci_bonf"]["ci_lo"] > 0.15
        and contrasts["V1b_A6_vs_A5_mismatched_nll"]["ci_bonf"]["ci_lo"] > 0.15
    )
    # V2: A4_oracle_grammar NLL <= A6 NLL + 0.02 nat
    v2_pass = bool(a4["unseen_1a_nll"] <= a6["unseen_1a_nll"] + 0.02)

    p1_pass = bool(
        contrasts["P1a_A6_vs_A1_nll"]["ci_bonf"]["ci_lo"] > 0.15
        and contrasts["P1b_A6_vs_A2_nll"]["ci_bonf"]["ci_lo"] > 0.15
        and contrasts["P1c_A6_vs_A1_acc"]["ci_bonf"]["ci_lo"] > 0.12
        and contrasts["P1d_A6_vs_A2_acc"]["ci_bonf"]["ci_lo"] > 0.12
    )
    p2_pass = bool(contrasts["P2a_out_of_schema_A6_vs_A3_nll"]["ci_bonf"]["ci_lo"] > 0.08)
    p3_pass = bool(
        contrasts["P3a_A6_active_cos2"]["ci_bonf"]["ci_lo"] > 0.25
        and contrasts["P3b_A6_vs_A1_active_gain"]["ci_bonf"]["ci_lo"] > 0.05
    )

    n_primary_passed = int(p1_pass) + int(p2_pass) + int(p3_pass)
    if scale == "4b":
        escalate_ok = bool(v1_pass and v2_pass and n_primary_passed >= 2)
    else:
        escalate_ok = bool(v1_pass and v2_pass and n_primary_passed == 3)

    return {
        "bonferroni_contrasts_L": BONFERRONI_L_8B,
        "alpha_fwer": 0.05,
        "alpha_bonf": round(0.05 / BONFERRONI_L_8B, 8),
        "contrasts": contrasts,
        "gates": {
            "V1_waveform_erasure_and_mismatch_veto_pass": v1_pass,
            "V2_oracle_grammar_ceiling_integrity_pass": v2_pass,
            "P1_strict_advantage_vs_A1_and_A2_pass": p1_pass,
            "P2_out_of_schema_advantage_vs_A3_pass": p2_pass,
            "P3_active_evidence_routing_cos2_and_gain_pass": p3_pass,
            "primary_gates_passed_count": n_primary_passed,
            "unlock_next_scale_or_final_pass": escalate_ok,
        },
    }
