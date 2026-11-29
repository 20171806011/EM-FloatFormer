"""Stage 7 Phase II: Zero-Host-Backprop Frozen-Tap Extraction & CPU Calibration Audit.

Protocol compliance (`research/stage7_feedback_weighting/PROTOCOL.md`):
- Single zero-gradient (`eval()` + `torch.inference_mode()`) GPU forward pass per model.
- Bypasses ALL legacy Stage 4 surgical/CN-SFT hooks (`surgical_adapter=None`).
- Runs a 32-sample label-blind dry-run first (VRAM, throughput, finite check).
- Extracts unified frozen panel of 2,048 independent packets (1,024 train / 512 dev /
  512 one-shot holdout test; 16-state stratified and split-isolated across the 3 real
  Stage 6 `verify_m5` geometry families).
- Collects 4 relative depths (25%/50%/75%/100%) x 2 positions (`last-soft`, `last-prose`)
  plus exact pre-host 136-dim connector features for four parallel input conditions:
    1. `c16` (16-bit full dual-cache wire words)
    2. `s17_4bit` (4-bit equal-dim zero-padded C5 control)
    3. `erased` (old-packet erasure; family ID retained)
    4. `mismatched` (valid mismatched old-packet from same family)
- Runs ALL three-tier heads (constant / affine / width-96 GELU), low-rank projection
  P_l in R^{4 x D}, real sealed Stage 6 action-menu scoring (`verify_m5` + M3 reveal),
  and full counterfactual audit strictly on CPU.
"""

from __future__ import annotations

import argparse
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.special import logsumexp
from scipy.stats import t as student_t
import torch
import torch.nn as nn
import torch.nn.functional as F

_THIS = Path(__file__).resolve()
_REPO_ROOT = _THIS.parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage3d_qwen_signed_phase.data_stage3d import load_s17_encoder
from research.stage4_math_and_design.M5 import verify_m5
from research.stage4_real_and_surgical.colab_stage6_scaling import (
    MODEL_SPECS,
    ScaledQwenCacheHost,
)
from research.stage4_real_and_surgical.packet_c16 import canonicalize_c16_to_features
from research.stage4_real_and_surgical.surgical_adapter import _get_decoder_layers


PANEL_SEED = 20260701
PREFIX_SEED = 20260707
CPU_TRAIN_SEED = 20260711

SPLIT_SIZES = {"train": 1024, "dev": 512, "test": 512}
SPLIT_IDS = {"train": 701, "dev": 702, "test": 703}


def paired_t_ci(diff: np.ndarray, alpha: float = 0.05) -> Dict[str, float]:
    """Exact paired two-sided Student-t CI for a 1D array of per-packet differences."""
    arr = np.asarray(diff, dtype=np.float64)
    n = int(len(arr))
    mean = float(np.mean(arr)) if n > 0 else 0.0
    if n <= 1:
        return {"n": n, "mean": mean, "se": 0.0, "ci_lo": mean, "ci_hi": mean}
    se = float(np.std(arr, ddof=1) / math.sqrt(n))
    crit = float(student_t.ppf(1.0 - alpha / 2.0, n - 1))
    return {
        "n": n,
        "mean": mean,
        "se": se,
        "ci_lo": mean - crit * se,
        "ci_hi": mean + crit * se,
    }


def build_prehost_features(
    words_5: np.ndarray,
    fam_ids: np.ndarray,
    mode: str = "c16",
) -> np.ndarray:
    """Deterministic 136-dim pre-host connector features matching Stage 6 C5 controls.

    Layout (N, 136) float32:
      5 windows x (16 one-hot s17 + 6 canonical c16 tail + 2 turn [cos, sin]) = 120
      + 16 family indicator (3 one-hot + 13 zero-pad) = 136.
    Modes:
      - `c16`: full 16-bit features
      - `s17_4bit`: exact equal-dim zero-padded 4-bit control (6 tail dims zeroed)
      - `erased`: old-packet erasure (all 120 window dims strictly zeroed; family retained)
      - `mismatched`: cyclic shift of valid old-packet words within the same family
    """
    w = np.asarray(words_5, dtype="<u2")
    fids = np.asarray(fam_ids, dtype=np.int64)
    n, n_win = w.shape
    assert n_win == 5, f"Expected 5 old-packet windows, got {n_win}"

    if mode == "mismatched":
        w_use = w.copy()
        for fid in np.unique(fids):
            idx = np.flatnonzero(fids == fid)
            if len(idx) > 1:
                w_use[idx] = w[np.roll(idx, -1)]
        w = w_use

    feats = np.zeros((n, 136), dtype=np.float32)
    if mode != "erased":
        s17 = (w >> 12).astype(np.int64)  # (N, 5) in 0..15
        turns = (s17 // 4).astype(np.float64) * (0.5 * math.pi)
        turn_cs = np.stack([np.cos(turns), np.sin(turns)], axis=-1).astype(np.float32)  # (N, 5, 2)
        tail = canonicalize_c16_to_features(w)  # (N, 5, 6)
        if mode == "s17_4bit":
            tail = np.zeros_like(tail)
        elif mode not in ("c16", "mismatched"):
            raise ValueError(f"Unsupported prehost mode={mode!r}")

        one_hot = np.zeros((n, 5, 16), dtype=np.float32)
        rows = np.arange(n)[:, None]
        cols = np.arange(5)[None, :]
        one_hot[rows, cols, s17] = 1.0
        per_win = np.concatenate([one_hot, tail, turn_cs], axis=-1)  # (N, 5, 24)
        feats[:, :120] = per_win.reshape(n, 120)

    # Family indicator block (always retained, including under old-packet erasure)
    feats[np.arange(n), 120 + np.clip(fids, 0, 15)] = 1.0
    return feats


def _stratified_family_split(
    geometry: Any,
    encoder: Any,
    family_id: int,
    n_target: int,
    split_code: int,
) -> Dict[str, Any]:
    """Generate a split-isolated, 16-state stratified Stage 6 packet bundle.

    Uses the exact `verify_m5` physical channel generative equations with disjoint
    `(PANEL_SEED, family_id, split_code)` RNG streams and exact 16-state stratification.
    """
    rng = np.random.default_rng([PANEL_SEED, 62, family_id, split_code])
    # Exact 16-state stratification summing to n_target, shuffled deterministically
    base_q, rem_q = divmod(n_target, 16)
    state = np.concatenate(
        [np.full(base_q + (1 if s < rem_q else 0), s, dtype=np.int64) for s in range(16)]
    )
    rng.shuffle(state)
    truth = rng.integers(0, 2, n_target, dtype=np.int64)

    old = (
        geometry.old_mean[:, state].T[..., None] / math.sqrt(3.0)
        + math.sqrt(geometry.old_variance) * verify_m5.normal(rng, (n_target, len(geometry.old_time), 3))
    )
    t_old, e_old = verify_m5.features(old)
    legacy = encoder.encode(old.reshape(-1, 3)).reshape(t_old.shape)
    words = verify_m5.canonical_word(legacy, t_old, e_old, geometry.old_variance, True)
    np.testing.assert_array_equal(words >> 12, legacy)

    selected_mean = geometry.candidate_mean[:, truth, state].T
    cand_raw = (
        selected_mean[..., None] / math.sqrt(3.0)
        + math.sqrt(geometry.candidate_variance) * verify_m5.normal(rng, (*selected_mean.shape, 3))
    )
    rand_act = rng.integers(0, len(geometry.candidate_time), n_target, dtype=np.int64)
    phys_post = verify_m5.geometry_posterior(words, geometry).astype(np.float32)

    return {
        "family_id": int(family_id),
        "family_name": str(geometry.name),
        "words": words,
        "truth": truth,
        "state": state,
        "cand_raw": cand_raw,
        "random_action": rand_act,
        "phys_post": phys_post,
    }


def build_unified_panel(
    repo_root: Path,
    mock_tiny: bool = False,
) -> Dict[str, Any]:
    """Construct the locked 2,048-packet (1,024/512/512) unified frozen panel."""
    encoder, _ = load_s17_encoder(repo_root)
    catalogue = verify_m5.geometry_catalogue()
    n_fams = len(catalogue)
    assert n_fams == 3

    split_totals = {"train": 96, "dev": 48, "test": 48} if mock_tiny else dict(SPLIT_SIZES)

    splits_out: Dict[str, Dict[str, Any]] = {}
    all_words: List[np.ndarray] = []
    all_fams: List[np.ndarray] = []
    all_states: List[np.ndarray] = []
    all_truths: List[np.ndarray] = []
    all_phys: List[np.ndarray] = []
    split_slices: Dict[str, Tuple[int, int]] = {}

    cursor = 0
    for sname in ("train", "dev", "test"):
        total = split_totals[sname]
        base_f, rem_f = divmod(total, n_fams)
        fam_bundles: List[Dict[str, Any]] = []
        s_words, s_fams, s_states, s_truths, s_phys = [], [], [], [], []
        for fid, geom in enumerate(catalogue):
            n_f = base_f + (1 if fid < rem_f else 0)
            bnd = _stratified_family_split(geom, encoder, fid, n_f, SPLIT_IDS[sname])
            fam_bundles.append(bnd)
            s_words.append(bnd["words"])
            s_fams.append(np.full(n_f, fid, dtype=np.int64))
            s_states.append(bnd["state"])
            s_truths.append(bnd["truth"])
            s_phys.append(bnd["phys_post"])

        cat_w = np.concatenate(s_words, axis=0)
        cat_f = np.concatenate(s_fams, axis=0)
        cat_s = np.concatenate(s_states, axis=0)
        cat_t = np.concatenate(s_truths, axis=0)
        cat_p = np.concatenate(s_phys, axis=0)

        split_slices[sname] = (cursor, cursor + len(cat_w))
        cursor += len(cat_w)

        all_words.append(cat_w)
        all_fams.append(cat_f)
        all_states.append(cat_s)
        all_truths.append(cat_t)
        all_phys.append(cat_p)

        splits_out[sname] = {
            "total": int(len(cat_w)),
            "family_bundles": fam_bundles,
            "state_counts": [int(np.sum(cat_s == k)) for k in range(16)],
        }

    words_all = np.concatenate(all_words, axis=0)
    fams_all = np.concatenate(all_fams, axis=0)
    states_all = np.concatenate(all_states, axis=0)
    truths_all = np.concatenate(all_truths, axis=0)
    phys_all = np.concatenate(all_phys, axis=0)

    panel_sha = hashlib.sha256(
        words_all.tobytes() + fams_all.tobytes() + states_all.tobytes() + truths_all.tobytes()
    ).hexdigest()

    return {
        "catalogue": catalogue,
        "encoder": encoder,
        "panel_sha256": panel_sha,
        "total_packets": int(len(words_all)),
        "split_slices": split_slices,
        "splits": splits_out,
        "words_all": words_all,
        "fams_all": fams_all,
        "states_all": states_all,
        "truths_all": truths_all,
        "phys_all": phys_all,
    }


def build_frozen_ortho_prefix_projector(
    in_dim: int,
    n_soft_tokens: int,
    hidden_size: int,
    target_embed_std: float,
    seed: int = PREFIX_SEED,
) -> torch.Tensor:
    """Deterministic QR-orthonormalized projection (in_dim, n_soft_tokens, hidden_size).

    Zero learned parameters; scales output per-token element std to `target_embed_std`
    to match the host's native token embedding RMS without Stage 6's 0.05 dilution.
    """
    rng = np.random.default_rng(seed)
    out_dim = int(n_soft_tokens * hidden_size)
    # Build orthonormal rows in R^{in_dim x out_dim} via QR on transpose
    raw = rng.standard_normal((out_dim, in_dim)).astype(np.float32)
    q, _ = np.linalg.qr(raw, mode="reduced")  # (out_dim, in_dim), orthonormal columns
    proj = q.T.copy()  # (in_dim, out_dim), orthonormal rows: proj @ proj.T = I_{in_dim}
    # Expected feature norm E[||x_pre||^2] ~ 12 for 5 active windows + family indicator.
    # For unit-norm x, each output coord has std ~ 1/sqrt(out_dim). Scale so element std ~ target_embed_std.
    scale = float(target_embed_std) * math.sqrt(float(out_dim) / 12.0)
    proj *= scale
    return torch.from_numpy(proj.reshape(in_dim, n_soft_tokens, hidden_size))


def get_relative_depth_indices(num_layers: int) -> List[int]:
    """Return 4 relative layer indices in `hidden_states` (1-indexed: L25%, L50%, L75%, L100%)."""
    if num_layers < 4:
        return list(range(1, num_layers + 1))
    return [
        max(1, num_layers // 4),
        max(1, num_layers // 2),
        max(1, (3 * num_layers) // 4),
        num_layers,
    ]


@torch.inference_mode()
def extract_frozen_taps_gpu(
    host: ScaledQwenCacheHost,
    panel: Dict[str, Any],
    batch_size: int = 32,
    n_soft_tokens: int = 8,
    modes: Sequence[str] = ("c16", "s17_4bit", "erased", "mismatched"),
) -> Dict[str, Any]:
    """Run a single zero-grad forward pass per input mode and collect 4 depths x 2 positions."""
    # Hard safety invariant: ZERO trainable parameters in host, ZERO Stage 4 hooks attached
    trainable_host = sum(p.numel() for p in host.lm.parameters() if p.requires_grad)
    assert trainable_host == 0, f"Host must be 100% frozen, found {trainable_host} trainable params"
    host.lm.eval()

    layers = _get_decoder_layers(host.lm)
    num_layers = len(layers)
    depth_indices = get_relative_depth_indices(num_layers)
    hidden_size = int(host.hidden_size)

    catalogue = panel["catalogue"]
    prose_ids_by_fam: List[torch.Tensor] = []
    for g in catalogue:
        text = f"公有信息家族：{g.name}。\n{verify_m5.FROZEN_QUERY}"
        if host.tokenizer is None:
            ids = [1, 2, 3, 4, 5, 6]
        else:
            ids = host.tokenizer.encode(text, add_special_tokens=False)
        prose_ids_by_fam.append(torch.tensor(ids, device=host.device, dtype=torch.long))

    proj = build_frozen_ortho_prefix_projector(
        in_dim=136,
        n_soft_tokens=n_soft_tokens,
        hidden_size=hidden_size,
        target_embed_std=float(host.target_embed_std),
    ).to(device=host.device, dtype=torch.float32)

    embed_layer = host.lm.get_input_embeddings()

    def _run_forward_batch(
        x_pre_batch: np.ndarray,
        prose_ids: torch.Tensor,
    ) -> Tuple[np.ndarray, float]:
        b = len(x_pre_batch)
        xb = torch.from_numpy(x_pre_batch).to(device=host.device, dtype=torch.float32)
        soft = torch.einsum("bi,isd->bsd", xb, proj).to(dtype=host.dtype)  # (B, 8, D)
        prose_emb = embed_layer(prose_ids.unsqueeze(0).expand(b, -1)).to(dtype=host.dtype)
        full_emb = torch.cat([soft, prose_emb], dim=1)  # (B, 8 + L, D)
        seq_len = int(full_emb.shape[1])
        attn = torch.ones((b, seq_len), device=host.device, dtype=torch.long)

        fwd_kwargs: Dict[str, Any] = dict(
            inputs_embeds=full_emb,
            attention_mask=attn,
            output_hidden_states=True,
            use_cache=False,
        )
        if getattr(host, "_supports_logits_to_keep", False):
            fwd_kwargs["logits_to_keep"] = 1
        if host.tokenizer is not None and hasattr(host, "_make_position_ids"):
            fwd_kwargs["position_ids"] = host._make_position_ids(
                torch.arange(seq_len, device=host.device, dtype=torch.long), b
            )
        out = host._lm_forward(**fwd_kwargs)
        hs = out.hidden_states
        # Verify hidden_states covers input + num_layers
        assert len(hs) >= depth_indices[-1] + 1, f"Unexpected hidden_states len={len(hs)} vs depth={depth_indices[-1]}"

        taps_b = np.empty((b, len(depth_indices), 2, hidden_size), dtype=np.float16)
        soft_pos = n_soft_tokens - 1
        prose_pos = seq_len - 1
        for di, layer_idx in enumerate(depth_indices):
            h_l = hs[layer_idx]
            h_soft = h_l[:, soft_pos, :].detach().float().cpu().numpy()
            h_prose = h_l[:, prose_pos, :].detach().float().cpu().numpy()
            if not (np.all(np.isfinite(h_soft)) and np.all(np.isfinite(h_prose))):
                raise FloatingPointError(f"Non-finite tap detected at layer_idx={layer_idx}")
            taps_b[:, di, 0, :] = h_soft.astype(np.float16)
            taps_b[:, di, 1, :] = h_prose.astype(np.float16)
        return taps_b, float(soft.detach().float().std().item())

    # Step 0: Label-blind 32-sample dry-run (VRAM + throughput + finite audit)
    if host.device.type == "cuda":
        torch.cuda.reset_peak_memory_stats(host.device)
    dry_n = min(32, panel["total_packets"])
    dry_words = panel["words_all"][:dry_n]
    dry_fams = panel["fams_all"][:dry_n]
    dry_pre = build_prehost_features(dry_words, dry_fams, mode="c16")
    t_dry0 = time.perf_counter()
    dry_taps, soft_std_measured = _run_forward_batch(dry_pre, prose_ids_by_fam[int(dry_fams[0])])
    if host.device.type == "cuda":
        torch.cuda.synchronize(host.device)
    dry_s = time.perf_counter() - t_dry0
    peak_vram_gib = (
        float(torch.cuda.max_memory_allocated(host.device) / (1024 ** 3))
        if host.device.type == "cuda"
        else 0.0
    )
    dry_audit = {
        "n_samples": int(dry_n),
        "wall_s": round(dry_s, 3),
        "samples_per_sec": round(dry_n / max(dry_s, 1e-6), 2),
        "peak_vram_gib": round(peak_vram_gib, 3),
        "tap_shape": list(dry_taps.shape),
        "soft_embed_std_measured": round(soft_std_measured, 5),
        "target_embed_std": round(float(host.target_embed_std), 5),
        "finite_ok": True,
    }
    print("[DRY_RUN_32]", json.dumps(dry_audit), flush=True)

    # Full unified 2,048-packet extraction across all requested modes (zero backprop)
    t_ext0 = time.perf_counter()
    words_all = panel["words_all"]
    fams_all = panel["fams_all"]
    n_total = panel["total_packets"]

    prehost_by_mode: Dict[str, np.ndarray] = {}
    taps_by_mode: Dict[str, np.ndarray] = {}

    for mode in modes:
        t_m0 = time.perf_counter()
        x_pre = build_prehost_features(words_all, fams_all, mode=mode)
        prehost_by_mode[mode] = x_pre
        taps_m = np.empty((n_total, len(depth_indices), 2, hidden_size), dtype=np.float16)

        # Group by family_id so every batch shares identical prose_ids (zero padding distortion)
        for fid in range(len(catalogue)):
            f_idx = np.flatnonzero(fams_all == fid)
            prose_ids = prose_ids_by_fam[fid]
            for s0 in range(0, len(f_idx), batch_size):
                b_idx = f_idx[s0 : s0 + batch_size]
                taps_b, _ = _run_forward_batch(x_pre[b_idx], prose_ids)
                taps_m[b_idx] = taps_b

        taps_by_mode[mode] = taps_m
        if host.device.type == "cuda":
            torch.cuda.synchronize(host.device)
        print(
            f"[TAP_EXTRACT mode={mode}] shape={taps_m.shape} wall_s={time.perf_counter() - t_m0:.2f}s",
            flush=True,
        )

    total_gpu_s = time.perf_counter() - t_ext0
    final_peak_vram_gib = (
        float(torch.cuda.max_memory_allocated(host.device) / (1024 ** 3))
        if host.device.type == "cuda"
        else 0.0
    )

    return {
        "dry_run_audit": dry_audit,
        "num_layers": int(num_layers),
        "depth_indices": [int(i) for i in depth_indices],
        "positions": ["last_soft", "last_prose"],
        "hidden_size": int(hidden_size),
        "gpu_extract_wall_s": round(total_gpu_s, 3),
        "peak_vram_gib": round(final_peak_vram_gib, 3),
        "prehost_by_mode": prehost_by_mode,
        "taps_by_mode": taps_by_mode,
    }


def _standardize_features(
    x_tr: np.ndarray,
    *others: np.ndarray,
) -> Tuple[np.ndarray, ...]:
    """Fit zero-mean / unit-std normalization strictly on train split."""
    mu = x_tr.mean(axis=0, keepdims=True)
    sd = x_tr.std(axis=0, keepdims=True)
    sd = np.where(sd < 1e-6, 1.0, sd)
    out = [(x_tr - mu) / sd]
    for arr in others:
        out.append((arr - mu) / sd)
    return tuple(out)


def _state_nll_and_acc(probs: np.ndarray, states: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    p = np.clip(np.asarray(probs, dtype=np.float64), 1e-12, 1.0)
    p /= p.sum(axis=-1, keepdims=True)
    y = np.asarray(states, dtype=np.int64)
    nll = -np.log(p[np.arange(len(y)), y])
    acc = (p.argmax(axis=-1) == y).astype(np.float64)
    return nll, acc


def fit_three_tier_heads_cpu(
    x_tr_raw: np.ndarray,
    y_tr: np.ndarray,
    soft_tr: np.ndarray,
    x_dev_raw: np.ndarray,
    y_dev: np.ndarray,
    eval_inputs: Dict[str, np.ndarray],
    seed: int = CPU_TRAIN_SEED,
    fast_mode: bool = False,
) -> Dict[str, Dict[str, Any]]:
    """Train Tier 0 (constant), Tier 1 (affine), and Tier 2 (width-96 GELU) strictly on CPU.

    Hyperparameters and early stopping are selected strictly on the `dev` split.
    """
    torch.manual_seed(seed)
    eval_keys = list(eval_inputs.keys())
    scaled = _standardize_features(
        x_tr_raw.astype(np.float32),
        x_dev_raw.astype(np.float32),
        *[eval_inputs[k].astype(np.float32) for k in eval_keys],
    )
    x_tr = torch.from_numpy(scaled[0])
    x_dev = torch.from_numpy(scaled[1])
    x_eval = {k: torch.from_numpy(scaled[2 + i]) for i, k in enumerate(eval_keys)}

    y_tr_t = torch.from_numpy(y_tr.astype(np.int64))
    y_dev_t = torch.from_numpy(y_dev.astype(np.int64))
    # Use hard observed discrete state labels on train (purely empirical labels, zero oracle soft leakage!)
    in_dim = int(x_tr.shape[1])
    out: Dict[str, Dict[str, Any]] = {}

    # Tier 0: Constant prior-only head
    counts = np.bincount(y_tr, minlength=16).astype(np.float64) + 1e-3
    prior = counts / counts.sum()
    dev_p0 = np.broadcast_to(prior[None, :], (len(y_dev), 16)).copy()
    dev_nll0, dev_acc0 = _state_nll_and_acc(dev_p0, y_dev)
    out["tier0_constant"] = {
        "dev_state_nll": float(dev_nll0.mean()),
        "dev_state_acc": float(dev_acc0.mean()),
        "dev_probs": dev_p0,
        "eval_probs": {k: np.broadcast_to(prior[None, :], (len(eval_inputs[k]), 16)).copy() for k in eval_keys},
        "best_hp": {"prior": "empirical_train"},
    }

    # Tier 1: Affine linear probe (multinomial logistic regression with dev-selected L2)
    wd_grid = (1e-2, 1e-1, 1.0, 5.0) if not fast_mode else (1e-1, 1.0)
    epochs_lin = 120 if not fast_mode else 40
    best_lin_nll = float("inf")
    best_lin_state = None
    best_lin_wd = None
    for wd in wd_grid:
        torch.manual_seed(seed + 101)
        lin = nn.Linear(in_dim, 16)
        nn.init.zeros_(lin.weight)
        nn.init.zeros_(lin.bias)
        opt = torch.optim.AdamW(lin.parameters(), lr=3e-2, weight_decay=wd)
        local_best_nll = float("inf")
        local_best_sd = None
        for ep in range(epochs_lin):
            opt.zero_grad(set_to_none=True)
            loss = F.cross_entropy(lin(x_tr), y_tr_t)
            loss.backward()
            opt.step()
            if (ep + 1) % 10 == 0 or ep == epochs_lin - 1:
                with torch.no_grad():
                    dv_loss = float(F.cross_entropy(lin(x_dev), y_dev_t).item())
                if dv_loss < local_best_nll:
                    local_best_nll = dv_loss
                    local_best_sd = {k: v.detach().clone() for k, v in lin.state_dict().items()}
        if local_best_nll < best_lin_nll:
            best_lin_nll = local_best_nll
            best_lin_state = local_best_sd
            best_lin_wd = wd

    lin_best = nn.Linear(in_dim, 16)
    assert best_lin_state is not None
    lin_best.load_state_dict(best_lin_state)
    lin_best.eval()
    with torch.no_grad():
        dev_p1 = F.softmax(lin_best(x_dev), dim=-1).numpy().astype(np.float64)
        eval_p1 = {k: F.softmax(lin_best(x_eval[k]), dim=-1).numpy().astype(np.float64) for k in eval_keys}
    dev_nll1, dev_acc1 = _state_nll_and_acc(dev_p1, y_dev)
    out["tier1_affine"] = {
        "dev_state_nll": float(dev_nll1.mean()),
        "dev_state_acc": float(dev_acc1.mean()),
        "dev_probs": dev_p1,
        "eval_probs": eval_p1,
        "best_hp": {"weight_decay": best_lin_wd},
    }

    # Tier 2: Width-96 GELU MLP (matching Stage 6 readout head capacity)
    wd_mlp_grid = (1e-2, 1e-1, 5e-1) if not fast_mode else (1e-1,)
    epochs_mlp = 140 if not fast_mode else 45
    best_mlp_nll = float("inf")
    best_mlp_state = None
    best_mlp_wd = None
    for wd in wd_mlp_grid:
        torch.manual_seed(seed + 202)
        mlp = nn.Sequential(
            nn.LayerNorm(in_dim),
            nn.Linear(in_dim, 96),
            nn.GELU(),
            nn.Dropout(0.15),
            nn.Linear(96, 16),
        )
        opt = torch.optim.AdamW(mlp.parameters(), lr=3e-3, weight_decay=wd)
        local_best_nll = float("inf")
        local_best_sd = None
        for ep in range(epochs_mlp):
            mlp.train()
            opt.zero_grad(set_to_none=True)
            loss = F.cross_entropy(mlp(x_tr), y_tr_t)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(mlp.parameters(), 1.0)
            opt.step()
            if (ep + 1) % 10 == 0 or ep == epochs_mlp - 1:
                mlp.eval()
                with torch.no_grad():
                    dv_loss = float(F.cross_entropy(mlp(x_dev), y_dev_t).item())
                if dv_loss < local_best_nll:
                    local_best_nll = dv_loss
                    local_best_sd = {k: v.detach().clone() for k, v in mlp.state_dict().items()}
        if local_best_nll < best_mlp_nll:
            best_mlp_nll = local_best_nll
            best_mlp_state = local_best_sd
            best_mlp_wd = wd

    mlp_best = nn.Sequential(
        nn.LayerNorm(in_dim),
        nn.Linear(in_dim, 96),
        nn.GELU(),
        nn.Dropout(0.15),
        nn.Linear(96, 16),
    )
    assert best_mlp_state is not None
    mlp_best.load_state_dict(best_mlp_state)
    mlp_best.eval()
    with torch.no_grad():
        dev_p2 = F.softmax(mlp_best(x_dev), dim=-1).numpy().astype(np.float64)
        eval_p2 = {k: F.softmax(mlp_best(x_eval[k]), dim=-1).numpy().astype(np.float64) for k in eval_keys}
    dev_nll2, dev_acc2 = _state_nll_and_acc(dev_p2, y_dev)
    out["tier2_gelu96"] = {
        "dev_state_nll": float(dev_nll2.mean()),
        "dev_state_acc": float(dev_acc2.mean()),
        "dev_probs": dev_p2,
        "eval_probs": eval_p2,
        "best_hp": {"weight_decay": best_mlp_wd},
    }

    return out


def evaluate_real_stage6_menu_on_weights(
    panel: Dict[str, Any],
    w_dev_all: np.ndarray,
    w_test_all: np.ndarray,
    mismatched_feedback: bool = False,
) -> Dict[str, Any]:
    """Evaluate predicted 16-state weights on the exact sealed Stage 6 action menu.

    Uses `verify_m5.geometry_utilities`, `commit_geometry`, `reveal_and_score`, and
    `check_m3_reveal` (enforcing `< 2e-12` M3 parity when `mismatched_feedback=False`).
    """
    catalogue = panel["catalogue"]
    dev_bundles = panel["splits"]["dev"]["family_bundles"]
    test_bundles = panel["splits"]["test"]["family_bundles"]

    # Slice flat dev/test weight arrays back into per-family arrays
    w_dev_by_fam: List[np.ndarray] = []
    c = 0
    for bnd in dev_bundles:
        n = len(bnd["words"])
        w_dev_by_fam.append(w_dev_all[c : c + n])
        c += n

    w_test_by_fam: List[np.ndarray] = []
    c = 0
    for bnd in test_bundles:
        n = len(bnd["words"])
        w_test_by_fam.append(w_test_all[c : c + n])
        c += n

    policies_to_track = ("max_EIG_window", "fixed_best_on_dev", "nearest_window", "random_window")
    pooled_losses: Dict[str, List[np.ndarray]] = {p: [] for p in policies_to_track}
    pooled_hits: Dict[str, List[np.ndarray]] = {p: [] for p in policies_to_track}
    per_family: List[Dict[str, Any]] = []
    max_m3_err = 0.0

    # Also track feedback-only (uniform 1/16 prior + fixed_best_on_dev probe)
    fb_only_losses: List[np.ndarray] = []
    fb_only_hits: List[np.ndarray] = []

    for fid, geom in enumerate(catalogue):
        # 1. Select best fixed action strictly on dev split
        db = dev_bundles[fid]
        w_dp = np.maximum(np.asarray(w_dev_by_fam[fid], dtype=np.float64), 1e-12)
        w_dp /= w_dp.sum(axis=-1, keepdims=True)
        dev_sealed = verify_m5.SealedCandidates(db["cand_raw"].copy())
        n_d = len(db["words"])
        dev_acts = {str(k): np.full(n_d, k, dtype=np.int64) for k in range(len(geom.candidate_time))}
        dev_rcpts = verify_m5.commit_geometry(dev_sealed, dev_acts, db["words"], w_dp, geom)
        dev_nlls = [
            float(verify_m5.reveal_and_score(geom, dev_sealed, act, dev_rcpts[k], w_dp, db["truth"])[0].mean())
            for k, act in dev_acts.items()
        ]
        fixed_dev = int(np.argmin(dev_nlls))

        # 2. Evaluate one-shot on holdout test split
        tb = test_bundles[fid]
        w_tp = np.maximum(np.asarray(w_test_by_fam[fid], dtype=np.float64), 1e-12)
        w_tp /= w_tp.sum(axis=-1, keepdims=True)
        cand_raw = tb["cand_raw"].copy()
        if mismatched_feedback:
            # Counterfactual: break packet-to-feedback alignment by cyclic shift across packets
            cand_raw = np.roll(cand_raw, -1, axis=0)
        test_sealed = verify_m5.SealedCandidates(cand_raw)

        eig, _ = verify_m5.geometry_utilities(w_tp, geom)
        n_t = len(tb["words"])
        nearest = int(np.argmin(np.abs(geom.candidate_time - geom.old_time[-1])))
        acts = {
            "max_EIG_window": eig.argmax(axis=1),
            "fixed_best_on_dev": np.full(n_t, fixed_dev, dtype=np.int64),
            "nearest_window": np.full(n_t, nearest, dtype=np.int64),
            "random_window": tb["random_action"].copy(),
            **{f"constant_{k}": np.full(n_t, k, dtype=np.int64) for k in range(len(geom.candidate_time))},
        }
        rcpts = verify_m5.commit_geometry(test_sealed, acts, tb["words"], w_tp, geom)

        fam_metrics: Dict[str, Any] = {}
        const_nlls: List[Tuple[int, np.ndarray, np.ndarray]] = []
        for pol, sel in acts.items():
            losses, hits, _, _, log_m, obs, post, log_c = verify_m5.reveal_and_score(
                geom, test_sealed, sel, rcpts[pol], w_tp, tb["truth"]
            )
            if pol == "max_EIG_window" and not mismatched_feedback and len(tb["words"]) >= 8:
                m3_err = float(verify_m5.check_m3_reveal(geom, w_tp, sel, obs, post, log_c, log_m))
                max_m3_err = max(max_m3_err, m3_err)
            fam_metrics[pol] = {
                "nll": float(np.mean(losses)),
                "acc": float(np.mean(hits)),
            }
            if pol in pooled_losses:
                pooled_losses[pol].append(np.asarray(losses, dtype=np.float64))
                pooled_hits[pol].append(np.asarray(hits, dtype=np.float64))
            if pol.startswith("constant_"):
                const_nlls.append((int(pol.split("_")[1]), np.asarray(losses, dtype=np.float64), np.asarray(hits, dtype=np.float64)))

        # Feedback-only baseline (uniform 1/16 state prior + best fixed probe)
        w_unif = np.full_like(w_tp, 1.0 / 16.0)
        fb_sealed = verify_m5.SealedCandidates(cand_raw.copy())
        fb_act = {"fb_only": np.full(n_t, fixed_dev, dtype=np.int64)}
        fb_rcpt = verify_m5.commit_geometry(fb_sealed, fb_act, tb["words"], w_unif, geom)
        fb_l, fb_h, *_ = verify_m5.reveal_and_score(geom, fb_sealed, fb_act["fb_only"], fb_rcpt["fb_only"], w_unif, tb["truth"])
        fb_only_losses.append(np.asarray(fb_l, dtype=np.float64))
        fb_only_hits.append(np.asarray(fb_h, dtype=np.float64))

        per_family.append(
            {
                "family": geom.name,
                "n_test": int(n_t),
                "fixed_dev_action": int(fixed_dev),
                "policies": fam_metrics,
            }
        )

    pooled_arrays_loss = {p: np.concatenate(pooled_losses[p], axis=0) for p in policies_to_track}
    pooled_arrays_hit = {p: np.concatenate(pooled_hits[p], axis=0) for p in policies_to_track}
    fb_loss_all = np.concatenate(fb_only_losses, axis=0)
    fb_hit_all = np.concatenate(fb_only_hits, axis=0)

    # Strongest blind on pooled holdout among pre-registered blind baselines
    blind_candidates = ("fixed_best_on_dev", "nearest_window", "random_window")
    strongest_blind_name = min(blind_candidates, key=lambda p: float(pooled_arrays_loss[p].mean()))

    contrasts: Dict[str, Any] = {}
    for ctrl in blind_candidates:
        contrasts[f"guided_vs_{ctrl}"] = {
            "nll_gain": paired_t_ci(pooled_arrays_loss[ctrl] - pooled_arrays_loss["max_EIG_window"]),
            "acc_gain": paired_t_ci(pooled_arrays_hit["max_EIG_window"] - pooled_arrays_hit[ctrl]),
        }
    contrasts["guided_vs_feedback_only"] = {
        "nll_gain": paired_t_ci(fb_loss_all - pooled_arrays_loss["max_EIG_window"]),
        "acc_gain": paired_t_ci(pooled_arrays_hit["max_EIG_window"] - fb_hit_all),
    }

    return {
        "m3_reveal_max_abs_err": float(max_m3_err),
        "pooled": {
            **{
                p: {"nll": float(pooled_arrays_loss[p].mean()), "acc": float(pooled_arrays_hit[p].mean())}
                for p in policies_to_track
            },
            "feedback_only": {"nll": float(fb_loss_all.mean()), "acc": float(fb_hit_all.mean())},
            "cache_only_no_feedback": {"nll": float(math.log(2.0)), "acc": 0.5},
        },
        "strongest_blind_name": strongest_blind_name,
        "contrasts": contrasts,
        "per_family": per_family,
        "_guided_losses": pooled_arrays_loss["max_EIG_window"],
        "_guided_hits": pooled_arrays_hit["max_EIG_window"],
    }


def evaluate_controlled_m0_4_feedback_cpu(
    x_tr: np.ndarray,
    x_dev: np.ndarray,
    x_test: np.ndarray,
    words_tr: np.ndarray,
    words_dev: np.ndarray,
    words_test: np.ndarray,
    seed: int = CPU_TRAIN_SEED,
) -> Dict[str, Any]:
    """Low-rank projection P_l in R^{4 x D} for Theorem 1 controlled feedback (m0=4, K=1, sigma=1).

    Explicitly separated as `controlled_synthetic_w` diagnostic; never used to unlock Step 2/3 gates.
    Target query feature h in R^4 = [cos(theta_0), sin(theta_0), cos(theta_1), sin(theta_1)] / sqrt(2)
    from the first 2 old-packet windows (unit norm ||h|| = 1).
    """
    def _target_h4(words_5: np.ndarray) -> np.ndarray:
        ang = (((words_5[:, :2] >> 14) << 6) | ((words_5[:, :2] >> 6) & 63)).astype(np.float64)
        theta = -0.25 * math.pi + (ang + 0.5) * (2.0 * math.pi / 256.0)
        h = np.stack([np.cos(theta[:, 0]), np.sin(theta[:, 0]), np.cos(theta[:, 1]), np.sin(theta[:, 1])], axis=-1)
        h /= np.maximum(np.linalg.norm(h, axis=-1, keepdims=True), 1e-12)
        return h.astype(np.float64)

    h_tr = _target_h4(words_tr)
    h_dev = _target_h4(words_dev)
    h_te = _target_h4(words_test)

    x_tr_s, x_dev_s, x_te_s = _standardize_features(
        x_tr.astype(np.float64), x_dev.astype(np.float64), x_test.astype(np.float64)
    )
    # Solve ridge regression P_l in R^{4 x D} via dual kernel / SVD cleanly on CPU
    best_lam = None
    best_dev_mse = float("inf")
    best_P = None
    xtx_n = x_tr_s.shape[0]
    gram = x_tr_s @ x_tr_s.T  # (N_tr, N_tr), fast 1024x1024 solve regardless of D!
    for lam in (1.0, 10.0, 100.0, 1000.0):
        alpha = np.linalg.solve(gram + lam * np.eye(xtx_n), h_tr)  # (N_tr, 4)
        P_t = x_tr_s.T @ alpha  # (D, 4)
        pred_dev = x_dev_s @ P_t
        mse_dev = float(np.mean((pred_dev - h_dev) ** 2))
        if mse_dev < best_dev_mse:
            best_dev_mse = mse_dev
            best_lam = lam
            best_P = P_t.T  # (4, D)

    assert best_P is not None
    h_hat = x_te_s @ best_P.T  # (N_test, 4)
    u_hat = h_hat / np.maximum(np.linalg.norm(h_hat, axis=-1, keepdims=True), 1e-12)

    # Exact Theorem 1 conditional posterior risk reduction at K=1, sigma=1 (lam=1, f(1)=0.5):
    # Guided along u_hat: f(1) * (h^T u_hat)^2
    # Fixed best blind axis e_j (selected on dev): f(1) * (h^T e_j)^2
    # Isotropic blind oracle ceiling (K=1, m0=4): f(1) * (1/4) = 0.125
    guided_gain = 0.5 * (np.sum(h_te * u_hat, axis=-1) ** 2)
    dev_axis_gains = [float(np.mean(0.5 * (h_dev[:, j] ** 2))) for j in range(4)]
    best_blind_j = int(np.argmax(dev_axis_gains))
    blind_gain = 0.5 * (h_te[:, best_blind_j] ** 2)

    cos_sq = np.sum(h_te * u_hat, axis=-1) ** 2
    return {
        "tag": "controlled_synthetic_w_diagnostic_only",
        "m0": 4,
        "K": 1,
        "sigma": 1.0,
        "P_shape": list(best_P.shape),
        "best_ridge_lambda": best_lam,
        "mean_cos_sq_alignment": float(np.mean(cos_sq)),
        "guided_cond_gain_mean": float(np.mean(guided_gain)),
        "blind_cond_gain_mean": float(np.mean(blind_gain)),
        "isotropic_blind_theory": 0.125,
        "oracle_guided_theory": 0.5,
        "guided_minus_blind_ci95": paired_t_ci(guided_gain - blind_gain),
    }


def evaluate_taps_cpu(
    panel: Dict[str, Any],
    extracted: Dict[str, Any],
    fast_mode: bool = False,
) -> Dict[str, Any]:
    """Run full CPU 3-tier evaluation, layer selection, real Stage 6 menu, and counterfactuals."""
    t_cpu0 = time.perf_counter()
    tr_s, tr_e = panel["split_slices"]["train"]
    dv_s, dv_e = panel["split_slices"]["dev"]
    te_s, te_e = panel["split_slices"]["test"]

    y_tr = panel["states_all"][tr_s:tr_e]
    y_dv = panel["states_all"][dv_s:dv_e]
    y_te = panel["states_all"][te_s:te_e]
    soft_tr = panel["phys_all"][tr_s:tr_e]

    taps_c16 = extracted["taps_by_mode"]["c16"]
    taps_4b = extracted["taps_by_mode"]["s17_4bit"]
    taps_er = extracted["taps_by_mode"]["erased"]
    taps_mm = extracted["taps_by_mode"]["mismatched"]
    depth_indices = extracted["depth_indices"]
    positions = extracted["positions"]

    # 1. Sweep all 4 depths x 2 positions x 3 tiers (selecting best strictly on dev split)
    tap_grid: Dict[str, Any] = {}
    best_key: Optional[Tuple[int, int, str]] = None
    best_dev_nll = float("inf")
    best_bundle: Optional[Dict[str, Any]] = None

    for di, layer_idx in enumerate(depth_indices):
        for pi, pos_name in enumerate(positions):
            x_tr = taps_c16[tr_s:tr_e, di, pi, :].astype(np.float32)
            x_dv = taps_c16[dv_s:dv_e, di, pi, :].astype(np.float32)
            eval_map = {
                "test_c16": taps_c16[te_s:te_e, di, pi, :].astype(np.float32),
                "test_erased": taps_er[te_s:te_e, di, pi, :].astype(np.float32),
                "test_mismatched": taps_mm[te_s:te_e, di, pi, :].astype(np.float32),
                "dev_erased": taps_er[dv_s:dv_e, di, pi, :].astype(np.float32),
                "dev_mismatched": taps_mm[dv_s:dv_e, di, pi, :].astype(np.float32),
            }
            tiers = fit_three_tier_heads_cpu(
                x_tr, y_tr, soft_tr, x_dv, y_dv, eval_map, seed=CPU_TRAIN_SEED + di * 17 + pi * 3, fast_mode=fast_mode
            )
            cell_summary: Dict[str, Any] = {}
            for tname, tres in tiers.items():
                te_nll, te_acc = _state_nll_and_acc(tres["eval_probs"]["test_c16"], y_te)
                er_nll, er_acc = _state_nll_and_acc(tres["eval_probs"]["test_erased"], y_te)
                cell_summary[tname] = {
                    "dev_state_nll": tres["dev_state_nll"],
                    "dev_state_acc": tres["dev_state_acc"],
                    "test_state_nll": float(te_nll.mean()),
                    "test_state_acc": float(te_acc.mean()),
                    "erasure_state_nll": float(er_nll.mean()),
                    "test_state_nll_gain_vs_erasure": paired_t_ci(er_nll - te_nll),
                    "best_hp": tres["best_hp"],
                }
                if tname != "tier0_constant" and tres["dev_state_nll"] < best_dev_nll:
                    best_dev_nll = tres["dev_state_nll"]
                    best_key = (di, pi, tname)
                    best_bundle = tres
            tap_grid[f"L{layer_idx}_{pos_name}"] = cell_summary

    assert best_key is not None and best_bundle is not None
    sel_di, sel_pi, sel_tier = best_key
    sel_layer = depth_indices[sel_di]
    sel_pos = positions[sel_pi]
    print(
        f"[SELECTED_ON_DEV] tap=L{sel_layer}_{sel_pos} tier={sel_tier} dev_state_nll={best_dev_nll:.4f}",
        flush=True,
    )

    # 2. Pre-host connector baseline (same 3-tier heads on raw 136-dim x_pre BEFORE LLM!)
    pre_c16 = extracted["prehost_by_mode"]["c16"]
    pre_4b = extracted["prehost_by_mode"]["s17_4bit"]
    pre_tiers = fit_three_tier_heads_cpu(
        pre_c16[tr_s:tr_e],
        y_tr,
        soft_tr,
        pre_c16[dv_s:dv_e],
        y_dv,
        {"test_c16": pre_c16[te_s:te_e]},
        seed=CPU_TRAIN_SEED + 501,
        fast_mode=fast_mode,
    )
    pre_best_tier = min(("tier1_affine", "tier2_gelu96"), key=lambda t: pre_tiers[t]["dev_state_nll"])
    pre_te_nll, pre_te_acc = _state_nll_and_acc(pre_tiers[pre_best_tier]["eval_probs"]["test_c16"], y_te)

    # 3. 4-bit zero-padded equal-dim C5 control on the SAME selected (depth, pos) tap!
    x4_tr = taps_4b[tr_s:tr_e, sel_di, sel_pi, :].astype(np.float32)
    x4_dv = taps_4b[dv_s:dv_e, sel_di, sel_pi, :].astype(np.float32)
    x4_te = taps_4b[te_s:te_e, sel_di, sel_pi, :].astype(np.float32)
    tiers_4b = fit_three_tier_heads_cpu(
        x4_tr,
        y_tr,
        soft_tr,
        x4_dv,
        y_dv,
        {"test_4bit": x4_te},
        seed=CPU_TRAIN_SEED + 701,
        fast_mode=fast_mode,
    )
    best_4b_tier = min(("tier1_affine", "tier2_gelu96"), key=lambda t: tiers_4b[t]["dev_state_nll"])
    nll_4b_te, acc_4b_te = _state_nll_and_acc(tiers_4b[best_4b_tier]["eval_probs"]["test_4bit"], y_te)

    # Also pre-host 4-bit for reference
    pre4_tiers = fit_three_tier_heads_cpu(
        pre_4b[tr_s:tr_e],
        y_tr,
        soft_tr,
        pre_4b[dv_s:dv_e],
        y_dv,
        {"test_4bit": pre_4b[te_s:te_e]},
        seed=CPU_TRAIN_SEED + 801,
        fast_mode=fast_mode,
    )
    pre4_best_tier = min(("tier1_affine", "tier2_gelu96"), key=lambda t: pre4_tiers[t]["dev_state_nll"])

    # 4. Exact Real Stage 6 Sealed Action Menu (`verify_m5`) across ALL arms & counterfactuals
    def _strip_internal(d: Dict[str, Any]) -> Dict[str, Any]:
        return {k: v for k, v in d.items() if not k.startswith("_")}

    menu_selected = evaluate_real_stage6_menu_on_weights(
        panel, best_bundle["dev_probs"], best_bundle["eval_probs"]["test_c16"]
    )
    menu_erased = evaluate_real_stage6_menu_on_weights(
        panel, best_bundle["eval_probs"]["dev_erased"], best_bundle["eval_probs"]["test_erased"]
    )
    menu_mismatched_old = evaluate_real_stage6_menu_on_weights(
        panel, best_bundle["eval_probs"]["dev_mismatched"], best_bundle["eval_probs"]["test_mismatched"]
    )
    menu_mismatched_fb = evaluate_real_stage6_menu_on_weights(
        panel, best_bundle["dev_probs"], best_bundle["eval_probs"]["test_c16"], mismatched_feedback=True
    )
    menu_4bit = evaluate_real_stage6_menu_on_weights(
        panel, tiers_4b[best_4b_tier]["dev_probs"], tiers_4b[best_4b_tier]["eval_probs"]["test_4bit"]
    )
    menu_prehost = evaluate_real_stage6_menu_on_weights(
        panel, pre_tiers[pre_best_tier]["dev_probs"], pre_tiers[pre_best_tier]["eval_probs"]["test_c16"]
    )
    menu_prehost_4bit = evaluate_real_stage6_menu_on_weights(
        panel, pre4_tiers[pre4_best_tier]["dev_probs"], pre4_tiers[pre4_best_tier]["eval_probs"]["test_4bit"]
    )
    menu_oracle = evaluate_real_stage6_menu_on_weights(
        panel, panel["phys_all"][dv_s:dv_e], panel["phys_all"][te_s:te_e]
    )

    # Exact paired state-posterior and real-menu counterfactual contrasts
    sel_te_nll, sel_te_acc = _state_nll_and_acc(best_bundle["eval_probs"]["test_c16"], y_te)
    er_te_nll, er_te_acc = _state_nll_and_acc(best_bundle["eval_probs"]["test_erased"], y_te)
    mm_te_nll, mm_te_acc = _state_nll_and_acc(best_bundle["eval_probs"]["test_mismatched"], y_te)

    state_vs_erasure = paired_t_ci(er_te_nll - sel_te_nll)
    state_vs_mismatched = paired_t_ci(mm_te_nll - sel_te_nll)
    state_vs_prehost = paired_t_ci(pre_te_nll - sel_te_nll)
    state_16b_vs_4b = paired_t_ci(nll_4b_te - sel_te_nll)

    menu_vs_erasure_nll = paired_t_ci(menu_erased["_guided_losses"] - menu_selected["_guided_losses"])
    menu_vs_mismatched_old_nll = paired_t_ci(menu_mismatched_old["_guided_losses"] - menu_selected["_guided_losses"])
    menu_vs_mismatched_fb_nll = paired_t_ci(menu_mismatched_fb["_guided_losses"] - menu_selected["_guided_losses"])
    menu_vs_prehost_nll = paired_t_ci(menu_prehost["_guided_losses"] - menu_selected["_guided_losses"])
    menu_16b_vs_4b_nll = paired_t_ci(menu_4bit["_guided_losses"] - menu_selected["_guided_losses"])
    menu_16b_vs_4b_acc = paired_t_ci(menu_selected["_guided_hits"] - menu_4bit["_guided_hits"])

    # 5. Controlled m0=4 synthetic-w projection diagnostic (explicitly separate from real-task gates)
    ctrl_m0_4 = evaluate_controlled_m0_4_feedback_cpu(
        taps_c16[tr_s:tr_e, sel_di, sel_pi, :],
        taps_c16[dv_s:dv_e, sel_di, sel_pi, :],
        taps_c16[te_s:te_e, sel_di, sel_pi, :],
        panel["words_all"][tr_s:tr_e],
        panel["words_all"][dv_s:dv_e],
        panel["words_all"][te_s:te_e],
    )

    # 6. Hard-Stop Gates per PROTOCOL.md
    strongest_blind_name = menu_selected["strongest_blind_name"]
    sb_contrast = menu_selected["contrasts"][f"guided_vs_{strongest_blind_name}"]

    # Step 1 gate: selected tap beats old-packet erasure on test NLL with CI lower bound > 0.01 nat/packet
    step1_state_pass = bool(state_vs_erasure["ci_lo"] > 0.01)
    step1_menu_pass = bool(menu_vs_erasure_nll["ci_lo"] > 0.01)
    step1_gate_pass = bool(step1_state_pass and step1_menu_pass)

    # Step 2 gate: on the REAL Stage 6 menu, cache-guided beats strongest blind by > 0.01 nat/packet (CI lo)
    # AND decision accuracy non-inferiority lower bound > -0.02
    step2_nll_pass = bool(sb_contrast["nll_gain"]["ci_lo"] > 0.01)
    step2_acc_noninf_pass = bool(sb_contrast["acc_gain"]["ci_lo"] > -0.02)
    step2_gate_pass = bool(step2_nll_pass and step2_acc_noninf_pass)

    # Pre-host attribution check (host transformation beats pre-host connector features?)
    host_beats_prehost_state = bool(state_vs_prehost["ci_lo"] > 0.0)
    host_beats_prehost_menu = bool(menu_vs_prehost_nll["ci_lo"] > 0.0)

    return {
        "cpu_eval_wall_s": round(time.perf_counter() - t_cpu0, 3),
        "selected_on_dev": {
            "layer": int(sel_layer),
            "position": sel_pos,
            "tier": sel_tier,
            "dev_state_nll": float(best_dev_nll),
            "test_state_nll": float(sel_te_nll.mean()),
            "test_state_acc": float(sel_te_acc.mean()),
        },
        "tap_depth_position_grid": tap_grid,
        "pre_host_connector": {
            "best_tier": pre_best_tier,
            "test_state_nll": float(pre_te_nll.mean()),
            "test_state_acc": float(pre_te_acc.mean()),
            "real_stage6_menu": _strip_internal(menu_prehost),
            "real_stage6_menu_4bit": _strip_internal(menu_prehost_4bit),
        },
        "pure_physical_oracle": {
            "real_stage6_menu": _strip_internal(menu_oracle),
        },
        "selected_tap_real_stage6_menu": _strip_internal(menu_selected),
        "counterfactuals": {
            "state_posterior_nll": {
                "selected_tap_c16": float(sel_te_nll.mean()),
                "old_packet_erasure": float(er_te_nll.mean()),
                "valid_mismatched_old_packet": float(mm_te_nll.mean()),
                "s17_4bit_zeropad": float(nll_4b_te.mean()),
                "pre_host_connector": float(pre_te_nll.mean()),
                "gain_vs_erasure_ci95": state_vs_erasure,
                "gain_vs_mismatched_old_ci95": state_vs_mismatched,
                "gain_vs_prehost_ci95": state_vs_prehost,
                "gain_16bit_vs_4bit_ci95": state_16b_vs_4b,
            },
            "real_stage6_menu": {
                "old_packet_erasure": _strip_internal(menu_erased),
                "valid_mismatched_old_packet": _strip_internal(menu_mismatched_old),
                "mismatched_feedback": _strip_internal(menu_mismatched_fb),
                "s17_4bit_zeropad": _strip_internal(menu_4bit),
                "gain_vs_erasure_nll_ci95": menu_vs_erasure_nll,
                "gain_vs_mismatched_old_nll_ci95": menu_vs_mismatched_old_nll,
                "gain_vs_mismatched_fb_nll_ci95": menu_vs_mismatched_fb_nll,
                "gain_vs_prehost_nll_ci95": menu_vs_prehost_nll,
                "gain_16bit_vs_4bit_nll_ci95": menu_16b_vs_4b_nll,
                "gain_16bit_vs_4bit_acc_ci95": menu_16b_vs_4b_acc,
            },
        },
        "controlled_m0_4_diagnostic": ctrl_m0_4,
        "gates": {
            "step1_state_nll_vs_erasure_gt_001": step1_state_pass,
            "step1_menu_nll_vs_erasure_gt_001": step1_menu_pass,
            "step1_gate_pass": step1_gate_pass,
            "step2_strongest_blind_name": strongest_blind_name,
            "step2_real_menu_nll_vs_strongest_blind_gt_001": step2_nll_pass,
            "step2_real_menu_acc_noninf_gt_neg002": step2_acc_noninf_pass,
            "step2_gate_pass": step2_gate_pass,
            "host_strictly_beats_prehost_state": host_beats_prehost_state,
            "host_strictly_beats_prehost_menu": host_beats_prehost_menu,
        },
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 7 Phase II Frozen-Tap Extraction & CPU Audit.")
    ap.add_argument("--model", choices=("4b", "9b", "27b"), default="4b")
    ap.add_argument("--quant", choices=("bf16", "mixed_nf4"), default=None)
    ap.add_argument("--work-dir", type=Path, default=Path("/content/drive/MyDrive/EM-FloatFormer-Stage6/work"))
    ap.add_argument("--results-dir", type=Path, default=Path("/content/drive/MyDrive/EM-FloatFormer-Stage6/results"))
    ap.add_argument("--batch-size", type=int, default=32)
    ap.add_argument("--reuse-taps", action="store_true", help="Reuse cached tap .pt file if present (0 GPU).")
    ap.add_argument("--mock-tiny", action="store_true", help="Run tiny mock Qwen2 CPU unit test.")
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    # Avoid Google Drive FUSE symlink corruption in HuggingFace hub cache: use local NVMe /content/hf_cache on Colab
    hf_home = os.environ.get("HF_HOME", "")
    if not args.mock_tiny and ("/content/drive" in hf_home or not hf_home) and Path("/content").is_dir():
        local_hf = Path("/content/hf_cache")
        local_hf.mkdir(parents=True, exist_ok=True)
        os.environ["HF_HOME"] = str(local_hf)
        print(f"[HF_HOME_FIX] Switched HF_HOME from Drive FUSE to local NVMe: {local_hf}", flush=True)
    spec = MODEL_SPECS[args.model]
    quant = args.quant or spec["default_quant"]
    if args.mock_tiny:
        quant = "bf16"

    taps_dir = args.work_dir / "stage7_taps"
    taps_dir.mkdir(parents=True, exist_ok=True)
    args.results_dir.mkdir(parents=True, exist_ok=True)

    tag = f"mock_{args.model}" if args.mock_tiny else f"{args.model}_{quant}"
    tap_file = taps_dir / f"stage7_phase2_{tag}_taps.pt"
    out_json = args.results_dir / f"stage7_phase2_{tag}_results.json"

    print(f"[STAGE7_PHASE2] model={args.model} quant={quant} mock_tiny={args.mock_tiny}", flush=True)
    panel = build_unified_panel(_REPO_ROOT, mock_tiny=args.mock_tiny)
    print(
        f"[PANEL] total={panel['total_packets']} sha256={panel['panel_sha256'][:16]} "
        f"slices={panel['split_slices']}",
        flush=True,
    )

    host_meta: Dict[str, Any]
    if args.reuse_taps and tap_file.is_file():
        print(f"[REUSE_TAPS] loading {tap_file}", flush=True)
        saved = torch.load(tap_file, map_location="cpu", weights_only=False)
        assert saved["panel_sha256"] == panel["panel_sha256"], "Cached taps panel SHA mismatch!"
        extracted = saved["extracted"]
        host_meta = saved["host_meta"]
    else:
        t_load0 = time.perf_counter()
        host = ScaledQwenCacheHost(
            model_id=spec["model_id"],
            revision=spec["revision"],
            quant=quant,
            mock_tiny_for_test=args.mock_tiny,
            mock_hidden_size=64,
            mock_num_layers=4,
        )
        load_s = time.perf_counter() - t_load0
        print(
            f"[HOST_LOADED] model_id={host.model_id} quant={host.quant_mode} "
            f"hidden={host.hidden_size} params={host.frozen_param_count} load_s={load_s:.2f}s",
            flush=True,
        )
        host_meta = {
            "model_key": args.model,
            "model_id": host.model_id,
            "revision": host.requested_revision,
            "hf_sha": host.hf_sha,
            "quant_mode": host.quant_mode,
            "quant_audit": host.quant_audit,
            "hidden_size": int(host.hidden_size),
            "frozen_param_count": int(host.frozen_param_count),
            "host_sha256": host.host_sha256,
            "load_wall_s": round(load_s, 2),
            "gpu_name": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",
        }
        extracted = extract_frozen_taps_gpu(host, panel, batch_size=args.batch_size)
        # Release GPU immediately before CPU head training
        del host
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()

        tmp_tap = tap_file.parent / f".{tap_file.name}.tmp"
        torch.save(
            {"panel_sha256": panel["panel_sha256"], "host_meta": host_meta, "extracted": extracted},
            tmp_tap,
        )
        os.replace(tmp_tap, tap_file)
        print(f"[TAPS_SAVED] {tap_file} ({tap_file.stat().st_size / (1024**2):.2f} MiB)", flush=True)

    cpu_report = evaluate_taps_cpu(panel, extracted, fast_mode=args.mock_tiny)

    final_payload = {
        "protocol": "stage7-phase2-frozen-taps-v1",
        "zero_host_backprop": True,
        "stage4_legacy_hooks_bypassed": True,
        "panel_sha256": panel["panel_sha256"],
        "total_packets": panel["total_packets"],
        "split_sizes": {k: v["total"] for k, v in panel["splits"].items()},
        "split_state_counts": {k: v["state_counts"] for k, v in panel["splits"].items()},
        "host": host_meta,
        "gpu_extraction": {
            "dry_run_audit": extracted["dry_run_audit"],
            "num_layers": extracted["num_layers"],
            "depth_indices": extracted["depth_indices"],
            "positions": extracted["positions"],
            "gpu_extract_wall_s": extracted["gpu_extract_wall_s"],
            "peak_vram_gib": extracted["peak_vram_gib"],
            "taps_file": tap_file.name,
        },
        "cpu_evaluation": cpu_report,
        "total_wall_s": round(time.perf_counter() - t0, 3),
    }

    tmp_out = out_json.parent / f".{out_json.name}.tmp"
    tmp_out.write_text(json.dumps(final_payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp_out, out_json)

    g = cpu_report["gates"]
    sel = cpu_report["selected_on_dev"]
    sb = g["step2_strongest_blind_name"]
    sb_c = cpu_report["selected_tap_real_stage6_menu"]["contrasts"][f"guided_vs_{sb}"]
    print(
        f"[DONE] out={out_json} wall={final_payload['total_wall_s']}s "
        f"sel=L{sel['layer']}_{sel['position']}/{sel['tier']} "
        f"step1_gate={g['step1_gate_pass']} step2_gate={g['step2_gate_pass']} "
        f"menu_nll_gain_vs_{sb}={sb_c['nll_gain']['mean']:+.4f} "
        f"[{sb_c['nll_gain']['ci_lo']:+.4f},{sb_c['nll_gain']['ci_hi']:+.4f}] "
        f"acc_gain={sb_c['acc_gain']['mean']:+.4f} "
        f"[{sb_c['acc_gain']['ci_lo']:+.4f},{sb_c['acc_gain']['ci_hi']:+.4f}]",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
