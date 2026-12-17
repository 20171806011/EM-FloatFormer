"""Stage 10 Step 1A: Dual-Endpoint Evaluation (Complex Relative L2 + Frozen 85K GPT).

Consumes the EXACT SAME per-packet complex predictions produced by ``predictor.py``
across both endpoints:

- **Endpoint 1 (Complex Relative L2)**: pooled ``sqrt(sum(SSE) / sum(||C_E||^2))``,
  per-mode (1/2/3 stream) & overall, per-packet loss diff vs fallback, negative-transfer
  counts, fallback rates, exact disk-intersection ``assumption_satisfied`` audit, and
  Theorem 3 upper-bound verification across ``E_COMMON`` (26 bins), ``U_K`` (29/28/27/26),
  and Legacy ``K=1`` (29 bins, ``330c452`` parity).
- **Endpoint 2 (Frozen 85K Pretrained Sorting GPT)**: loads the pinned ``gpt-nano-sort``
  checkpoint (exact SHA-256 verified), reproduces the Legacy ``K=1`` 754-panel baseline
  (``174/754`` old, ``142/754`` late_one_bin), evaluates the balanced 676-panel set on
  ``E_COMMON`` identically across ``K=1..4``, asserts ``0`` GPT-vs-exact-sort mismatches,
  and performs Theorem 4 margin-preserved classification (``> eps``) and pairwise ordering
  (``> 2*eps``) coverage & soundness analysis.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import math
from pathlib import Path
import sys
import tempfile
from typing import Any, Mapping, Sequence
from urllib.request import urlopen

import numpy as np

# Allow both module execution (`python -m research.stage10.csi.eval_dual`) and script execution.
_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage10.common import contracts
from research.stage10.csi.predictor import (
    ANCHORS,
    ARM_METADATA,
    ARM_NAMES,
    BINS,
    E_COMMON,
    SOURCE_COMMIT,
    SOURCE_SHA256,
    WRITE_PACKETS,
    PreRegisteredConfig,
    anchor_set,
    build_prediction_set,
    complex_array_sha256,
    extract_mode_splits,
    load_csi_data,
    parse_intel5300_frames,
    serialize_emit_payload,
    unseen_domain,
)

# ---------------------------------------------------------------------------
# Pinned frozen 85K sorting GPT constants (matching run_pretrained_sorter.py)
# ---------------------------------------------------------------------------

CHECKPOINT_COMMIT = "9da93742382f1bf36c020c38a1ace454e82c4490"
CHECKPOINT_URL = (
    f"https://raw.githubusercontent.com/bbycroft/llm-viz/{CHECKPOINT_COMMIT}"
    "/public/gpt-nano-sort-model.json"
)
CHECKPOINT_SHA256 = "a38d5f450e0c808305973c587cdd389ca4de92bbf60fa6a4482bf9a03f0a6051"
QUERY_SEED = 62048
MARGIN_SWEEP_RHOS: tuple[float, ...] = (0.25, 0.50, 1.00)

# Within-panel 15 index pairs for 6-bin panels
_PANEL_PAIR_I, _PANEL_PAIR_J = np.triu_indices(6, k=1)


# ---------------------------------------------------------------------------
# Frozen 85K sorting GPT loader & deterministic NumPy forward pass
# ---------------------------------------------------------------------------


def _default_cache_dir() -> Path:
    return Path(tempfile.gettempdir()) / "em_floatformer_stage10_cache"


def load_gpt_weights(checkpoint_path: Path | str | None = None) -> dict[str, np.ndarray]:
    """Load and SHA-256 verify the pinned 85K ternary sorting GPT checkpoint."""
    if checkpoint_path is not None:
        raw = Path(checkpoint_path).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != CHECKPOINT_SHA256:
            raise ValueError(
                f"GPT checkpoint SHA-256 mismatch: got {digest}, expected {CHECKPOINT_SHA256}"
            )
    else:
        cache_file = _default_cache_dir() / "gpt-nano-sort-model.json"
        if cache_file.is_file() and hashlib.sha256(cache_file.read_bytes()).hexdigest() == CHECKPOINT_SHA256:
            raw = cache_file.read_bytes()
        else:
            with urlopen(CHECKPOINT_URL, timeout=60) as response:
                raw = response.read()
            digest = hashlib.sha256(raw).hexdigest()
            if digest != CHECKPOINT_SHA256:
                raise ValueError(
                    f"Downloaded GPT checkpoint SHA-256 mismatch: got {digest}, expected {CHECKPOINT_SHA256}"
                )
            cache_file.parent.mkdir(parents=True, exist_ok=True)
            cache_file.write_bytes(raw)

    state = json.loads(raw)
    cfg = state.pop("config")
    weights: dict[str, np.ndarray] = {}
    for name, entry in state.items():
        if entry["dtype"] != "torch.float32":
            raise ValueError(f"Unexpected tensor dtype for {name}: {entry['dtype']}")
        weights[name] = np.frombuffer(base64.b64decode(entry["data"]), dtype="<f4").reshape(entry["shape"])
    if (cfg["n_layer"], cfg["n_head"], cfg["n_embd"], cfg["vocab_size"]) != (3, 3, 48, 3):
        raise ValueError(f"Unexpected GPT config: {cfg}")
    return weights


def _next_token(
    tokens: np.ndarray,
    weights: Mapping[str, np.ndarray],
    prefix_embeddings: np.ndarray,
) -> np.ndarray:
    """Single autoregressive step of the frozen 3-layer GPT-nano sorter."""
    def linear(x: np.ndarray, key: str) -> np.ndarray:
        return x @ weights[key + ".weight"].T + weights[key + ".bias"]

    def norm(x: np.ndarray, key: str) -> np.ndarray:
        centered = x - x.mean(axis=-1, keepdims=True)
        standardized = centered / np.sqrt((centered ** 2).mean(axis=-1, keepdims=True) + 1.0e-5)
        return standardized * weights[key + ".weight"] + weights[key + ".bias"]

    batch, t = tokens.shape
    token_vectors = weights["transformer.wte.weight"][tokens]
    token_vectors[:, :6] = prefix_embeddings
    x = token_vectors + weights["transformer.wpe.weight"][:t]
    mask = np.triu(np.ones((t, t), dtype=bool), 1)
    for layer in range(3):
        key = f"transformer.h.{layer}"
        qkv = linear(norm(x, key + ".ln_1"), key + ".attn.c_attn")
        q, k, v = [z.reshape(batch, t, 3, 16).transpose(0, 2, 1, 3) for z in np.split(qkv, 3, axis=-1)]
        scores = (q @ k.swapaxes(-1, -2)) / 4.0
        scores = np.where(mask, -np.inf, scores)
        attention = np.exp(scores - scores.max(axis=-1, keepdims=True))
        attention /= attention.sum(axis=-1, keepdims=True)
        attended = (attention @ v).transpose(0, 2, 1, 3).reshape(batch, t, 48)
        x = x + linear(attended, key + ".attn.c_proj")
        z = linear(norm(x, key + ".ln_2"), key + ".mlp.c_fc")
        z = 0.5 * z * (1.0 + np.tanh(np.sqrt(2.0 / np.pi) * (z + 0.044715 * z ** 3)))
        x = x + linear(z, key + ".mlp.c_proj")
    logits = norm(x[:, -1, :], "transformer.ln_f") @ weights["lm_head.weight"].T
    return logits.argmax(axis=-1)


def decode_from_written_embeddings(
    prompt_ids: np.ndarray,
    tables: np.ndarray,
    owners: np.ndarray,
    weights: Mapping[str, np.ndarray],
    *,
    batch_size: int = 32,
) -> np.ndarray:
    """Run the frozen sorting GPT over per-record host embedding tables.

    Deduplicates exact float32 ``(6, 48)`` written prefix tensors before running
    the frozen 3-layer Transformer, matching ``run_pretrained_sorter.py``
    bit-identically (each batch row is independent) while cutting redundant
    forward passes by >15x.
    """
    prefix_all = np.ascontiguousarray(tables[owners[:, None], prompt_ids], dtype=np.float32)
    n_rows, seq_len, n_embd = prefix_all.shape
    flat = prefix_all.reshape(n_rows, seq_len * n_embd)
    unique_flat, inverse = np.unique(flat, axis=0, return_inverse=True)
    unique_prefix = unique_flat.reshape(-1, seq_len, n_embd)

    outputs: list[np.ndarray] = []
    for start in range(0, len(unique_prefix), batch_size):
        prefix = unique_prefix[start : start + batch_size]
        seq = np.zeros((len(prefix), seq_len), dtype=int)
        for _ in range(6):
            seq = np.column_stack([seq, _next_token(seq, weights, prefix)])
        outputs.append(seq[:, 6:])
    unique_out = np.concatenate(outputs, axis=0)
    return unique_out[inverse.reshape(-1)]


# ---------------------------------------------------------------------------
# Endpoint 1: Blind Complex Relative L2 & Theorem 3 Certificate Scorer
# ---------------------------------------------------------------------------


def check_model_assumption_exact(
    *,
    x: np.ndarray,
    y: np.ndarray,
    W_E: np.ndarray,
    C_E: np.ndarray,
    B_A: float | None,
    B_E: float | None,
    strict_no_be: bool = False,
) -> dict[str, Any]:
    """Exact disk-intersection feasibility check for Theorem 3 assumptions.

    Tests whether there EXISTS ``c_* in C`` such that
    ``||y - c_* x||_2 <= B_A`` AND ``||C_E - c_* W_E||_2 <= B_E``.
    Computed strictly inside the blind scorer (never visible to the predictor).
    """
    s = float(np.linalg.norm(x))
    s_e = float(np.linalg.norm(W_E))
    c0 = complex(np.vdot(x, y) / (s * s)) if s > 0.0 else 0.0 + 0.0j
    q_a = float(np.sum(np.abs(y - c0 * x) ** 2))
    c_e = complex(np.vdot(W_E, C_E) / (s_e * s_e)) if s_e > 0.0 else 0.0 + 0.0j
    q_e = float(np.sum(np.abs(C_E - c_e * W_E) ** 2))

    # Full-packet oracle LS diagnostic (purely scorer-side)
    s_all_sq = s * s + s_e * s_e
    c_all = (
        complex((np.vdot(x, y) + np.vdot(W_E, C_E)) / s_all_sq)
        if s_all_sq > 0.0
        else 0.0 + 0.0j
    )
    oracle_eA = float(np.linalg.norm(y - c_all * x))
    oracle_eE = float(np.linalg.norm(C_E - c_all * W_E))

    if strict_no_be:
        return {
            "assumption_satisfied": True,
            "witness_eA_norm": None,
            "witness_eE_norm": None,
            "oracle_ls_eA_norm": oracle_eA,
            "oracle_ls_eE_norm": oracle_eE,
        }

    if B_A is None or B_E is None:
        return {
            "assumption_satisfied": False,
            "witness_eA_norm": None,
            "witness_eE_norm": None,
            "oracle_ls_eA_norm": oracle_eA,
            "oracle_ls_eE_norm": oracle_eE,
        }

    tol = 1e-12
    if q_a > B_A * B_A + tol or q_e > B_E * B_E + tol:
        return {
            "assumption_satisfied": False,
            "witness_eA_norm": None,
            "witness_eE_norm": None,
            "oracle_ls_eA_norm": oracle_eA,
            "oracle_ls_eE_norm": oracle_eE,
        }

    if s == 0.0 or s_e == 0.0:
        # Degenerate zero-weight case
        c_star = c_e if s == 0.0 else c0
        e_a_norm = float(np.linalg.norm(y - c_star * x))
        e_e_norm = float(np.linalg.norm(C_E - c_star * W_E))
        sat = bool(e_a_norm <= B_A + 1e-9 and e_e_norm <= B_E + 1e-9)
        return {
            "assumption_satisfied": sat,
            "witness_eA_norm": e_a_norm if sat else None,
            "witness_eE_norm": e_e_norm if sat else None,
            "oracle_ls_eA_norm": oracle_eA,
            "oracle_ls_eE_norm": oracle_eE,
        }

    r_a = math.sqrt(max(0.0, B_A * B_A - q_a)) / s
    r_e = math.sqrt(max(0.0, B_E * B_E - q_e)) / s_e
    dist = abs(c0 - c_e)
    if dist <= r_a + r_e + tol:
        if dist == 0.0:
            c_star = c0
        else:
            t = min(1.0, r_a / dist)
            c_star = c0 + t * (c_e - c0)
        e_a_norm = float(np.linalg.norm(y - c_star * x))
        e_e_norm = float(np.linalg.norm(C_E - c_star * W_E))
        return {
            "assumption_satisfied": True,
            "witness_eA_norm": e_a_norm,
            "witness_eE_norm": e_e_norm,
            "oracle_ls_eA_norm": oracle_eA,
            "oracle_ls_eE_norm": oracle_eE,
        }

    return {
        "assumption_satisfied": False,
        "witness_eA_norm": None,
        "witness_eE_norm": None,
        "oracle_ls_eA_norm": oracle_eA,
        "oracle_ls_eE_norm": oracle_eE,
    }


def score_endpoint1_complex_l2(
    pset: Mapping[str, Any],
    test_records: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    """Score Endpoint 1 (complex relative L2 + per-packet Theorem 3 certificates)."""
    anchors = pset["anchors_zero_based"]
    eval_domain = pset["eval_domain_zero_based"]
    k = int(pset["K"])

    targets = np.stack([np.asarray(r["C"], dtype=np.complex128)[eval_domain] for r in test_records], axis=0)
    target_energies = np.sum(np.abs(targets) ** 2, axis=1).astype(np.float64)
    modes = np.array([int(r["mode_ntx"]) for r in test_records], dtype=int)

    flat_preds = pset["predictions"]["flat_from_late"]
    interp_preds = pset["predictions"]["anchor_interp_from_late"]
    flat_sses = np.sum(np.abs(flat_preds - targets) ** 2, axis=1).astype(np.float64)
    interp_sses = np.sum(np.abs(interp_preds - targets) ** 2, axis=1).astype(np.float64)

    arm_summaries: dict[str, Any] = {}
    per_arm_certificates: dict[str, list[dict[str, Any]]] = {}

    for arm in ARM_NAMES:
        meta = ARM_METADATA[arm]
        preds = pset["predictions"][arm]
        pred_sha = complex_array_sha256(preds)
        if pred_sha != pset["prediction_sha256"][arm]:
            raise RuntimeError(f"Endpoint 1 prediction SHA mismatch for {arm}")

        sses = np.sum(np.abs(preds - targets) ** 2, axis=1).astype(np.float64)
        fb_name = meta["fallback_name"]
        fb_sses = interp_sses if fb_name == "anchor_interp_from_late" else flat_sses
        cert_class = meta["certification_class"]
        is_strict_no_be = cert_class == "CERTIFIED_STRICT_NO_BE"
        is_certified_family = cert_class.startswith("CERTIFIED_")

        augmented_certs: list[dict[str, Any]] = []
        for idx, rec in enumerate(test_records):
            causal = dict(pset["causal_certificates"][arm][idx])
            # Strip per-bin arrays from compact packet certificate JSON (kept in margin scorer)
            causal.pop("causal_per_bin_eps_worst", None)
            causal.pop("causal_per_bin_eps_bin", None)

            w_arr = np.asarray(rec["W"], dtype=np.complex128)
            c_arr = np.asarray(rec["C"], dtype=np.complex128)
            x = w_arr[anchors]
            y = c_arr[anchors]
            w_e = w_arr[eval_domain]
            c_e = targets[idx]

            assump = check_model_assumption_exact(
                x=x,
                y=y,
                W_E=w_e,
                C_E=c_e,
                B_A=causal["B_A"],
                B_E=causal["B_E"],
                strict_no_be=is_strict_no_be,
            )

            pred_sse = float(sses[idx])
            fb_sse = float(fb_sses[idx])
            flat_sse = float(flat_sses[idx])
            loss_diff = pred_sse - fb_sse
            loss_diff_vs_flat = pred_sse - flat_sse
            cert_ub = causal["certified_upper_bound_loss_diff"]

            thm3_holds: bool | None = None
            if is_certified_family and assump["assumption_satisfied"] and cert_ub is not None:
                thm3_holds = bool(loss_diff <= float(cert_ub) + 1e-7)
                if not thm3_holds:
                    raise AssertionError(
                        f"Theorem 3 violation on {arm} K={k} pkt={rec['packet_id']}: "
                        f"actual_loss_diff={loss_diff} > ub={cert_ub}"
                    )

            augmented_certs.append(
                {
                    "packet_id": causal["packet_id"],
                    "write_packet": causal["write_packet"],
                    "mode_ntx": causal["mode_ntx"],
                    "K": causal["K"],
                    "shape_identifiability": causal["shape_identifiability"],
                    "s": causal["s"],
                    "c0_real": causal["c0_real"],
                    "c0_imag": causal["c0_imag"],
                    "c0_abs": causal["c0_abs"],
                    "c_lambda_abs": causal["c_lambda_abs"],
                    "lambda_reg": causal["lambda_reg"],
                    "Q": causal["Q"],
                    "B_A": causal["B_A"],
                    "B_E": causal["B_E"],
                    "cone_pass": causal["cone_pass"],
                    "residual_pass": causal["residual_pass"],
                    "d": causal["d"],
                    "D": causal["D"],
                    "alpha_safe": causal["alpha_safe"],
                    "fallback_used": causal["fallback_used"],
                    "certified_upper_bound_loss_diff": cert_ub,
                    "target_energy": float(target_energies[idx]),
                    "pred_sse": pred_sse,
                    "fallback_sse": fb_sse,
                    "flat_fallback_sse": flat_sse,
                    "actual_loss_diff": loss_diff,
                    "actual_loss_diff_vs_flat": loss_diff_vs_flat,
                    "negative_transfer": bool(loss_diff > 1e-9),
                    "negative_transfer_vs_flat": bool(loss_diff_vs_flat > 1e-9),
                    "assumption_satisfied": assump["assumption_satisfied"],
                    "witness_eA_norm": assump["witness_eA_norm"],
                    "witness_eE_norm": assump["witness_eE_norm"],
                    "oracle_ls_eA_norm": assump["oracle_ls_eA_norm"],
                    "oracle_ls_eE_norm": assump["oracle_ls_eE_norm"],
                    "theorem3_bound_holds": thm3_holds,
                }
            )

        per_arm_certificates[arm] = augmented_certs

        # Group summaries: overall ("all") and modes "1", "2", "3"
        by_group: dict[str, Any] = {}
        for gname, mask in (
            ("all", np.ones(len(test_records), dtype=bool)),
            ("1", modes == 1),
            ("2", modes == 2),
            ("3", modes == 3),
        ):
            idxs = np.flatnonzero(mask)
            tot_e = float(np.sum(target_energies[idxs]))
            tot_sse = float(np.sum(sses[idxs]))
            rel_l2 = math.sqrt(tot_sse / tot_e) if tot_e > 0.0 else 0.0
            grp_certs = [augmented_certs[int(i)] for i in idxs]
            loss_diffs = [c["actual_loss_diff"] for c in grp_certs]
            loss_diffs_flat = [c["actual_loss_diff_vs_flat"] for c in grp_certs]
            fb_cnt = sum(1 for c in grp_certs if c["fallback_used"])
            nt_cnt = sum(1 for c in grp_certs if c["negative_transfer"])
            nt_flat_cnt = sum(1 for c in grp_certs if c["negative_transfer_vs_flat"])
            assump_cnt = sum(1 for c in grp_certs if c["assumption_satisfied"])
            cone_cnt = sum(1 for c in grp_certs if c["cone_pass"])
            res_cnt = sum(1 for c in grp_certs if c["residual_pass"])
            viol_cnt = sum(1 for c in grp_certs if c["theorem3_bound_holds"] is False)
            by_group[gname] = {
                "packets": len(idxs),
                "relative_complex_l2": float(rel_l2),
                "sum_sse": tot_sse,
                "sum_target_energy": tot_e,
                "sum_loss_diff": float(sum(loss_diffs)),
                "mean_loss_diff": float(np.mean(loss_diffs)),
                "max_loss_diff": float(max(loss_diffs)),
                "sum_loss_diff_vs_flat": float(sum(loss_diffs_flat)),
                "negative_transfer_count": int(nt_cnt),
                "negative_transfer_vs_flat_count": int(nt_flat_cnt),
                "fallback_count": int(fb_cnt),
                "fallback_rate": float(fb_cnt / len(idxs)),
                "cone_pass_count": int(cone_cnt),
                "residual_pass_count": int(res_cnt),
                "assumption_satisfied_count": int(assump_cnt),
                "theorem3_violations": int(viol_cnt),
                "mean_alpha_safe": float(np.mean([c["alpha_safe"] for c in grp_certs])),
            }

        arm_summaries[arm] = {
            "certification_class": cert_class,
            "fallback_name": fb_name,
            "prediction_sha256": pred_sha,
            "by_group": by_group,
        }

    return {
        "domain_name": pset["domain_name"],
        "K": k,
        "anchors_zero_based": anchors,
        "eval_domain_zero_based": eval_domain,
        "shape_identifiability": pset["shape_identifiability"],
        "arms": arm_summaries,
        "per_packet_certificates": per_arm_certificates,
    }


# ---------------------------------------------------------------------------
# Endpoint 2: Frozen 85K Pretrained Sorting GPT + Theorem 4 Margin Scorer
# ---------------------------------------------------------------------------


def make_balanced_panels(domain: Sequence[int], seed: int = QUERY_SEED) -> tuple[np.ndarray, np.ndarray]:
    """Generate cyclic balanced 6-bin panels covering every bin in ``domain`` exactly 6 times."""
    dom = np.array(domain, dtype=int)
    if len(dom) < 6:
        raise ValueError(f"Domain too small for 6-bin panels: len={len(dom)}")
    order = np.random.default_rng(seed).permutation(dom)
    panels = np.stack([np.roll(order, -j)[:6] for j in range(len(order))], axis=0)
    if len(np.unique(np.sort(panels, axis=1), axis=0)) != len(dom):
        raise AssertionError("Panel uniqueness assertion failed")
    counts = np.bincount(panels.ravel(), minlength=BINS)
    if not np.all(counts[dom] == 6):
        raise AssertionError("Panel balance assertion failed: every domain bin must appear 6 times")
    excluded = np.setdiff1d(np.arange(BINS), dom)
    if len(excluded) > 0 and not np.all(counts[excluded] == 0):
        raise AssertionError("Panel leaked outside blind domain")
    return order, panels


def _summarize_gpt(
    predicted_classes: np.ndarray,
    generated: np.ndarray,
    target_classes: np.ndarray,
) -> dict[str, Any]:
    """Exact summary matching ``run_csi_gpt.summarize``."""
    sorted_target = np.sort(target_classes, axis=1)
    analytic = np.sort(predicted_classes, axis=1)

    def _acc(ans: np.ndarray) -> dict[str, Any]:
        correct = ans == sorted_target
        return {
            "full_panels_correct": int(correct.all(axis=1).sum()),
            "panels": int(len(ans)),
            "full_panel_accuracy": float(correct.all(axis=1).mean()),
            "rank_labels_correct": int(correct.sum()),
            "rank_labels": int(correct.size),
            "rank_accuracy": float(correct.mean()),
            "correct_by_ascending_rank": [int(v) for v in correct.sum(axis=0).tolist()],
        }

    input_correct = predicted_classes == target_classes
    mismatches = int(np.count_nonzero(generated != analytic))
    return {
        "unsorted_bin_accuracy": float(input_correct.mean()),
        "unsorted_bins_correct": int(input_correct.sum()),
        "unsorted_bins": int(input_correct.size),
        "gpt": _acc(generated),
        "exact_sort_same_inputs": _acc(analytic),
        "gpt_vs_exact_sort_mismatched_labels": mismatches,
    }


def _evaluate_margin_regime(
    *,
    pred_E: np.ndarray,
    target_E: np.ndarray,
    pred_classes_E: np.ndarray,
    target_classes_E: np.ndarray,
    thresholds_per_pkt: np.ndarray,
    eps_matrix: np.ndarray,
    panels_local: np.ndarray,
    panel_full_correct: np.ndarray,
) -> dict[str, Any]:
    """Evaluate Theorem 4 margin-preserved classification (> eps) & ordering (> 2*eps).

    ``eps_matrix`` has shape ``(26, |E|)``; entries may be ``np.nan`` to denote abstention
    (no finite causal error radius on fallback/rejected packets).
    """
    n_pkt, m_e = pred_E.shape
    pred_abs = np.abs(pred_E)
    targ_abs = np.abs(target_E)
    cplx_err = np.abs(pred_E - target_E)

    tau1 = thresholds_per_pkt[:, 0:1]
    tau2 = thresholds_per_pkt[:, 1:2]
    cls_margin = np.minimum(np.abs(pred_abs - tau1), np.abs(pred_abs - tau2))

    finite_mask = np.isfinite(eps_matrix)
    bin_covered = finite_mask & (cls_margin > eps_matrix)
    bin_correct = pred_classes_E == target_classes_E
    bin_err_ok = finite_mask & (cplx_err <= eps_matrix + 1e-12)

    # Theorem 4 classification soundness check:
    # (margin > eps) AND (|pred - target| <= eps) => class MUST match!
    thm4_cls_checked = bin_covered & bin_err_ok
    thm4_cls_violations = int(np.sum(thm4_cls_checked & (~bin_correct)))
    if thm4_cls_violations != 0:
        raise AssertionError(f"Theorem 4 classification soundness violation: {thm4_cls_violations}")

    total_bins = int(n_pkt * m_e)
    cov_bins = int(np.sum(bin_covered))
    cov_bins_correct = int(np.sum(bin_covered & bin_correct))
    cov_bins_err_ok = int(np.sum(thm4_cls_checked))

    # Within-panel pairwise ordering (676 panels x 15 pairs = 10,140 pairs)
    # panels_local has shape (n_panels_per_pkt, 6) indexing into 0..|E|-1
    pi = panels_local[:, _PANEL_PAIR_I]  # (P_per_pkt, 15)
    pj = panels_local[:, _PANEL_PAIR_J]

    # Broadcast across 26 packets -> (26, P_per_pkt, 15)
    a_hat_i = pred_abs[:, pi]
    a_hat_j = pred_abs[:, pj]
    a_tru_i = targ_abs[:, pi]
    a_tru_j = targ_abs[:, pj]
    q_tru_i = target_classes_E[:, pi]
    q_tru_j = target_classes_E[:, pj]
    eps_i = eps_matrix[:, pi]
    eps_j = eps_matrix[:, pj]
    err_i = cplx_err[:, pi]
    err_j = cplx_err[:, pj]

    pair_finite = np.isfinite(eps_i) & np.isfinite(eps_j)
    pair_gap = np.abs(a_hat_i - a_hat_j)
    # Reduces to > 2*eps whenever eps_i == eps_j == eps
    pair_covered = pair_finite & (pair_gap > (eps_i + eps_j))

    # Strict magnitude order preserved: (a_hat_i > a_hat_j => a_tru_i > a_tru_j) and vice versa
    strict_order_ok = (
        ((a_hat_i > a_hat_j) & (a_tru_i > a_tru_j))
        | ((a_hat_i < a_hat_j) & (a_tru_i < a_tru_j))
        | ((a_hat_i == a_hat_j) & (a_tru_i == a_tru_j))
    )
    # Monotone ternary class order preserved (non-inversion of discrete labels)
    class_order_ok = (
        ((a_hat_i > a_hat_j) & (q_tru_i >= q_tru_j))
        | ((a_hat_i < a_hat_j) & (q_tru_i <= q_tru_j))
        | (a_hat_i == a_hat_j)
    )
    pair_err_ok = pair_finite & (err_i <= eps_i + 1e-12) & (err_j <= eps_j + 1e-12)
    thm4_pair_checked = pair_covered & pair_err_ok
    thm4_pair_violations = int(np.sum(thm4_pair_checked & (~strict_order_ok)))
    if thm4_pair_violations != 0:
        raise AssertionError(f"Theorem 4 pairwise ordering soundness violation: {thm4_pair_violations}")

    total_pairs = int(pair_covered.size)
    cov_pairs = int(np.sum(pair_covered))
    cov_pairs_strict_ok = int(np.sum(pair_covered & strict_order_ok))
    cov_pairs_class_ok = int(np.sum(pair_covered & class_order_ok))
    cov_pairs_err_ok = int(np.sum(thm4_pair_checked))

    # Full-6-bin panel margin certification: all 6 bins in the panel satisfy margin > eps_j
    panel_all6_covered = np.all(bin_covered[:, panels_local], axis=2).reshape(-1)  # (26 * P_per_pkt,)
    panel_all6_err_ok = np.all(thm4_cls_checked[:, panels_local], axis=2).reshape(-1)
    thm4_panel_violations = int(np.sum(panel_all6_err_ok & (~panel_full_correct)))
    if thm4_panel_violations != 0:
        raise AssertionError(f"Theorem 4 full-panel soundness violation: {thm4_panel_violations}")

    total_panels = int(len(panel_full_correct))
    cov_panels = int(np.sum(panel_all6_covered))
    cov_panels_correct = int(np.sum(panel_all6_covered & panel_full_correct))

    return {
        "bins_total": total_bins,
        "bins_margin_covered": cov_bins,
        "bin_margin_coverage": float(cov_bins / total_bins),
        "bin_acc_on_covered": float(cov_bins_correct / cov_bins) if cov_bins > 0 else None,
        "bin_acc_full_sample": float(np.mean(bin_correct)),
        "bins_covered_and_err_within_eps": cov_bins_err_ok,
        "bin_err_within_eps_rate_on_covered": float(cov_bins_err_ok / cov_bins) if cov_bins > 0 else None,
        "thm4_class_violations": thm4_cls_violations,
        "pairs_total": total_pairs,
        "pairs_margin_covered": cov_pairs,
        "pair_margin_coverage": float(cov_pairs / total_pairs),
        "pair_strict_order_acc_on_covered": float(cov_pairs_strict_ok / cov_pairs) if cov_pairs > 0 else None,
        "pair_strict_order_acc_full_sample": float(np.mean(strict_order_ok)),
        "pair_class_order_acc_on_covered": float(cov_pairs_class_ok / cov_pairs) if cov_pairs > 0 else None,
        "pair_class_order_acc_full_sample": float(np.mean(class_order_ok)),
        "pairs_covered_and_err_within_eps": cov_pairs_err_ok,
        "thm4_pair_violations": thm4_pair_violations,
        "panels_total": total_panels,
        "panels_all6_margin_covered": cov_panels,
        "panel_all6_margin_coverage": float(cov_panels / total_panels),
        "panel_full_acc_on_covered": float(cov_panels_correct / cov_panels) if cov_panels > 0 else None,
        "panel_full_acc_full_sample": float(np.mean(panel_full_correct)),
        "thm4_panel_violations": thm4_panel_violations,
    }


def score_endpoint2_gpt_and_margins(
    pset: Mapping[str, Any],
    test_records: Sequence[Mapping[str, Any]],
    write_by_mode: Mapping[int, tuple[int, np.ndarray]],
    weights: Mapping[str, np.ndarray],
    *,
    include_margins: bool = True,
) -> dict[str, Any]:
    """Score Endpoint 2 (frozen 85K sorting GPT + Theorem 4 margin coverage) on ``pset``."""
    eval_domain = list(pset["eval_domain_zero_based"])
    domain_to_local = {b: idx for idx, b in enumerate(eval_domain)}
    order, panels = make_balanced_panels(eval_domain, seed=QUERY_SEED)
    panels_local = np.vectorize(domain_to_local.__getitem__)(panels)

    # Frozen mode-first-packet 1/3 & 2/3 magnitude thresholds on U_1 (inherited from 330c452)
    u1_bins = list(unseen_domain(1))
    thresholds_by_mode: dict[str, list[float]] = {}
    thresholds_arr_by_mode: dict[int, np.ndarray] = {}
    for ntx in (1, 2, 3):
        _, w_csi = write_by_mode[ntx]
        thr = np.quantile(np.abs(w_csi[u1_bins]), [1.0 / 3.0, 2.0 / 3.0], method="linear")
        if not (0.0 < thr[0] < thr[1]):
            raise AssertionError(f"Degenerate thresholds for mode {ntx}: {thr}")
        thresholds_by_mode[str(ntx)] = [float(thr[0]), float(thr[1])]
        thresholds_arr_by_mode[ntx] = thr

    native = weights["transformer.wte.weight"]
    n_pkt = len(test_records)
    n_panels_per_pkt = len(panels)

    prompts = np.concatenate([panels for _ in range(n_pkt)], axis=0)
    owners = np.repeat(np.arange(n_pkt, dtype=int), n_panels_per_pkt)
    mode_per_panel = np.repeat(np.array([int(r["mode_ntx"]) for r in test_records], dtype=int), n_panels_per_pkt)
    thresholds_per_pkt = np.stack([thresholds_arr_by_mode[int(r["mode_ntx"])] for r in test_records], axis=0)

    targets_E = np.stack([np.asarray(r["C"], dtype=np.complex128)[eval_domain] for r in test_records], axis=0)
    target_classes_E = np.stack(
        [
            np.searchsorted(thresholds_arr_by_mode[int(r["mode_ntx"])], np.abs(targets_E[i]), side="right")
            for i, r in enumerate(test_records)
        ],
        axis=0,
    )
    target_full_codes = np.zeros((n_pkt, BINS), dtype=int)
    target_full_codes[:, eval_domain] = target_classes_E
    target_panels = target_full_codes[owners[:, None], prompts]

    sets = {
        "overall": np.ones(len(owners), dtype=bool),
        "mode_1": mode_per_panel == 1,
        "mode_2": mode_per_panel == 2,
        "mode_3": mode_per_panel == 3,
    }

    arm_results: dict[str, Any] = {}
    for arm in ARM_NAMES:
        preds_E = pset["predictions"][arm]
        pred_sha = complex_array_sha256(preds_E)
        if pred_sha != pset["prediction_sha256"][arm]:
            raise RuntimeError(f"Endpoint 2 prediction SHA mismatch for {arm}")

        pred_classes_E = np.stack(
            [
                np.searchsorted(thresholds_arr_by_mode[int(r["mode_ntx"])], np.abs(preds_E[i]), side="right")
                for i, r in enumerate(test_records)
            ],
            axis=0,
        )
        codes_full = np.zeros((n_pkt, BINS), dtype=int)
        codes_full[:, eval_domain] = pred_classes_E

        generated = decode_from_written_embeddings(prompts, native[codes_full], owners, weights)
        input_codes = codes_full[owners[:, None], prompts]
        exact_sorted = np.sort(input_codes, axis=1)
        if not np.array_equal(generated, exact_sorted):
            raise AssertionError(f"Frozen GPT disagreed with exact sort on arm {arm} K={pset['K']}")

        gpt_by_split = {
            name: _summarize_gpt(input_codes[mask], generated[mask], target_panels[mask])
            for name, mask in sets.items()
        }

        entry: dict[str, Any] = {
            "certification_class": ARM_METADATA[arm]["certification_class"],
            "prediction_sha256": pred_sha,
            "gpt_results": gpt_by_split,
        }

        if include_margins:
            sorted_target_panels = np.sort(target_panels, axis=1)
            panel_full_correct = np.all(generated == sorted_target_panels, axis=1)
            margins_out: dict[str, Any] = {}

            # 1. Causal certified per-bin radii (worst-case l2->linf and per-bin budget)
            certs = pset["causal_certificates"][arm]
            for key_name, field_name in (
                ("causal_l2_worst", "causal_per_bin_eps_worst"),
                ("causal_per_bin_budget", "causal_per_bin_eps_bin"),
            ):
                eps_mat = np.full((n_pkt, len(eval_domain)), np.nan, dtype=np.float64)
                for idx, cert in enumerate(certs):
                    vals = cert.get(field_name)
                    if vals is not None:
                        eps_mat[idx, :] = np.asarray(vals, dtype=np.float64)
                margins_out[key_name] = _evaluate_margin_regime(
                    pred_E=preds_E,
                    target_E=targets_E,
                    pred_classes_E=pred_classes_E,
                    target_classes_E=target_classes_E,
                    thresholds_per_pkt=thresholds_per_pkt,
                    eps_matrix=eps_mat,
                    panels_local=panels_local,
                    panel_full_correct=panel_full_correct,
                )

            # 2. Pre-registered uniform threshold-gap sweep: eps = rho * (tau_2 - tau_1)
            tau_span = thresholds_per_pkt[:, 1:2] - thresholds_per_pkt[:, 0:1]
            sweep_out: dict[str, Any] = {}
            for rho in MARGIN_SWEEP_RHOS:
                eps_mat = np.broadcast_to(rho * tau_span, (n_pkt, len(eval_domain))).copy()
                sweep_out[f"rho_{rho:.2f}"] = _evaluate_margin_regime(
                    pred_E=preds_E,
                    target_E=targets_E,
                    pred_classes_E=pred_classes_E,
                    target_classes_E=target_classes_E,
                    thresholds_per_pkt=thresholds_per_pkt,
                    eps_matrix=eps_mat,
                    panels_local=panels_local,
                    panel_full_correct=panel_full_correct,
                )
            margins_out["uniform_threshold_gap_sweep"] = sweep_out
            entry["theorem4_margins"] = margins_out

        arm_results[arm] = entry

    return {
        "domain_name": pset["domain_name"],
        "K": int(pset["K"]),
        "anchors_zero_based": pset["anchors_zero_based"],
        "eval_domain_zero_based": eval_domain,
        "query_seed": QUERY_SEED,
        "query_order_zero_based": [int(v) for v in order.tolist()],
        "thresholds_from_first_packet_by_mode": thresholds_by_mode,
        "tie_policy": "left-closed classes; threshold equality maps up (side='right'); tied labels repeat",
        "panels": int(len(owners)),
        "distinct_bins_per_packet": int(len(eval_domain)),
        "withheld_bin_values": int(len(eval_domain) * n_pkt),
        "overlapping_rank_positions": int(target_panels.size),
        "measured_target_histogram_with_panel_repetitions": [
            int(v) for v in np.bincount(target_panels.ravel(), minlength=3).tolist()
        ],
        "arms": arm_results,
    }


# ---------------------------------------------------------------------------
# Full dual-endpoint orchestration & artifact writer
# ---------------------------------------------------------------------------


def evaluate_all(
    *,
    data_path: Path | str | None = None,
    checkpoint_path: Path | str | None = None,
    config: PreRegisteredConfig | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Run the full shared-predictor dual-endpoint evaluation.

    Returns ``(emit_payload, full_results)``.
    """
    cfg = config or PreRegisteredConfig()
    raw_csi = load_csi_data(data_path)
    frames = parse_intel5300_frames(raw_csi)
    write_by_mode, test_records = extract_mode_splits(frames)
    gpt_weights = load_gpt_weights(checkpoint_path)

    # 1. Generate single shared complex PredictionSets (strictly causal)
    pset_e_common: dict[int, dict[str, Any]] = {}
    pset_u_k: dict[int, dict[str, Any]] = {}
    for k in (1, 2, 3, 4):
        pset_e_common[k] = build_prediction_set(
            test_records,
            k=k,
            eval_domain=E_COMMON,
            domain_name="E_COMMON",
            config=cfg,
        )
        pset_u_k[k] = build_prediction_set(
            test_records,
            k=k,
            eval_domain=unseen_domain(k),
            domain_name=f"U_{k}",
            config=cfg,
        )

    # Verify U_4 == E_COMMON bit-identically across all arms
    for arm in ARM_NAMES:
        if pset_u_k[4]["prediction_sha256"][arm] != pset_e_common[4]["prediction_sha256"][arm]:
            raise AssertionError(f"U_4 vs E_COMMON prediction SHA mismatch on arm {arm}")

    emit_payload = serialize_emit_payload(
        {"E_COMMON": pset_e_common, "U_K": pset_u_k},
        config=cfg,
    )

    # 2. Endpoint 1: Complex Relative L2 across E_COMMON (K=1..4) and U_K (K=1..4)
    ep1_e_common = {
        f"K={k}": score_endpoint1_complex_l2(pset_e_common[k], test_records) for k in (1, 2, 3, 4)
    }
    ep1_u_k = {
        f"K={k}": score_endpoint1_complex_l2(pset_u_k[k], test_records) for k in (1, 2, 3, 4)
    }

    # 3. Endpoint 2: Frozen 85K Pretrained Sorting GPT + Theorem 4 Margins
    # Primary cross-K common blind domain E_COMMON (676 panels, K=1..4)
    ep2_e_common = {
        f"K={k}": score_endpoint2_gpt_and_margins(
            pset_e_common[k],
            test_records,
            write_by_mode,
            gpt_weights,
            include_margins=True,
        )
        for k in (1, 2, 3, 4)
    }
    # Legacy K=1 754-panel replay on U_1 (29 bins) verifying exact 330c452 parity
    ep2_legacy_k1 = score_endpoint2_gpt_and_margins(
        pset_u_k[1],
        test_records,
        write_by_mode,
        gpt_weights,
        include_margins=True,
    )

    # 4. Cryptographic proof that Endpoint 1 and Endpoint 2 consumed bit-identical complex predictions
    parity_checks: list[dict[str, Any]] = []
    for k in (1, 2, 3, 4):
        k_key = f"K={k}"
        for arm in ARM_NAMES:
            h_emit = pset_e_common[k]["prediction_sha256"][arm]
            h_ep1 = ep1_e_common[k_key]["arms"][arm]["prediction_sha256"]
            h_ep2 = ep2_e_common[k_key]["arms"][arm]["prediction_sha256"]
            if not (h_emit == h_ep1 == h_ep2):
                raise AssertionError(f"Shared predictor SHA mismatch on E_COMMON {k_key} {arm}")
            parity_checks.append(
                {"domain": "E_COMMON", "K": k, "arm": arm, "prediction_sha256": h_emit, "match": True}
            )
    for arm in ARM_NAMES:
        h_emit = pset_u_k[1]["prediction_sha256"][arm]
        h_ep1 = ep1_u_k["K=1"]["arms"][arm]["prediction_sha256"]
        h_ep2 = ep2_legacy_k1["arms"][arm]["prediction_sha256"]
        if not (h_emit == h_ep1 == h_ep2):
            raise AssertionError(f"Shared predictor SHA mismatch on U_1 K=1 {arm}")
        parity_checks.append(
            {"domain": "U_1_LEGACY", "K": 1, "arm": arm, "prediction_sha256": h_emit, "match": True}
        )

    # 5. Legacy 330c452 exact sanity assertions
    leg_gpt = ep2_legacy_k1["arms"]
    assert leg_gpt["old_weights"]["gpt_results"]["overall"]["gpt"]["full_panels_correct"] == 174
    assert leg_gpt["unregularized_ls_AK"]["gpt_results"]["overall"]["gpt"]["full_panels_correct"] == 142
    assert leg_gpt["flat_from_late"]["gpt_results"]["overall"]["gpt"]["full_panels_correct"] == 10
    assert leg_gpt["zero"]["gpt_results"]["overall"]["gpt"]["full_panels_correct"] == 22
    assert leg_gpt["halfband_rotated_plus_late"]["gpt_results"]["overall"]["gpt"]["full_panels_correct"] == 58

    full_results: dict[str, Any] = {
        "schema": "stage10.csi.dual_results.v1",
        "source_commit": SOURCE_COMMIT,
        "source_sha256": SOURCE_SHA256,
        "checkpoint_commit": CHECKPOINT_COMMIT,
        "checkpoint_sha256": CHECKPOINT_SHA256,
        "write_packets": list(WRITE_PACKETS),
        "test_packets": len(test_records),
        "anchors_frozen_order": list(ANCHORS),
        "common_blind_domain": list(E_COMMON),
        "pre_registered_config": cfg.to_dict(),
        "arm_metadata": ARM_METADATA,
        "shared_predictor_parity": {
            "all_matched": all(c["match"] for c in parity_checks),
            "checked_entries": len(parity_checks),
        },
        "endpoint1_complex_l2": {
            "E_COMMON": ep1_e_common,
            "U_K": ep1_u_k,
        },
        "endpoint2_frozen_gpt": {
            "E_COMMON": ep2_e_common,
            "LEGACY_K1_754": ep2_legacy_k1,
        },
    }
    return emit_payload, full_results


def write_emit_manifest(
    csi_dir: Path,
    *,
    repo_root: Path = _REPO_ROOT,
    run_id: str = "stage10_csi_step1a_v1",
    created_utc: str | None = None,
) -> dict[str, Any]:
    """Build and validate ``csi_emit_manifest.json`` via ``contracts.build_emit_manifest``."""
    candidate_artifacts = [
        ("csi_emit_predictions.json", "emit_predictions"),
        ("csi_results.json", "dual_evaluation_report"),
        ("predictor.py", "shared_predictor_code"),
        ("eval_dual.py", "dual_evaluator_code"),
        ("verify.py", "verification_suite"),
        ("README.md", "scientific_report"),
    ]
    artifacts: list[dict[str, Any]] = []
    for fname, role in candidate_artifacts:
        fpath = csi_dir / fname
        if fpath.is_file():
            rel = fpath.resolve().relative_to(repo_root.resolve()).as_posix()
            artifacts.append(
                {
                    "path": rel,
                    "sha256": contracts.file_sha256(fpath),
                    "bytes": int(fpath.stat().st_size),
                    "role": role,
                }
            )

    manifest = contracts.build_emit_manifest(
        track="csi",
        run_id=run_id,
        artifacts=artifacts,
        repo_root=repo_root,
        created_utc=created_utc,
        metadata={
            "source_commit": SOURCE_COMMIT,
            "source_sha256": SOURCE_SHA256,
            "checkpoint_commit": CHECKPOINT_COMMIT,
            "checkpoint_sha256": CHECKPOINT_SHA256,
            "anchors_frozen_order": list(ANCHORS),
            "common_blind_domain_size": len(E_COMMON),
            "arm_count": len(ARM_NAMES),
        },
    )
    manifest_path = csi_dir / "csi_emit_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    contracts.validate_emit_manifest(manifest, base_dir=repo_root, check_hashes=True)
    return manifest


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, help="Optional path to pinned log.all_csi.6.7.6")
    parser.add_argument("--checkpoint", type=Path, help="Optional path to pinned gpt-nano-sort-model.json")
    parser.add_argument("--out-dir", type=Path, default=_THIS_DIR, help="Output directory (default: research/stage10/csi)")
    args = parser.parse_args()

    out_dir = args.out_dir.resolve()
    emit_payload, full_results = evaluate_all(data_path=args.data, checkpoint_path=args.checkpoint)

    contracts.check_finite_json(emit_payload, "csi_emit_predictions")
    contracts.check_finite_json(full_results, "csi_results")

    emit_path = out_dir / "csi_emit_predictions.json"
    results_path = out_dir / "csi_results.json"
    emit_path.write_text(
        json.dumps(emit_payload, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n",
        encoding="utf-8",
    )
    results_path.write_text(
        json.dumps(full_results, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n",
        encoding="utf-8",
    )

    manifest = write_emit_manifest(out_dir, repo_root=_REPO_ROOT)

    print("Wrote:", emit_path.name, results_path.name, "csi_emit_manifest.json")
    print("Manifest emit_digest_sha256:", manifest["emit_digest_sha256"])
    print("\n=== Primary Cross-K Common Blind Domain E_COMMON (26 bins, 676 panels) ===")
    key_arms = (
        "old_weights",
        "unregularized_ls_AK",
        "flat_from_late",
        "anchor_interp_from_late",
        "anchor_mean_AK",
        "zero",
        "safe_no_external_BE_flat",
        "u5_safe_flat",
        "u5_safe_anchor_interp",
        "u5_safe_flat_ls",
        "obs_empirical_shrink_flat",
        "obs_empirical_shrink_anchor_interp",
    )
    for k in (1, 2, 3, 4):
        k_key = f"K={k}"
        ep1 = full_results["endpoint1_complex_l2"]["E_COMMON"][k_key]["arms"]
        ep2 = full_results["endpoint2_frozen_gpt"]["E_COMMON"][k_key]["arms"]
        print(f"\n--- {k_key} ({ep1['u5_safe_flat']['by_group']['all']['fallback_count']}/26 fallback on u5_safe_flat) ---")
        for arm in key_arms:
            g1 = ep1[arm]["by_group"]["all"]
            g2 = ep2[arm]["gpt_results"]["overall"]
            print(
                f"  {arm:34s} | L2={g1['relative_complex_l2']:.4f} "
                f"NT={g1['negative_transfer_count']:2d}/26 FB={g1['fallback_count']:2d}/26 | "
                f"GPT unsort={g2['unsorted_bin_accuracy']*100:5.2f}% "
                f"rank={g2['gpt']['rank_accuracy']*100:5.2f}% "
                f"full={g2['gpt']['full_panels_correct']:3d}/676"
            )


if __name__ == "__main__":
    main()
