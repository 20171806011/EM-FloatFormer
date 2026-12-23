"""Stage 22C Offline Early-Layer Linear Probe Diagnostics (`Z, X, h^(0), h^(1), h^(2), h^(3)`).

Purely offline mechanistic diagnostic suite (NEVER fed back into training weights or loss!):
1. Extracts signal-token representations `(Z, X, h^(0), h^(1), h^(2), h^(3))` strictly BEFORE
   any late query (prefix + 10 signal tokens only, under `torch.no_grad()`).
2. Fits closed-form L2-regularized linear probes (exact FP64 primal/dual ridge, zero test leakage,
   train-only centering and RMS scaling) on independent `probe_train` roots and evaluates on
   strictly disjoint `probe_test` roots across all five diagnostic targets:
   - `atomic_physical_state`: continuous 4D phase `(re0, im0, re1, im1)` regression (`R^2`, `MAE`)
     and binary `h0`/`h1` reversal detection (`dot(h0, h1) < 0`).
   - `slot`: 10-way row identity (`S0..S3, P01..P23`), slot validity classification, and `start_blk`
     continuous regression.
   - `directed_edge`: directed `SIGN` (2-way) and directed `AXIS` (3-way) probes over
     `[feat[u], feat[v], feat[pair(u,v)]]`, plus canonical undirected pair-row `SIGN`.
   - `phase_class`: 4-way Z4 `h0` phase classification on pair rows and directed `PHASE` roots.
   - `counterfactual_flip`: paired difference probes (`SIGN` flip direction, 4-way `JUMP` slot
     localization) plus counterfactual L2/cosine signal preservation ratio across layers `0..3`.
"""
from __future__ import annotations

import math
import time
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn.functional as F

from research.stage20_rcg_rnd.data_s20 import (
    MAX_SLOTS,
    PAIR_INDICES,
    S20AtomicRoot,
    canonicalize_state_and_aliases,
    encode_s20_state_to_307d_rows,
    extract_s20_operator_state,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    S20HostBundle,
    _forward_accepts_logits_to_keep_kw,
    _locate_text_layers,
    build_causal_gate_mask,
    modality_gate_context,
    render_s20_chat_segments,
)

from . import S22C_NUM_OP_ROWS, S22C_RAW_24_DIM
from .frontend_s22c import S22CBContFrontend

_PLACEHOLDER_SUFFIX: str = "\n</iq_signal>\nBindings: Cedar=S0\nTask: JUMP\nA=CLEAN\nReply:"
_PAIR_INDEX_LOOKUP: dict[tuple[int, int], int] = {p: idx for idx, p in enumerate(PAIR_INDICES)}


def _pair_row_idx(u: int, v: int) -> int:
    lo, hi = (int(u), int(v)) if int(u) < int(v) else (int(v), int(u))
    return MAX_SLOTS + _PAIR_INDEX_LOOKUP[(lo, hi)]


def _z4_axis_from_int(r0: int, m0: int) -> int | None:
    if abs(r0) == abs(m0) or (r0 == 0 and m0 == 0):
        return None
    if abs(r0) > abs(m0):
        return 0 if r0 > 0 else 2
    return 1 if m0 > 0 else 3


# ---------------------------------------------------------------------------
# Closed-Form FP64 Primal/Dual Ridge Regression & Linear Classification
# ---------------------------------------------------------------------------

def _standardize_train_test(
    x_tr: np.ndarray,
    x_te: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Train-only mean centering and single scalar RMS scaling (equalizes regularization across dims)."""
    x_tr64 = np.asarray(x_tr, dtype=np.float64)
    x_te64 = np.asarray(x_te, dtype=np.float64)
    mu = np.mean(x_tr64, axis=0, keepdims=True)
    c_tr = x_tr64 - mu
    c_te = x_te64 - mu
    sq_norms = np.sum(c_tr * c_tr, axis=1)
    scale = math.sqrt(float(np.mean(sq_norms))) if sq_norms.size else 1.0
    if scale < 1e-8 or not math.isfinite(scale):
        scale = 1.0
    return c_tr / scale, c_te / scale


def _solve_ridge_fp64(
    x_tr: np.ndarray,
    y_tr: np.ndarray,
    x_te: np.ndarray,
    *,
    lam: float = 1.0,
) -> tuple[np.ndarray, np.ndarray]:
    """Exact closed-form FP64 ridge regression with unpenalized intercept (primal if D<=N else dual).

    Uses `torch.linalg.solve` on CPU FP64 tensors to avoid cross-library OpenMP runtime clashes
    between PyTorch and NumPy/MKL LAPACK on Windows.
    """
    z_tr_np, z_te_np = _standardize_train_test(x_tr, x_te)
    z_tr = torch.from_numpy(np.ascontiguousarray(z_tr_np, dtype=np.float64))
    z_te = torch.from_numpy(np.ascontiguousarray(z_te_np, dtype=np.float64))
    y_tr_t = torch.from_numpy(np.ascontiguousarray(y_tr, dtype=np.float64))
    if y_tr_t.ndim == 1:
        y_tr_t = y_tr_t.unsqueeze(1)

    n_tr, d = int(z_tr.shape[0]), int(z_tr.shape[1])
    y_mu = y_tr_t.mean(dim=0, keepdim=True)
    yc_tr = y_tr_t - y_mu

    reg = max(1e-8, float(lam))
    if d <= n_tr:
        gram = z_tr.T @ z_tr
        gram.diagonal().add_(reg)
        w = torch.linalg.solve(gram, z_tr.T @ yc_tr)
        pred_tr = z_tr @ w + y_mu
        pred_te = z_te @ w + y_mu
    else:
        kern = z_tr @ z_tr.T
        kern.diagonal().add_(reg)
        alpha = torch.linalg.solve(kern, yc_tr)
        pred_tr = (z_tr @ (z_tr.T @ alpha)) + y_mu
        pred_te = (z_te @ (z_tr.T @ alpha)) + y_mu
    return pred_tr.numpy(), pred_te.numpy()


def fit_eval_ridge_regression(
    x_tr: np.ndarray,
    y_tr: np.ndarray,
    x_te: np.ndarray,
    y_te: np.ndarray,
    *,
    lam: float = 1.0,
) -> dict[str, Any]:
    if len(x_tr) < 2 or len(x_te) < 1:
        return {"n_train": int(len(x_tr)), "n_test": int(len(x_te)), "skipped": True}
    y_tr64 = np.asarray(y_tr, dtype=np.float64)
    y_te64 = np.asarray(y_te, dtype=np.float64)
    if y_tr64.ndim == 1:
        y_tr64 = y_tr64[:, None]
    if y_te64.ndim == 1:
        y_te64 = y_te64[:, None]

    pred_tr, pred_te = _solve_ridge_fp64(x_tr, y_tr64, x_te, lam=lam)

    def _r2(y_true: np.ndarray, y_pred: np.ndarray) -> float:
        ss_res = float(np.sum((y_true - y_pred) ** 2))
        ss_tot = float(np.sum((y_true - np.mean(y_true, axis=0, keepdims=True)) ** 2))
        if ss_tot <= 1e-12:
            return 1.0 if ss_res <= 1e-12 else 0.0
        return float(1.0 - ss_res / ss_tot)

    return {
        "n_train": int(len(x_tr)),
        "n_test": int(len(x_te)),
        "train_r2": _r2(y_tr64, pred_tr),
        "test_r2": _r2(y_te64, pred_te),
        "train_mae": float(np.mean(np.abs(y_tr64 - pred_tr))),
        "test_mae": float(np.mean(np.abs(y_te64 - pred_te))),
        "test_mse": float(np.mean((y_te64 - pred_te) ** 2)),
    }


def fit_eval_ridge_classifier(
    x_tr: np.ndarray,
    y_tr: np.ndarray,
    x_te: np.ndarray,
    y_te: np.ndarray,
    *,
    num_classes: int,
    lam: float = 1.0,
) -> dict[str, Any]:
    if len(x_tr) < 2 or len(x_te) < 1:
        return {"n_train": int(len(x_tr)), "n_test": int(len(x_te)), "skipped": True}
    yi_tr = np.asarray(y_tr, dtype=np.int64).reshape(-1)
    yi_te = np.asarray(y_te, dtype=np.int64).reshape(-1)
    c = int(num_classes)
    oh_tr = np.zeros((len(yi_tr), c), dtype=np.float64)
    oh_tr[np.arange(len(yi_tr)), yi_tr] = 1.0
    scores_tr, scores_te = _solve_ridge_fp64(x_tr, oh_tr, x_te, lam=lam)
    pred_tr = np.argmax(scores_tr, axis=1)
    pred_te = np.argmax(scores_te, axis=1)
    return {
        "n_train": int(len(yi_tr)),
        "n_test": int(len(yi_te)),
        "num_classes": c,
        "chance": 1.0 / float(c),
        "train_acc": float(np.mean(pred_tr == yi_tr)),
        "test_acc": float(np.mean(pred_te == yi_te)),
        "test_correct": int(np.sum(pred_te == yi_te)),
    }


# ---------------------------------------------------------------------------
# Signal-Position Representation Extraction: `(Z, X, h0, h1, h2, h3)`
# ---------------------------------------------------------------------------

@torch.no_grad()
def extract_early_layer_reps_for_page(
    bundle: S20HostBundle,
    frontend: S22CBContFrontend,
    page: np.ndarray,
    *,
    prefix_ids: Sequence[int],
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    target_layers: Sequence[int] = (0, 1, 2, 3),
) -> tuple[dict[str, np.ndarray], Any]:
    """Extract `[10, D]` FP32 numpy arrays for `Z`, `X`, and decoder layers `h0..h3` BEFORE any late query."""
    dev = bundle.device
    dt = bundle.dtype

    st_raw = extract_s20_operator_state(page, mode="full")
    st, _, _ = canonicalize_state_and_aliases(st_raw)
    rows_307 = encode_s20_state_to_307d_rows(st).to(device=dev)

    z_64, _, _ = frontend.encode_rows_24_to_64_unit(rows_307)
    z_24_np = z_64[:, :S22C_RAW_24_DIM].detach().to(device="cpu", dtype=torch.float32).numpy().copy()

    sig_emb = frontend.lift_rows(rows_307, out_dtype=dt, state_sha256=st.state_sha256)
    x_np = sig_emb.detach().to(device="cpu", dtype=torch.float32).numpy().copy()
    if sig_emb.ndim == 2:
        sig_emb = sig_emb.unsqueeze(0)

    embed_layer = bundle.model.get_input_embeddings()
    p_emb = embed_layer(torch.tensor([list(prefix_ids)], dtype=torch.long, device=dev)).to(dtype=dt)
    in_emb = torch.cat([p_emb, sig_emb], dim=1)
    n_p = int(p_emb.shape[1])
    n_sig = int(sig_emb.shape[1])
    assert n_sig == S22C_NUM_OP_ROWS
    seq_len = int(in_emb.shape[1])

    sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=dev)
    sig_mask[0, n_p : n_p + n_sig] = True
    attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=dev)
    pos_ids = torch.arange(seq_len, dtype=torch.long, device=dev).unsqueeze(0)
    g_state, _ = build_causal_gate_mask(
        gate_mode,
        batch_size=1,
        seq_len=seq_len,
        signal_token_mask=sig_mask,
        device=dev,
    )

    _, layers = _locate_text_layers(bundle.model)
    valid_layers = [int(li) for li in target_layers if 0 <= int(li) < len(layers)]
    captured: dict[str, np.ndarray] = {}
    handles = []

    def _make_hook(layer_key: str) -> Any:
        def _hook(_mod: Any, _inp: Any, out: Any) -> None:
            h_t = out[0] if isinstance(out, tuple) else out
            captured[layer_key] = (
                h_t[0, n_p : n_p + n_sig, :].detach().to(device="cpu", dtype=torch.float32).numpy().copy()
            )
        return _hook

    try:
        for li in valid_layers:
            handles.append(layers[li].register_forward_hook(_make_hook(f"h{li}")))
        ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(bundle.model) else {}
        with modality_gate_context(g_state):
            bundle.model(
                inputs_embeds=in_emb,
                attention_mask=attn_mask,
                position_ids=pos_ids,
                use_cache=False,
                return_dict=True,
                **ltk_kw,
            )
    finally:
        for h in handles:
            h.remove()

    reps: dict[str, np.ndarray] = {"Z": z_24_np, "X": x_np}
    for li in valid_layers:
        key = f"h{li}"
        if key not in captured:
            raise RuntimeError(f"Failed to capture hidden state for layer {li}")
        reps[key] = captured[key]
    return reps, st


# ---------------------------------------------------------------------------
# Offline Probe Dataset Assembly & Full Runner
# ---------------------------------------------------------------------------

def _collect_split_features_and_targets(
    bundle: S20HostBundle,
    frontend: S22CBContFrontend,
    roots: Sequence[S20AtomicRoot],
    *,
    prefix_ids: Sequence[int],
    gate_mode: Literal["frozen", "prefix_latched"],
    target_layers: Sequence[int],
) -> tuple[list[str], dict[str, dict[str, list[Any]]]]:
    rep_keys: list[str] | None = None
    buckets: dict[str, dict[str, list[Any]]] = {}

    def _ensure_keys(keys: list[str]) -> None:
        nonlocal rep_keys
        if rep_keys is not None:
            return
        rep_keys = list(keys)
        for rk in rep_keys:
            buckets[rk] = {
                # 1. atomic_physical_state
                "phys_phase_x": [],
                "phys_phase_y": [],
                "phys_jump_edge_x": [],
                "phys_jump_edge_y": [],
                # 2. slot
                "row_id_x": [],
                "row_id_y": [],
                "slot_valid_x": [],
                "slot_valid_y": [],
                "slot_sb_x": [],
                "slot_sb_y": [],
                # 3. directed_edge
                "dir_sign_x": [],
                "dir_sign_y": [],
                "pair_sign_x": [],
                "pair_sign_y": [],
                "dir_axis_x": [],
                "dir_axis_y": [],
                # 4. phase_class
                "pair_z4_x": [],
                "pair_z4_y": [],
                "dir_phase_x": [],
                "dir_phase_y": [],
                # 5. counterfactual_flip
                "cf_sign_diff_x": [],
                "cf_sign_diff_y": [],
                "cf_jump_diff_x": [],
                "cf_jump_diff_y": [],
                "cf_rel_l2_pair_rows": [],
                "cf_target_cos_dist": [],
            }

    axis_lbl_to_id = {"POS": 0, "NEG": 1, "NON_ORTHO": 2}

    for r in roots:
        reps_a, st_a = extract_early_layer_reps_for_page(
            bundle, frontend, r.page_a, prefix_ids=prefix_ids, gate_mode=gate_mode, target_layers=target_layers
        )
        reps_b, st_b = extract_early_layer_reps_for_page(
            bundle, frontend, r.page_b, prefix_ids=prefix_ids, gate_mode=gate_mode, target_layers=target_layers
        )
        _ensure_keys(list(reps_a.keys()))
        assert rep_keys is not None

        for rk in rep_keys:
            bkt = buckets[rk]
            fa = reps_a[rk]  # [10, D]
            fb = reps_b[rk]  # [10, D]

            # Per-page targets (both page_a and page_b)
            for feat, st, q in ((fa, st_a, r.query_a), (fb, st_b, r.query_b)):
                # Row identity (10-way) & slot validity / start_blk
                for row_i in range(S22C_NUM_OP_ROWS):
                    bkt["row_id_x"].append(feat[row_i])
                    bkt["row_id_y"].append(row_i)
                for s_i, (v, sb, _p0, _p1) in enumerate(st.slot_rows):
                    bkt["slot_valid_x"].append(feat[s_i])
                    bkt["slot_valid_y"].append(int(v))
                    if int(v) == 1:
                        bkt["slot_sb_x"].append(feat[s_i])
                        bkt["slot_sb_y"].append(float(sb) / 64.0)

                # Valid pair rows -> continuous 4D phase + Z4 phase class + jump edge dot<0
                for p_i, (v, r0, m0, r1, m1) in enumerate(st.pair_rows):
                    if int(v) != 1:
                        continue
                    prow = feat[MAX_SLOTS + p_i]
                    bkt["phys_phase_x"].append(prow)
                    bkt["phys_phase_y"].append(
                        np.array([r0 / 127.0, m0 / 127.0, r1 / 127.0, m1 / 127.0], dtype=np.float64)
                    )
                    z4_k = _z4_axis_from_int(r0, m0)
                    if z4_k is not None:
                        bkt["pair_z4_x"].append(prow)
                        bkt["pair_z4_y"].append(z4_k)
                    if r.atom_class == "JUMP":
                        dot = int(r0) * int(r1) + int(m0) * int(m1)
                        bkt["phys_jump_edge_x"].append(prow)
                        bkt["phys_jump_edge_y"].append(1 if dot < 0 else 0)

                # Directed edge & phase class targets
                if r.atom_class == "SIGN":
                    u, v = int(q.expr_spec["u"]), int(q.expr_spec["v"])
                    pr_idx = _pair_row_idx(u, v)
                    bkt["dir_sign_x"].append(np.concatenate([feat[u], feat[v], feat[pr_idx]], axis=0))
                    bkt["dir_sign_y"].append(1 if q.truth_fields["label"] == "POS" else 0)
                    # Canonical undirected pair row im_sum > 0
                    _, _r0, m0, _r1, m1 = st.pair_rows[pr_idx - MAX_SLOTS]
                    bkt["pair_sign_x"].append(feat[pr_idx])
                    bkt["pair_sign_y"].append(1 if (m0 + m1) > 0 else 0)
                elif r.atom_class == "AXIS":
                    u, v = int(q.expr_spec["u"]), int(q.expr_spec["v"])
                    pr_idx = _pair_row_idx(u, v)
                    bkt["dir_axis_x"].append(np.concatenate([feat[u], feat[v], feat[pr_idx]], axis=0))
                    bkt["dir_axis_y"].append(axis_lbl_to_id[str(q.truth_fields["label"])])
                elif r.atom_class == "PHASE":
                    u, v = int(q.expr_spec["u"]), int(q.expr_spec["v"])
                    pr_idx = _pair_row_idx(u, v)
                    bkt["dir_phase_x"].append(np.concatenate([feat[u], feat[v], feat[pr_idx]], axis=0))
                    bkt["dir_phase_y"].append(int(q.truth_fields["k"]))

            # Counterfactual pair diagnostics & flip probes
            diff_pairs = fa[MAX_SLOTS:] - fb[MAX_SLOTS:]
            norm_a = math.sqrt(float(np.sum(fa[MAX_SLOTS:] * fa[MAX_SLOTS:])))
            norm_b = math.sqrt(float(np.sum(fb[MAX_SLOTS:] * fb[MAX_SLOTS:])))
            denom = 0.5 * (norm_a + norm_b)
            bkt["cf_rel_l2_pair_rows"].append(
                math.sqrt(float(np.sum(diff_pairs * diff_pairs))) / max(1e-12, denom)
            )

            if r.atom_class in ("SIGN", "AXIS", "PHASE"):
                u, v = int(r.query_a.expr_spec["u"]), int(r.query_a.expr_spec["v"])
                pr_idx = _pair_row_idx(u, v)
                va_t = torch.from_numpy(fa[pr_idx]).unsqueeze(0)
                vb_t = torch.from_numpy(fb[pr_idx]).unsqueeze(0)
                cos_ab = float(F.cosine_similarity(va_t, vb_t).item())
                bkt["cf_target_cos_dist"].append(1.0 - cos_ab)
                if r.atom_class == "SIGN":
                    bkt["cf_sign_diff_x"].append(fa[pr_idx] - fb[pr_idx])
                    bkt["cf_sign_diff_y"].append(1 if r.query_a.truth_fields["label"] == "POS" else 0)
            elif r.atom_class == "JUMP":
                j_slot = int(r.query_a.meta["jump_slot"])
                a_is_clean = str(r.query_a.truth_fields["label"]) == "CLEAN"
                f_clean, f_jump = (fa, fb) if a_is_clean else (fb, fa)
                bkt["cf_jump_diff_x"].append((f_jump[MAX_SLOTS:] - f_clean[MAX_SLOTS:]).reshape(-1))
                bkt["cf_jump_diff_y"].append(j_slot)
                # Average cosine distance on the 3 edges incident to j_slot
                dists = []
                for p_i, (i_s, j_s) in enumerate(PAIR_INDICES):
                    if j_slot in (i_s, j_s):
                        va_t = torch.from_numpy(fa[MAX_SLOTS + p_i]).unsqueeze(0)
                        vb_t = torch.from_numpy(fb[MAX_SLOTS + p_i]).unsqueeze(0)
                        dists.append(1.0 - float(F.cosine_similarity(va_t, vb_t).item()))
                if dists:
                    bkt["cf_target_cos_dist"].append(sum(dists) / len(dists))

    assert rep_keys is not None
    return rep_keys, buckets


@torch.no_grad()
def run_early_layer_probes(
    bundle: S20HostBundle,
    frontend: S22CBContFrontend,
    *,
    probe_train_roots: Sequence[S20AtomicRoot],
    probe_test_roots: Sequence[S20AtomicRoot],
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    target_layers: Sequence[int] = (0, 1, 2, 3),
    ridge_lambda: float = 1.0,
) -> dict[str, Any]:
    """Run full offline linear probe battery across `(Z, X, h0, h1, h2, h3)` on disjoint train/test splits."""
    if not probe_train_roots or not probe_test_roots:
        raise ValueError("probe_train_roots and probe_test_roots must be non-empty")

    # Fail-closed disjointness verification between probe_train and probe_test
    tr_ids = {r.root_id for r in probe_train_roots}
    te_ids = {r.root_id for r in probe_test_roots}
    if not tr_ids.isdisjoint(te_ids):
        raise ValueError("probe_train_roots and probe_test_roots share root_id(s)!")
    tr_digs = {r.provenance["master_digest"] for r in probe_train_roots}
    te_digs = {r.provenance["master_digest"] for r in probe_test_roots}
    if not tr_digs.isdisjoint(te_digs):
        raise ValueError("probe_train_roots and probe_test_roots share master_digest(s)!")

    t0 = time.monotonic()
    p_ids, _, _ = render_s20_chat_segments(bundle.tokenizer, user_suffix=_PLACEHOLDER_SUFFIX, signal_text=None)

    rep_keys, tr_bkt = _collect_split_features_and_targets(
        bundle, frontend, probe_train_roots, prefix_ids=p_ids, gate_mode=gate_mode, target_layers=target_layers
    )
    rep_keys_te, te_bkt = _collect_split_features_and_targets(
        bundle, frontend, probe_test_roots, prefix_ids=p_ids, gate_mode=gate_mode, target_layers=target_layers
    )
    assert rep_keys == rep_keys_te

    def _arr(xs: list[Any]) -> np.ndarray:
        return np.stack(xs, axis=0) if xs else np.zeros((0, 1), dtype=np.float64)

    layers_report: dict[str, Any] = {}
    for rk in rep_keys:
        tr = tr_bkt[rk]
        te = te_bkt[rk]
        feat_dim = int(tr["row_id_x"][0].shape[0]) if tr["row_id_x"] else 0

        # 1. atomic_physical_state
        phys_phase = fit_eval_ridge_regression(
            _arr(tr["phys_phase_x"]), _arr(tr["phys_phase_y"]),
            _arr(te["phys_phase_x"]), _arr(te["phys_phase_y"]),
            lam=ridge_lambda,
        )
        phys_jump_edge = fit_eval_ridge_classifier(
            _arr(tr["phys_jump_edge_x"]), np.asarray(tr["phys_jump_edge_y"]),
            _arr(te["phys_jump_edge_x"]), np.asarray(te["phys_jump_edge_y"]),
            num_classes=2, lam=ridge_lambda,
        )

        # 2. slot
        slot_row_id = fit_eval_ridge_classifier(
            _arr(tr["row_id_x"]), np.asarray(tr["row_id_y"]),
            _arr(te["row_id_x"]), np.asarray(te["row_id_y"]),
            num_classes=S22C_NUM_OP_ROWS, lam=ridge_lambda,
        )
        slot_valid = fit_eval_ridge_classifier(
            _arr(tr["slot_valid_x"]), np.asarray(tr["slot_valid_y"]),
            _arr(te["slot_valid_x"]), np.asarray(te["slot_valid_y"]),
            num_classes=2, lam=ridge_lambda,
        )
        slot_sb = fit_eval_ridge_regression(
            _arr(tr["slot_sb_x"]), np.asarray(tr["slot_sb_y"]),
            _arr(te["slot_sb_x"]), np.asarray(te["slot_sb_y"]),
            lam=ridge_lambda,
        )

        # 3. directed_edge
        dir_sign = fit_eval_ridge_classifier(
            _arr(tr["dir_sign_x"]), np.asarray(tr["dir_sign_y"]),
            _arr(te["dir_sign_x"]), np.asarray(te["dir_sign_y"]),
            num_classes=2, lam=ridge_lambda,
        )
        pair_sign = fit_eval_ridge_classifier(
            _arr(tr["pair_sign_x"]), np.asarray(tr["pair_sign_y"]),
            _arr(te["pair_sign_x"]), np.asarray(te["pair_sign_y"]),
            num_classes=2, lam=ridge_lambda,
        )
        dir_axis = fit_eval_ridge_classifier(
            _arr(tr["dir_axis_x"]), np.asarray(tr["dir_axis_y"]),
            _arr(te["dir_axis_x"]), np.asarray(te["dir_axis_y"]),
            num_classes=3, lam=ridge_lambda,
        )

        # 4. phase_class
        pair_z4 = fit_eval_ridge_classifier(
            _arr(tr["pair_z4_x"]), np.asarray(tr["pair_z4_y"]),
            _arr(te["pair_z4_x"]), np.asarray(te["pair_z4_y"]),
            num_classes=4, lam=ridge_lambda,
        )
        dir_phase = fit_eval_ridge_classifier(
            _arr(tr["dir_phase_x"]), np.asarray(tr["dir_phase_y"]),
            _arr(te["dir_phase_x"]), np.asarray(te["dir_phase_y"]),
            num_classes=4, lam=ridge_lambda,
        )

        # 5. counterfactual_flip
        cf_sign = fit_eval_ridge_classifier(
            _arr(tr["cf_sign_diff_x"]), np.asarray(tr["cf_sign_diff_y"]),
            _arr(te["cf_sign_diff_x"]), np.asarray(te["cf_sign_diff_y"]),
            num_classes=2, lam=ridge_lambda,
        )
        cf_jump = fit_eval_ridge_classifier(
            _arr(tr["cf_jump_diff_x"]), np.asarray(tr["cf_jump_diff_y"]),
            _arr(te["cf_jump_diff_x"]), np.asarray(te["cf_jump_diff_y"]),
            num_classes=4, lam=ridge_lambda,
        )

        te_rel_l2 = te["cf_rel_l2_pair_rows"]
        te_cos_d = te["cf_target_cos_dist"]
        layers_report[rk] = {
            "feature_dim": feat_dim,
            "atomic_physical_state": {
                "continuous_phase_4d_reg": phys_phase,
                "jump_edge_reversal_binary": phys_jump_edge,
            },
            "slot": {
                "row_identity_10way": slot_row_id,
                "slot_validity_binary": slot_valid,
                "slot_start_blk_reg": slot_sb,
            },
            "directed_edge": {
                "directed_sign_2way": dir_sign,
                "canonical_pair_sign_2way": pair_sign,
                "directed_axis_3way": dir_axis,
            },
            "phase_class": {
                "pair_row_z4_4way": pair_z4,
                "directed_phase_4way": dir_phase,
            },
            "counterfactual_flip": {
                "sign_flip_direction_2way": cf_sign,
                "jump_slot_localization_4way": cf_jump,
                "test_cf_rel_l2_pair_rows_mean": float(np.mean(te_rel_l2)) if te_rel_l2 else 0.0,
                "test_cf_target_cos_dist_mean": float(np.mean(te_cos_d)) if te_cos_d else 0.0,
            },
        }

    return {
        "offline_diagnostic_only": True,
        "frontend_variant": frontend.variant,
        "frontend_regime": frontend.regime,
        "frontend_trainable_params": frontend.trainable_param_count(),
        "gate_mode": gate_mode,
        "ridge_lambda": float(ridge_lambda),
        "n_probe_train_roots": len(probe_train_roots),
        "n_probe_test_roots": len(probe_test_roots),
        "extracted_layers": rep_keys,
        "layers": layers_report,
        "wall_seconds": round(time.monotonic() - t0, 3),
    }


__all__ = [
    "extract_early_layer_reps_for_page",
    "fit_eval_ridge_classifier",
    "fit_eval_ridge_regression",
    "run_early_layer_probes",
]
