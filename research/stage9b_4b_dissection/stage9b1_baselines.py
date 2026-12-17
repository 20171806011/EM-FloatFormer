"""Matched-budget zero-intrusion baselines (`L8_last_prose`, `S2_F3`, `A3_fixed_rule`)
and temperature-calibrated evaluation helpers for Stage 9B-1.
"""
from __future__ import annotations

import math
import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import logsumexp
import torch
import torch.nn as nn
import torch.nn.functional as F

from clean_task_a import (
    build_clean_prehost_features,
    parse_fixed_rule_a3_clean,
    score_routing_vectors,
)


def rmsnorm_np(x: np.ndarray, eps: float = 1e-6) -> np.ndarray:
    arr = np.asarray(x, dtype=np.float32)
    rms = np.sqrt(np.mean(arr * arr, axis=-1, keepdims=True) + float(eps))
    return (arr / rms).astype(np.float32)


def binary_logits_nll_acc(logits_2c: np.ndarray, y: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    z = np.asarray(logits_2c, dtype=np.float64)
    labels = np.asarray(y, dtype=np.int64)
    lse = logsumexp(z, axis=-1)
    nll = lse - z[np.arange(len(labels)), labels]
    acc = (np.argmax(z, axis=-1) == labels).astype(np.float64)
    return nll, acc


def fit_temperature_scaling_dev(
    logits_dev: np.ndarray,
    y_dev: np.ndarray,
    logits_eval: Dict[str, np.ndarray],
    t_bounds: Tuple[float, float] = (0.05, 50.0),
) -> Dict[str, Any]:
    z_dv = np.asarray(logits_dev, dtype=np.float64)
    y_dv = np.asarray(y_dev, dtype=np.int64)
    raw_dv_nll, _ = binary_logits_nll_acc(z_dv, y_dv)

    def _obj(log_t: float) -> float:
        inv_t = math.exp(-log_t)
        nll, _ = binary_logits_nll_acc(z_dv * inv_t, y_dv)
        return float(np.mean(nll))

    res = minimize_scalar(
        _obj,
        bounds=(math.log(t_bounds[0]), math.log(t_bounds[1])),
        method="bounded",
        options={"xatol": 1e-7},
    )
    t_opt = float(math.exp(float(res.x)))
    cal_dv_nll, _ = binary_logits_nll_acc(z_dv / t_opt, y_dv)
    if float(np.mean(cal_dv_nll)) > float(np.mean(raw_dv_nll)):
        t_opt = 1.0

    eval_out: Dict[str, Dict[str, np.ndarray]] = {}
    for k, z_ev in logits_eval.items():
        z_cal = np.asarray(z_ev, dtype=np.float64) / t_opt
        nll_e, acc_e = binary_logits_nll_acc(z_cal, y_dv if k == "dev" else np.zeros(len(z_cal), dtype=np.int64))
        eval_out[k] = {"logits_cal": z_cal, "_nll_dummy": nll_e, "_acc_dummy": acc_e}
    return {"optimal_T": t_opt, "dev_nll_cal": float(np.mean(cal_dv_nll)), "eval": eval_out}


def _train_binary_and_routing_head(
    x_tr: np.ndarray,
    y_tr: np.ndarray,
    h_tr: np.ndarray,
    x_dv: np.ndarray,
    y_dv: np.ndarray,
    h_dv: np.ndarray,
    eval_x: Dict[str, np.ndarray],
    arch: str,
    wd_grid: Sequence[float],
    hidden_width: int = 128,
    epochs: int = 120,
    lr: float = 3e-3,
    seed: int = 20260920,
) -> Dict[str, Any]:
    """Train matched-budget Task A classifier + routing head on `(x_tr, y_tr, h_tr)`, select on dev."""
    in_dim = int(x_tr.shape[1])
    xt = torch.from_numpy(x_tr.astype(np.float32))
    xd = torch.from_numpy(x_dv.astype(np.float32))
    yt = torch.from_numpy(y_tr.astype(np.int64))
    yd = torch.from_numpy(y_dv.astype(np.int64))
    ht = torch.from_numpy(h_tr.astype(np.float32))
    xe = {k: torch.from_numpy(v.astype(np.float32)) for k, v in eval_x.items()}

    def _build_model(wd_seed: int) -> Tuple[nn.Module, nn.Module]:
        torch.manual_seed(wd_seed)
        if arch == "affine":
            cls_net: nn.Module = nn.Linear(in_dim, 2)
        elif arch == "mlp":
            cls_net = nn.Sequential(
                nn.LayerNorm(in_dim),
                nn.Linear(in_dim, hidden_width),
                nn.GELU(),
                nn.Dropout(0.15),
                nn.Linear(hidden_width, 2),
            )
        else:
            raise ValueError(f"Unknown arch={arch!r}")
        route_net = nn.Linear(in_dim, 8)
        return cls_net, route_net

    best_dv_nll = float("inf")
    best_cls_sd = None
    best_wd = wd_grid[0]
    for wd in wd_grid:
        cls_net, _ = _build_model(seed + 11)
        opt = torch.optim.AdamW(cls_net.parameters(), lr=lr, weight_decay=float(wd))
        loc_best = float("inf")
        loc_sd = None
        for ep in range(epochs):
            cls_net.train()
            opt.zero_grad(set_to_none=True)
            loss = F.cross_entropy(cls_net(xt), yt)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(cls_net.parameters(), 1.0)
            opt.step()
            if (ep + 1) % 10 == 0 or ep == epochs - 1:
                cls_net.eval()
                with torch.no_grad():
                    dv_l = float(F.cross_entropy(cls_net(xd), yd).item())
                if dv_l < loc_best:
                    loc_best = dv_l
                    loc_sd = {k: v.detach().clone() for k, v in cls_net.state_dict().items()}
        if loc_best < best_dv_nll:
            best_dv_nll = loc_best
            best_cls_sd = loc_sd
            best_wd = wd

    cls_best, route_best = _build_model(seed + 11)
    assert best_cls_sd is not None
    cls_best.load_state_dict(best_cls_sd)
    cls_best.eval()

    # Fit routing ridge/linear predictor on train, pick best wd on dev cos^2
    best_c2 = -1.0
    best_r_sd = None
    for wd_r in (0.1, 1.0, 10.0, 50.0):
        torch.manual_seed(seed + 53)
        r_net = nn.Linear(in_dim, 8)
        opt_r = torch.optim.AdamW(r_net.parameters(), lr=1e-2, weight_decay=wd_r)
        for _ in range(100):
            opt_r.zero_grad(set_to_none=True)
            pred_u = r_net(xt)
            loss_r = F.mse_loss(pred_u, ht)
            loss_r.backward()
            opt_r.step()
        with torch.no_grad():
            u_dv = r_net(xd).numpy().astype(np.float64)
            u_dv /= np.maximum(np.linalg.norm(u_dv, axis=-1, keepdims=True), 1e-12)
            c2 = float(np.mean(np.sum(h_dv * u_dv, axis=-1) ** 2))
        if c2 > best_c2:
            best_c2 = c2
            best_r_sd = {k: v.detach().clone() for k, v in r_net.state_dict().items()}
    assert best_r_sd is not None
    route_best.load_state_dict(best_r_sd)
    route_best.eval()

    cls_params = int(sum(p.numel() for p in cls_best.parameters()))
    route_params = int(sum(p.numel() for p in route_best.parameters()))

    with torch.no_grad():
        dv_logits = cls_best(xd).numpy().astype(np.float64)
        ev_logits = {k: cls_best(xe[k]).numpy().astype(np.float64) for k in eval_x}
        ev_u = {k: route_best(xe[k]).numpy().astype(np.float64) for k in eval_x}

    tcal = fit_temperature_scaling_dev(dv_logits, y_dv, ev_logits)
    return {
        "cls_param_count": cls_params,
        "route_param_count": route_params,
        "total_param_count": cls_params + route_params,
        "best_wd": float(best_wd),
        "optimal_T": tcal["optimal_T"],
        "dev_nll_cal": tcal["dev_nll_cal"],
        "eval_logits_cal": {k: v["logits_cal"] for k, v in tcal["eval"].items()},
        "eval_u_pred": ev_u,
    }


def _summarize_task_a_eval(
    arm_name: str,
    logits_cal: np.ndarray,
    u_pred: np.ndarray,
    te_split: Dict[str, Any],
    param_count: int,
    frozen_layers_run: int,
    extra: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    nll_arr, acc_arr = binary_logits_nll_acc(logits_cal, te_split["y_1a"])
    oos = te_split["is_out_of_schema"].astype(bool)
    ins = ~oos
    kinds = te_split["kinds"]
    k2_sw_mask = np.array([k in ("unseen_k2_ab", "unseen_k2_ba") for k in kinds], dtype=bool)
    rout = score_routing_vectors(
        te_split["h_joint"], u_pred, te_split["xi_fresh"], te_split["active_eps"], te_split["y_route"]
    )
    out: Dict[str, Any] = {
        "arm_name": arm_name,
        "param_count": int(param_count),
        "frozen_layers_run": int(frozen_layers_run),
        "unseen_acc": float(np.mean(acc_arr)),
        "unseen_nll": float(np.mean(nll_arr)),
        "in_schema_acc": float(np.mean(acc_arr[ins])),
        "in_schema_nll": float(np.mean(nll_arr[ins])),
        "out_of_schema_acc": float(np.mean(acc_arr[oos])),
        "out_of_schema_nll": float(np.mean(nll_arr[oos])),
        "k2_order_swapped_acc": float(np.mean(acc_arr[k2_sw_mask])) if np.any(k2_sw_mask) else None,
        "k2_order_swapped_nll": float(np.mean(nll_arr[k2_sw_mask])) if np.any(k2_sw_mask) else None,
        "routing_cos2": rout["mean_cos2"],
        "routing_cos_signed": rout["mean_cos_signed"],
        "routing_cond_gain": rout["mean_cond_gain"],
        "routing_post_read_acc": rout["post_read_acc"],
        "routing_post_read_nll": rout["post_read_nll"],
        "_acc_arr": acc_arr,
        "_nll_arr": nll_arr,
        "_u_pred": u_pred,
    }
    if extra:
        out.update(extra)
    return out


def evaluate_zero_intrusion_baselines_task_a(
    panel: Dict[str, Any],
    taps_c16: np.ndarray,
    taps_erased_te: np.ndarray,
    taps_mismatched_te: np.ndarray,
    taps_swap_te: np.ndarray,
    depth_indices: Sequence[int],
    fast_mode: bool = False,
    seed: int = 20260920,
) -> Dict[str, Dict[str, Any]]:
    """Evaluate all zero-intrusion Task A baselines under matched visible info & budgets:
      - L8_last_prose (tier1_affine, tier2_gelu96, matched_328k_mlp128)
      - S2_multitap_F3 (tier1_affine, matched_328k_mlp32)
      - A3_fixed_rule (schema-only order-blind parser + shared x_pre)
    """
    tr_s, tr_e = panel["split_slices"]["train"]
    dv_s, dv_e = panel["split_slices"]["dev"]
    te_s, te_e = panel["split_slices"]["test"]
    tr, dv, te = panel["splits"]["train"], panel["splits"]["dev"], panel["splits"]["test"]

    epochs = 45 if fast_mode else 120
    results: Dict[str, Dict[str, Any]] = {}

    # 1. L8_last_prose (`di=0, pi=1`)
    l8_tr = rmsnorm_np(taps_c16[tr_s:tr_e, 0, 1, :])
    l8_dv = rmsnorm_np(taps_c16[dv_s:dv_e, 0, 1, :])
    l8_te = rmsnorm_np(taps_c16[te_s:te_e, 0, 1, :])

    for tag, arch, hw, wd_g in (
        ("L8_last_prose_tier1_affine", "affine", 0, (1e-2, 1e-1, 1.0, 5.0, 20.0)),
        ("L8_last_prose_tier2_gelu96", "mlp", 96, (1e-2, 1e-1, 5e-1)),
        ("L8_last_prose_matched_328k", "mlp", 128, (1e-2, 1e-1, 5e-1)),
    ):
        fit = _train_binary_and_routing_head(
            l8_tr, tr["y_1a"], tr["h_joint"],
            l8_dv, dv["y_1a"], dv["h_joint"],
            {"test": l8_te},
            arch=arch,
            wd_grid=wd_g if not fast_mode else wd_g[:2],
            hidden_width=hw,
            epochs=epochs,
            lr=3e-2 if arch == "affine" else 3e-3,
            seed=seed,
        )
        results[tag] = _summarize_task_a_eval(
            tag, fit["eval_logits_cal"]["test"], fit["eval_u_pred"]["test"], te,
            param_count=fit["cls_param_count"], frozen_layers_run=int(depth_indices[0]),
            extra={"dev_nll_cal": fit["dev_nll_cal"], "route_param_count": fit["route_param_count"]},
        )

    # 2. S2 Multi-Tap Schur/BLUE Fusion F3 = [L8_soft, L8_prose, L16_soft, L24_soft]
    def _f3_concat(arr: np.ndarray, s0: int, s1: int) -> np.ndarray:
        return np.concatenate(
            [
                rmsnorm_np(arr[s0:s1, 0, 0, :]),
                rmsnorm_np(arr[s0:s1, 0, 1, :]),
                rmsnorm_np(arr[s0:s1, 1, 0, :]),
                rmsnorm_np(arr[s0:s1, 2, 0, :]),
            ],
            axis=-1,
        )

    f3_tr = _f3_concat(taps_c16, tr_s, tr_e)
    f3_dv = _f3_concat(taps_c16, dv_s, dv_e)
    f3_te = _f3_concat(taps_c16, te_s, te_e)
    f3_er = _f3_concat(taps_erased_te, 0, te["n_packets"])
    f3_mm = _f3_concat(taps_mismatched_te, 0, te["n_packets"])
    f3_sw = _f3_concat(taps_swap_te, 0, te["n_packets"])

    for tag, arch, hw, wd_g in (
        ("S2_F3_tier1_affine", "affine", 0, (1e-2, 1e-1, 1.0, 5.0, 20.0)),
        ("S2_F3_matched_328k", "mlp", 32, (1e-2, 1e-1, 5e-1)),
    ):
        fit = _train_binary_and_routing_head(
            f3_tr, tr["y_1a"], tr["h_joint"],
            f3_dv, dv["y_1a"], dv["h_joint"],
            {"test": f3_te, "erased": f3_er, "mismatched": f3_mm, "swap": f3_sw},
            arch=arch,
            wd_grid=wd_g if not fast_mode else wd_g[:2],
            hidden_width=hw,
            epochs=epochs,
            lr=3e-2 if arch == "affine" else 3e-3,
            seed=seed + 100,
        )
        results[tag] = _summarize_task_a_eval(
            tag, fit["eval_logits_cal"]["test"], fit["eval_u_pred"]["test"], te,
            param_count=fit["cls_param_count"], frozen_layers_run=int(depth_indices[2]),
            extra={"dev_nll_cal": fit["dev_nll_cal"], "route_param_count": fit["route_param_count"]},
        )

    # 3. A3 Fixed Rule (schema-only order-blind parser + identical clean x_pre; ZERO oracle OOS flag)
    x_pre_tr = build_clean_prehost_features(tr["words_8"], tr["fam_ids"], mode="c16")
    x_pre_dv = build_clean_prehost_features(dv["words_8"], dv["fam_ids"], mode="c16")
    x_pre_te = build_clean_prehost_features(te["words_8"], te["fam_ids"], mode="c16")

    sch_tr = np.stack([parse_fixed_rule_a3_clean(q)["schema_vec"] for q in tr["queries"]], axis=0)
    sch_dv = np.stack([parse_fixed_rule_a3_clean(q)["schema_vec"] for q in dv["queries"]], axis=0)
    sch_te = np.stack([parse_fixed_rule_a3_clean(q)["schema_vec"] for q in te["queries"]], axis=0)

    # Compact low-parameter bilinear / schema-gated rule (<= 64 calibrated scalar weights on 6 primitives + schema)
    # Plus matched-input linear concatenation [x_pre, sch_vec]
    a3_tr = np.concatenate([x_pre_tr, sch_tr], axis=-1)
    a3_dv = np.concatenate([x_pre_dv, sch_dv], axis=-1)
    a3_te = np.concatenate([x_pre_te, sch_te], axis=-1)

    fit_a3_lin = _train_binary_and_routing_head(
        a3_tr, tr["y_1a"], tr["h_joint"],
        a3_dv, dv["y_1a"], dv["h_joint"],
        {"test": a3_te},
        arch="affine",
        wd_grid=(1e-2, 1e-1, 1.0, 5.0),
        epochs=epochs,
        lr=3e-2,
        seed=seed + 200,
    )
    results["A3_fixed_rule_linear"] = _summarize_task_a_eval(
        "A3_fixed_rule_linear", fit_a3_lin["eval_logits_cal"]["test"], fit_a3_lin["eval_u_pred"]["test"], te,
        param_count=fit_a3_lin["cls_param_count"], frozen_layers_run=0,
        extra={"dev_nll_cal": fit_a3_lin["dev_nll_cal"]},
    )

    # Bilinear order-blind rule: [x_pre * sch_prim_j] interaction features (still strictly order-blind & schema-only!)
    def _a3_bilinear(xp: np.ndarray, sv: np.ndarray) -> np.ndarray:
        # Take per-window cosine/sine/radial (24d/win -> 192d) and outer/gating with 6 prim_counts + pol + op_counts
        prim_c = sv[:, :6]  # (N, 6)
        pol = sv[:, 8:9]    # (N, 1)
        # Compact bilinear: project xp[:, :192] (8x24) -> (N, 6) and gate with prim_c
        return np.concatenate([xp, sv, (xp[:, :6] * prim_c), pol * np.ones((len(xp), 1), dtype=np.float32)], axis=-1)

    fit_a3_mlp = _train_binary_and_routing_head(
        _a3_bilinear(x_pre_tr, sch_tr), tr["y_1a"], tr["h_joint"],
        _a3_bilinear(x_pre_dv, sch_dv), dv["y_1a"], dv["h_joint"],
        {"test": _a3_bilinear(x_pre_te, sch_te)},
        arch="mlp",
        wd_grid=(1e-2, 1e-1, 5e-1),
        hidden_width=64,
        epochs=epochs,
        lr=3e-3,
        seed=seed + 210,
    )
    results["A3_fixed_rule_bilinear_order_blind"] = _summarize_task_a_eval(
        "A3_fixed_rule_bilinear_order_blind", fit_a3_mlp["eval_logits_cal"]["test"], fit_a3_mlp["eval_u_pred"]["test"], te,
        param_count=fit_a3_mlp["cls_param_count"], frozen_layers_run=0,
        extra={"dev_nll_cal": fit_a3_mlp["dev_nll_cal"]},
    )

    return results
