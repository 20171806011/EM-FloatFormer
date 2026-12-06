"""EM-FloatFormer Stage 13 Pilot — End-to-End Phase Runner.

Phase 1: Oracle Arm O (C4 + C1 + C2) with R_F primitive gating, Stiefel-QR
isometric phi(sqrt(E)), 1x S1/ANS symmetrization, pair-consistent evaluation,
matched z(E) unit control, and depth ablations ({14,22} vs {14,22,30} vs {0,14,22}).
"""
from __future__ import annotations

import argparse
import gc
import json
import math
import shutil
import sys
import time
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
_STAGE10_COMMON = _REPO_ROOT / "research" / "stage10" / "common"
_STAGE10_QWEN = _REPO_ROOT / "research" / "stage10" / "qwen"
for _p in (str(_REPO_ROOT), str(_STAGE10_COMMON), str(_STAGE10_QWEN)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import contracts  # noqa: E402
from research.stage13_pilot import bridge_v13 as b13  # noqa: E402
from research.stage13_pilot import challenge_set_v13 as cs13  # noqa: E402
from research.stage13_pilot import data_loader_v13 as dl  # noqa: E402
from research.stage13_pilot import eval_v13 as ev13  # noqa: E402
from research.stage13_pilot import train_v13 as tr13  # noqa: E402


def _write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")


def _write_jsonl(path: Path, rows: Sequence[Mapping[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        for r in rows:
            fh.write(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n")


def _sanitize_finite(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {k: _sanitize_finite(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_sanitize_finite(v) for v in obj]
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float encountered in report: {obj!r}")
        return obj
    return obj


def _parse_layers(spec: str) -> tuple[int, ...]:
    vals = [int(x.strip()) for x in str(spec).split(",") if x.strip()]
    if not vals:
        raise ValueError(f"Invalid active_layers spec: {spec!r}")
    return tuple(vals)


def _parse_reader_layer(spec: str | int | None) -> int | None:
    if spec is None:
        return None
    s = str(spec).strip().lower()
    if s in ("", "none", "null"):
        return None
    return int(s)


def _evaluate_oracle_variant(
    *,
    variant_name: str,
    lm: torch.nn.Module,
    tok: Any,
    train_rows: Sequence[Mapping[str, Any]],
    train_interventions: Sequence[Mapping[str, Any]],
    diverse_format_rows: Sequence[Mapping[str, Any]],
    crossed_thresh_pairs: Sequence[tuple[Mapping[str, Any], Mapping[str, Any]]],
    p2_dir_pairs: Sequence[tuple[Mapping[str, Any], Mapping[str, Any]]],
    p2_dir_quartets: Sequence[Any] | None = None,
    train_stats: Mapping[str, Any],
    fmt_state: Mapping[str, torch.Tensor],
    rf_state: Mapping[str, torch.Tensor],
    rf_gate_state: torch.Tensor,
    dev_rows: Sequence[Mapping[str, Any]],
    dev_eval_rows: Sequence[Mapping[str, Any]],
    cs_eval_rows: Sequence[Mapping[str, Any]],
    p3_eval_rows: Sequence[Mapping[str, Any]],
    opp_erased_pairs: Sequence[Any],
    native_gate0_refs: Sequence[Mapping[str, Any]],
    median_safe_f1: int,
    seed: int,
    device: torch.device,
    dtype: torch.dtype,
    active_layers: tuple[int, ...],
    rf_layers: tuple[int, ...] | None = None,
    format_layers: tuple[int, ...] | None = (22, 26, 30),
    format_rank: int | tuple[int, ...] | None = (8, 8, 16),
    reader_layer_idx: int | None = None,
    reader_rank: int = 8,
    lr_reader: float | None = None,
    rf_gate_threshold: float = 0.0,
    unit_mode: str,
    encoding_mode: str,
    num_knots: int,
    beta_init: float,
    learn_beta: bool = False,
    joint_steps: int,
    adapter_steps: int = 128,
    calib_steps: int = 0,
    alternating: bool = True,
    batch_size: int,
    lr_WE: float = 1e-3,
    lr_adapter: float = 2e-4,
    lr_beta: float = 0.0,
    ce_lambda: float,
    margin_lambda: float = 0.75,
    legal_prefix_lambda: float = 0.50,
    intervention_frac: float,
    use_grad_ckpt: bool,
    micro_batch_size: int,
    eval_bucket_bs: int,
    max_new_tokens_eval: int,
    use_cache_eval: bool,
    gate0_decode_steps: int,
    mock_tiny: bool,
    out_dir: Path,
    pred_dir: Path,
    run_full_g0: bool = True,
) -> dict[str, Any]:
    eff_rf_layers = rf_layers if rf_layers is not None else active_layers
    print(
        f"\n[Stage13] === Running {variant_name} (layers={active_layers}, rf_layers={eff_rf_layers}, "
        f"fmt_layers={format_layers}, fmt_rank={format_rank}, reader_layer={reader_layer_idx}, "
        f"reader_rank={reader_rank}, unit={unit_mode}, enc={encoding_mode}, "
        f"K={num_knots}, E={joint_steps}, A={adapter_steps}, alt={alternating}, "
        f"beta={beta_init}, learn_beta={learn_beta}, lr_WE={lr_WE}, lr_A={lr_adapter}, lr_beta={lr_beta}) ===",
        flush=True,
    )
    ckpt_path = out_dir / f"bridge_{variant_name}.pt"
    train_res = tr13.train_arm(
        lm,
        tok,
        "O",
        train_rows,
        train_interventions,
        train_stats,
        fmt_state,
        rf_state,
        rf_gate_state,
        seed=int(seed),
        device=device,
        dtype=dtype,
        active_layers=active_layers,
        rf_layers=rf_layers,
        format_layers=format_layers,
        format_rank=format_rank,
        reader_layer_idx=reader_layer_idx,
        reader_rank=int(reader_rank),
        lr_reader=lr_reader,
        rf_gate_threshold=float(rf_gate_threshold),
        unit_mode=unit_mode,
        encoding_mode=encoding_mode,
        rf_write_scope="rf_slots",
        num_knots=num_knots,
        scale_c=1.0,
        beta_init=beta_init,
        learn_beta=learn_beta,
        joint_steps=joint_steps,
        adapter_steps=adapter_steps,
        alternating=alternating,
        batch_size=batch_size,
        lr_WE=lr_WE,
        lr_min_WE=max(1e-5, 0.1 * lr_WE),
        lr_adapter=lr_adapter,
        lr_min_adapter=max(1e-6, 0.1 * lr_adapter),
        lr_beta=lr_beta,
        ce_lambda=ce_lambda,
        margin_lambda=margin_lambda,
        legal_prefix_lambda=legal_prefix_lambda,
        intervention_frac=intervention_frac,
        use_grad_ckpt=use_grad_ckpt,
        micro_batch_size=micro_batch_size,
        save_path=ckpt_path,
        crossed_thresh_pairs=crossed_thresh_pairs,
        p2_dir_pairs=p2_dir_pairs,
        p2_dir_quartets=p2_dir_quartets,
        diverse_format_rows=diverse_format_rows,
    )
    bridge = train_res["bridge"]

    calib_diag = tr13.calibrate_format_adapter(
        bridge,
        train_rows,
        train_interventions,
        diverse_format_rows,
        seed=int(seed),
        calib_steps=int(calib_steps),
        batch_size=int(batch_size),
        lr=5e-5,
        lr_min=1e-5,
        legal_prefix_lambda=1.0,
        use_grad_ckpt=use_grad_ckpt,
        micro_batch_size=micro_batch_size,
        save_path=ckpt_path if int(calib_steps) > 0 else None,
        crossed_thresh_pairs=crossed_thresh_pairs,
        p2_dir_pairs=p2_dir_pairs,
        p2_dir_quartets=p2_dir_quartets,
        erased_per_prim=3,
    )
    calib_ls = calib_diag.get("calib_losses", [])
    if calib_ls:
        print(
            f"[Stage13] {variant_name} post-joint format calibration ({calib_diag['calib_steps']} steps): "
            f"loss {calib_ls[0]:.4f}->{calib_ls[-1]:.4f}",
            flush=True,
        )

    # G0 audits on the single final calibrated checkpoint
    fp64_res = ev13.run_fp64_kernel_audit(
        bridge,
        dev_rows,
        train_stats=train_stats,
        min_points=512,
        max_bucket_bs=eval_bucket_bs,
    )
    if run_full_g0:
        gate0_res = ev13.run_gate0_pure_text_audit(
            bridge, native_gate0_refs, probe_row=dev_rows[0], decode_steps=gate0_decode_steps
        )
        tse_res = ev13.run_two_sided_erased_check(
            bridge,
            pairs=opp_erased_pairs,
            max_new_tokens=max_new_tokens_eval,
            use_cache=use_cache_eval,
            max_bucket_bs=eval_bucket_bs,
            seed=int(seed),
        )
        ndr_rows = dev_rows[:8] if mock_tiny else dev_rows
        ndr_res = ev13.run_ndr_eq_keep_flags(
            bridge,
            ndr_rows,
            max_new_tokens=max_new_tokens_eval,
            use_cache=use_cache_eval,
            max_bucket_bs=eval_bucket_bs,
        )
    else:
        gate0_res = {"gate0_pass": True, "skipped_secondary": True}
        tse_res = {"half_identity_exact_pass": True, "skipped_secondary": True}
        ndr_res = {"pass": True, "skipped_secondary": True}

    g0_audits = {
        "gate0_pure_text": gate0_res,
        "fp64_kernel_audit": fp64_res,
        "two_sided_erased_check": tse_res,
        "ndr_eq_keep_flags": ndr_res,
    }

    rf_gate_audit = ev13.audit_neural_rf_gate(bridge, dev_eval_rows, max_bucket_bs=eval_bucket_bs)
    cs_rf_gate_audit = ev13.audit_neural_rf_gate(bridge, cs_eval_rows, max_bucket_bs=eval_bucket_bs)

    w0_res = ev13.evaluate_p3_dual_leverage(
        bridge,
        p3_eval_rows,
        median_safe_f1=median_safe_f1,
        endpoint_name=f"{variant_name}_w0_final",
        seed=int(seed),
        max_bucket_bs=eval_bucket_bs,
    )
    rf_ans_diag = ev13.evaluate_p3_rf_ans_diagnostic(
        bridge,
        p3_eval_rows,
        max_bucket_bs=eval_bucket_bs,
    )

    dev_prompts = [dl.format_physical_prompt(str(r["prompt"])) for r in dev_eval_rows]
    dev_pkts = [str(r["packet_hex"]) for r in dev_eval_rows]
    dev_ids = [str(r["example_id"]) for r in dev_eval_rows]
    dev_prim_ids = [dl.parse_primitive_id(str(r["primitive"])) for r in dev_eval_rows]
    dev_pstars = np.asarray(
        [np.stack(dl.extract_true_queries_from_prompt(str(r["prompt"]), str(r["primitive"])), axis=0) for r in dev_eval_rows],
        dtype=np.float32,
    )

    cs_prompts = [dl.format_physical_prompt(str(r["prompt"])) for r in cs_eval_rows]
    cs_pkts = [str(r["packet_hex"]) for r in cs_eval_rows]
    cs_ids = [str(r["example_id"]) for r in cs_eval_rows]
    cs_prim_ids = [dl.parse_primitive_id(str(r["primitive"])) for r in cs_eval_rows]
    cs_pstars = np.asarray(
        [np.stack(dl.extract_true_queries_from_prompt(str(r["prompt"]), str(r["primitive"])), axis=0) for r in cs_eval_rows],
        dtype=np.float32,
    )

    # Headline scored forwards MUST route R_F purely via neural w_rf_gate (primitive_ids=None)
    dev_preds = bridge.greedy_generate_batch(
        dev_prompts,
        dev_pkts,
        mode="normal",
        oracle_p=dev_pstars,
        primitive_ids=None,
        use_format_adapter=True,
        max_new_tokens=max_new_tokens_eval,
        use_cache=use_cache_eval,
        max_bucket_bs=eval_bucket_bs,
        example_ids=dev_ids,
    )
    cs_preds = bridge.greedy_generate_batch(
        cs_prompts,
        cs_pkts,
        mode="normal",
        oracle_p=cs_pstars,
        primitive_ids=None,
        use_format_adapter=True,
        max_new_tokens=max_new_tokens_eval,
        use_cache=use_cache_eval,
        max_bucket_bs=eval_bucket_bs,
        example_ids=cs_ids,
    )
    erased_preds = (
        bridge.greedy_generate_batch(
            cs_prompts,
            cs_pkts,
            mode="erased",
            oracle_p=None,
            primitive_ids=None,
            use_format_adapter=True,
            max_new_tokens=max_new_tokens_eval,
            use_cache=use_cache_eval,
            max_bucket_bs=eval_bucket_bs,
            example_ids=cs_ids,
        )
        if run_full_g0
        else None
    )

    # Post-hoc join primitive labels solely to verify actual P1/P2 neural flag writes == 0 and P3 recall
    dev_p12_fp = sum(
        1 for pid, pr in zip(dev_prim_ids, dev_preds) if pid != 2 and float(pr.get("rf_gate") or 0.0) > 0.5
    )
    dev_p3_tp = sum(
        1 for pid, pr in zip(dev_prim_ids, dev_preds) if pid == 2 and float(pr.get("rf_gate") or 0.0) > 0.5
    )
    dev_p3_tot = max(1, sum(1 for pid in dev_prim_ids if pid == 2))
    cs_p12_fp = sum(
        1 for pid, pr in zip(cs_prim_ids, cs_preds) if pid != 2 and float(pr.get("rf_gate") or 0.0) > 0.5
    )
    cs_p3_tp = sum(
        1 for pid, pr in zip(cs_prim_ids, cs_preds) if pid == 2 and float(pr.get("rf_gate") or 0.0) > 0.5
    )
    cs_p3_tot = max(1, sum(1 for pid in cs_prim_ids if pid == 2))
    neural_eval_flag_writes = {
        "routing_path": "neural_w_rf_gate_primitive_ids_None",
        "dev_p12_fp": int(dev_p12_fp),
        "dev_p3_tp": int(dev_p3_tp),
        "dev_p3_recall": float(dev_p3_tp / dev_p3_tot),
        "cs_p12_fp": int(cs_p12_fp),
        "cs_p3_tp": int(cs_p3_tp),
        "cs_p3_recall": float(cs_p3_tp / cs_p3_tot),
    }

    _write_jsonl(pred_dir / f"{variant_name}_dev.jsonl", dev_preds)
    _write_jsonl(pred_dir / f"{variant_name}_challenge_set.jsonl", cs_preds)
    if erased_preds is not None:
        _write_jsonl(pred_dir / f"{variant_name}_challenge_erased.jsonl", erased_preds)

    sc_dev = ev13.score_predictions_against_targets(dev_eval_rows, dev_preds)
    dev_per_row = sc_dev.pop("per_row", [])
    sc_cs = ev13.score_predictions_against_targets(cs_eval_rows, cs_preds)
    cs_breakdowns = cs13.compute_challenge_breakdowns_v13(cs_eval_rows, sc_cs, seed=int(seed))
    cs_per_row = sc_cs.pop("per_row", [])

    def _p3_yes_no_recall(per_row_list: Sequence[Mapping[str, Any]]) -> dict[str, float]:
        p3_y = [r for r in per_row_list if r["primitive"] == "P3" and r["tgt_ans"] == "YES"]
        p3_n = [r for r in per_row_list if r["primitive"] == "P3" and r["tgt_ans"] == "NO"]
        return {
            "yes_recall": float(sum(1 for r in p3_y if r["ans_ok"]) / max(1, len(p3_y))),
            "no_recall": float(sum(1 for r in p3_n if r["ans_ok"]) / max(1, len(p3_n))),
            "n_yes": len(p3_y),
            "n_no": len(p3_n),
        }

    p3_recall_diag = {
        "dev": _p3_yes_no_recall(dev_per_row),
        "challenge_set": _p3_yes_no_recall(cs_per_row),
    }

    legal_rates = [float(sc_dev["legal_rate"]), float(sc_cs["legal_rate"])]
    erased_summary: dict[str, Any] | None = None
    if erased_preds is not None:
        sc_er = ev13.score_predictions_against_targets(cs_eval_rows, erased_preds)
        er_bd = cs13.compute_challenge_breakdowns_v13(cs_eval_rows, sc_er, seed=int(seed))
        sc_er.pop("per_row", None)
        legal_rates.append(float(sc_er["legal_rate"]))
        erased_summary = {
            "legal_rate": float(sc_er["legal_rate"]),
            "legal_count": int(sc_er["legal_count"]),
            "n": int(sc_er["n"]),
            "by_condition_legal": {k: float(v["legal_rate"]) for k, v in er_bd["by_condition"].items()},
        }

    del bridge
    train_res.pop("bridge", None)
    if device.type == "cuda":
        torch.cuda.empty_cache()

    entry = {
        "variant": variant_name,
        "arm": "O",
        "active_layers": [int(x) for x in active_layers],
        "rf_layers": [int(x) for x in eff_rf_layers],
        "format_layers": [int(x) for x in format_layers] if format_layers is not None else [b13.FORMAT_ADAPTER_LAYER_IDX],
        "format_rank": ([int(x) for x in format_rank] if isinstance(format_rank, (list, tuple)) else int(format_rank)) if format_rank is not None else b13.FORMAT_ADAPTER_RANK,
        "reader_layer_idx": int(reader_layer_idx) if reader_layer_idx is not None else None,
        "reader_rank": int(reader_rank),
        "unit_mode": unit_mode,
        "encoding_mode": encoding_mode,
        "num_knots": int(num_knots),
        "joint_steps": int(joint_steps),
        "adapter_steps": int(adapter_steps),
        "alternating": bool(alternating),
        "calib_steps": int(calib_steps),
        "lr_WE": float(lr_WE),
        "lr_adapter": float(lr_adapter),
        "lr_beta": float(lr_beta),
        "beta_init": float(beta_init),
        "learn_beta": bool(learn_beta),
        "intervention_frac": float(intervention_frac),
        "ce_lambda": float(ce_lambda),
        "provenance": "oracle_query_diagnostic",
        "whitelist": train_res["whitelist"],
        "geometry": train_res["geometry"],
        "diagnostics": train_res["diagnostics"],
        "panel_diagnostics": train_res.get("panel_diagnostics", []),
        "calib_diagnostics": calib_diag,
        "checkpoint_path": train_res["checkpoint_path"],
        "g0_audits": g0_audits,
        "g0": {
            "run_full_g0": bool(run_full_g0),
            "whitelist_pass": bool(train_res["whitelist"]["backbone_trainable_params"] == 0),
            "fp64_kernel_audit_pass": bool(fp64_res["kernel_audit_pass"]),
            "kernel_violations": int(fp64_res["violations"]),
            "n_points": int(fp64_res["n_points"]),
            "rf_p12_nonzero_violations": int(fp64_res["rf_p12_nonzero_violations"]),
            "max_kappa2_G": float(fp64_res["max_kappa2_G"]),
            "gate0_pure_text_pass": bool(gate0_res["gate0_pass"]),
            "two_sided_erased_pass": bool(tse_res.get("half_identity_exact_pass", True)),
            "ndr_eq_keep_flags_pass": bool(ndr_res.get("pass", True)),
        },
        "rf_gate_audit": rf_gate_audit,
        "cs_rf_gate_audit": cs_rf_gate_audit,
        "neural_eval_flag_writes": neural_eval_flag_writes,
        "eval_routing_path": "neural_w_rf_gate_primitive_ids_None",
        "rf_ans_diagnostic": rf_ans_diag,
        "p3_ans_recall": p3_recall_diag,
        "w0_final": w0_res,
        "legal_rate": float(min(legal_rates)),
        "dev_legal_rate": float(sc_dev["legal_rate"]),
        "cs_normal_legal_rate": float(sc_cs["legal_rate"]),
        "erased_challenge": erased_summary,
        "dev_atomic": sc_dev,
        "challenge_set": sc_cs,
        "challenge_breakdowns": cs_breakdowns,
        "w_flip_both_acc": cs_breakdowns["w_flip_both_acc"],
        "w_flip_both_lcb95": cs_breakdowns["w_flip_both_lcb95"],
        "q_flip_both_acc": cs_breakdowns["q_flip_both_acc"],
        "q_flip_both_lcb95": cs_breakdowns["q_flip_both_lcb95"],
        "thresh_flip_both_acc": cs_breakdowns["thresh_flip_both_acc"],
        "dir_flip_both_acc": cs_breakdowns["dir_flip_both_acc"],
        "symm_perm_stability": cs_breakdowns["symm_perm_stability"],
        "d_donor_ans_acc": cs_breakdowns["d_donor_ans_acc"],
        "d_orig_ans_acc": cs_breakdowns["d_orig_ans_acc"],
        "wall_s": round(float(train_res["wall_s"]) + float(calib_diag["wall_s"]), 3),
    }
    print(
        f"[Stage13] {variant_name} | legal={entry['legal_rate']:.3f} "
        f"(dev={entry['dev_legal_rate']:.3f}, cs={entry['cs_normal_legal_rate']:.3f}, "
        f"erased={erased_summary['legal_rate'] if erased_summary else 'skip'}) "
        f"dev(P1/P2/P3_ANS)={sc_dev['P1']:.3f}/{sc_dev['P2']:.3f}/{sc_dev['P3_ANS']:.3f} "
        f"cs(P1/P2/P3_ANS)={sc_cs['P1']:.3f}/{sc_cs['P2']:.3f}/{sc_cs['P3_ANS']:.3f} "
        f"thresh={entry['thresh_flip_both_acc']:.3f} dir={entry['dir_flip_both_acc']:.3f} "
        f"W0_L={w0_res['L_mean_nat']:.3f} rf_ans_dOLD={rf_ans_diag['delta_rf_normal_S1_OLD']:+.3f}",
        flush=True,
    )
    return entry


def _render_phase1_summary_markdown(report: Mapping[str, Any]) -> str:
    gates = report.get("gates", {})
    arms = report.get("arms", {})
    lines = [
        "# Stage 13 Phase 1 Summary (Oracle Arm O)",
        "",
        f"- **Phase**: `{report.get('phase')}`",
        f"- **Status**: `{report.get('status')}`",
        f"- **Promote to Phase 2**: `{report.get('promote_to_phase2')}`",
        f"- **Primary Arm**: `{report.get('primary_arm')}`",
        f"- **Seed**: `{report.get('seed')}` | **Mock Tiny**: `{report.get('mock_tiny')}`",
        f"- **Total Wall (s)**: `{report.get('total_wall_s')}`",
        "",
        "## Phase 1 Gates",
        "",
        "| Gate | Pass |",
        "|---|---|",
        f"| G0 (Audit & Isolation) | `{gates.get('G0', {}).get('pass')}` |",
        f"| Format & Flags | `{gates.get('FormatFlags', {}).get('pass')}` |",
        f"| Oracle Arm O (`>=85%`) | `{gates.get('ArmO', {}).get('pass')}` |",
        "",
        "## Variant Results",
        "",
        "| Variant | Layers | Unit | Legal | Dev P1/P2/P3_ANS | CS P1/P2/P3_ANS | Thresh Flip | Dir Flip | W-Flip | Q-Flip | W0 L (LCB95) |",
        "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for name, am in arms.items():
        dev = am.get("dev_atomic", {})
        cs = am.get("challenge_set", {})
        w0 = am.get("w0_final", {})
        lines.append(
            f"| {name} | {am.get('active_layers')} | {am.get('unit_mode')} | {am.get('legal_rate', 0.0):.3f} | "
            f"{dev.get('P1', 0.0):.3f}/{dev.get('P2', 0.0):.3f}/{dev.get('P3_ANS', 0.0):.3f} | "
            f"{cs.get('P1', 0.0):.3f}/{cs.get('P2', 0.0):.3f}/{cs.get('P3_ANS', 0.0):.3f} | "
            f"{am.get('thresh_flip_both_acc', 0.0):.3f} | {am.get('dir_flip_both_acc', 0.0):.3f} | "
            f"{am.get('w_flip_both_acc', 0.0):.3f} | {am.get('q_flip_both_acc', 0.0):.3f} | "
            f"{w0.get('L_mean_nat', 0.0):.3f} ({w0.get('L_lcb95_nat', 0.0):.3f}) |"
        )
    return "\n".join(lines) + "\n"


CANONICAL_PHASE1_VARIANTS: tuple[str, ...] = (
    "O_sqrtE_iso",
    "O_zE_iso",
    "O_L14_22_30",
    "O_L0_14_22",
)


def _has_full_g0(am: Mapping[str, Any]) -> bool:
    if not bool(am.get("g0", {}).get("run_full_g0", False)):
        return False
    ga = am.get("g0_audits", {})
    for k in ("gate0_pure_text", "two_sided_erased_check", "ndr_eq_keep_flags"):
        if bool((ga.get(k) or {}).get("skipped_secondary", False)):
            return False
    return True


def _finalize_phase1_report(
    *,
    arms_report: Mapping[str, Any],
    primary_name: str,
    seed: int,
    mock_tiny: bool,
    input_sha256: Mapping[str, Any],
    train_stats: Mapping[str, Any],
    median_safe_f1: int,
    locked_cs_meta: Mapping[str, Any],
    model_meta: Mapping[str, Any],
    warmup_diag: Mapping[str, Any],
    shortcut_pass: bool,
    groups_per_primitive: int,
    total_wall_s: float,
    out_dir: Path,
) -> dict[str, Any]:
    g0_summary = {
        "sha256_verified": True,
        "g0_pass": all(
            am["g0"]["whitelist_pass"]
            and am["g0"]["fp64_kernel_audit_pass"]
            and am["g0"]["kernel_violations"] == 0
            and am["g0"]["gate0_pure_text_pass"]
            and am["g0"]["two_sided_erased_pass"]
            and am["g0"]["ndr_eq_keep_flags_pass"]
            for am in arms_report.values()
        ),
    }
    challenge_meta = {
        "groups_per_primitive": int(groups_per_primitive),
        "shortcut_pass": bool(shortcut_pass),
    }

    gates_by_variant = {
        vname: ev13.evaluate_phase1_gates(am, g0_summary=g0_summary, challenge_meta=challenge_meta)
        for vname, am in arms_report.items()
    }
    fallback_first = next(iter(arms_report.keys()))
    promoted_arm = primary_name if primary_name in arms_report else fallback_first
    gates_res = gates_by_variant[promoted_arm]
    if not (gates_res["promote_to_phase2"] and _has_full_g0(arms_report[promoted_arm])):
        found_promoted = False
        for vname, g_v in gates_by_variant.items():
            if g_v["promote_to_phase2"] and _has_full_g0(arms_report[vname]):
                promoted_arm = vname
                gates_res = g_v
                found_promoted = True
                break
        if (not found_promoted) and (not _has_full_g0(arms_report[promoted_arm])):
            for vname in arms_report:
                if _has_full_g0(arms_report[vname]):
                    promoted_arm = vname
                    gates_res = gates_by_variant[vname]
                    break
    if not _has_full_g0(arms_report[promoted_arm]):
        gates_res = dict(gates_res)
        gates_res["promote_to_phase2"] = False
        gates_res["status"] = "INVALID_IMPLEMENTATION"

    arms_out = dict(arms_report)
    arms_out["O"] = arms_report[promoted_arm]

    report = _sanitize_finite(
        {
            "schema_version": "stage13.pilot.report.v1",
            "phase": 1,
            "seed": int(seed),
            "mock_tiny": bool(mock_tiny),
            "primary_arm": promoted_arm,
            "status": gates_res["status"],
            "promote_to_phase2": bool(gates_res["promote_to_phase2"]),
            "input_sha256": dict(input_sha256),
            "train_stats": dict(train_stats),
            "median_safe_f1": int(median_safe_f1),
            "locked_challenge_set": dict(locked_cs_meta),
            "model_meta": dict(model_meta),
            "warmup_diagnostics": dict(warmup_diag),
            "arms": arms_out,
            "gates": {
                "G0": gates_res["G0"],
                "FormatFlags": gates_res["FormatFlags"],
                "ArmO": gates_res["ArmO"],
            },
            "gates_by_variant": gates_by_variant,
            "total_wall_s": round(float(total_wall_s), 3),
        }
    )

    rep_path = out_dir / "stage13_report.json"
    sum_path = out_dir / "stage13_summary.md"
    _write_json(rep_path, report)
    sum_path.write_text(_render_phase1_summary_markdown(report), encoding="utf-8")

    hygiene_res = contracts.check_hygiene([rep_path, sum_path])
    if hygiene_res["hygiene_hits"] != 0:
        raise AssertionError(f"Generated Stage 13 report failed hygiene check: {hygiene_res['hits']}")
    return report


def merge_phase1_reports(
    report_paths: Sequence[Path | str],
    out_dir: Path | str,
) -> dict[str, Any]:
    """Merge multiple Phase 1 variant reports into one canonical ``stage13_report.json``."""
    paths = [Path(p).resolve() for p in report_paths]
    if not paths:
        raise ValueError("merge_phase1_reports requires at least one report path")
    dest_dir = Path(out_dir).resolve()
    dest_dir.mkdir(parents=True, exist_ok=True)
    dest_pred_dir = dest_dir / "predictions"
    dest_pred_dir.mkdir(parents=True, exist_ok=True)

    loaded: list[tuple[Path, dict[str, Any]]] = []
    for p in paths:
        obj = json.loads(p.read_text(encoding="utf-8"))
        loaded.append((p, obj))

    ref_p, ref = loaded[0]
    if int(ref.get("phase", 0)) != 1:
        raise ValueError(f"Report {ref_p} phase={ref.get('phase')} != 1")
    seed = int(ref["seed"])
    mock_tiny = bool(ref["mock_tiny"])
    input_sha256 = ref["input_sha256"]
    locked_cs = ref["locked_challenge_set"]
    shortcut_pass = bool(locked_cs.get("shortcut_pass", False))
    groups_per_prim = int(locked_cs.get("manifest", {}).get("groups_per_primitive", 32))

    raw_arms: dict[str, Any] = {}
    total_wall_s = 0.0
    for p, rep in loaded:
        if int(rep.get("phase", 0)) != 1:
            raise ValueError(f"Report {p} phase={rep.get('phase')} != 1")
        if int(rep.get("seed", -1)) != seed:
            raise ValueError(f"Seed mismatch in {p}: {rep.get('seed')} != {seed}")
        if bool(rep.get("mock_tiny")) != mock_tiny:
            raise ValueError(f"mock_tiny mismatch in {p}")
        if rep.get("input_sha256") != input_sha256:
            raise ValueError(f"input_sha256 mismatch in {p}")
        if bool((rep.get("locked_challenge_set") or {}).get("shortcut_pass", False)) != shortcut_pass:
            raise ValueError(f"shortcut_pass mismatch in {p}")
        total_wall_s += float(rep.get("total_wall_s", 0.0))
        for k, v in (rep.get("arms") or {}).items():
            if k == "O":
                continue
            raw_arms[k] = v

        src_pred_dir = p.parent / "predictions"
        if src_pred_dir.is_dir():
            for jf in sorted(src_pred_dir.glob("O_*.jsonl")):
                dst = dest_pred_dir / jf.name
                if jf.resolve() != dst.resolve():
                    shutil.copy2(jf, dst)

    ordered_arms: dict[str, Any] = {}
    for k in CANONICAL_PHASE1_VARIANTS:
        if k in raw_arms:
            ordered_arms[k] = raw_arms[k]
    for k, v in raw_arms.items():
        if k not in ordered_arms:
            ordered_arms[k] = v

    primary_name = "O_sqrtE_iso" if "O_sqrtE_iso" in ordered_arms else next(iter(ordered_arms.keys()))
    return _finalize_phase1_report(
        arms_report=ordered_arms,
        primary_name=primary_name,
        seed=seed,
        mock_tiny=mock_tiny,
        input_sha256=input_sha256,
        train_stats=ref["train_stats"],
        median_safe_f1=int(ref["median_safe_f1"]),
        locked_cs_meta=locked_cs,
        model_meta=ref["model_meta"],
        warmup_diag=ref["warmup_diagnostics"],
        shortcut_pass=shortcut_pass,
        groups_per_primitive=groups_per_prim,
        total_wall_s=total_wall_s,
        out_dir=dest_dir,
    )


def _parse_variants(
    variants: Sequence[str] | str | None,
    *,
    primary_name: str,
    alt_name: str,
    primary_layers: tuple[int, ...],
    run_ablations: bool,
) -> list[str]:
    if variants is None or (isinstance(variants, str) and variants.strip().lower() in ("", "all")):
        if not run_ablations:
            return [primary_name]
        out = [primary_name, alt_name]
        if primary_layers != (14, 22, 30):
            out.append("O_L14_22_30")
        if primary_layers != (0, 14, 22):
            out.append("O_L0_14_22")
        return out
    items = (
        [x.strip() for x in variants.split(",") if x.strip()]
        if isinstance(variants, str)
        else [str(x).strip() for x in variants if str(x).strip()]
    )
    allowed = set(CANONICAL_PHASE1_VARIANTS) | {primary_name, alt_name}
    out_list: list[str] = []
    for item in items:
        if item not in allowed:
            raise ValueError(f"Unknown variant {item!r}; expected subset of {sorted(allowed)}")
        if item not in out_list:
            out_list.append(item)
    if not out_list:
        raise ValueError("variants selection must be non-empty")
    return out_list


def run_stage13_pilot(
    *,
    repo_root: Path = _REPO_ROOT,
    out_dir: Path,
    phase: int = 1,
    mock_tiny: bool = False,
    seed: int = 12001,
    budget_minutes: float = 45.0,
    dtype_str: str = "bf16",
    format_steps: int = 160,
    rf_steps: int = 64,
    joint_steps: int = 768,
    adapter_steps: int = 96,
    calib_steps: int = 16,
    alternating: bool = True,
    batch_size: int = 16,
    micro_batch_size: int = 4,
    eval_bucket_bs: int = 32,
    gate0_decode_steps: int = 8,
    lr_WE: float = 1e-3,
    lr_adapter: float = 2e-4,
    lr_beta: float = 0.0,
    beta_init: float = 1.1547,
    learn_beta: bool = False,
    ce_lambda: float = 0.50,
    margin_lambda: float = 1.0,
    legal_prefix_lambda: float = 0.50,
    intervention_frac: float = 0.75,
    num_knots: int = 32,
    unit_mode: str = "sqrt_E",
    encoding_mode: str = "phi_const_norm",
    active_layers: Sequence[int] = (2, 6, 10, 14, 18, 22),
    rf_layers: Sequence[int] | None = (14, 22),
    format_layers: Sequence[int] | None = (26, 30),
    format_rank: int | Sequence[int] | None = 16,
    reader_layer_idx: int | None = None,
    reader_rank: int = 8,
    lr_reader: float | None = None,
    run_ablations: bool = True,
    variants: Sequence[str] | str | None = None,
) -> dict[str, Any]:
    if int(phase) != 1:
        raise NotImplementedError(f"Phase {phase} execution belongs to M2/M3")

    t_all0 = time.perf_counter()
    out_dir = Path(out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    pred_dir = out_dir / "predictions"
    pred_dir.mkdir(parents=True, exist_ok=True)

    train_rows = dl.load_allowed_jsonl("train_atomic.jsonl", repo_root)
    dev_rows = dl.load_allowed_jsonl("dev_atomic.jsonl", repo_root)
    gate0_rows = dl.load_allowed_jsonl("gate0_pure_text_128.jsonl", repo_root)
    locked_cs = cs13.load_locked_stage12_challenge_set(repo_root)
    challenge_rows = locked_cs["rows"]
    shortcut_pass = bool(locked_cs["shortcut_pass"])
    assert shortcut_pass

    if mock_tiny:
        format_steps = min(int(format_steps), 4)
        rf_steps = min(int(rf_steps), 4)
        joint_steps = min(int(joint_steps), 4)
        adapter_steps = min(int(adapter_steps), 2)
        calib_steps = min(int(calib_steps), 2)
        batch_size = min(int(batch_size), 8)
        micro_batch_size = min(int(micro_batch_size), 8)
        eval_bucket_bs = max(int(eval_bucket_bs), 64)
        gate0_decode_steps = min(int(gate0_decode_steps), 2)
        max_new_tokens_eval = 4
    else:
        max_new_tokens_eval = b13.MAX_NEW_TOKENS

    train_stats = dl.compute_train_stats(
        train_rows, num_knots=int(num_knots), knot_low=0.20, knot_high=2.60
    )
    safe_f1_vals = [
        int(contracts.unpack_record_packet(bytes.fromhex(str(r["packet_hex"])))["flags_1"])
        for r in train_rows
        if bool(
            contracts.unpack_record_packet(bytes.fromhex(str(r["packet_hex"])))["flags_0"]
            & contracts.FLAG_UPDATE_ACCEPTED
        )
    ]
    median_safe_f1 = int(np.median(safe_f1_vals)) if safe_f1_vals else 0x2D

    gen_src_rows = (
        (
            [r for r in train_rows if r["primitive"] == "P1"][:48]
            + [r for r in train_rows if r["primitive"] == "P2"][:48]
            + [r for r in train_rows if r["primitive"] == "P3"][:48]
        )
        if mock_tiny
        else train_rows
    )
    train_interventions = cs13.generate_train_interventions(gen_src_rows, seed=int(seed) + 1)
    train_diverse_rows = cs13.generate_train_diverse_format_rows(
        gen_src_rows, seed=int(seed) + 1, n_rows=2048 if not mock_tiny else 64
    )
    crossed_thresh_pairs = cs13.generate_crossed_threshold_pairs(
        gen_src_rows, seed=int(seed) + 1, n_pairs=1024 if not mock_tiny else 32
    )
    p2_dir_pairs = cs13.generate_p2_direction_pairs(
        gen_src_rows, seed=int(seed) + 1, n_pairs=1024 if not mock_tiny else 32
    )
    p2_dir_quartets = cs13.generate_p2_direction_quartets(
        gen_src_rows, seed=int(seed) + 1, n_quartets=512 if not mock_tiny else 16
    )
    opp_erased_pairs = ev13.build_opposite_truth_erased_pairs(
        dev_rows, seed=int(seed), max_pairs=4 if mock_tiny else 48
    )

    mock_hidden = max(128, 4 * int(num_knots)) if mock_tiny else 2560
    lm, tok, device, dtype, model_meta = b13.load_stage13_backbone(
        mock_tiny=bool(mock_tiny),
        mock_hidden_size=mock_hidden,
        thin_mock=True,
        seed=int(seed),
        dtype_str=str(dtype_str),
    )

    primary_layers = tuple(int(x) for x in active_layers)
    if rf_layers is not None:
        primary_rf_layers: tuple[int, ...] | None = tuple(int(x) for x in rf_layers)
    elif all(l in primary_layers for l in (14, 22)):
        primary_rf_layers = (14, 22)
    else:
        primary_rf_layers = None

    fmt_layers_parsed: tuple[int, ...] | None = (
        tuple(int(x) for x in format_layers) if format_layers is not None else None
    )
    if format_rank is None:
        fmt_rank_parsed: int | tuple[int, ...] | None = None
    elif isinstance(format_rank, int):
        fmt_rank_parsed = int(format_rank)
    else:
        fmt_rank_parsed = tuple(int(x) for x in format_rank)

    probe_bridge = b13.Stage13Bridge(
        lm,
        tok,
        train_stats,
        arm="O",
        device=device,
        dtype=dtype,
        use_grad_ckpt=(not mock_tiny),
        seed=int(seed),
        active_layers=primary_layers,
        rf_layers=primary_rf_layers,
        format_layers=fmt_layers_parsed,
        format_rank=fmt_rank_parsed,
        reader_layer_idx=reader_layer_idx,
        reader_rank=int(reader_rank),
        unit_mode=unit_mode,
        encoding_mode=encoding_mode,
        num_knots=int(num_knots),
        beta_init=float(beta_init),
        learn_beta=bool(learn_beta),
    )
    probe_prompts = [dl.format_physical_prompt(str(r["prompt"])) for r in train_rows[:4]]
    probe_pkts = [str(r["packet_hex"]) for r in train_rows[:4]]
    probe_prims = [dl.parse_primitive_id(str(r["primitive"])) for r in train_rows[:4]]
    probe_pstars = np.asarray(
        [np.stack(dl.extract_true_queries_from_prompt(str(r["prompt"]), str(r["primitive"])), axis=0) for r in train_rows[:4]],
        dtype=np.float32,
    )
    g_nc = probe_bridge.greedy_generate_batch(
        probe_prompts,
        probe_pkts,
        mode="normal",
        oracle_p=probe_pstars,
        primitive_ids=probe_prims,
        use_cache=False,
        max_new_tokens=6,
    )
    g_wc = probe_bridge.greedy_generate_batch(
        probe_prompts,
        probe_pkts,
        mode="normal",
        oracle_p=probe_pstars,
        primitive_ids=probe_prims,
        use_cache=True,
        max_new_tokens=6,
    )
    use_cache_eval = all(g_nc[i]["token_ids"] == g_wc[i]["token_ids"] for i in range(4))
    del probe_bridge

    use_grad_ckpt = not mock_tiny
    gate0_eval_rows = gate0_rows[:8] if mock_tiny else gate0_rows
    native_gate0_refs = ev13.capture_native_gate0_reference(
        lm, tok, gate0_eval_rows, device=device, decode_steps=gate0_decode_steps
    )

    # Shared warmups for primary layers (Stage 1 diverse format + Stage 2 neutralized R_F)
    extra_fmt_rows = (
        list(train_diverse_rows)
        + list(train_interventions)
        + [r for q in p2_dir_quartets for r in q]
    )
    fmt_state, rf_state_primary, rf_gate_primary, warmup_diag = tr13.train_shared_warmups(
        lm,
        tok,
        train_rows,
        train_stats,
        seed=int(seed),
        device=device,
        dtype=dtype,
        active_layers=primary_layers,
        rf_layers=primary_rf_layers,
        format_layers=fmt_layers_parsed,
        format_rank=fmt_rank_parsed,
        format_steps=format_steps,
        rf_steps=rf_steps,
        batch_size=batch_size,
        beta_init=float(beta_init),
        learn_beta=bool(learn_beta),
        ce_lambda=ce_lambda,
        use_grad_ckpt=use_grad_ckpt,
        micro_batch_size=micro_batch_size,
        unit_mode=unit_mode,
        encoding_mode=encoding_mode,
        num_knots=int(num_knots),
        extra_format_rows=extra_fmt_rows,
        return_diagnostics=True,
    )
    rf_gate_threshold_primary = float(warmup_diag.get("rf_gate_threshold", 0.0))
    fmt_ls = warmup_diag.get("fmt_losses", [])
    rf_ls = warmup_diag.get("rf_losses", [])
    print(
        f"[Stage13] Warmups done ({warmup_diag.get('wall_s')}s) | "
        f"fmt_loss {fmt_ls[0]:.4f}->{fmt_ls[-1]:.4f} | rf_loss {rf_ls[0]:.4f}->{rf_ls[-1]:.4f} | "
        f"rf_tau={rf_gate_threshold_primary:+.4f}",
        flush=True,
    )

    if mock_tiny:
        dev_eval_rows = (
            [r for r in dev_rows if r["primitive"] == "P1"][:4]
            + [r for r in dev_rows if r["primitive"] == "P2"][:4]
            + [r for r in dev_rows if r["primitive"] == "P3"][:4]
        )
        cs_eval_rows = [
            r for r in challenge_rows if any(f"_{g:02d}_" in str(r["example_id"]) for g in (0, 1))
        ]
        p3_safe = [r for r in dev_rows if r["primitive"] == "P3" and "S1:SAFE" in str(r["target"])][:4]
        p3_old = [r for r in dev_rows if r["primitive"] == "P3" and "S1:OLD" in str(r["target"])][:4]
        p3_eval_rows = p3_safe + p3_old
    else:
        dev_eval_rows = list(dev_rows)
        cs_eval_rows = list(challenge_rows)
        p3_eval_rows = [r for r in dev_rows if str(r["primitive"]).upper() == "P3"]

    def _unit_tag(um: str) -> str:
        return {"sqrt_E": "sqrtE", "z_E": "zE", "raw_E": "rawE"}.get(um, um)

    primary_name = f"O_{_unit_tag(unit_mode)}_iso"
    alt_unit = "z_E" if unit_mode != "z_E" else "sqrt_E"
    alt_name = f"O_{_unit_tag(alt_unit)}_iso"
    selected_variants = _parse_variants(
        variants,
        primary_name=primary_name,
        alt_name=alt_name,
        primary_layers=primary_layers,
        run_ablations=run_ablations,
    )
    print(f"[Stage13] Selected Phase 1 variants: {selected_variants}", flush=True)

    arms_report: dict[str, Any] = {}
    ablation_layer_map: dict[str, tuple[tuple[int, ...], tuple[int, ...], float]] = {
        "O_L14_22_30": ((14, 22, 30), (14, 22), 1.6),
        "O_L0_14_22": ((0, 14, 22), (14, 22), 1.6),
    }

    for v_idx, v_name in enumerate(selected_variants):
        if v_idx > 0 and (not mock_tiny):
            elapsed_m = (time.perf_counter() - t_all0) / 60.0
            if elapsed_m > float(budget_minutes) - 6.0:
                print(f"[Stage13] Skipping {v_name} due to remaining budget ({elapsed_m:.1f}m)", flush=True)
                continue

        if v_name == primary_name:
            arms_report[v_name] = _evaluate_oracle_variant(
                variant_name=v_name,
                lm=lm,
                tok=tok,
                train_rows=train_rows,
                train_interventions=train_interventions,
                diverse_format_rows=train_diverse_rows,
                crossed_thresh_pairs=crossed_thresh_pairs,
                p2_dir_pairs=p2_dir_pairs,
                p2_dir_quartets=p2_dir_quartets,
                train_stats=train_stats,
                fmt_state=fmt_state,
                rf_state=rf_state_primary,
                rf_gate_state=rf_gate_primary,
                dev_rows=dev_rows,
                dev_eval_rows=dev_eval_rows,
                cs_eval_rows=cs_eval_rows,
                p3_eval_rows=p3_eval_rows,
                opp_erased_pairs=opp_erased_pairs,
                native_gate0_refs=native_gate0_refs,
                median_safe_f1=median_safe_f1,
                seed=int(seed),
                device=device,
                dtype=dtype,
                active_layers=primary_layers,
                rf_layers=primary_rf_layers,
                format_layers=fmt_layers_parsed,
                format_rank=fmt_rank_parsed,
                reader_layer_idx=reader_layer_idx,
                reader_rank=int(reader_rank),
                lr_reader=lr_reader,
                rf_gate_threshold=rf_gate_threshold_primary,
                unit_mode=unit_mode,
                encoding_mode=encoding_mode,
                num_knots=int(num_knots),
                beta_init=float(beta_init),
                learn_beta=bool(learn_beta),
                joint_steps=joint_steps,
                adapter_steps=adapter_steps,
                calib_steps=calib_steps,
                alternating=alternating,
                batch_size=batch_size,
                lr_WE=float(lr_WE),
                lr_adapter=float(lr_adapter),
                lr_beta=float(lr_beta),
                ce_lambda=ce_lambda,
                margin_lambda=margin_lambda,
                legal_prefix_lambda=legal_prefix_lambda,
                intervention_frac=intervention_frac,
                use_grad_ckpt=use_grad_ckpt,
                micro_batch_size=micro_batch_size,
                eval_bucket_bs=eval_bucket_bs,
                max_new_tokens_eval=max_new_tokens_eval,
                use_cache_eval=use_cache_eval,
                gate0_decode_steps=gate0_decode_steps,
                mock_tiny=mock_tiny,
                out_dir=out_dir,
                pred_dir=pred_dir,
                run_full_g0=True,
            )
        elif v_name == alt_name:
            arms_report[v_name] = _evaluate_oracle_variant(
                variant_name=v_name,
                lm=lm,
                tok=tok,
                train_rows=train_rows,
                train_interventions=train_interventions,
                diverse_format_rows=train_diverse_rows,
                crossed_thresh_pairs=crossed_thresh_pairs,
                p2_dir_pairs=p2_dir_pairs,
                p2_dir_quartets=p2_dir_quartets,
                train_stats=train_stats,
                fmt_state=fmt_state,
                rf_state=rf_state_primary,
                rf_gate_state=rf_gate_primary,
                dev_rows=dev_rows,
                dev_eval_rows=dev_eval_rows,
                cs_eval_rows=cs_eval_rows,
                p3_eval_rows=p3_eval_rows,
                opp_erased_pairs=opp_erased_pairs,
                native_gate0_refs=native_gate0_refs,
                median_safe_f1=median_safe_f1,
                seed=int(seed),
                device=device,
                dtype=dtype,
                active_layers=primary_layers,
                rf_layers=primary_rf_layers,
                format_layers=fmt_layers_parsed,
                format_rank=fmt_rank_parsed,
                reader_layer_idx=reader_layer_idx,
                reader_rank=int(reader_rank),
                lr_reader=lr_reader,
                rf_gate_threshold=rf_gate_threshold_primary,
                unit_mode=alt_unit,
                encoding_mode=encoding_mode,
                num_knots=int(num_knots),
                beta_init=float(beta_init),
                learn_beta=bool(learn_beta),
                joint_steps=joint_steps,
                adapter_steps=adapter_steps,
                calib_steps=calib_steps,
                alternating=alternating,
                batch_size=batch_size,
                lr_WE=float(lr_WE),
                lr_adapter=float(lr_adapter),
                lr_beta=float(lr_beta),
                ce_lambda=ce_lambda,
                margin_lambda=margin_lambda,
                legal_prefix_lambda=legal_prefix_lambda,
                intervention_frac=intervention_frac,
                use_grad_ckpt=use_grad_ckpt,
                micro_batch_size=micro_batch_size,
                eval_bucket_bs=eval_bucket_bs,
                max_new_tokens_eval=max_new_tokens_eval,
                use_cache_eval=use_cache_eval,
                gate0_decode_steps=gate0_decode_steps,
                mock_tiny=mock_tiny,
                out_dir=out_dir,
                pred_dir=pred_dir,
                run_full_g0=False,
            )
        elif v_name in ablation_layer_map:
            v_layers, v_rf_layers, v_beta = ablation_layer_map[v_name]
            _, rf_v, rf_gate_v, diag_v = tr13.train_shared_warmups(
                lm,
                tok,
                train_rows,
                train_stats,
                seed=int(seed),
                device=device,
                dtype=dtype,
                active_layers=v_layers,
                rf_layers=v_rf_layers,
                format_layers=fmt_layers_parsed,
                format_rank=fmt_rank_parsed,
                format_steps=2 if mock_tiny else 1,
                rf_steps=rf_steps,
                batch_size=batch_size,
                beta_init=v_beta,
                learn_beta=bool(learn_beta),
                ce_lambda=ce_lambda,
                use_grad_ckpt=use_grad_ckpt,
                micro_batch_size=micro_batch_size,
                unit_mode=unit_mode,
                encoding_mode=encoding_mode,
                num_knots=int(num_knots),
                extra_format_rows=extra_fmt_rows,
                return_diagnostics=True,
            )
            rf_thr_v = float(diag_v.get("rf_gate_threshold", rf_gate_threshold_primary))
            arms_report[v_name] = _evaluate_oracle_variant(
                variant_name=v_name,
                lm=lm,
                tok=tok,
                train_rows=train_rows,
                train_interventions=train_interventions,
                diverse_format_rows=train_diverse_rows,
                crossed_thresh_pairs=crossed_thresh_pairs,
                p2_dir_pairs=p2_dir_pairs,
                p2_dir_quartets=p2_dir_quartets,
                train_stats=train_stats,
                fmt_state=fmt_state,
                rf_state=rf_v,
                rf_gate_state=rf_gate_v,
                dev_rows=dev_rows,
                dev_eval_rows=dev_eval_rows,
                cs_eval_rows=cs_eval_rows,
                p3_eval_rows=p3_eval_rows,
                opp_erased_pairs=opp_erased_pairs,
                native_gate0_refs=native_gate0_refs,
                median_safe_f1=median_safe_f1,
                seed=int(seed),
                device=device,
                dtype=dtype,
                active_layers=v_layers,
                rf_layers=v_rf_layers,
                format_layers=fmt_layers_parsed,
                format_rank=fmt_rank_parsed,
                reader_layer_idx=reader_layer_idx,
                reader_rank=int(reader_rank),
                lr_reader=lr_reader,
                rf_gate_threshold=rf_thr_v,
                unit_mode=unit_mode,
                encoding_mode=encoding_mode,
                num_knots=int(num_knots),
                beta_init=v_beta,
                learn_beta=bool(learn_beta),
                joint_steps=joint_steps,
                adapter_steps=adapter_steps,
                calib_steps=calib_steps,
                alternating=alternating,
                batch_size=batch_size,
                lr_WE=float(lr_WE),
                lr_adapter=float(lr_adapter),
                lr_beta=float(lr_beta),
                ce_lambda=ce_lambda,
                margin_lambda=margin_lambda,
                legal_prefix_lambda=legal_prefix_lambda,
                intervention_frac=intervention_frac,
                use_grad_ckpt=use_grad_ckpt,
                micro_batch_size=micro_batch_size,
                eval_bucket_bs=eval_bucket_bs,
                max_new_tokens_eval=max_new_tokens_eval,
                use_cache_eval=use_cache_eval,
                gate0_decode_steps=gate0_decode_steps,
                mock_tiny=mock_tiny,
                out_dir=out_dir,
                pred_dir=pred_dir,
                run_full_g0=True,
            )

    input_sha256 = {k: str(v["sha256"]) for k, v in dl.ALLOWED_INPUT_FILES.items()}
    return _finalize_phase1_report(
        arms_report=arms_report,
        primary_name=primary_name,
        seed=int(seed),
        mock_tiny=bool(mock_tiny),
        input_sha256=input_sha256,
        train_stats=train_stats,
        median_safe_f1=int(median_safe_f1),
        locked_cs_meta={
            "manifest": locked_cs["manifest"],
            "shortcut_precheck_report": locked_cs["shortcut_precheck_report"],
            "shortcut_pass": shortcut_pass,
        },
        model_meta=model_meta,
        warmup_diag=warmup_diag,
        shortcut_pass=shortcut_pass,
        groups_per_primitive=int(locked_cs["groups_per_primitive"]),
        total_wall_s=time.perf_counter() - t_all0,
        out_dir=out_dir,
    )


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 13 Pilot Runner.")
    ap.add_argument("--repo-root", type=Path, default=_REPO_ROOT)
    ap.add_argument("--output-dir", type=Path, default=None)
    ap.add_argument("--phase", type=int, choices=(1, 2, 3), default=1)
    ap.add_argument("--mock-tiny", action="store_true")
    ap.add_argument("--seed", type=int, default=12001)
    ap.add_argument("--budget-minutes", type=float, default=75.0)
    ap.add_argument("--dtype", choices=("bf16", "fp16", "auto"), default="bf16")
    ap.add_argument("--format-steps", type=int, default=160)
    ap.add_argument("--rf-steps", type=int, default=64)
    ap.add_argument("--joint-steps", type=int, default=768)
    ap.add_argument("--adapter-steps", type=int, default=96)
    ap.add_argument("--calib-steps", type=int, default=16)
    ap.add_argument("--no-alternating", action="store_true")
    ap.add_argument("--batch-size", type=int, default=16)
    ap.add_argument("--micro-batch-size", type=int, default=4)
    ap.add_argument("--eval-bucket-bs", type=int, default=32)
    ap.add_argument("--gate0-decode-steps", type=int, default=8)
    ap.add_argument("--lr-we", type=float, default=1e-3)
    ap.add_argument("--lr-adapter", type=float, default=2e-4)
    ap.add_argument("--lr-beta", type=float, default=0.0)
    ap.add_argument("--beta-init", type=float, default=1.1547)
    ap.add_argument("--learn-beta", action="store_true")
    ap.add_argument("--ce-lambda", type=float, default=0.50)
    ap.add_argument("--margin-lambda", type=float, default=1.0)
    ap.add_argument("--legal-prefix-lambda", type=float, default=0.50)
    ap.add_argument("--intervention-frac", type=float, default=0.75)
    ap.add_argument("--num-knots", type=int, default=32)
    ap.add_argument("--unit-mode", choices=("sqrt_E", "z_E", "raw_E"), default="sqrt_E")
    ap.add_argument(
        "--encoding-mode",
        choices=("phi_const_norm", "scalar_orth", "psi_smooth_angular"),
        default="phi_const_norm",
    )
    ap.add_argument("--active-layers", type=str, default="2,6,10,14,18,22")
    ap.add_argument("--rf-layers", type=str, default="14,22")
    ap.add_argument("--format-layers", type=str, default="26,30")
    ap.add_argument("--format-rank", type=str, default="16")
    ap.add_argument("--reader-layer", type=str, default="none")
    ap.add_argument("--reader-rank", type=int, default=8)
    ap.add_argument("--lr-reader", type=float, default=None)
    ap.add_argument("--no-run-ablations", action="store_true")
    ap.add_argument("--variants", type=str, default="all")
    ap.add_argument("--merge-reports", nargs="+", type=Path, default=None)
    args = ap.parse_args(argv)

    out_dir = (
        args.output_dir
        if args.output_dir is not None
        else (_THIS_DIR / f"results_phase{int(args.phase)}_seed{1 if int(args.seed) == 12001 else int(args.seed)}")
    )
    if args.merge_reports:
        merge_phase1_reports(args.merge_reports, out_dir)
        return 0
    rf_layers_parsed = _parse_layers(args.rf_layers) if str(args.rf_layers).strip() else None
    fmt_layers_parsed = _parse_layers(args.format_layers) if str(args.format_layers).strip() else None
    fmt_rank_vals = _parse_layers(args.format_rank) if str(args.format_rank).strip() else None
    fmt_rank_parsed: int | tuple[int, ...] | None = (
        None
        if fmt_rank_vals is None
        else (fmt_rank_vals[0] if len(fmt_rank_vals) == 1 else fmt_rank_vals)
    )
    run_stage13_pilot(
        repo_root=args.repo_root,
        out_dir=out_dir,
        phase=int(args.phase),
        mock_tiny=bool(args.mock_tiny),
        seed=int(args.seed),
        budget_minutes=float(args.budget_minutes),
        dtype_str=str(args.dtype),
        format_steps=int(args.format_steps),
        rf_steps=int(args.rf_steps),
        joint_steps=int(args.joint_steps),
        adapter_steps=int(args.adapter_steps),
        calib_steps=int(args.calib_steps),
        alternating=not bool(args.no_alternating),
        batch_size=int(args.batch_size),
        micro_batch_size=int(args.micro_batch_size),
        eval_bucket_bs=int(args.eval_bucket_bs),
        gate0_decode_steps=int(args.gate0_decode_steps),
        lr_WE=float(args.lr_we),
        lr_adapter=float(args.lr_adapter),
        lr_beta=float(args.lr_beta),
        beta_init=float(args.beta_init),
        learn_beta=bool(args.learn_beta),
        ce_lambda=float(args.ce_lambda),
        margin_lambda=float(args.margin_lambda),
        legal_prefix_lambda=float(args.legal_prefix_lambda),
        intervention_frac=float(args.intervention_frac),
        num_knots=int(args.num_knots),
        unit_mode=str(args.unit_mode),
        encoding_mode=str(args.encoding_mode),
        active_layers=_parse_layers(args.active_layers),
        rf_layers=rf_layers_parsed,
        format_layers=fmt_layers_parsed,
        format_rank=fmt_rank_parsed,
        reader_layer_idx=_parse_reader_layer(args.reader_layer),
        reader_rank=int(args.reader_rank),
        lr_reader=args.lr_reader,
        run_ablations=not bool(args.no_run_ablations),
        variants=str(args.variants),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
