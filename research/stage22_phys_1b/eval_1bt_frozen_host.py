"""Stage 22B Deliverable 3C: Ready-to-Run Frozen-Host Paired Evaluator (`eval_1bt_frozen_host.py`).

Clean CLI accepting any frozen Stage 22A LoRA checkpoint (`--lora-ckpt`) — or running frozen
base host `A0` / CPU `--mock` verification — to evaluate paired physical frontend uplift:
  - Delta_phys(cond)     = Acc(H_frozen(T_EM2)) - Acc(H_frozen(T_B0_PHYS))
  - Delta_robustness     = Delta_phys(degraded) - Delta_phys(clean)
on the EXACT same physical roots, noise draws, aliases, late queries, and option maps.

Enforces all Stage 20/22A/22B invariants:
- Runtime-isolated `PromptBlindPhysicalFrontend1BT` seals `table_sha256` BEFORE late queries.
- Constant `352`-token Stage 20/22A `B-Struct` table schema (`Qwen/Qwen3.5-4B @ 851bf6e8`).
- Single parent prefill (`batch=1`, pure causal, zero padding) + isolated child-fork decoding
  with strict raw-token-ID validation and parent cache byte-immutability checks.
- Paired exact 2x2 McNemar test on `T_EM2` vs `T_B0_PHYS`, deterministic conditional bound
  verification `|Acc(H(T_E)) - Acc(H(T_ref))| <= Pr(T_E != T_ref)`, and `POWER_68`/`NULL_68`
  negative controls with verified twin cache SHA-256 identity.
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_phys_1b"

import argparse
import hashlib
import json
import math
import time
from typing import Any, Literal, Sequence

import numpy as np
import torch

from research.stage20_pairformer_cpu.data_s20c import adc_i16_to_c64
from research.stage20_pairformer_cpu.run_stage20c import assert_all_finite, exact_mcnemar_2x2
from research.stage20_rcg_rnd import S20_INIT_SEEDS
from research.stage20_rcg_rnd.data_s20 import page_sha256
from research.stage20_rcg_rnd.lora_cache_s20 import (
    PrefilledParentRecord,
    S20HostBundle,
    collect_s20_lora_params,
    fork_and_generate_s20_strict,
    hash_lora_snapshot,
    inject_s20_lora,
    load_s20_host_bundle,
    load_s20_lora_weights,
    prefill_parent_page_s20,
    render_s20_chat_segments,
    verify_parent_intact,
    verify_tokenizer_s20_contract,
)

from . import (
    ALL_FRONTENDS,
    DEPLOYABLE_FRONTENDS,
    PRIMARY_FRONTEND,
    STAGE22_1B_DOMAIN_PREFIX,
    STAGE22_1B_SPEC_ID,
)
from .frontend_1bt import (
    ControlMode,
    FrontendName,
    OracleDiagnosticMetadata,
    PermittedPhysicalMetadata,
    PromptBlindPhysicalFrontend1BT,
    SealedFrontendTable1BT,
    attach_late_query,
)
from .panels_1bt import (
    ALL_PANELS_1BT,
    PairedPhysicalRoot1BT,
    Panel1BTName,
    build_all_panels_for_cell,
)


def _extract_lora_state_dict(raw_obj: Any) -> dict[str, torch.Tensor]:
    """Accept either a flat LoRA snapshot dict or a Stage 20/22A checkpoint wrapper dict."""
    if not isinstance(raw_obj, dict):
        raise ValueError(f"Unsupported LoRA checkpoint object type: {type(raw_obj).__name__}")
    for key in ("lora_state", "lora_weights", "lora_state_dict", "state_dict", "weights"):
        cand = raw_obj.get(key)
        if isinstance(cand, dict) and cand and all(torch.is_tensor(v) for v in cand.values()):
            return dict(cand)
    if raw_obj and all(torch.is_tensor(v) for v in raw_obj.values()):
        return dict(raw_obj)
    raise ValueError("Could not locate tensor LoRA state dict inside checkpoint")


def load_frozen_host_with_optional_lora(
    *,
    lora_ckpt: str | Path | None = None,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> tuple[S20HostBundle, Literal["frozen", "prefix_latched"], dict[str, Any]]:
    """Load frozen host (`Qwen/Qwen3.5-4B` or CPU `--mock`) and optionally attach a frozen Stage 22A LoRA."""
    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    lora_info: dict[str, Any] = {
        "lora_loaded": False,
        "lora_ckpt_name": None,
        "lora_sha256": None,
        "trainable_params_after_freeze": 0,
    }
    if lora_ckpt is None:
        return bundle, "frozen", lora_info

    ckpt_path = Path(lora_ckpt)
    if not ckpt_path.is_file():
        raise FileNotFoundError(f"LoRA checkpoint not found: {ckpt_path.name}")

    inject_s20_lora(bundle.model, init_seed=S20_INIT_SEEDS["prod"])
    raw_ckpt = torch.load(ckpt_path, map_location="cpu", weights_only=True)
    snap = _extract_lora_state_dict(raw_ckpt)
    load_s20_lora_weights(bundle.model, snap)
    # Strictly freeze ALL parameters (zero gradient / frozen host contract!)
    for p in bundle.model.parameters():
        p.requires_grad_(False)
    bundle.model.eval()

    n_trainable = sum(int(p.numel()) for p in bundle.model.parameters() if p.requires_grad)
    assert n_trainable == 0, f"Frozen host must have 0 trainable params, got {n_trainable}"
    lora_info = {
        "lora_loaded": True,
        "lora_ckpt_name": ckpt_path.name,
        "lora_sha256": hash_lora_snapshot(snap),
        "n_lora_tensors": len(collect_s20_lora_params(bundle.model)),
        "trainable_params_after_freeze": n_trainable,
    }
    return bundle, "prefix_latched", lora_info


def _prefill_sealed_table_1bt(
    bundle: S20HostBundle,
    sealed: SealedFrontendTable1BT,
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
) -> PrefilledParentRecord:
    """Prefill one cryptographically sealed 352-token table ONCE before any late query."""
    if not sealed.verify_seal():
        raise RuntimeError(f"Tampered sealed table for {sealed.frontend_name}")
    placeholder_suf = "\n</iq_signal>\nBindings: Cedar=S0\nTask: JUMP\nA=CLEAN\nReply:"
    p_ids, sig_ids, _ = render_s20_chat_segments(
        bundle.tokenizer, user_suffix=placeholder_suf, signal_text=sealed.table_text
    )
    assert sig_ids is not None
    return prefill_parent_page_s20(
        bundle.model,
        prefix_ids=p_ids,
        signal_embeds=None,
        signal_text_ids=sig_ids,
        page_sha256=sealed.input_iq_sha256,
        state_sha256=sealed.state_sha256,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode=gate_mode,
    )


def evaluate_paired_condition_on_frozen_host(
    bundle: S20HostBundle,
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
    condition_name: str,
    g_rad: float,
    snr_db: float,
    n_roots: int = 64,
    panels: Sequence[Panel1BTName] = ALL_PANELS_1BT,
    frontends: Sequence[FrontendName] = ("T_EM2", "T_B0_PHYS"),
    include_controls: bool = True,
    verify_oracle: bool = True,
) -> dict[str, Any]:
    """Run paired evaluation of frontends on the EXACT same physical roots, noise, queries, and options."""
    split = f"s22_host_{condition_name}_g{g_rad:.1f}_snr{snr_db:.1f}"
    panel_roots = build_all_panels_for_cell(
        split, g_rad, snr_db, n_roots=n_roots, panels=panels, verify_oracle=verify_oracle
    )
    fe = PromptBlindPhysicalFrontend1BT()

    per_panel_out: dict[str, Any] = {}
    pooled_root_vecs: dict[FrontendName, list[bool]] = {fn: [] for fn in frontends}
    pooled_query_vecs: dict[FrontendName, list[bool]] = {fn: [] for fn in frontends}
    pooled_em2_b0_table_eq: list[bool] = []
    controls_out: dict[str, Any] = {}

    for panel_name in panels:
        roots: list[PairedPhysicalRoot1BT] = panel_roots[panel_name]
        n_r = len(roots)
        fe_root_ok: dict[FrontendName, list[bool]] = {fn: [] for fn in frontends}
        fe_query_ok: dict[FrontendName, list[bool]] = {fn: [] for fn in frontends}
        fe_query_legal: dict[FrontendName, int] = {fn: 0 for fn in frontends}
        fe_cache_intact: dict[FrontendName, bool] = {fn: True for fn in frontends}
        fe_table_hashes_by_root: dict[FrontendName, list[tuple[str, ...]]] = {fn: [] for fn in frontends}

        for root in roots:
            # 1. Seal physical tables for ALL requested frontends BEFORE looking at ANY late query!
            sealed_by_fe_page: dict[tuple[FrontendName, str], SealedFrontendTable1BT] = {}
            for fn in frontends:
                root_hashes: list[str] = []
                for ptag in sorted(root.pages_i16.keys()):
                    meta = PermittedPhysicalMetadata(
                        frontend_name=fn,
                        mode="full",
                        allow_diagnostic_oracle=(fn == "T_ORACLE"),
                        oracle_diagnostics=(
                            OracleDiagnosticMetadata(starts=root.starts, omegas=root.omegas)
                            if fn == "T_ORACLE"
                            else None
                        ),
                    )
                    st_sealed = fe.extract_and_seal(root.pages_i16[ptag], meta)
                    sealed_by_fe_page[(fn, ptag)] = st_sealed
                    root_hashes.append(st_sealed.table_sha256)
                fe_table_hashes_by_root[fn].append(tuple(root_hashes))

            # 2. Prefill each sealed page ONCE and fork independently for every late query
            for fn in frontends:
                root_all_ok = True
                for ptag in sorted(root.pages_i16.keys()):
                    st_sealed = sealed_by_fe_page[(fn, ptag)]
                    parent = _prefill_sealed_table_1bt(bundle, st_sealed, gate_mode=gate_mode)
                    for q in root.queries_by_page.get(ptag, ()):
                        env = attach_late_query(st_sealed, q.user_suffix)
                        _, _, s_ids = render_s20_chat_segments(
                            bundle.tokenizer, user_suffix=env.late_query_suffix, signal_text=None
                        )
                        res = fork_and_generate_s20_strict(
                            bundle.model,
                            bundle.tokenizer,
                            parent,
                            query=q,
                            suffix_ids=s_ids,
                            device=bundle.device,
                            dtype=bundle.dtype,
                            verify_parent_immutable=False,
                        )
                        ok_q = bool(res["strict_correct"])
                        fe_query_ok[fn].append(ok_q)
                        pooled_query_vecs[fn].append(ok_q)
                        if res["legal"]:
                            fe_query_legal[fn] += 1
                        if not ok_q:
                            root_all_ok = False
                    if not verify_parent_intact(parent):
                        fe_cache_intact[fn] = False
                fe_root_ok[fn].append(root_all_ok)
                pooled_root_vecs[fn].append(root_all_ok)

        # Panel-level metrics & paired comparisons
        fe_panel_metrics: dict[str, Any] = {}
        for fn in frontends:
            rk = sum(1 for x in fe_root_ok[fn] if x)
            qk = sum(1 for x in fe_query_ok[fn] if x)
            qt = max(1, len(fe_query_ok[fn]))
            fe_panel_metrics[fn] = {
                "is_deployable": bool(fn in DEPLOYABLE_FRONTENDS),
                "roots_strict_pass": rk,
                "n_roots": n_r,
                "root_strict_acc": float(rk / max(1, n_r)),
                "queries_strict_correct": qk,
                "queries_total": len(fe_query_ok[fn]),
                "query_strict_acc": float(qk / qt),
                "query_legal_rate": float(fe_query_legal[fn] / qt),
                "parent_cache_intact_all": bool(fe_cache_intact[fn]),
            }

        paired_panel: dict[str, Any] = {}
        if "T_EM2" in frontends and "T_B0_PHYS" in frontends:
            em2_v = fe_root_ok["T_EM2"]
            b0_v = fe_root_ok["T_B0_PHYS"]
            em2_qv = fe_query_ok["T_EM2"]
            b0_qv = fe_query_ok["T_B0_PHYS"]
            table_eq_vec = [
                h_e == h_b
                for h_e, h_b in zip(fe_table_hashes_by_root["T_EM2"], fe_table_hashes_by_root["T_B0_PHYS"])
            ]
            pooled_em2_b0_table_eq.extend(table_eq_vec)
            pr_ne = 1.0 - (sum(1 for x in table_eq_vec if x) / float(max(1, n_r)))
            delta_root = fe_panel_metrics["T_EM2"]["root_strict_acc"] - fe_panel_metrics["T_B0_PHYS"]["root_strict_acc"]
            delta_query = fe_panel_metrics["T_EM2"]["query_strict_acc"] - fe_panel_metrics["T_B0_PHYS"]["query_strict_acc"]
            assert abs(delta_root) <= pr_ne + 1e-12, "Deterministic conditional bound violated!"
            paired_panel["EM2_vs_B0_PHYS"] = {
                "delta_phys_root_strict": float(delta_root),
                "delta_phys_query_strict": float(delta_query),
                "pr_tables_differ_root": float(pr_ne),
                "deterministic_bound_satisfied": bool(abs(delta_root) <= pr_ne + 1e-12),
                "exact_mcnemar_root_strict": exact_mcnemar_2x2(b0_v, em2_v),
                "exact_mcnemar_query_strict": exact_mcnemar_2x2(b0_qv, em2_qv),
            }

        per_panel_out[panel_name] = {
            "panel": panel_name,
            "n_roots": n_r,
            "frontends": fe_panel_metrics,
            "paired": paired_panel,
        }

        # Optional POWER_68 & NULL_68 negative controls on first min(4, n_r) roots per panel (fast & exact)
        if include_controls:
            ctrl_n = min(4, n_r)
            panel_ctrl: dict[str, Any] = {}
            for cm in ("power_68", "null_68"):
                cm_res: dict[str, Any] = {}
                for fn in frontends:
                    if fn not in DEPLOYABLE_FRONTENDS:
                        continue
                    strict_hits = 0
                    twin_cache_eq = 0
                    for root in roots[:ctrl_n]:
                        c_hashes: set[str] = set()
                        all_ok_c = True
                        for ptag in sorted(root.pages_i16.keys()):
                            st_c = fe.extract_and_seal(
                                root.pages_i16[ptag],
                                PermittedPhysicalMetadata(frontend_name=fn, mode=cm),  # type: ignore[arg-type]
                            )
                            parent_c = _prefill_sealed_table_1bt(bundle, st_c, gate_mode=gate_mode)
                            c_hashes.add(parent_c.cache_sha256)
                            for q in root.queries_by_page.get(ptag, ()):
                                _, _, s_ids = render_s20_chat_segments(
                                    bundle.tokenizer, user_suffix=q.user_suffix, signal_text=None
                                )
                                res_c = fork_and_generate_s20_strict(
                                    bundle.model,
                                    bundle.tokenizer,
                                    parent_c,
                                    query=q,
                                    suffix_ids=s_ids,
                                    device=bundle.device,
                                    dtype=bundle.dtype,
                                    verify_parent_immutable=False,
                                )
                                if not res_c["strict_correct"]:
                                    all_ok_c = False
                            verify_parent_intact(parent_c)
                        if len(c_hashes) == 1:
                            twin_cache_eq += 1
                        if all_ok_c:
                            strict_hits += 1
                    cm_res[fn] = {
                        "n_roots_checked": ctrl_n,
                        "strict_pass": strict_hits,
                        "twin_cache_sha256_identical_roots": twin_cache_eq,
                        "passed": bool(twin_cache_eq == ctrl_n),
                    }
                panel_ctrl[cm] = cm_res
            controls_out[panel_name] = panel_ctrl

    # Pooled summary across all evaluated panels for this condition
    pooled_metrics: dict[str, Any] = {}
    for fn in frontends:
        rv = pooled_root_vecs[fn]
        qv = pooled_query_vecs[fn]
        pooled_metrics[fn] = {
            "roots_strict_pass": sum(1 for x in rv if x),
            "n_roots_pooled": len(rv),
            "root_strict_acc": float(sum(1 for x in rv if x) / max(1, len(rv))),
            "queries_strict_correct": sum(1 for x in qv if x),
            "n_queries_pooled": len(qv),
            "query_strict_acc": float(sum(1 for x in qv if x) / max(1, len(qv))),
        }

    pooled_paired: dict[str, Any] = {}
    if "T_EM2" in frontends and "T_B0_PHYS" in frontends:
        d_root = pooled_metrics["T_EM2"]["root_strict_acc"] - pooled_metrics["T_B0_PHYS"]["root_strict_acc"]
        d_query = pooled_metrics["T_EM2"]["query_strict_acc"] - pooled_metrics["T_B0_PHYS"]["query_strict_acc"]
        pr_ne_pool = 1.0 - (sum(1 for x in pooled_em2_b0_table_eq if x) / float(max(1, len(pooled_em2_b0_table_eq))))
        pooled_paired["EM2_vs_B0_PHYS"] = {
            "delta_phys_root_strict": float(d_root),
            "delta_phys_query_strict": float(d_query),
            "pr_tables_differ_root": float(pr_ne_pool),
            "deterministic_bound_satisfied": bool(abs(d_root) <= pr_ne_pool + 1e-12),
            "exact_mcnemar_root_strict": exact_mcnemar_2x2(
                pooled_root_vecs["T_B0_PHYS"], pooled_root_vecs["T_EM2"]
            ),
            "exact_mcnemar_query_strict": exact_mcnemar_2x2(
                pooled_query_vecs["T_B0_PHYS"], pooled_query_vecs["T_EM2"]
            ),
        }

    return {
        "condition_name": condition_name,
        "g_rad": float(g_rad),
        "snr_db": float(snr_db),
        "panels": per_panel_out,
        "pooled": {
            "frontends": pooled_metrics,
            "paired": pooled_paired,
        },
        "controls": controls_out,
    }


def run_frozen_host_paired_eval(
    *,
    lora_ckpt: str | Path | None = None,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    n_roots: int = 64,
    panels: Sequence[Panel1BTName] = ALL_PANELS_1BT,
    frontends: Sequence[FrontendName] = ("T_EM2", "T_B0_PHYS"),
    clean_g: float = 0.0,
    clean_snr: float = 10.0,
    degraded_g: float = 4.0,
    degraded_snr: float = 0.0,
    include_controls: bool = True,
) -> dict[str, Any]:
    """Run paired Clean vs Degraded frozen-host evaluation returning Delta_phys and Delta_robustness."""
    t0 = time.monotonic()
    bundle, gate_mode, lora_info = load_frozen_host_with_optional_lora(
        lora_ckpt=lora_ckpt,
        device=device,
        dtype_str=dtype_str,
        mock=mock,
    )
    tok_audit = verify_tokenizer_s20_contract(bundle.tokenizer, expect_qwen_352=(not mock))

    clean_res = evaluate_paired_condition_on_frozen_host(
        bundle,
        gate_mode=gate_mode,
        condition_name="clean",
        g_rad=clean_g,
        snr_db=clean_snr,
        n_roots=n_roots,
        panels=panels,
        frontends=frontends,
        include_controls=include_controls,
        verify_oracle=True,
    )
    degraded_res = evaluate_paired_condition_on_frozen_host(
        bundle,
        gate_mode=gate_mode,
        condition_name="degraded",
        g_rad=degraded_g,
        snr_db=degraded_snr,
        n_roots=n_roots,
        panels=panels,
        frontends=frontends,
        include_controls=include_controls,
        verify_oracle=True,
    )

    robustness: dict[str, Any] = {}
    if "T_EM2" in frontends and "T_B0_PHYS" in frontends:
        d_clean_r = clean_res["pooled"]["paired"]["EM2_vs_B0_PHYS"]["delta_phys_root_strict"]
        d_deg_r = degraded_res["pooled"]["paired"]["EM2_vs_B0_PHYS"]["delta_phys_root_strict"]
        d_clean_q = clean_res["pooled"]["paired"]["EM2_vs_B0_PHYS"]["delta_phys_query_strict"]
        d_deg_q = degraded_res["pooled"]["paired"]["EM2_vs_B0_PHYS"]["delta_phys_query_strict"]
        per_panel_rob: dict[str, Any] = {}
        for pname in panels:
            pc = clean_res["panels"][pname]["paired"]["EM2_vs_B0_PHYS"]
            pd = degraded_res["panels"][pname]["paired"]["EM2_vs_B0_PHYS"]
            per_panel_rob[pname] = {
                "delta_phys_clean_root": pc["delta_phys_root_strict"],
                "delta_phys_degraded_root": pd["delta_phys_root_strict"],
                "delta_robustness_root": float(pd["delta_phys_root_strict"] - pc["delta_phys_root_strict"]),
                "delta_phys_clean_query": pc["delta_phys_query_strict"],
                "delta_phys_degraded_query": pd["delta_phys_query_strict"],
                "delta_robustness_query": float(pd["delta_phys_query_strict"] - pc["delta_phys_query_strict"]),
            }
        robustness = {
            "pooled_delta_phys_clean_root": float(d_clean_r),
            "pooled_delta_phys_degraded_root": float(d_deg_r),
            "pooled_delta_robustness_root": float(d_deg_r - d_clean_r),
            "pooled_delta_phys_clean_query": float(d_clean_q),
            "pooled_delta_phys_degraded_query": float(d_deg_q),
            "pooled_delta_robustness_query": float(d_deg_q - d_clean_q),
            "per_panel": per_panel_rob,
        }

    return {
        "schema": "stage22_1bt_frozen_host_eval_v1",
        "spec_id": STAGE22_1B_SPEC_ID,
        "domain_prefix": STAGE22_1B_DOMAIN_PREFIX,
        "is_mock": bool(mock),
        "host": {
            "repo_id": bundle.repo_id,
            "revision": bundle.revision,
            "arch_name": bundle.arch_name,
            "device": str(bundle.device),
            "dtype": str(bundle.dtype),
            "gate_mode": gate_mode,
            **lora_info,
        },
        "tokenizer_contract_passed": bool(tok_audit["passed"]),
        "signal_table_token_len": int(tok_audit["signal_table_token_len"]),
        "frontends": list(frontends),
        "panels": list(panels),
        "n_roots_per_panel": int(n_roots),
        "clean": clean_res,
        "degraded": degraded_res,
        "delta_robustness_summary": robustness,
        "wall_seconds": round(time.monotonic() - t0, 3),
        "passed": bool(tok_audit["passed"]),
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Stage 22B Frozen-Host Paired 1B-T Evaluator (Delta_phys & Delta_robustness)."
    )
    parser.add_argument("--lora-ckpt", type=str, default=None, help="Path to frozen Stage 22A LoRA checkpoint (.pt)")
    parser.add_argument("--device", type=str, default="cpu", help="Device: cuda or cpu (default: cpu)")
    parser.add_argument("--dtype", type=str, default="float32", help="Dtype: bfloat16 or float32 (default: float32)")
    parser.add_argument("--mock", action="store_true", help="Run CPU-only mock host end-to-end verification")
    parser.add_argument("--n-roots", type=int, default=64, help="Roots per panel per condition (default: 64)")
    parser.add_argument(
        "--panels",
        type=str,
        default=",".join(ALL_PANELS_1BT),
        help="Comma-separated panels (default: B1,AB,B2_JUMP,B2_COMP,B2_NONDEG64)",
    )
    parser.add_argument(
        "--frontends",
        type=str,
        default="T_EM2,T_B0_PHYS",
        help="Comma-separated frontends (default: T_EM2,T_B0_PHYS)",
    )
    parser.add_argument("--clean-g", type=float, default=0.0)
    parser.add_argument("--clean-snr", type=float, default=10.0)
    parser.add_argument("--degraded-g", type=float, default=4.0)
    parser.add_argument("--degraded-snr", type=float, default=0.0)
    parser.add_argument("--no-controls", action="store_true", help="Skip POWER_68/NULL_68 controls")
    parser.add_argument("--output", type=str, default=None, help="Optional JSON output file path")
    args = parser.parse_args()

    panels = tuple(p.strip() for p in args.panels.split(",") if p.strip())
    frontends = tuple(f.strip() for f in args.frontends.split(",") if f.strip())
    res = run_frozen_host_paired_eval(
        lora_ckpt=args.lora_ckpt,
        device=args.device,
        dtype_str=args.dtype,
        mock=bool(args.mock),
        n_roots=int(args.n_roots),
        panels=panels,  # type: ignore[arg-type]
        frontends=frontends,  # type: ignore[arg-type]
        clean_g=float(args.clean_g),
        clean_snr=float(args.clean_snr),
        degraded_g=float(args.degraded_g),
        degraded_snr=float(args.degraded_snr),
        include_controls=(not bool(args.no_controls)),
    )
    assert_all_finite(res, "eval_1bt_frozen_host")

    if args.output:
        out_p = Path(args.output)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        raw = (json.dumps(res, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
        out_p.write_bytes(raw)
        print(f"Wrote {out_p.name} ({len(raw)} bytes, sha256={hashlib.sha256(raw).hexdigest()[:16]})", flush=True)
    else:
        print(json.dumps(res["delta_robustness_summary"], indent=2, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
