"""EM-FloatFormer Stage 12 Pilot — End-to-End Orchestrator.

Runs strictly on allowlisted inputs:
  - research/stage10/qwen/blind_inputs/train_atomic.jsonl
  - research/stage10/qwen/blind_inputs/dev_atomic.jsonl
  - research/stage10/qwen/blind_inputs/gate0_pure_text_128.jsonl

Strictly process-isolates Arm B0 and Arm B+ inference via ``neural_worker.py``
subprocesses on sanitized JSONLs (``example_id``, ``prompt``, ``packet_hex`` only).
"""
from __future__ import annotations

import argparse
import gc
import json
import math
import shutil
import subprocess
import sys
import time
from collections import defaultdict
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

import baselines  # noqa: E402
import contracts  # noqa: E402
from research.stage12_pilot import attribution_v12 as attr12  # noqa: E402
from research.stage12_pilot import bridge_v12 as b12  # noqa: E402
from research.stage12_pilot import challenge_set as cs12  # noqa: E402
from research.stage12_pilot import data_loader as dl  # noqa: E402
from research.stage12_pilot import eval_v12 as ev12  # noqa: E402
from research.stage12_pilot import train_v12 as tr12  # noqa: E402


def _write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")


def _write_jsonl(path: Path, rows: Sequence[Mapping[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        for r in rows:
            fh.write(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n")


def _read_jsonl(path: Path) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            s = line.strip()
            if s:
                out.append(json.loads(s))
    return out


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


def _invoke_neural_worker(
    *,
    checkpoint_path: Path,
    rows: Sequence[Mapping[str, Any]],
    in_jsonl: Path,
    out_jsonl: Path,
    arm: str,
    mode: str,
    mock_tiny: bool,
    dtype_str: str,
    max_new_tokens: int,
    max_bucket_bs: int,
    use_cache: bool,
    seed: int,
) -> list[dict[str, Any]]:
    sanitized = dl.sanitize_rows_for_neural_worker(rows)
    _write_jsonl(in_jsonl, sanitized)
    worker_script = _THIS_DIR / "neural_worker.py"
    cmd = [
        sys.executable,
        str(worker_script),
        "--checkpoint",
        str(checkpoint_path),
        "--sanitized-input-jsonl",
        str(in_jsonl),
        "--output-jsonl",
        str(out_jsonl),
        "--arm",
        str(arm),
        "--mode",
        str(mode),
        "--dtype",
        str(dtype_str),
        "--max-new-tokens",
        str(int(max_new_tokens)),
        "--max-bucket-bs",
        str(int(max_bucket_bs)),
        "--seed",
        str(int(seed)),
    ]
    if mock_tiny:
        cmd.append("--mock-tiny")
    if not use_cache:
        cmd.append("--no-use-cache")

    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    cp = subprocess.run(cmd, cwd=str(_REPO_ROOT), capture_output=True, text=True, check=False)
    if cp.returncode != 0:
        raise RuntimeError(
            f"neural_worker failed (arm={arm}, mode={mode}, rc={cp.returncode}):\n"
            f"STDOUT:\n{cp.stdout[-1000:]}\nSTDERR:\n{cp.stderr[-1000:]}"
        )
    return _read_jsonl(out_jsonl)


def _compute_challenge_breakdowns(
    challenge_rows: Sequence[Mapping[str, Any]],
    scored_normal: Mapping[str, Any],
    *,
    seed: int,
) -> dict[str, Any]:
    per_row = scored_normal["per_row"]
    assert len(per_row) == len(challenge_rows)

    by_cond: dict[str, list[dict[str, Any]]] = defaultdict(list)
    by_group: dict[tuple[str, str], dict[str, dict[str, Any]]] = defaultdict(dict)
    raw_by_group: dict[tuple[str, str], dict[str, Mapping[str, Any]]] = defaultdict(dict)

    for row, rec in zip(challenge_rows, per_row):
        cond = str(row["condition"])
        prim = str(row["primitive"]).upper()
        gid = str(row["group_id"])
        by_cond[cond].append(rec)
        by_group[(prim, gid)][cond] = rec
        raw_by_group[(prim, gid)][cond] = row

    cond_acc = {
        cond: {
            "n": len(recs),
            "exact_acc": float(sum(1 for r in recs if r["exact_ok"]) / max(1, len(recs))),
            "ans_acc": float(sum(1 for r in recs if r["ans_ok"]) / max(1, len(recs))),
            "legal_rate": float(sum(1 for r in recs if r["legal"]) / max(1, len(recs))),
        }
        for cond, recs in sorted(by_cond.items())
    }

    # Pair accuracies & 10k cluster bootstrap CIs
    w_vals: list[float] = []
    w_gids: list[str] = []
    q_vals: list[float] = []
    q_gids: list[str] = []
    thresh_vals: list[float] = []
    dir_vals: list[float] = []
    symm_vals: list[float] = []
    d_donor_hits: list[float] = []
    d_orig_hits: list[float] = []

    for (prim, gid), gmap in sorted(by_group.items()):
        r1 = gmap.get("1_orig")
        r2 = gmap.get("2_w_flip")
        r4 = gmap.get("4_coeff_flip")
        r5 = gmap.get("5_thresh_dir_flip")
        r7 = gmap.get("7_symm_perm")

        if r1 is not None and r2 is not None:
            w_vals.append(1.0 if (r1["exact_ok"] and r2["exact_ok"]) else 0.0)
            w_gids.append(f"{prim}:{gid}")
            if prim in ("P1", "P2") and r2["tgt_ans"] != r1["tgt_ans"]:
                d_donor_hits.append(1.0 if r2["ans_ok"] else 0.0)
                d_orig_hits.append(1.0 if (r2["legal"] and r2["pred_ans"] == r1["tgt_ans"]) else 0.0)

        if r1 is not None and r4 is not None:
            q_vals.append(1.0 if (r1["exact_ok"] and r4["exact_ok"]) else 0.0)
            q_gids.append(f"{prim}:{gid}")

        if r1 is not None and r5 is not None:
            both_5 = 1.0 if (r1["exact_ok"] and r5["exact_ok"]) else 0.0
            q_vals.append(both_5)
            q_gids.append(f"{prim}:{gid}")
            if prim in ("P1", "P3"):
                thresh_vals.append(both_5)
            elif prim == "P2":
                dir_vals.append(both_5)

        if r1 is not None and r7 is not None:
            same_pred = bool(
                r1["legal"]
                and r7["legal"]
                and r1["pred_s1"] == r7["pred_s1"]
                and r1["pred_ans"] == r7["pred_ans"]
            )
            symm_vals.append(1.0 if same_pred else 0.0)

    w_boot = ev12.single_cluster_bootstrap_mean(w_vals, w_gids, n_boot=10000, seed=int(seed) + 701)
    q_boot = ev12.single_cluster_bootstrap_mean(q_vals, q_gids, n_boot=10000, seed=int(seed) + 702)

    return {
        "by_condition": cond_acc,
        "w_flip_both_acc": float(w_boot["point_diff"]),
        "w_flip_both_lcb95": float(w_boot["lcb95_one_sided"]),
        "w_flip_boot": w_boot,
        "q_flip_both_acc": float(q_boot["point_diff"]),
        "q_flip_both_lcb95": float(q_boot["lcb95_one_sided"]),
        "q_flip_boot": q_boot,
        "thresh_flip_both_acc": float(np.mean(thresh_vals)) if thresh_vals else 0.0,
        "dir_flip_both_acc": float(np.mean(dir_vals)) if dir_vals else 0.0,
        "symm_perm_stability": float(np.mean(symm_vals)) if symm_vals else 0.0,
        "d_subset_n": len(d_donor_hits),
        "d_donor_ans_acc": float(np.mean(d_donor_hits)) if d_donor_hits else 0.0,
        "d_orig_ans_acc": float(np.mean(d_orig_hits)) if d_orig_hits else 0.0,
    }


def _compute_g5_dynamic_gains(
    challenge_rows: Sequence[Mapping[str, Any]],
    scored_normal: Mapping[str, Any],
    scored_keep_flags: Mapping[str, Any],
    scored_fixed_unif: Mapping[str, Any],
    *,
    seed: int,
) -> dict[str, Any]:
    pr_norm = scored_normal["per_row"]
    pr_kf = scored_keep_flags["per_row"]
    pr_fu = scored_fixed_unif["per_row"]

    p12_idx = [i for i, r in enumerate(challenge_rows) if str(r["primitive"]).upper() in ("P1", "P2")]
    p12_gids = [f"{challenge_rows[i]['primitive']}:{challenge_rows[i]['group_id']}" for i in p12_idx]
    v_norm = [1.0 if pr_norm[i]["exact_ok"] else 0.0 for i in p12_idx]
    v_kf = [1.0 if pr_kf[i]["exact_ok"] else 0.0 for i in p12_idx]
    v_fu = [1.0 if pr_fu[i]["exact_ok"] else 0.0 for i in p12_idx]

    boot_kf = ev12.paired_cluster_bootstrap(v_norm, v_kf, p12_gids, n_boot=10000, seed=int(seed) + 801)
    boot_fu = ev12.paired_cluster_bootstrap(v_norm, v_fu, p12_gids, n_boot=10000, seed=int(seed) + 802)

    breakdowns: dict[str, Any] = {}
    for cond_name in ("4_coeff_flip", "5_thresh_dir_flip", "8_ood_template"):
        c_idx = [
            i
            for i, r in enumerate(challenge_rows)
            if str(r["condition"]) == cond_name and str(r["primitive"]).upper() in ("P1", "P2")
        ]
        c_gids = [f"{challenge_rows[i]['primitive']}:{challenge_rows[i]['group_id']}" for i in c_idx]
        cn = [1.0 if pr_norm[i]["exact_ok"] else 0.0 for i in c_idx]
        ck = [1.0 if pr_kf[i]["exact_ok"] else 0.0 for i in c_idx]
        cf = [1.0 if pr_fu[i]["exact_ok"] else 0.0 for i in c_idx]
        all_c_idx = [i for i, r in enumerate(challenge_rows) if str(r["condition"]) == cond_name]
        breakdowns[cond_name] = {
            "n_all": len(all_c_idx),
            "n_p1_p2": len(c_idx),
            "normal_all_exact_acc": float(sum(1 for i in all_c_idx if pr_norm[i]["exact_ok"]) / max(1, len(all_c_idx))),
            "normal_p1_p2_exact_acc": float(np.mean(cn)) if cn else 0.0,
            "keep_flags_p1_p2_exact_acc": float(np.mean(ck)) if ck else 0.0,
            "fixed_unif_p1_p2_exact_acc": float(np.mean(cf)) if cf else 0.0,
            "minus_keep_flags": ev12.paired_cluster_bootstrap(cn, ck, c_gids, n_boot=2000, seed=int(seed) + 810),
            "minus_fixed_unif": ev12.paired_cluster_bootstrap(cn, cf, c_gids, n_boot=2000, seed=int(seed) + 820),
        }

    return {
        "p1_p2_minus_keep_flags_diff": float(boot_kf["point_diff"]),
        "p1_p2_minus_keep_flags_lcb95": float(boot_kf["lcb95_one_sided"]),
        "p1_p2_minus_keep_flags_boot": boot_kf,
        "p1_p2_minus_fixed_unif_diff": float(boot_fu["point_diff"]),
        "p1_p2_minus_fixed_unif_lcb95": float(boot_fu["lcb95_one_sided"]),
        "p1_p2_minus_fixed_unif_boot": boot_fu,
        "breakdowns": breakdowns,
    }


def _render_summary_markdown(report: Mapping[str, Any]) -> str:
    gates = report.get("gates", {})
    arms = report.get("arms", {})
    attr = report.get("attribution_2x2", {})
    diag = report.get("zero_training_text_numerical_diagnostic", {})
    lines = [
        "# Stage 12 Pilot Summary",
        "",
        f"- **Status**: `{report.get('status')}`",
        f"- **Promote to Seed 2**: `{report.get('promote_to_seed2')}`",
        f"- **Seed**: `{report.get('seed')}` | **Mock Tiny**: `{report.get('mock_tiny')}`",
        f"- **Total Wall (s)**: `{report.get('total_wall_s')}`",
        "",
        "## Gates (G0-G5)",
        "",
        "| Gate | Pass |",
        "|---|---|",
    ]
    for g in ("G0", "G1", "G2", "G3", "G4", "G5"):
        lines.append(f"| {g} | `{gates.get(g, {}).get('pass')}` |")

    lines.extend(["", "## Four-Arm Results", "", "| Arm | Provenance | Dev Exact | Challenge P1/P2/P3_ANS | W-Flip Both | Q-Flip Both | W=0 L (LCB95) |", "|---|---|---:|---:|---:|---:|---:|"])
    for arm_name in ("A", "O", "B0", "B+"):
        am = arms.get(arm_name, {})
        dev = am.get("dev_atomic", {})
        cs = am.get("challenge_set", {})
        w0 = am.get("w0_final", {})
        lines.append(
            f"| {arm_name} | {am.get('provenance', '')} | {dev.get('exact_acc', 0.0):.3f} | "
            f"{cs.get('P1', 0.0):.3f}/{cs.get('P2', 0.0):.3f}/{cs.get('P3_ANS', 0.0):.3f} | "
            f"{am.get('w_flip_both_acc', 0.0):.3f} | {am.get('q_flip_both_acc', 0.0):.3f} | "
            f"{w0.get('L_mean_nat', 0.0):.3f} ({w0.get('L_lcb95_nat', 0.0):.3f}) |"
        )

    if diag:
        fg = diag.get("free_generation", {})
        lo = diag.get("legal_log_odds", {})
        lines.extend([
            "",
            "## Zero-Training Text-Numerical Diagnostic",
            f"- Free generation exact_acc: `{fg.get('exact_acc', 0.0):.4f}`, legal_rate: `{fg.get('legal_rate', 0.0):.4f}`",
            f"- Legal log-odds exact_acc: `{lo.get('exact_acc', 0.0):.4f}`, mean_margin_nat: `{lo.get('mean_margin_nat', 0.0):.4f}`",
        ])

    if attr:
        lines.extend(["", "## 2x2 Replacement Attribution (B0 & B+)"])
        for arm_name in ("B0", "B+"):
            aobj = attr.get(arm_name, {})
            mat = aobj.get("matrix", {})
            sc = aobj.get("summary_counts", {})
            lines.extend([
                f"### Arm {arm_name}",
                f"- `(p*, C*)`: `{mat.get('p_star_c_star', {}).get('exact_acc', 0.0):.4f}` | "
                f"`(p*, C_theta)`: `{mat.get('p_star_c_theta', {}).get('exact_acc', 0.0):.4f}` | "
                f"`(p_hat, C*)`: `{mat.get('p_hat_c_star', {}).get('exact_acc', 0.0):.4f}` | "
                f"`(p_hat, C_theta)`: `{mat.get('p_hat_c_theta', {}).get('exact_acc', 0.0):.4f}`",
                f"- Fixed by true query: `{sc.get('rows_fixed_by_true_query', 0)}` | "
                f"Fixed by exact comparator: `{sc.get('rows_fixed_by_exact_comparator', 0)}` | "
                f"Wrong under both: `{sc.get('rows_wrong_under_both_single_replacements', 0)}` | "
                f"Cert-verified errors: `{sc.get('certificate_verified_error_rows', 0)}`",
            ])

    return "\n".join(lines) + "\n"


def run_stage12_pilot(
    *,
    repo_root: Path = _REPO_ROOT,
    out_dir: Path,
    mock_tiny: bool = False,
    seed: int = 12001,
    budget_minutes: float = 30.0,
    dtype_str: str = "bf16",
    format_steps: int = 16,
    rf_steps: int = 16,
    joint_steps: int = 128,
    batch_size: int = 16,
    micro_batch_size: int = 16,
    eval_bucket_bs: int = 32,
    gate0_decode_steps: int = 8,
) -> dict[str, Any]:
    t_all0 = time.perf_counter()
    out_dir = Path(out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    pred_dir = out_dir / "predictions"
    pred_dir.mkdir(parents=True, exist_ok=True)

    # 1. Strict allowlisted data loading (resolved path + SHA-256 verification)
    train_rows = dl.load_allowed_jsonl("train_atomic.jsonl", repo_root)
    dev_rows = dl.load_allowed_jsonl("dev_atomic.jsonl", repo_root)
    gate0_rows = dl.load_allowed_jsonl("gate0_pure_text_128.jsonl", repo_root)
    input_sha256 = {
        k: str(v["sha256"]) for k, v in dl.ALLOWED_INPUT_FILES.items()
    }

    if mock_tiny:
        format_steps = min(int(format_steps), 2)
        rf_steps = min(int(rf_steps), 2)
        joint_steps = min(int(joint_steps), 4)
        batch_size = min(int(batch_size), 8)
        micro_batch_size = min(int(micro_batch_size), 8)
        eval_bucket_bs = max(int(eval_bucket_bs), 64)
        gate0_decode_steps = min(int(gate0_decode_steps), 2)
        max_new_tokens_eval = 4
    else:
        max_new_tokens_eval = b12.MAX_NEW_TOKENS

    # 2. Train-only statistics, train-only interventions, and locked 8-condition challenge set
    train_stats = dl.compute_train_stats(train_rows)
    safe_f1_vals = [
        int(contracts.unpack_record_packet(bytes.fromhex(str(r["packet_hex"])))["flags_1"])
        for r in train_rows
        if bool(contracts.unpack_record_packet(bytes.fromhex(str(r["packet_hex"])))["flags_0"] & contracts.FLAG_UPDATE_ACCEPTED)
    ]
    median_safe_f1 = int(np.median(safe_f1_vals)) if safe_f1_vals else 0x2D

    cs_out_dir = out_dir / "locked_challenge_set"
    repo_locked_dir = _THIS_DIR / "locked_challenge_set"
    repo_locked_cs = repo_locked_dir / "challenge_set.jsonl"
    repo_locked_manifest = repo_locked_dir / "manifest.json"
    repo_locked_precheck = repo_locked_dir / "shortcut_precheck_report.json"

    if repo_locked_cs.is_file() and repo_locked_manifest.is_file() and repo_locked_precheck.is_file():
        manifest_obj = json.loads(repo_locked_manifest.read_text(encoding="utf-8"))
        repo_cs_sha = contracts.file_sha256(repo_locked_cs)
        repo_pre_sha = contracts.file_sha256(repo_locked_precheck)
        assert manifest_obj["artifact_sha256"]["challenge_set.jsonl"] == repo_cs_sha, (
            f"Locked challenge_set.jsonl SHA256 mismatch: {repo_cs_sha} != {manifest_obj['artifact_sha256']['challenge_set.jsonl']}"
        )
        assert manifest_obj["artifact_sha256"]["shortcut_precheck_report.json"] == repo_pre_sha, (
            f"Locked shortcut_precheck_report.json SHA256 mismatch: {repo_pre_sha}"
        )
        challenge_rows = _read_jsonl(repo_locked_cs)
        precheck_rep = cs12._run_offline_shortcut_prechecks(challenge_rows)
        cs_out_dir.mkdir(parents=True, exist_ok=True)
        if cs_out_dir.resolve() != repo_locked_dir.resolve():
            shutil.copy2(repo_locked_cs, cs_out_dir / "challenge_set.jsonl")
            shutil.copy2(repo_locked_manifest, cs_out_dir / "manifest.json")
            shutil.copy2(repo_locked_precheck, cs_out_dir / "shortcut_precheck_report.json")
        cs_res = {
            "challenge_set_path": str(cs_out_dir / "challenge_set.jsonl"),
            "manifest": manifest_obj,
            "shortcut_precheck_report": precheck_rep,
        }
    else:
        cs_res = cs12.generate_and_lock_challenge_set(
            train_rows=train_rows,
            dev_rows=dev_rows,
            out_dir=cs_out_dir,
            seed=12001,
            groups_per_primitive=32,
        )
        challenge_rows = _read_jsonl(Path(cs_res["challenge_set_path"]))
        precheck_rep = cs_res["shortcut_precheck_report"]

    c123 = precheck_rep["constant_threshold_1_23_on_c1_vs_c5"]
    ceq = precheck_rep["support_equal_weight_on_c1_vs_c4"]
    shortcut_pass = bool(
        c123["P1"]["pair_correct"] == 0
        and c123["P3"]["pair_correct"] == 0
        and ceq["P1"]["pair_correct"] == 0
        and ceq["P2"]["pair_correct"] == 0
        and ceq["P3"]["pair_correct"] == 0
    )
    assert shortcut_pass, f"Challenge set shortcut precheck failed: {precheck_rep}"

    train_interventions = cs12.generate_train_interventions(train_rows, seed=int(seed) + 1)
    opp_erased_pairs = ev12.build_opposite_truth_erased_pairs(
        dev_rows, seed=int(seed), max_pairs=4 if mock_tiny else 48
    )

    # 3. Load frozen backbone + check use_cache equivalence
    mock_hidden = 64 if mock_tiny else 2560
    lm, tok, device, dtype, model_meta = b12.load_stage12_backbone(
        mock_tiny=bool(mock_tiny),
        mock_hidden_size=mock_hidden,
        thin_mock=True,
        seed=int(seed),
        dtype_str=str(dtype_str),
    )

    probe_bridge = b12.Stage12Bridge(
        lm, tok, train_stats, arm="O", device=device, dtype=dtype, use_grad_ckpt=(not mock_tiny), seed=int(seed)
    )
    probe_prompts = [dl.format_physical_prompt(str(r["prompt"])) for r in train_rows[:4]]
    probe_pkts = [str(r["packet_hex"]) for r in train_rows[:4]]
    probe_pstars = np.asarray(
        [np.stack(dl.extract_true_queries_from_prompt(str(r["prompt"]), str(r["primitive"])), axis=0) for r in train_rows[:4]],
        dtype=np.float32,
    )
    g_nc = probe_bridge.greedy_generate_batch(
        probe_prompts, probe_pkts, mode="normal", oracle_p=probe_pstars, use_cache=False, max_new_tokens=6
    )
    g_wc = probe_bridge.greedy_generate_batch(
        probe_prompts, probe_pkts, mode="normal", oracle_p=probe_pstars, use_cache=True, max_new_tokens=6
    )
    use_cache_eval = all(g_nc[i]["token_ids"] == g_wc[i]["token_ids"] for i in range(4))

    # 4. Throughput benchmark & --budget-minutes gate
    t_b0 = time.perf_counter()
    use_grad_ckpt = not mock_tiny
    dry_steps = 1 if mock_tiny else 3
    dry_items = tr12._build_cached_sequences_v12(probe_bridge, train_rows[: batch_size * dry_steps], batch_size=batch_size)
    for p in probe_bridge.R_E.parameters():
        p.requires_grad_(True)
    dry_opt = torch.optim.AdamW(list(probe_bridge.R_E.parameters()), lr=3e-3)
    t_tr0 = time.perf_counter()
    for ds in range(dry_steps):
        sub = dry_items[ds * batch_size : (ds + 1) * batch_size]
        dry_opt.zero_grad()
        _ = tr12._run_cached_step_accum(
            probe_bridge,
            sub,
            packet_hexes=[str(x["packet_hex"]) for x in sub],
            mode="normal",
            use_format_adapter=True,
            use_grad_ckpt=use_grad_ckpt,
            micro_batch_size=micro_batch_size,
            oracle_p_batch=tr12._resolve_oracle_queries(sub),
        )
        dry_opt.step()
    if device.type == "cuda":
        torch.cuda.synchronize()
    sec_per_train_step = (time.perf_counter() - t_tr0) / max(1, dry_steps)

    dry_gen_n = min(16 if mock_tiny else 32, len(train_rows))
    dry_p_stars = np.asarray(
        [np.stack(dl.extract_true_queries_from_prompt(str(r["prompt"]), str(r["primitive"])), axis=0) for r in train_rows[:dry_gen_n]],
        dtype=np.float32,
    )
    t_g0 = time.perf_counter()
    _ = probe_bridge.greedy_generate_batch(
        [dl.format_physical_prompt(str(r["prompt"])) for r in train_rows[:dry_gen_n]],
        [str(r["packet_hex"]) for r in train_rows[:dry_gen_n]],
        mode="normal",
        oracle_p=dry_p_stars,
        max_new_tokens=max_new_tokens_eval,
        use_cache=use_cache_eval,
        max_bucket_bs=eval_bucket_bs,
    )
    if device.type == "cuda":
        torch.cuda.synchronize()
    sec_per_eval_256 = (time.perf_counter() - t_g0) * (len(dev_rows) / float(dry_gen_n))

    t_g0ref = time.perf_counter()
    _sample_ref = ev12.capture_native_gate0_reference(
        lm, tok, gate0_rows[: min(8, len(gate0_rows))], device=device, decode_steps=gate0_decode_steps
    )
    sec_per_gate0_full = (time.perf_counter() - t_g0ref) * (len(gate0_rows) / float(max(1, len(_sample_ref))))

    total_train_steps = format_steps + rf_steps + 4 * joint_steps
    est_raw_s = (
        total_train_steps * sec_per_train_step
        + 24.0 * sec_per_eval_256
        + 5.0 * sec_per_gate0_full
        + (2.0 if mock_tiny else 90.0)
    )
    est_margin_min = (est_raw_s * 1.20) / 60.0
    elapsed_min = (time.perf_counter() - t_all0) / 60.0
    within_budget = bool(est_margin_min <= float(budget_minutes) and elapsed_min <= float(budget_minutes))
    budget_report = {
        "gpu_name": model_meta.get("gpu_name", "cpu"),
        "vram_gb": float(model_meta.get("vram_gb", 0.0)),
        "use_cache_eval": bool(use_cache_eval),
        "use_grad_ckpt": bool(use_grad_ckpt),
        "sec_per_train_step": round(sec_per_train_step, 4),
        "sec_per_eval_256": round(sec_per_eval_256, 3),
        "sec_per_gate0_full": round(sec_per_gate0_full, 3),
        "total_train_steps": int(total_train_steps),
        "est_raw_min": round(est_raw_s / 60.0, 4),
        "est_with_20pct_headroom_min": round(est_margin_min, 4),
        "budget_minutes": float(budget_minutes),
        "within_budget": within_budget,
        "benchmark_wall_s": round(time.perf_counter() - t_b0, 3),
    }
    _write_json(out_dir / "throughput_budget.json", _sanitize_finite(budget_report))
    print(f"[Stage12] Throughput budget: {json.dumps(budget_report)}", flush=True)
    del probe_bridge

    if not within_budget:
        incomplete_report = _sanitize_finite(
            {
                "schema_version": "stage12.pilot.report.v1",
                "seed": int(seed),
                "mock_tiny": bool(mock_tiny),
                "status": "INCOMPLETE_BUDGET",
                "incomplete_budget": True,
                "promote_to_seed2": False,
                "input_sha256": input_sha256,
                "locked_challenge_set": {
                    "manifest": cs_res["manifest"],
                    "shortcut_precheck_report": precheck_rep,
                    "shortcut_pass": shortcut_pass,
                },
                "model_meta": model_meta,
                "throughput_budget": budget_report,
                "total_wall_s": round(time.perf_counter() - t_all0, 3),
            }
        )
        _write_json(out_dir / "stage12_report.json", incomplete_report)
        (out_dir / "stage12_summary.md").write_text(
            f"# Stage 12 Pilot Summary\n\n- **Status**: `INCOMPLETE_BUDGET`\n- **Est (min)**: `{est_margin_min:.4f}` > `{budget_minutes}`\n",
            encoding="utf-8",
        )
        return incomplete_report

    # 5. Native Gate 0 reference (once) & Zero-training text-numerical diagnostic
    native_gate0_refs = ev12.capture_native_gate0_reference(
        lm, tok, gate0_rows, device=device, decode_steps=gate0_decode_steps
    )
    diag_rows = (
        [r for r in dev_rows if r["primitive"] == "P1"][:2]
        + [r for r in dev_rows if r["primitive"] == "P2"][:2]
        + [r for r in dev_rows if r["primitive"] == "P3"][:2]
        if mock_tiny
        else dev_rows
    )
    zero_train_diag = ev12.run_zero_train_text_numerical_diagnostic(
        lm,
        tok,
        diag_rows,
        device=device,
        dtype=dtype,
        precision=4,
        max_new_tokens=max_new_tokens_eval,
        max_bucket_bs=eval_bucket_bs,
    )

    print(
        f"[Stage12] Zero-train text-numerical diag | legal={zero_train_diag.get('legal_rate', 0.0):.3f} "
        f"exact={zero_train_diag.get('exact_acc', 0.0):.3f} ans={zero_train_diag.get('ans_acc', 0.0):.3f}",
        flush=True,
    )

    # 6. Shared warmups (FormatAdapterRank2 + balanced flag-only R_F)
    fmt_state, rf_state, warmup_diag = tr12.train_shared_warmups(
        lm,
        tok,
        train_rows,
        train_stats,
        seed=int(seed),
        device=device,
        dtype=dtype,
        format_steps=format_steps,
        rf_steps=rf_steps,
        batch_size=batch_size,
        use_grad_ckpt=use_grad_ckpt,
        micro_batch_size=micro_batch_size,
        return_diagnostics=True,
    )
    fmt_ls = warmup_diag.get("fmt_losses", [])
    rf_ls = warmup_diag.get("rf_losses", [])
    print(
        f"[Stage12] Warmups done ({warmup_diag.get('wall_s')}s) | "
        f"fmt_loss {fmt_ls[0]:.4f}->{fmt_ls[-1]:.4f} | rf_loss {rf_ls[0]:.4f}->{rf_ls[-1]:.4f}",
        flush=True,
    )

    # Precompute oracle queries for Arm O & prebuild prompt/packet lists
    if mock_tiny:
        dev_eval_rows = (
            [r for r in dev_rows if r["primitive"] == "P1"][:4]
            + [r for r in dev_rows if r["primitive"] == "P2"][:4]
            + [r for r in dev_rows if r["primitive"] == "P3"][:4]
        )
        # First 2 groups per primitive (48 rows across all 8 conditions and 3 primitives)
        cs_eval_rows = [
            r for r in challenge_rows
            if any(f"_{g:02d}_" in str(r["example_id"]) for g in (0, 1))
        ]
        p3_safe = [r for r in dev_rows if r["primitive"] == "P3" and "S1:SAFE" in str(r["target"])][:4]
        p3_old = [r for r in dev_rows if r["primitive"] == "P3" and "S1:OLD" in str(r["target"])][:4]
        p3_eval_rows = p3_safe + p3_old
    else:
        dev_eval_rows = list(dev_rows)
        cs_eval_rows = list(challenge_rows)
        p3_eval_rows = [r for r in dev_rows if str(r["primitive"]).upper() == "P3"]

    dev_prompts = [dl.format_physical_prompt(str(r["prompt"])) for r in dev_eval_rows]
    dev_pkts = [str(r["packet_hex"]) for r in dev_eval_rows]
    dev_ids = [str(r["example_id"]) for r in dev_eval_rows]
    dev_pstars = np.asarray(
        [np.stack(dl.extract_true_queries_from_prompt(str(r["prompt"]), str(r["primitive"])), axis=0) for r in dev_eval_rows],
        dtype=np.float32,
    )

    cs_prompts = [dl.format_physical_prompt(str(r["prompt"])) for r in cs_eval_rows]
    cs_pkts = [str(r["packet_hex"]) for r in cs_eval_rows]
    cs_ids = [str(r["example_id"]) for r in cs_eval_rows]
    cs_pstars = np.asarray(
        [np.stack(dl.extract_true_queries_from_prompt(str(r["prompt"]), str(r["primitive"])), axis=0) for r in cs_eval_rows],
        dtype=np.float32,
    )

    # 7. Four-Arm Training, Fixed Audits, Inference & 2x2 Attribution
    arms_report: dict[str, Any] = {}
    attribution_2x2: dict[str, Any] = {}

    for arm_name in ("A", "O", "B0", "B+"):
        print(f"\n[Stage12] === Running Arm {arm_name} (seed={seed}) ===", flush=True)
        ckpt_path = out_dir / f"bridge_{arm_name}.pt"
        train_res = tr12.train_arm(
            lm,
            tok,
            arm_name,
            train_rows,
            train_interventions,
            train_stats,
            fmt_state,
            rf_state,
            seed=int(seed),
            device=device,
            dtype=dtype,
            joint_steps=joint_steps,
            batch_size=batch_size,
            use_grad_ckpt=use_grad_ckpt,
            micro_batch_size=micro_batch_size,
            save_path=ckpt_path,
        )
        bridge = train_res["bridge"]

        # G0 Fixed Audits
        gate0_res = ev12.run_gate0_pure_text_audit(
            bridge, native_gate0_refs, probe_row=dev_rows[0], decode_steps=gate0_decode_steps
        )
        fp64_res = ev12.run_fp64_kernel_audit(
            bridge, dev_rows, train_stats=train_stats, min_points=512, max_bucket_bs=eval_bucket_bs
        )
        g0_audits: dict[str, Any] = {
            "gate0_pure_text": gate0_res,
            "fp64_kernel_audit": fp64_res,
        }
        if arm_name in ("O", "B0", "B+"):
            tse_res = ev12.run_two_sided_erased_check(
                bridge,
                pairs=opp_erased_pairs,
                max_new_tokens=max_new_tokens_eval,
                use_cache=use_cache_eval,
                max_bucket_bs=eval_bucket_bs,
                seed=int(seed),
            )
            ndr_rows = dev_rows[:8] if mock_tiny else dev_rows
            ndr_res = ev12.run_ndr_eq_keep_flags(
                bridge,
                ndr_rows,
                max_new_tokens=max_new_tokens_eval,
                use_cache=use_cache_eval,
                max_bucket_bs=eval_bucket_bs,
            )
            g0_audits["two_sided_erased_check"] = tse_res
            g0_audits["ndr_eq_keep_flags"] = ndr_res

        # W=0 P3 dual leverage
        w0_res = ev12.evaluate_p3_dual_leverage(
            bridge,
            p3_eval_rows,
            median_safe_f1=median_safe_f1,
            endpoint_name=f"{arm_name}_w0_final",
            seed=int(seed),
            max_bucket_bs=eval_bucket_bs,
        )

        # Inference (B0/B+ strictly process-isolated via neural_worker.py subprocess!)
        if arm_name in ("A", "O"):
            oracle_dev = dev_pstars if arm_name == "O" else None
            oracle_cs = cs_pstars if arm_name == "O" else None
            dev_preds = bridge.greedy_generate_batch(
                dev_prompts,
                dev_pkts,
                mode="normal",
                oracle_p=oracle_dev,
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
                oracle_p=oracle_cs,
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
                    use_format_adapter=True,
                    max_new_tokens=max_new_tokens_eval,
                    use_cache=use_cache_eval,
                    max_bucket_bs=eval_bucket_bs,
                    example_ids=cs_ids,
                )
                if arm_name == "O"
                else None
            )
            kf_preds = None
            fu_preds = None
            inference_parser_used = (arm_name == "O")
        else:
            # Release GPU bridge references and offload parent backbone before subprocess inference (avoids 24GB L4 OOM)
            del bridge
            train_res.pop("bridge", None)
            if device.type == "cuda":
                lm.to("cpu")
                gc.collect()
                torch.cuda.empty_cache()
            try:
                dev_preds = _invoke_neural_worker(
                    checkpoint_path=ckpt_path,
                    rows=dev_eval_rows,
                    in_jsonl=out_dir / f"worker_in_{arm_name}_dev.jsonl",
                    out_jsonl=out_dir / f"worker_out_{arm_name}_dev.jsonl",
                    arm=arm_name,
                    mode="normal",
                    mock_tiny=mock_tiny,
                    dtype_str=dtype_str,
                    max_new_tokens=max_new_tokens_eval,
                    max_bucket_bs=eval_bucket_bs,
                    use_cache=use_cache_eval,
                    seed=int(seed),
                )
                cs_preds = _invoke_neural_worker(
                    checkpoint_path=ckpt_path,
                    rows=cs_eval_rows,
                    in_jsonl=out_dir / f"worker_in_{arm_name}_cs_normal.jsonl",
                    out_jsonl=out_dir / f"worker_out_{arm_name}_cs_normal.jsonl",
                    arm=arm_name,
                    mode="normal",
                    mock_tiny=mock_tiny,
                    dtype_str=dtype_str,
                    max_new_tokens=max_new_tokens_eval,
                    max_bucket_bs=eval_bucket_bs,
                    use_cache=use_cache_eval,
                    seed=int(seed),
                )
                erased_preds = _invoke_neural_worker(
                    checkpoint_path=ckpt_path,
                    rows=cs_eval_rows,
                    in_jsonl=out_dir / f"worker_in_{arm_name}_cs_erased.jsonl",
                    out_jsonl=out_dir / f"worker_out_{arm_name}_cs_erased.jsonl",
                    arm=arm_name,
                    mode="erased",
                    mock_tiny=mock_tiny,
                    dtype_str=dtype_str,
                    max_new_tokens=max_new_tokens_eval,
                    max_bucket_bs=eval_bucket_bs,
                    use_cache=use_cache_eval,
                    seed=int(seed),
                )
                kf_preds = _invoke_neural_worker(
                    checkpoint_path=ckpt_path,
                    rows=cs_eval_rows,
                    in_jsonl=out_dir / f"worker_in_{arm_name}_cs_keep_flags.jsonl",
                    out_jsonl=out_dir / f"worker_out_{arm_name}_cs_keep_flags.jsonl",
                    arm=arm_name,
                    mode="erased_keep_flags",
                    mock_tiny=mock_tiny,
                    dtype_str=dtype_str,
                    max_new_tokens=max_new_tokens_eval,
                    max_bucket_bs=eval_bucket_bs,
                    use_cache=use_cache_eval,
                    seed=int(seed),
                )
                fu_preds = _invoke_neural_worker(
                    checkpoint_path=ckpt_path,
                    rows=cs_eval_rows,
                    in_jsonl=out_dir / f"worker_in_{arm_name}_cs_fixed_unif.jsonl",
                    out_jsonl=out_dir / f"worker_out_{arm_name}_cs_fixed_unif.jsonl",
                    arm=arm_name,
                    mode="fixed_uniform",
                    mock_tiny=mock_tiny,
                    dtype_str=dtype_str,
                    max_new_tokens=max_new_tokens_eval,
                    max_bucket_bs=eval_bucket_bs,
                    use_cache=use_cache_eval,
                    seed=int(seed),
                )
            finally:
                if device.type == "cuda":
                    gc.collect()
                    torch.cuda.empty_cache()
                    lm.to(device=device, dtype=dtype)
            inference_parser_used = False

        _write_jsonl(pred_dir / f"{arm_name}_dev.jsonl", dev_preds)
        _write_jsonl(pred_dir / f"{arm_name}_challenge_set.jsonl", cs_preds)

        sc_dev = ev12.score_predictions_against_targets(dev_eval_rows, dev_preds)
        sc_dev_per_row = sc_dev.pop("per_row")
        sc_cs = ev12.score_predictions_against_targets(cs_eval_rows, cs_preds)
        cs_breakdowns = _compute_challenge_breakdowns(cs_eval_rows, sc_cs, seed=int(seed))
        sc_cs.pop("per_row")

        legal_rates = [float(sc_dev["legal_rate"]), float(sc_cs["legal_rate"])]
        if erased_preds is not None:
            sc_er = ev12.score_predictions_against_targets(cs_eval_rows, erased_preds)
            legal_rates.append(float(sc_er["legal_rate"]))

        g5_metrics: dict[str, Any] = {}
        if kf_preds is not None and fu_preds is not None:
            sc_cs_full = ev12.score_predictions_against_targets(cs_eval_rows, cs_preds)
            sc_kf_full = ev12.score_predictions_against_targets(cs_eval_rows, kf_preds)
            sc_fu_full = ev12.score_predictions_against_targets(cs_eval_rows, fu_preds)
            legal_rates.append(float(sc_kf_full["legal_rate"]))
            legal_rates.append(float(sc_fu_full["legal_rate"]))
            g5_metrics = _compute_g5_dynamic_gains(
                cs_eval_rows, sc_cs_full, sc_kf_full, sc_fu_full, seed=int(seed)
            )

        provenance = (
            "supervised_query_grounding"
            if arm_name == "B+"
            else ("end_to_end_control" if arm_name == "B0" else ("oracle_query_diagnostic" if arm_name == "O" else "full_basis_control"))
        )

        arm_entry: dict[str, Any] = {
            "arm": arm_name,
            "provenance": provenance,
            "supervised_query_grounding": bool(arm_name == "B+"),
            "inference_parser_used": bool(inference_parser_used),
            "whitelist": train_res["whitelist"],
            "diagnostics": train_res["diagnostics"],
            "uniform_fallback_count": int(train_res["uniform_fallback_count"]),
            "checkpoint_path": str(ckpt_path),
            "g0_audits": g0_audits,
            "g0": {
                "whitelist_pass": bool(train_res["whitelist"]["backbone_trainable_params"] == 0),
                "fp64_kernel_audit_pass": bool(fp64_res["kernel_audit_pass"]),
                "kernel_violations": int(fp64_res["violations"]),
                "gate0_pure_text_pass": bool(gate0_res["gate0_pass"]),
                "two_sided_erased_pass": bool(g0_audits.get("two_sided_erased_check", {}).get("half_identity_exact_pass", True)),
                "ndr_eq_keep_flags_pass": bool(g0_audits.get("ndr_eq_keep_flags", {}).get("pass", True)),
                "process_isolation_pass": bool(not inference_parser_used) if arm_name in ("B0", "B+") else True,
            },
            "w0_final": w0_res,
            "legal_rate": float(min(legal_rates)),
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
            **g5_metrics,
        }
        arms_report[arm_name] = arm_entry

        # 2x2 Attribution & Analytic Certificates for frozen B0 and B+
        if arm_name in ("B0", "B+"):
            attr_rows = cs_eval_rows
            preds_phat_ctheta = cs_preds
            p_hat_by_id = {str(p["example_id"]): p["p_hat"] for p in cs_preds}
            preds_pstar_ctheta = attr12.evaluate_pstar_ctheta_from_checkpoint(
                lm,
                tok,
                train_stats,
                ckpt_path,
                attr_rows,
                device=device,
                dtype=dtype,
                max_new_tokens=max_new_tokens_eval,
                use_cache=use_cache_eval,
                max_bucket_bs=eval_bucket_bs,
            )
            attr_res = attr12.compute_2x2_and_certificates(
                attr_rows, preds_pstar_ctheta, preds_phat_ctheta, p_hat_by_id
            )
            attribution_2x2[arm_name] = attr_res
        print(
            f"[Stage12] Arm {arm_name} done | dev_exact={sc_dev['exact_acc']:.3f} "
            f"cs_P1/P2/P3_ANS={sc_cs['P1']:.3f}/{sc_cs['P2']:.3f}/{sc_cs['P3_ANS']:.3f} "
            f"W0_L={w0_res['L_mean_nat']:.3f}",
            flush=True,
        )
        del sc_dev_per_row

    # 8. Evaluate Gates G0-G5 & Seed 2 Promotion
    g0_summary = {
        "sha256_verified": True,
        "g0_pass": all(
            arms_report[a]["g0"]["whitelist_pass"]
            and arms_report[a]["g0"]["fp64_kernel_audit_pass"]
            and arms_report[a]["g0"]["kernel_violations"] == 0
            and arms_report[a]["g0"]["gate0_pure_text_pass"]
            and arms_report[a]["g0"]["two_sided_erased_pass"]
            and arms_report[a]["g0"]["ndr_eq_keep_flags_pass"]
            and arms_report[a]["g0"]["process_isolation_pass"]
            for a in ("A", "O", "B0", "B+")
        ),
    }
    challenge_meta = {
        "groups_per_primitive": 32,
        "shortcut_pass": shortcut_pass,
    }
    gates_res = ev12.evaluate_gates_g0_to_g5(arms_report, g0_summary=g0_summary, challenge_meta=challenge_meta)

    report = _sanitize_finite(
        {
            "schema_version": "stage12.pilot.report.v1",
            "seed": int(seed),
            "mock_tiny": bool(mock_tiny),
            "status": gates_res["status"],
            "promote_to_seed2": bool(gates_res["promote_to_seed2"]),
            "b0_all_pass": bool(gates_res["b0_all_pass"]),
            "input_sha256": input_sha256,
            "train_stats": train_stats,
            "median_safe_f1": int(median_safe_f1),
            "locked_challenge_set": {
                "manifest": cs_res["manifest"],
                "shortcut_precheck_report": precheck_rep,
                "shortcut_pass": shortcut_pass,
            },
            "model_meta": model_meta,
            "throughput_budget": budget_report,
            "warmup_diagnostics": warmup_diag,
            "zero_training_text_numerical_diagnostic": zero_train_diag,
            "arms": arms_report,
            "attribution_2x2": attribution_2x2,
            "gates": {k: gates_res[k] for k in ("G0", "G1", "G2", "G3", "G4", "G5")},
            "total_wall_s": round(time.perf_counter() - t_all0, 3),
        }
    )

    _write_json(out_dir / "stage12_report.json", report)
    (out_dir / "stage12_summary.md").write_text(_render_summary_markdown(report), encoding="utf-8")
    return report


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 12 Pilot Runner.")
    ap.add_argument("--repo-root", type=Path, default=_REPO_ROOT)
    ap.add_argument("--output-dir", type=Path, default=None)
    ap.add_argument("--mock-tiny", action="store_true")
    ap.add_argument("--seed", type=int, default=12001)
    ap.add_argument("--budget-minutes", type=float, default=30.0)
    ap.add_argument("--dtype", choices=("bf16", "fp16", "auto"), default="bf16")
    ap.add_argument("--format-steps", type=int, default=16)
    ap.add_argument("--rf-steps", type=int, default=16)
    ap.add_argument("--joint-steps", type=int, default=128)
    ap.add_argument("--batch-size", type=int, default=16)
    ap.add_argument("--micro-batch-size", type=int, default=16)
    ap.add_argument("--eval-bucket-bs", type=int, default=32)
    ap.add_argument("--gate0-decode-steps", type=int, default=8)
    args = ap.parse_args(argv)

    out_dir = args.output_dir if args.output_dir is not None else (_THIS_DIR / f"results_seed{int(args.seed)}")
    run_stage12_pilot(
        repo_root=args.repo_root,
        out_dir=out_dir,
        mock_tiny=bool(args.mock_tiny),
        seed=int(args.seed),
        budget_minutes=float(args.budget_minutes),
        dtype_str=str(args.dtype),
        format_steps=int(args.format_steps),
        rf_steps=int(args.rf_steps),
        joint_steps=int(args.joint_steps),
        batch_size=int(args.batch_size),
        micro_batch_size=int(args.micro_batch_size),
        eval_bucket_bs=int(args.eval_bucket_bs),
        gate0_decode_steps=int(args.gate0_decode_steps),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
