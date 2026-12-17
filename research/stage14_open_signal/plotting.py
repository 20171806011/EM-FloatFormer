"""Headless Publication Plotting Utilities for EM-FloatFormer Stages 14B–16."""
from __future__ import annotations

from pathlib import Path
from typing import Any, Mapping

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

from .structured_eval import STAGE14B_PRIMARY_FAMILIES


def plot_stage14b_summary(
    report: Mapping[str, Any],
    out_path: Path | str,
    *,
    raw_only_report: Mapping[str, Any] | None = None,
    train_history: Mapping[str, Any] | None = None,
) -> Path:
    """Render 2x2 Stage 14B frozen-base alignment summary figure (200 DPI PNG)."""
    out_p = Path(out_path)
    out_p.parent.mkdir(parents=True, exist_ok=True)

    fig, axes = plt.subplots(2, 2, figsize=(13.0, 9.5), dpi=200)
    fig.suptitle("EM-FloatFormer Stage 14B: Frozen-Base Frontend Alignment", fontsize=13, fontweight="bold")

    # Panel 1: Primary 500-Pair Both-Correct vs Evidence Swap
    ax1 = axes[0, 0]
    fams = list(STAGE14B_PRIMARY_FAMILIES)
    labels = ["Amp Ordering", "Signed Offset", "C5 Phase"]
    prim = report.get("primary_families", {})
    raw_prim = (
        raw_only_report.get("primary_families", {})
        if raw_only_report is not None
        else report.get("raw_only_primary_families", {})
    )

    full_acc = [float(prim.get(f, {}).get("both_correct_acc", 0.0)) * 100.0 for f in fams]
    full_swp = [float(prim.get(f, {}).get("evidence_swap_acc", 0.0)) * 100.0 for f in fams]
    x = np.arange(len(fams), dtype=np.float64)

    if raw_prim:
        raw_acc = [float(raw_prim.get(f, {}).get("both_correct_acc", 0.0)) * 100.0 for f in fams]
        raw_swp = [float(raw_prim.get(f, {}).get("evidence_swap_acc", 0.0)) * 100.0 for f in fams]
        w = 0.19
        b1 = ax1.bar(x - 1.5 * w, full_acc, width=w, label="full (500-pair)", color="#1f77b4")
        ax1.bar(x - 0.5 * w, full_swp, width=w, label="full (swap)", color="#aec7e8")
        ax1.bar(x + 0.5 * w, raw_acc, width=w, label="raw_only (500-pair)", color="#ff7f0e")
        ax1.bar(x + 1.5 * w, raw_swp, width=w, label="raw_only (swap)", color="#ffbb78")
    else:
        w = 0.34
        b1 = ax1.bar(x - 0.5 * w, full_acc, width=w, label="full (500-pair)", color="#1f77b4")
        ax1.bar(x + 0.5 * w, full_swp, width=w, label="full (swap)", color="#aec7e8")

    for i, rect in enumerate(b1):
        lead = full_acc[i] - full_swp[i]
        ax1.text(
            rect.get_x() + rect.get_width() / 2.0,
            rect.get_height() + 1.8,
            f"{full_acc[i]:.1f}%\n({lead:+.1f}pp)",
            ha="center",
            va="bottom",
            fontsize=7.5,
        )
    ax1.axhline(70.0, color="#2ca02c", linestyle="--", linewidth=1.2, label="70% gate")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels)
    ax1.set_ylim(0.0, 108.0)
    ax1.set_ylabel("Paired Both-Correct (%)")
    ax1.set_title("Primary 500-Pair Dev & Evidence Swaps")
    ax1.legend(loc="upper right", fontsize=7.5)
    ax1.grid(axis="y", alpha=0.25)

    # Panel 2: Secondary Atomic Families Breakdown
    ax2 = axes[0, 1]
    sec = report.get("secondary_families", {})
    sec_names: list[str] = []
    sec_vals: list[float] = []
    for k_name, disp in [
        ("timing_onset_offset_duration", "Timing"),
        ("unit_conversion", "Unit Conv"),
        ("multisource_description", "Mixture F1"),
        ("unidentifiable_abstention", "Abstain Rate"),
        ("answerable_coverage", "Ans Coverage"),
    ]:
        if k_name in sec and isinstance(sec[k_name], Mapping):
            val = sec[k_name].get("rate", sec[k_name].get("event_f1", sec[k_name].get("accuracy", 0.0)))
            sec_names.append(disp)
            sec_vals.append(float(val) * 100.0)
        elif k_name == "answerable_coverage" and "unidentifiable_abstention" in sec:
            cov = sec["unidentifiable_abstention"].get("answerable_coverage")
            if cov is not None:
                sec_names.append(disp)
                sec_vals.append(float(cov) * 100.0)
    if not sec_names:
        sec_names = ["Amp", "Offset", "C5 Phase"]
        sec_vals = full_acc
    xs = np.arange(len(sec_names))
    bars2 = ax2.bar(xs, sec_vals, width=0.52, color="#2b8cbe")
    for rect, val in zip(bars2, sec_vals):
        ax2.text(rect.get_x() + rect.get_width() / 2.0, val + 1.5, f"{val:.1f}%", ha="center", va="bottom", fontsize=8)
    ax2.set_xticks(xs)
    ax2.set_xticklabels(sec_names, rotation=15, ha="right")
    ax2.set_ylim(0.0, 108.0)
    ax2.set_ylabel("Score (%)")
    ax2.set_title("Secondary Atomic Suite Breakdown")
    ax2.grid(axis="y", alpha=0.25)

    # Panel 3: Training Loss Trajectory (full vs raw_only)
    ax3 = axes[1, 0]
    hist = train_history if train_history is not None else report.get("train_history", {})
    plotted_curve = False
    if isinstance(hist, Mapping):
        for mode_name, color in (("full", "#1f77b4"), ("raw_only", "#ff7f0e")):
            series = hist.get(mode_name)
            if isinstance(series, (list, tuple)) and len(series) > 0:
                toks = [float(pt.get("tokens", idx)) / 1000.0 for idx, pt in enumerate(series)]
                losses = [float(pt.get("loss", 0.0)) for pt in series]
                ax3.plot(toks, losses, marker="o", markersize=2.5, linewidth=1.6, color=color, label=f"{mode_name} CE")
                plotted_curve = True
    if plotted_curve:
        ax3.set_xlabel("Processed Student Tokens (k)")
        ax3.set_ylabel("Chunked Vocab CE Loss")
        ax3.set_title("Frozen-Base Frontend Alignment Loss")
        ax3.legend(loc="upper right", fontsize=8)
        ax3.grid(alpha=0.25)
    else:
        tel = report.get("step5_telemetry", {})
        ax3.bar(["Peak VRAM (GB)", "Tok/s (x10)"], [float(tel.get("peak_vram_gb", 0.0)), float(tel.get("tokens_per_sec", 0.0)) / 10.0], color="#4c72b0")
        ax3.set_title("Step-5 Telemetry Summary")
        ax3.grid(axis="y", alpha=0.25)

    # Panel 4: Post-Training BF16 Reversibility Audit
    ax4 = axes[1, 1]
    rev = report.get("reversibility_audit", {})
    nrmse_pass = float(rev.get("bf16_nrmse_lt_2pct_frac", 0.0)) * 100.0
    weak_rec = float(rev.get("weak_30dbc_recovery", 0.0)) * 100.0
    iso_err = max(float(rev.get("isometry_max_error", 1e-12)), 1e-12)
    sil_max = float(rev.get("silence_max_abs", 0.0))

    metrics_lbl = ["NRMSE <2% (%)", "-30 dBc Rec (%)", "Silence Zero"]
    metrics_val = [nrmse_pass, weak_rec, 100.0 if sil_max == 0.0 else 0.0]
    bars4 = ax4.bar(metrics_lbl, metrics_val, width=0.45, color=["#2ca02c", "#17becf", "#9467bd"])
    for rect, val in zip(bars4, metrics_val):
        ax4.text(rect.get_x() + rect.get_width() / 2.0, val + 1.5, f"{val:.1f}%", ha="center", va="bottom", fontsize=8.5)
    ax4.axhline(99.0, color="#2ca02c", linestyle="--", linewidth=1.0, label="99% NRMSE gate")
    ax4.axhline(95.0, color="#17becf", linestyle=":", linewidth=1.2, label="95% -30dBc gate")
    ax4.set_ylim(0.0, 110.0)
    ax4.set_ylabel("Pass Rate (%)")
    ax4.set_title(f"Post-Train BF16 Audit (QR iso={iso_err:.2e})")
    ax4.legend(loc="lower right", fontsize=7.5)
    ax4.grid(axis="y", alpha=0.25)

    fig.tight_layout(rect=[0, 0, 1, 0.96])
    fig.savefig(out_p, dpi=200)
    plt.close(fig)
    return out_p


def plot_stage14b_reversibility_c5(
    rev_audit: Mapping[str, Any],
    c5_metrics: Mapping[str, Any] | None,
    out_path: Path | str,
) -> Path:
    """Render Stage 14B post-training BF16 NRMSE & C5 ablation comparison figure (200 DPI PNG)."""
    out_p = Path(out_path)
    out_p.parent.mkdir(parents=True, exist_ok=True)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.5), dpi=200)
    fig.suptitle("Stage 14B Reversibility & C5 Complex Coherence Separation", fontsize=12, fontweight="bold")

    med = float(rev_audit.get("stress_median_nrmse_pct", 0.25))
    p99 = float(rev_audit.get("stress_p99_nrmse_pct", 0.35))
    mx = float(rev_audit.get("stress_max_nrmse_pct", 0.50))
    bars1 = ax1.bar(["Median", "p99", "Max"], [med, p99, mx], width=0.45, color=["#4c72b0", "#55a868", "#c44e52"])
    for rect, val in zip(bars1, [med, p99, mx]):
        ax1.text(rect.get_x() + rect.get_width() / 2.0, val + 0.04, f"{val:.3f}%", ha="center", va="bottom", fontsize=8.5)
    ax1.axhline(2.0, color="red", linestyle="--", linewidth=1.2, label="2.0% NRMSE ceiling")
    ax1.set_ylim(0.0, max(2.3, mx * 1.25))
    ax1.set_ylabel("BF16 Reconstruction NRMSE (%)")
    ax1.set_title("1,000-Page Stress NRMSE Distribution")
    ax1.legend(loc="upper left", fontsize=8)
    ax1.grid(axis="y", alpha=0.25)

    c5 = c5_metrics or {}
    cats = ["full (500-pair)", "full (swap)", "raw_only (500-pair)", "raw_only (swap)"]
    vals = [
        float(c5.get("full_both_correct_acc", 0.0)) * 100.0,
        float(c5.get("full_evidence_swap_acc", 0.0)) * 100.0,
        float(c5.get("raw_only_both_correct_acc", 0.0)) * 100.0,
        float(c5.get("raw_only_evidence_swap_acc", 0.0)) * 100.0,
    ]
    bars2 = ax2.bar(cats, vals, width=0.5, color=["#1f77b4", "#aec7e8", "#ff7f0e", "#ffbb78"])
    for rect, val in zip(bars2, vals):
        ax2.text(rect.get_x() + rect.get_width() / 2.0, val + 1.5, f"{val:.1f}%", ha="center", va="bottom", fontsize=8)
    ax2.axhline(70.0, color="#2ca02c", linestyle="--", linewidth=1.1, label="70% gate")
    ax2.set_ylim(0.0, 108.0)
    ax2.set_ylabel("C5 Relative Phase Both-Correct (%)")
    ax2.set_title("C5 Collision Ablation: full vs raw_only")
    ax2.tick_params(axis="x", labelsize=8)
    ax2.legend(loc="upper right", fontsize=8)
    ax2.grid(axis="y", alpha=0.25)

    fig.tight_layout(rect=[0, 0, 1, 0.93])
    fig.savefig(out_p, dpi=200)
    plt.close(fig)
    return out_p


def plot_stage15_pilot_summary(
    report: Mapping[str, Any],
    out_path: Path | str,
    *,
    train_history: Sequence[Mapping[str, Any]] | None = None,
) -> Path:
    """Render 2x2 Stage 15 adapter pilot summary figure (200 DPI PNG)."""
    out_p = Path(out_path)
    out_p.parent.mkdir(parents=True, exist_ok=True)

    fig, axes = plt.subplots(2, 2, figsize=(13.5, 9.5), dpi=200)
    fig.suptitle(
        "EM-FloatFormer Stage 15 Pilot: Prefix-Latched Rank-32 LoRA on Frozen 14B Frontend",
        fontsize=13,
        fontweight="bold",
    )

    # Panel 1: Primary 500-pair Both-Correct: prefix_latched vs swap vs frozen control
    ax1 = axes[0, 0]
    fams = list(STAGE14B_PRIMARY_FAMILIES)
    labels = ["Amp Ordering", "Signed Offset", "C5 Phase"]
    prim = report.get("primary_families", {})
    frz = report.get("frozen_control_primary_families", {})

    adp_acc = [float(prim.get(f, {}).get("both_correct_acc", 0.0)) * 100.0 for f in fams]
    swp_acc = [float(prim.get(f, {}).get("evidence_swap_acc", 0.0)) * 100.0 for f in fams]
    frz_acc = [float(frz.get(f, {}).get("both_correct_acc", 0.0)) * 100.0 for f in fams]

    x = np.arange(len(fams), dtype=np.float64)
    w = 0.25
    b_adp = ax1.bar(x - w, adp_acc, width=w, label="prefix_latched (intact)", color="#1f77b4")
    ax1.bar(x, swp_acc, width=w, label="prefix_latched (swap)", color="#aec7e8")
    ax1.bar(x + w, frz_acc, width=w, label="frozen control (intact)", color="#7f7f7f")

    for i, rect in enumerate(b_adp):
        lead_swp = adp_acc[i] - swp_acc[i]
        lead_frz = adp_acc[i] - frz_acc[i]
        ax1.text(
            rect.get_x() + rect.get_width() / 2.0,
            rect.get_height() + 1.5,
            f"{adp_acc[i]:.1f}%\n({lead_swp:+.1f}s/{lead_frz:+.1f}f)",
            ha="center",
            va="bottom",
            fontsize=7.0,
        )
    ax1.axhline(70.0, color="#2ca02c", linestyle="--", linewidth=1.2, label="70% gate")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels)
    ax1.set_ylim(0.0, 112.0)
    ax1.set_ylabel("Paired Both-Correct (%)")
    ax1.set_title("Primary 500-Pair Pilot vs Swap & Frozen Control")
    ax1.legend(loc="upper right", fontsize=7.5)
    ax1.grid(axis="y", alpha=0.25)

    # Panel 2: Pilot Loss Curves (Grounded CE, Anchor CE, Anchor Teacher KL)
    ax2 = axes[0, 1]
    hist = list(train_history) if train_history is not None else list(report.get("train_history", []))
    if hist:
        toks = [float(pt.get("tokens", i)) / 1000.0 for i, pt in enumerate(hist)]
        g_ce = [float(pt.get("grounded_ce", pt.get("loss", 0.0))) for pt in hist]
        a_ce = [float(pt.get("anchor_ce", 0.0)) for pt in hist]
        a_kl = [float(pt.get("anchor_kl", 0.0)) for pt in hist]
        ax2.plot(toks, g_ce, marker="o", markersize=2.5, linewidth=1.6, color="#1f77b4", label="Grounded CE")
        ax2.plot(toks, a_ce, marker="s", markersize=2.3, linewidth=1.4, color="#ff7f0e", label="Anchor CE")
        ax2.plot(toks, a_kl, marker="^", markersize=2.3, linewidth=1.4, color="#2ca02c", label="Anchor Teacher KL")
        ax2.set_xlabel("Processed Student Tokens (k)")
        ax2.set_ylabel("Mean Supervised Loss")
        ax2.set_title("Pilot Loss Trajectories (75% Grounded + 25% Real-I/Q Anchor)")
        ax2.legend(loc="upper right", fontsize=7.5)
        ax2.grid(alpha=0.25)
    else:
        ax2.text(0.5, 0.5, "No train history", ha="center", va="center", transform=ax2.transAxes)
        ax2.set_title("Pilot Loss Trajectories")

    # Panel 3: 50-Pair EBQ Cache-Clone Write vs Readout Decomposition
    ax3 = axes[1, 0]
    ebq = report.get("ebq_readout_check", {})
    ebq_names = ["NativeWrite\n+NativeRead", "AdaptedWrite\n+NativeRead", "AdaptedWrite\n+AdaptedRead"]
    ebq_vals = [
        float(ebq.get("native_write_native_read_both_acc", 0.0)) * 100.0,
        float(ebq.get("adapted_write_native_read_both_acc", 0.0)) * 100.0,
        float(ebq.get("adapted_write_adapted_read_both_acc", 0.0)) * 100.0,
    ]
    b3 = ax3.bar(ebq_names, ebq_vals, width=0.45, color=["#7f7f7f", "#ff7f0e", "#1f77b4"])
    for rect, val in zip(b3, ebq_vals):
        ax3.text(rect.get_x() + rect.get_width() / 2.0, val + 1.5, f"{val:.1f}%", ha="center", va="bottom", fontsize=8.5)
    w_gain = float(ebq.get("write_gain", 0.0)) * 100.0
    r_gain = float(ebq.get("readout_gain", 0.0)) * 100.0
    ax3.set_ylim(0.0, 108.0)
    ax3.set_ylabel("50-Pair Both-Correct (%)")
    ax3.set_title(f"EBQ Cache-Clone Decomposition (write={w_gain:+.1f}pp, read={r_gain:+.1f}pp)")
    ax3.grid(axis="y", alpha=0.25)

    # Panel 4: Throughput & Phase B Budget Projection
    ax4 = axes[1, 1]
    proj = report.get("throughput_and_phase_b_projection", {})
    p_train_hr = float(proj.get("projected_phase_b_train_hr", 0.0))
    p_eval_hr = float(proj.get("projected_phase_b_eval_and_retention_hr", 0.0))
    p_tot_hr = float(proj.get("projected_phase_b_total_hr", p_train_hr + p_eval_hr))
    pilot_hr = float(proj.get("pilot_total_gpu_hr", 0.0))
    cats = ["Pilot Actual", "Phase B Train\n(9x250k)", "Phase B Eval\n+Retention", "Phase B Total"]
    vals = [pilot_hr, p_train_hr, p_eval_hr, p_tot_hr]
    b4 = ax4.bar(cats, vals, width=0.48, color=["#17becf", "#4c72b0", "#55a868", "#c44e52"])
    for rect, val in zip(b4, vals):
        ax4.text(rect.get_x() + rect.get_width() / 2.0, val + 0.25, f"{val:.2f}h", ha="center", va="bottom", fontsize=8.5)
    ax4.axhline(15.0, color="red", linestyle="--", linewidth=1.2, label="15.0h Stage 15 cap")
    ax4.axhline(6.0, color="#2ca02c", linestyle=":", linewidth=1.1, label="6.0h lower est")
    ax4.set_ylim(0.0, max(16.5, p_tot_hr * 1.18))
    ax4.set_ylabel("GPU Hours")
    ax4.set_title(f"Stage 15 GPU Budget Projection ({report.get('gpu_name', 'GPU')})")
    ax4.legend(loc="upper left", fontsize=7.5)
    ax4.grid(axis="y", alpha=0.25)

    fig.tight_layout(rect=[0, 0, 1, 0.95])
    fig.savefig(out_p, dpi=200)
    plt.close(fig)
    return out_p


def plot_stage15_summary(report: Mapping[str, Any], out_path: Path | str, **kwargs: Any) -> Path:
    """Dispatch Stage 15 summary plotting for pilot or full 4-arm reports."""
    schema = str(report.get("schema", ""))
    if schema == "stage15_pilot_report_v1" or "ebq_readout_check" in report:
        return plot_stage15_pilot_summary(report, out_path, train_history=kwargs.get("train_history"))
    raise NotImplementedError("Full 4-arm Stage 15 plotting will be completed in Milestone M3B")


def plot_stage16_summary(*args: Any, **kwargs: Any) -> Path:
    """Placeholder entrypoint reserved for Milestone M4 (Stage 16)."""
    raise NotImplementedError("plot_stage16_summary will be implemented in Milestone M4")
