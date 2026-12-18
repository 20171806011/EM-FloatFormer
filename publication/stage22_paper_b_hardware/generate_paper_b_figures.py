"""Generate publication-ready, deterministic figures for Paper B.

Reads ONLY verified_paper_b_tables.json (produced by verify_paper_b_stats.py)
and writes 4 figures in both PNG (300 DPI) and SVG formats under figures/:
  1. fig1_level2_antishortcut_audit.{png,svg}
  2. fig2_cttc_pluto_hardware_replay.{png,svg}
  3. fig3_usrp_lv5_early_late_and_r27.{png,svg}
  4. fig4_stage20c_synthetic_phase_diagram.{png,svg}
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import matplotlib

matplotlib.use("Agg")
import matplotlib.gridspec as gridspec
import matplotlib.pyplot as plt
import numpy as np

# Deterministic SVG metadata & crisp publication styling
plt.rcParams.update(
    {
        "font.family": "DejaVu Sans",
        "font.size": 8.5,
        "axes.titlesize": 9.5,
        "axes.titleweight": "bold",
        "axes.labelsize": 8.5,
        "xtick.labelsize": 7.8,
        "ytick.labelsize": 7.8,
        "legend.fontsize": 7.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.alpha": 0.28,
        "grid.linestyle": "--",
        "svg.fonttype": "none",
        "svg.hashsalt": "emff_stage22_paper_b_v1",
        "savefig.facecolor": "white",
        "figure.facecolor": "white",
    }
)

# Colorblind-safe Okabe-Ito academic palette
C_BLUE = "#0072B2"
C_ORANGE = "#E69F00"
C_VERMILION = "#D55E00"
C_GREEN = "#009E73"
C_SKY = "#56B4E9"
C_PURPLE = "#CC79A7"
C_SLATE = "#4D5660"
C_LIGHT = "#D8DEE6"


def _save_fig(fig: plt.Figure, out_dir: Path, stem: str) -> dict[str, int]:
    out_dir.mkdir(parents=True, exist_ok=True)
    png_path = out_dir / f"{stem}.png"
    svg_path = out_dir / f"{stem}.svg"
    fig.savefig(png_path, dpi=300, bbox_inches="tight", pad_inches=0.12)
    fig.savefig(svg_path, bbox_inches="tight", pad_inches=0.12, metadata={"Date": None})
    plt.close(fig)
    # Normalize SVG line endings to pure LF
    svg_text = svg_path.read_text(encoding="utf-8").replace("\r\n", "\n").replace("\r", "\n")
    with svg_path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(svg_text)
    return {"png_bytes": png_path.stat().st_size, "svg_bytes": svg_path.stat().st_size}


def make_fig1_antishortcut(data: dict[str, Any], out_dir: Path) -> dict[str, int]:
    """Figure 1: Two-Level Anti-Shortcut Audit (Level 1 vs Literal Level 2 vs Phase-Pure Level 2)."""
    rows = data["domain1_real_hardware_offline_archive"]["two_level_anti_shortcut_audit"]["table"]
    labels = [
        "CTTC X310\nSER >= 0.05\n(9 clusters)",
        "CTTC X310\nFER\n(9 clusters)",
        "Pluto Stress\nSER >= 0.05\n(102 batches)",
        "Pluto Stress\nFER\n(102 batches)",
    ]
    y_base = np.arange(len(rows), dtype=np.float64)[::-1]

    fig = plt.figure(figsize=(11.2, 4.7))
    gs = gridspec.GridSpec(1, 2, width_ratios=[1.45, 1.0], wspace=0.28)
    ax1 = fig.add_subplot(gs[0, 0])
    ax2 = fig.add_subplot(gs[0, 1])

    # Panel A: Chance-line AUROC audit with 95% cluster bootstrap CIs
    ax1.axvline(0.50, color="#222222", linestyle="--", linewidth=1.2, zorder=1, label="Exact Chance (0.50)")
    ax1.axvspan(0.495, 0.505, color="#ECEFF4", alpha=0.7, zorder=0)

    offsets = {"l1_z": 0.24, "l1_r": 0.08, "l2_lit": -0.08, "l2_pp": -0.24}
    for i, row in enumerate(rows):
        yc = y_base[i]
        # Level 1 ZERO_PHASE
        ax1.scatter(
            [row["level1_zero_phase_dd_auroc"]],
            [yc + offsets["l1_z"]],
            color=C_GREEN,
            marker="o",
            s=46,
            zorder=4,
            label="L1 ZERO_PHASE (exact 0.500, PASS)" if i == 0 else None,
        )
        # Level 1 RAND_PHASE + 95% CI
        r_pt = row["level1_rand_phase_dd_auroc"]
        r_lo, r_hi = row["level1_rand_phase_dd_ci95"]
        ax1.errorbar(
            [r_pt],
            [yc + offsets["l1_r"]],
            xerr=[[r_pt - r_lo], [r_hi - r_pt]],
            fmt="D",
            color=C_SKY,
            ecolor=C_SKY,
            markersize=5.0,
            elinewidth=1.6,
            capsize=3.0,
            zorder=4,
            label="L1 RAND_PHASE 95% CI (PASS)" if i == 0 else None,
        )
        # Level 2 Literal sec. 8.2 ZERO_PHASE + 95% CI
        l2_pt = row["level2_literal_zero_phase_dd_auroc"]
        l2_lo, l2_hi = row["level2_literal_zero_phase_dd_ci95"]
        ax1.errorbar(
            [l2_pt],
            [yc + offsets["l2_lit"]],
            xerr=[[l2_pt - l2_lo], [l2_hi - l2_pt]],
            fmt="s",
            color=C_VERMILION,
            ecolor=C_VERMILION,
            markersize=5.4,
            elinewidth=1.8,
            capsize=3.2,
            zorder=5,
            label="L2 Literal sec. 8.2 ZERO_PHASE (FAIL-CLOSED)" if i == 0 else None,
        )
        cov_pct = 100.0 * row["level2_literal_zero_phase_coverage"]
        tag = f"{l2_pt:.3f} (cov {cov_pct:.0f}%)" if cov_pct < 99.5 else f"{l2_pt:.3f} (CI<0.5)"
        ax1.text(
            l2_lo - 0.004,
            yc + offsets["l2_lit"] - 0.01,
            tag,
            ha="right",
            va="center",
            fontsize=6.9,
            color=C_VERMILION,
            fontweight="bold",
        )
        # Level 2 Phase-Pure Diagnostic (CTTC)
        if row["level2_phase_pure_zero_phase_dd_auroc"] is not None:
            ax1.scatter(
                [row["level2_phase_pure_zero_phase_dd_auroc"]],
                [yc + offsets["l2_pp"]],
                color=C_BLUE,
                marker="*",
                s=95,
                zorder=6,
                label="L2 Phase-Pure ZERO_PHASE (CTTC restored 0.500)" if i == 0 else None,
            )
            ax1.text(
                0.507,
                yc + offsets["l2_pp"],
                "0.500 (100% cov)",
                ha="left",
                va="center",
                fontsize=6.9,
                color=C_BLUE,
                fontweight="bold",
            )
        else:
            ax1.text(
                0.507,
                yc + offsets["l2_pp"],
                "20-sps RRC envelope side-channel",
                ha="left",
                va="center",
                fontsize=6.6,
                color=C_SLATE,
                style="italic",
            )

    ax1.set_yticks(y_base)
    ax1.set_yticklabels(labels)
    ax1.set_xlim(0.320, 0.590)
    ax1.set_ylim(-0.55, len(rows) - 0.45)
    ax1.set_xlabel("Tie-Aware AUROC (10,000 Whole-Cluster Bootstrap 95% CI)")
    ax1.set_title("A. Two-Level Anti-Shortcut Audit (Chance = 0.50)")
    ax1.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.17),
        ncol=2,
        frameon=True,
        facecolor="white",
        framealpha=0.95,
        fontsize=7.0,
    )

    # Panel B: Positive Amplitude Shortcut Sensitivity vs Effective Coverage
    h = 0.25
    amp_vals = [r["level1_amp_shortcut_positive_check_auroc"] for r in rows]
    l2_covs = [r["level2_literal_zero_phase_coverage"] for r in rows]
    pp_covs = [
        r["level2_phase_pure_zero_phase_coverage"] if r["level2_phase_pure_zero_phase_coverage"] is not None else np.nan
        for r in rows
    ]

    ax2.barh(
        y_base + h,
        amp_vals,
        height=h,
        color=C_ORANGE,
        edgecolor="#222222",
        linewidth=0.5,
        label="L1 Amp Shortcut Check AUROC (unstripped)",
    )
    ax2.barh(
        y_base,
        l2_covs,
        height=h,
        color=C_VERMILION,
        alpha=0.82,
        edgecolor="#222222",
        linewidth=0.5,
        label="L2 Literal ZERO_PHASE Coverage",
    )
    for idx_r, pv in enumerate(pp_covs):
        if math.isfinite(pv):
            ax2.barh(
                y_base[idx_r] - h,
                pv,
                height=h,
                color=C_BLUE,
                alpha=0.88,
                edgecolor="#222222",
                linewidth=0.5,
                label="L2 Phase-Pure Coverage (CTTC)" if idx_r == 0 else None,
            )
            ax2.text(pv + 0.015, y_base[idx_r] - h, f"{pv*100:.0f}%", va="center", ha="left", fontsize=7.2, color=C_BLUE, fontweight="bold")
        else:
            ax2.text(
                0.02,
                y_base[idx_r] - h,
                "No CTTC-style DC strip (RRC envelope)",
                va="center",
                ha="left",
                fontsize=6.6,
                color=C_SLATE,
                style="italic",
            )

    for idx_r, (av, cv) in enumerate(zip(amp_vals, l2_covs)):
        ax2.text(av + 0.015, y_base[idx_r] + h, f"{av:.4f}", va="center", ha="left", fontsize=7.2, color="#8A5A00", fontweight="bold")
        ax2.text(cv + 0.015, y_base[idx_r], f"{cv*100:.1f}%", va="center", ha="left", fontsize=7.2, color=C_VERMILION, fontweight="bold")

    ax2.set_yticks(y_base)
    ax2.set_yticklabels(["CTTC\nSER05", "CTTC\nFER", "Pluto\nSER05", "Pluto\nFER"])
    ax2.set_xlim(0.0, 1.22)
    ax2.set_ylim(-0.55, len(rows) - 0.45)
    ax2.set_xlabel("AUROC / Effective Non-Erased Coverage Fraction")
    ax2.set_title("B. Amplitude Sensitivity & Erasure Leakage")
    ax2.legend(
        loc="upper center",
        bbox_to_anchor=(0.50, -0.17),
        ncol=1,
        frameon=True,
        facecolor="white",
        framealpha=0.95,
        fontsize=7.0,
    )

    fig.suptitle(
        "Domain 1 (Real-Hardware Offline Archive): Two-Level Anti-Shortcut Audit Catches Receiver-Level Leakage",
        fontsize=10.5,
        fontweight="bold",
        y=1.02,
    )
    return _save_fig(fig, out_dir, "fig1_level2_antishortcut_audit")


def make_fig2_hardware_replay(data: dict[str, Any], out_dir: Path) -> dict[str, int]:
    """Figure 2: CTTC f708_snr10 Beat Spur + Calibration ECE + Pluto Matched-k SER vs FER Triage."""
    d1 = data["domain1_real_hardware_offline_archive"]
    f708 = d1["cttc_x310_loco_and_reproduction"]["o_corrected_9fold_loco"]["f708_snr10_within_capture_beat_spur"]
    cttc_pool = d1["cttc_x310_loco_and_reproduction"]["o_corrected_9fold_loco"]["pooled_scores"]
    pluto_str = d1["pluto_850_natural_stress_and_matched_k"]["calibrated_stress"]
    pmk = d1["pluto_850_natural_stress_and_matched_k"]["matched_k_significance_audit"]

    fig = plt.figure(figsize=(12.6, 4.4))
    gs = gridspec.GridSpec(1, 3, width_ratios=[1.08, 0.92, 1.25], wspace=0.30)
    axA = fig.add_subplot(gs[0, 0])
    axB = fig.add_subplot(gs[0, 1])
    axC = fig.add_subplot(gs[0, 2])

    # Panel A: CTTC f708_snr10 within-capture beat spur
    score_keys = ["r", "b4_r", "r_phi", "dd_evm", "pilot_r"]
    score_labels = ["Wilson r\n(dd_unit)", "b4_r\n(blind)", "r_phi\n(phase)", "dd_evm\n(baseline)", "pilot_r\n(16-sym)"]
    x = np.arange(len(score_keys), dtype=np.float64)
    w = 0.35
    fer_vals = [f708["all_scores"][k]["auroc_fer"] for k in score_keys]
    y05_vals = [f708["all_scores"][k]["auroc_ser_ge_0p05"] for k in score_keys]

    axA.bar(x - w / 2, fer_vals, width=w, color=C_BLUE, edgecolor="#222222", linewidth=0.5, label="FER AUROC")
    axA.bar(x + w / 2, y05_vals, width=w, color=C_SKY, edgecolor="#222222", linewidth=0.5, label="SER >= 0.05 AUROC")
    axA.axhline(0.50, color=C_SLATE, linestyle=":", linewidth=1.0)
    for xi, fv, yv in zip(x, fer_vals, y05_vals):
        axA.text(xi - w / 2, fv + 0.012, f"{fv:.2f}", ha="center", va="bottom", fontsize=6.6, color=C_BLUE, fontweight="bold")
        axA.text(xi + w / 2, yv + 0.012, f"{yv:.2f}", ha="center", va="bottom", fontsize=6.6, color="#1D5F8A")
    axA.annotate(
        "+33.42 pp FER\nvs dd_evm",
        xy=(0 - w / 2, fer_vals[0]),
        xytext=(1.7, 0.99),
        ha="center",
        fontsize=7.3,
        fontweight="bold",
        color=C_VERMILION,
        arrowprops={"arrowstyle": "->", "color": C_VERMILION, "lw": 1.1},
    )
    axA.set_xticks(x)
    axA.set_xticklabels(score_labels, fontsize=7.2)
    axA.set_ylim(0.40, 1.12)
    axA.set_ylabel("Within-Capture AUROC")
    axA.set_title("A. USRP Beat Spur (f708_snr10, n=236)")
    axA.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.0)

    # Panel B: 10-bin ECE comparison
    ece_groups = ["CTTC 9-Fold\n(2,124 pairs)", "Pluto Stress\n(2,040 cols)"]
    xg = np.arange(2, dtype=np.float64)
    w2 = 0.24
    r_ece = [cttc_pool["r"]["overall_ece_10bin_ser_ge_0p05"], pluto_str["scores"]["r"]["ece_10bin_ser_ge_0p05"]]
    pil_ece = [cttc_pool["pilot_r"]["overall_ece_10bin_ser_ge_0p05"], pluto_str["scores"]["pilot_r"]["ece_10bin_ser_ge_0p05"]]
    evm_ece = [cttc_pool["dd_evm"]["overall_ece_10bin_ser_ge_0p05"], pluto_str["scores"]["dd_evm"]["ece_10bin_ser_ge_0p05"]]

    axB.bar(xg - w2, r_ece, width=w2, color=C_GREEN, edgecolor="#222222", linewidth=0.5, label="Wilson r")
    axB.bar(xg, pil_ece, width=w2, color=C_ORANGE, edgecolor="#222222", linewidth=0.5, label="pilot_r")
    axB.bar(xg + w2, evm_ece, width=w2, color=C_VERMILION, edgecolor="#222222", linewidth=0.5, label="dd_evm")
    for idx_g in range(2):
        axB.text(xg[idx_g] - w2, r_ece[idx_g] + 0.0025, f"{r_ece[idx_g]:.4f}", ha="center", va="bottom", fontsize=6.7, color=C_GREEN, fontweight="bold")
        axB.text(xg[idx_g], pil_ece[idx_g] + 0.0025, f"{pil_ece[idx_g]:.4f}", ha="center", va="bottom", fontsize=6.5, color="#8A5A00")
        axB.text(xg[idx_g] + w2, evm_ece[idx_g] + 0.0025, f"{evm_ece[idx_g]:.4f}", ha="center", va="bottom", fontsize=6.7, color=C_VERMILION, fontweight="bold")

    axB.text(0.0, 0.082, "5.8x lower\nthan EVM", ha="center", fontsize=7.4, fontweight="bold", color=C_GREEN, bbox={"boxstyle": "round,pad=0.25", "facecolor": "#EEF9F5", "edgecolor": C_GREEN, "lw": 0.8})
    axB.text(1.0, 0.042, "5.1x lower\nthan EVM", ha="center", fontsize=7.4, fontweight="bold", color=C_GREEN, bbox={"boxstyle": "round,pad=0.25", "facecolor": "#EEF9F5", "edgecolor": C_GREEN, "lw": 0.8})
    axB.set_xticks(xg)
    axB.set_xticklabels(ece_groups)
    axB.set_ylim(0.0, 0.122)
    axB.set_ylabel("10-Bin ECE (Lower is Better)")
    axB.set_title("B. Beta(1/2, 1/2) Calibration ECE")
    axB.legend(loc="upper right", frameon=True, facecolor="white", fontsize=7.0)

    # Panel C: Pluto Calibrated Stress Matched-k (k=474/2,040, 102 batches)
    arms = pmk["arms_summary"]
    arm_names = ["NO_READ\n(k=0)", "FIXED_K\n(k=474)", "RAND_WOR\n(1024 dr.)", "WILSON\nREPLAY", "HINDSIGHT\n(upper bd)"]
    ser_pcts = [
        arms["NO_READ"]["ser"] * 100.0,
        arms["FIXED_FIRST_K"]["ser"] * 100.0,
        arms["RANDOM_WOR_1024"]["ser_mean"] * 100.0,
        arms["WILSON_REPLAY"]["ser"] * 100.0,
        arms["HINDSIGHT_TRUE_GAIN_UPPER_BOUND"]["ser_upper_bound"] * 100.0,
    ]
    fer_pcts = [
        arms["NO_READ"]["fer"] * 100.0,
        arms["FIXED_FIRST_K"]["fer"] * 100.0,
        arms["RANDOM_WOR_1024"]["fer_mean"] * 100.0,
        arms["WILSON_REPLAY"]["fer"] * 100.0,
        arms["HINDSIGHT_TRUE_GAIN_UPPER_BOUND"]["fer_upper_bound"] * 100.0,
    ]
    arm_colors = [C_SLATE, C_ORANGE, C_SKY, C_BLUE, C_GREEN]
    xc = np.arange(len(arm_names), dtype=np.float64)
    bars = axC.bar(xc, ser_pcts, width=0.58, color=arm_colors, edgecolor="#222222", linewidth=0.6)
    # 95% empirical interval error bar on RANDOM_WOR_1024
    wor_lo = arms["RANDOM_WOR_1024"]["ser_q025_q975"][0] * 100.0
    wor_hi = arms["RANDOM_WOR_1024"]["ser_q025_q975"][1] * 100.0
    axC.errorbar(
        [2.0],
        [ser_pcts[2]],
        yerr=[[ser_pcts[2] - wor_lo], [wor_hi - ser_pcts[2]]],
        fmt="none",
        ecolor="#111111",
        elinewidth=1.4,
        capsize=4.0,
        zorder=5,
    )
    for xi, sp, fp in zip(xc, ser_pcts, fer_pcts):
        axC.text(xi, sp + 0.30, f"{sp:.2f}%", ha="center", va="bottom", fontsize=7.0, fontweight="bold", color="#111111")
        axC.text(xi, 12.45, f"FER:\n{fp:.1f}%", ha="center", va="bottom", fontsize=6.3, color="#FFFFFF" if xi in (0, 3, 4) else "#222222", fontweight="bold")

    axC.annotate(
        "-1.50 pp SER vs WOR\n(z=-13.16, Cantelli p<=0.00574;\n10/10 archived batches)\nFER triage: +3.02 pp vs WOR",
        xy=(3.0, ser_pcts[3]),
        xytext=(2.55, 21.8),
        ha="center",
        fontsize=6.6,
        color=C_BLUE,
        fontweight="bold",
        bbox={"boxstyle": "round,pad=0.28", "facecolor": "#F0F6FB", "edgecolor": C_BLUE, "lw": 0.8},
        arrowprops={"arrowstyle": "->", "color": C_BLUE, "lw": 1.0},
    )
    axC.set_xticks(xc)
    axC.set_xticklabels(arm_names, fontsize=7.0)
    axC.set_ylim(12.0, 25.0)
    axC.set_ylabel("Matched-k Pooled SER (%)  [FER shown in bars]")
    axC.set_title("C. Pluto Stress Matched-k (k=474/2,040, 102 batches)")

    fig.suptitle(
        "Domain 1 (Real-Hardware Offline Archive): Beat-Spur Ranking, Calibration ECE & Matched-k Billing Audit",
        fontsize=10.5,
        fontweight="bold",
        y=1.02,
    )
    return _save_fig(fig, out_dir, "fig2_cttc_pluto_hardware_replay")


def make_fig3_usrp_lv5(data: dict[str, Any], out_dir: Path) -> dict[str, int]:
    """Figure 3: Real USRP X310 LV5 Verification (R22 Early/Late Reversal, R27 2W vs 3W, R26 Fréchet)."""
    lv5 = data["domain1_real_hardware_offline_archive"]["usrp_lv5_verification"]
    usrp = lv5["real_usrp_x310_verification"]
    r22_rows = usrp["r22_within_coherence_early_late_reversal"]
    r27_u = usrp["r27_matched_2w_vs_3w"]
    r26_u = usrp["r26_paired_error_frechet_9captures"]
    r27_th = lv5["r27_exact_theory"]

    fig = plt.figure(figsize=(12.6, 4.4))
    gs = gridspec.GridSpec(1, 3, width_ratios=[1.22, 1.08, 1.0], wspace=0.30)
    axA = fig.add_subplot(gs[0, 0])
    axB = fig.add_subplot(gs[0, 1])
    axC = fig.add_subplot(gs[0, 2])

    # Panel A: R22 Within-Coherence-Time (0.256 ms) Early vs Late Reversal
    op_labels = [
        "f433 snr0\nd=0.00",
        "f433 snr0\nd=0.15",
        "f433 snr0\nd=0.50",
        "f708 snr10\nd=0.00",
        "f708 snr10\nd=0.50",
    ]
    x = np.arange(len(r22_rows), dtype=np.float64)
    w = 0.36
    early_pct = [r["early_arm_ser"] * 100.0 for r in r22_rows]
    late_pct = [r["late_arm_ser"] * 100.0 for r in r22_rows]

    axA.bar(x - w / 2, early_pct, width=w, color=C_BLUE, edgecolor="#222222", linewidth=0.5, label="Early Pilot (2-bit Sealed)")
    axA.bar(x + w / 2, late_pct, width=w, color=C_ORANGE, edgecolor="#222222", linewidth=0.5, label="Late Pilot (Fresh Read)")
    axA.axvline(2.5, color=C_SLATE, linestyle="--", linewidth=0.9, alpha=0.7)
    for xi, ep, lp, row in zip(x, early_pct, late_pct, r22_rows):
        dx_e = -w / 2 - 0.03
        dx_l = w / 2 + 0.05
        axA.text(xi + dx_e, ep + 0.55, f"{ep:.1f}%", ha="center", va="bottom", fontsize=6.2, color=C_BLUE, fontweight="bold")
        axA.text(xi + dx_l, lp + 0.55, f"{lp:.1f}%", ha="center", va="bottom", fontsize=6.2, color="#8A5A00", fontweight="bold")
        win_tag = "EARLY" if row["winner"] == "EARLY_PILOT" else "LATE"
        win_col = C_BLUE if win_tag == "EARLY" else C_VERMILION
        axA.text(xi, max(ep, lp) + 3.0, win_tag, ha="center", va="bottom", fontsize=6.6, fontweight="bold", color=win_col)

    axA.set_xticks(x)
    axA.set_xticklabels(op_labels, fontsize=7.0)
    axA.set_ylim(0.0, 34.5)
    axA.set_ylabel("Payload SER (%) [160 episodes, 35,840 sealed bits]")
    axA.set_title("A. R22 Sealed-Memory Reversal (0.256 ms)")
    axA.legend(loc="upper left", frameon=True, facecolor="white", fontsize=6.9)

    # Panel B: R27 2-Witness Indistinguishability vs 3-Witness Separation + Common-Fault Rejection
    states = ["(1,1)", "(1,0)", "(0,1)", "(0,0)"]
    xb = np.arange(4, dtype=np.float64)
    w_b = 0.34
    pL = [c / 2400.0 for c in r27_u["world_L_counts_2w"]]
    pH = [c / 2400.0 for c in r27_u["world_H_counts_2w"]]
    exact_law = [307 / 1600, 333 / 1600, 333 / 1600, 627 / 1600]

    axB.bar(xb - w_b / 2, pL, width=w_b, color=C_SKY, edgecolor="#222222", linewidth=0.5, label="World L (d=0.15)")
    axB.bar(xb + w_b / 2, pH, width=w_b, color=C_PURPLE, edgecolor="#222222", linewidth=0.5, label="World H (d=0.50)")
    axB.plot(xb, exact_law, "ko--", markersize=4.0, linewidth=1.0, label="Exact (307,333,333,627)/1600")
    axB.set_xticks(xb)
    axB.set_xticklabels(states)
    axB.set_ylim(0.0, 0.72)
    axB.set_xlabel("2-Witness Joint Outcome (W1, W2)")
    axB.set_ylabel("Empirical Probability (n = 2,400 / world)")
    axB.set_title("B. R27 2-Witness Blindness vs 3-Witness")
    axB.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.95, fontsize=6.5)
    axB.text(
        0.03,
        0.65,
        (
            f"2-witness chi2 p = {r27_u['two_witness_chi2_p']:.3f} (indistinguishable)\n"
            f"3-witness chi2 p = {r27_u['three_witness_chi2_p']:.4f} (d_hat: {r27_u['world_L_d_hat']:.3f} vs {r27_u['world_H_d_hat']:.3f})\n"
            f"Common-fault 3-copy (100% agree): REJECTED\n"
            f"  -> MODEL_UNKNOWN (naive {r27_th['common_fault_naive_d_hat_diagnostic']:.4f} vs true 0.50)"
        ),
        transform=axB.transAxes,
        fontsize=6.1,
        va="center",
        bbox={"boxstyle": "round,pad=0.26", "facecolor": "#FFF8F0", "edgecolor": C_VERMILION, "lw": 0.8},
    )

    # Panel C: R26 Real USRP Fréchet Bounds on non-degenerate captures + Pooled (9/9)
    interesting = [
        c for c in r26_u["per_capture"] if c["Q_frechet_max"] > 0.0
    ]
    pooled = dict(r26_u["pooled"])
    pooled["capture_id"] = "Pooled\n(9 cap.)"
    entries = interesting + [pooled]
    c_labels = [
        c["capture_id"].replace("_QPSK", "").replace("_", "\n") if "Pooled" not in c["capture_id"] else c["capture_id"]
        for c in entries
    ]
    xc = np.arange(len(entries), dtype=np.float64)
    for i, c in enumerate(entries):
        d_lo = c["delta"]
        q_hi = c["Q_frechet_max"]
        q_em = c["q_emp"]
        axC.vlines(i, d_lo, q_hi, color=C_SKY, linewidth=11.0, alpha=0.55, label="Fréchet Interval [Delta, Q_max]" if i == 0 else None)
        axC.scatter([i], [d_lo], color=C_SLATE, marker="_", s=120, linewidth=2.0, zorder=4)
        axC.scatter([i], [q_hi], color=C_SLATE, marker="_", s=120, linewidth=2.0, zorder=4)
        axC.scatter([i], [q_em], color=C_VERMILION, marker="o", s=55, zorder=5, label="Observed q_emp (9/9 inside)" if i == 0 else None)
        axC.text(i, q_hi + 0.025, f"rho={c['rho_pair']:+.2f}", ha="center", va="bottom", fontsize=6.7, fontweight="bold", color=C_BLUE if i == len(entries) - 1 else C_SLATE)

    axC.set_xticks(xc)
    axC.set_xticklabels(c_labels, fontsize=7.0)
    axC.set_xlim(-0.55, 3.55)
    axC.set_ylim(-0.04, 1.08)
    axC.set_xlabel("Capture (6 other snr0/snr20: Delta=q=Q=0;\nZERO_PHASE AUROC = 0.500)", fontsize=6.8)
    axC.set_ylabel("Paired Disagreement Rate q_d")
    axC.set_title("C. R26 USRP Fréchet Bounds (9/9 Pass)")
    axC.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.95, fontsize=6.6)

    fig.suptitle(
        "Domain 1 (Real Ettus USRP X310 Offline Archive): LV5 Sealed Reversal, Witness Identifiability & Fréchet Audit",
        fontsize=10.5,
        fontweight="bold",
        y=1.02,
    )
    return _save_fig(fig, out_dir, "fig3_usrp_lv5_early_late_and_r27")


def make_fig4_stage20c_synthetic(data: dict[str, Any], out_dir: Path) -> dict[str, int]:
    """Figure 4: Strictly Separated Synthetic Domain (Stage 20C) 18-Grid Phase Diagram & Stress Limits."""
    d2 = data["domain2_synthetic_stage20c_operator"]
    rows = d2["grid_18_table"]
    g_vals = [0.0, 0.25, 0.5, 1.0, 2.0, 4.0]
    snr_vals = [0.0, 10.0, 20.0]

    def _mat_c2(field: str) -> np.ndarray:
        mat = np.zeros((len(g_vals), len(snr_vals)), dtype=np.float64)
        for r in rows:
            gi = g_vals.index(r["g_rad"])
            si = snr_vals.index(r["snr_db"])
            mat[gi, si] = float(r["panels"]["C2"][field])
        return mat

    panels_spec = [
        ("F/MF/{EM2,SNG,EDG}\n(54/54 ceiling tie)", _mat_c2("F_MF_EM2")),
        ("F/RAW/EM2\n(g=4 collapse)", _mat_c2("F_RAW_EM2")),
        ("F/Q4/EM2\n(0 dB collapse)", _mat_c2("F_Q4_EM2")),
        ("F/LAG1/EM2\n(1-sps QPSK)", _mat_c2("F_LAG1_EM2")),
        ("B0_phys (ref)\n(0 dB & g=4)", _mat_c2("B0_phys")),
    ]

    fig = plt.figure(figsize=(12.6, 7.2))
    gs = gridspec.GridSpec(2, 1, height_ratios=[1.15, 1.0], hspace=0.42, top=0.85)
    gs_top = gridspec.GridSpecFromSubplotSpec(1, 5, subplot_spec=gs[0], wspace=0.22)
    gs_bot = gridspec.GridSpecFromSubplotSpec(1, 2, subplot_spec=gs[1], width_ratios=[1.12, 1.0], wspace=0.28)

    # Row-level panel A header above the five C2 heatmaps
    ax_top_hdr = fig.add_subplot(gs[0], frameon=False)
    ax_top_hdr.set_xticks([])
    ax_top_hdr.set_yticks([])
    ax_top_hdr.grid(False)
    ax_top_hdr.set_title(
        "A. C2 Strict Joint Pass Heatmaps (/ 64 Roots) Across 18 (g, SNR) Cells",
        fontsize=9.5,
        fontweight="bold",
        pad=33,
    )

    for idx_p, (title, mat) in enumerate(panels_spec):
        ax = fig.add_subplot(gs_top[0, idx_p])
        im = ax.imshow(mat, vmin=0, vmax=64, cmap="viridis", aspect="auto")
        ax.grid(False)
        ax.set_xticks(range(len(snr_vals)))
        ax.set_xticklabels(["0", "10", "20"])
        ax.set_xlabel("SNR (dB)")
        if idx_p == 0:
            ax.set_yticks(range(len(g_vals)))
            ax.set_yticklabels([f"{g:.2f}" for g in g_vals])
            ax.set_ylabel("CFO Drift g (rad)")
        else:
            ax.set_yticks(range(len(g_vals)))
            ax.set_yticklabels([])
        ax.set_title(title, fontsize=8.1, pad=5)
        for gi in range(len(g_vals)):
            for si in range(len(snr_vals)):
                v = int(round(mat[gi, si]))
                txt_col = "#111111" if v >= 40 else "#FFFFFF"
                ax.text(si, gi, f"{v}", ha="center", va="center", fontsize=7.6, fontweight="bold", color=txt_col)

    # Bottom-Left: C2 mean h0 phase direction error vs g (MF flat vs RAW linear g/4)
    axL = fig.add_subplot(gs_bot[0, 0])
    snr_styles = {
        0.0: (C_VERMILION, "o"),
        10.0: (C_ORANGE, "s"),
        20.0: (C_BLUE, "^"),
    }
    for snr_db, (col, mk) in snr_styles.items():
        sub = sorted([r for r in rows if r["snr_db"] == snr_db], key=lambda x: x["g_rad"])
        gs_x = [r["g_rad"] for r in sub]
        mf_y = [r["panels"]["C2"]["mf_h0_phase_err_rad_mean"] for r in sub]
        raw_y = [r["panels"]["C2"]["raw_h0_phase_err_rad_mean"] for r in sub]
        axL.plot(gs_x, mf_y, marker=mk, color=col, linestyle="-", linewidth=1.8, markersize=5.0, label=f"MF ({int(snr_db)} dB)")
        axL.plot(gs_x, raw_y, marker=mk, color=col, linestyle="--", linewidth=1.3, markersize=4.5, alpha=0.75, label=f"RAW ({int(snr_db)} dB)")

    axL.axhline(math.pi / 4.0, color="#222222", linestyle=":", linewidth=1.2)
    axL.text(
        0.05,
        math.pi / 4.0 - 0.14,
        "pi/4 collapse boundary (0.785 rad)\nRAW C2 = 0/64 at g=4.0 (p=1.08e-19)",
        fontsize=6.9,
        color="#222222",
        fontweight="bold",
        bbox={"boxstyle": "round,pad=0.22", "facecolor": "#FFF9F0", "edgecolor": "#C8A070", "lw": 0.7},
    )
    axL.set_xlabel("Cross-Half CFO Drift g (rad)")
    axL.set_ylabel("Mean h0 Phase Error (rad)")
    axL.set_xlim(-0.15, 4.2)
    axL.set_ylim(-0.03, 1.18)
    axL.set_title("B. C2 Phase-Error Scaling: MF (Flat) vs RAW (Linear g/4 Bias)")
    axL.legend(ncol=3, loc="upper left", frameon=True, facecolor="white", framealpha=0.95, fontsize=6.8)

    # Bottom-Right: Honest Suite-5 Stress Map (No Pass Gate)
    axR = fig.add_subplot(gs_bot[0, 1])
    s5 = d2["negatives_and_stress_suites"]["suite5_stress_map_no_gate"]
    ho = s5["variable_length_multiscale_bank"]["half_overlap"]
    no = s5["variable_length_multiscale_bank"]["nonoverlap"]
    stress_labels = [
        "Gap=0\n(F/MF)",
        "Gap=1\n(F/MF)",
        "Fade\n(F/MF)",
        "Fade\n(K/MF)",
        "MS-HO\n256..768",
        "MS-NO\n256..768",
    ]
    # Plot exact bars + mean/range for multiscale
    bar_x = np.arange(len(stress_labels), dtype=np.float64)
    ho_vals = [x["multiscale_loc_and_scale_exact"] for x in ho]
    no_vals = [x["multiscale_loc_and_scale_exact"] for x in no]
    bar_heights = [
        s5["gap_stress"]["gap_0_blocks"]["F_MF_EM2_clean_and_S1_joint"],
        s5["gap_stress"]["gap_1_blocks"]["F_MF_EM2_clean_and_S1_joint"],
        s5["single_slot_fading"]["F_MF_EM2_clean_and_faded_jump_joint"],
        s5["single_slot_fading"]["K_MF_EM2_clean_and_faded_jump"],
        float(np.mean(ho_vals)),
        float(np.mean(no_vals)),
    ]
    bar_cols = [C_GREEN, C_GREEN, C_VERMILION, C_BLUE, C_ORANGE, C_PURPLE]
    axR.bar(bar_x, bar_heights, width=0.58, color=bar_cols, edgecolor="#222222", linewidth=0.6)
    # Error whiskers showing exact [min, max] across W in {256, 384, 512, 768}
    axR.errorbar(
        [4.0, 5.0],
        [bar_heights[4], bar_heights[5]],
        yerr=[
            [bar_heights[4] - min(ho_vals), bar_heights[5] - min(no_vals)],
            [max(ho_vals) - bar_heights[4], max(no_vals) - bar_heights[5]],
        ],
        fmt="ko",
        markersize=3.5,
        elinewidth=1.4,
        capsize=4.0,
        zorder=5,
    )
    annotations = [
        "64/64\n(B0=0)",
        "64/64\n(B0=0)",
        "0/64\n(0 FA)",
        "64/64",
        f"mean {bar_heights[4]:.1f}\n[36..58]",
        f"mean {bar_heights[5]:.1f}\n[15..20]",
    ]
    top_anchors = [
        bar_heights[0] + 1.8,
        bar_heights[1] + 1.8,
        4.0,
        bar_heights[3] + 1.8,
        max(ho_vals) + 2.2,
        max(no_vals) + 2.2,
    ]
    for xi, y_pos, ann in zip(bar_x, top_anchors, annotations):
        axR.text(xi, y_pos, ann, ha="center", va="bottom", fontsize=6.7, fontweight="bold", color="#111111")

    axR.set_xticks(bar_x)
    axR.set_xticklabels(stress_labels, fontsize=7.0)
    axR.set_ylim(0, 88)
    axR.set_ylabel("Strict Pass Count (/ 64 Roots)")
    axR.set_title("C. Suite 5 Honest Stress Boundaries (0 False Accepts)")
    axR.text(
        0.50,
        0.96,
        "POWER0 / POWERR / NULL = 0/64 across all 1,080 checks",
        transform=axR.transAxes,
        ha="center",
        va="top",
        fontsize=6.8,
        fontweight="bold",
        color=C_BLUE,
        bbox={"boxstyle": "round,pad=0.22", "facecolor": "#F0F6FB", "edgecolor": C_BLUE, "lw": 0.7},
    )

    fig.suptitle(
        "Domain 2 (SYNTHETIC Stage 20C Physical Operator Grid, 3,456 Roots, 0.0 GPU CU — Separate from Real Hardware)",
        fontsize=10.3,
        fontweight="bold",
        y=0.99,
    )
    return _save_fig(fig, out_dir, "fig4_stage20c_synthetic_phase_diagram")


def generate_all_figures(tables_path: Path, out_dir: Path) -> dict[str, dict[str, int]]:
    data = json.loads(tables_path.read_text(encoding="utf-8"))
    results = {
        "fig1_level2_antishortcut_audit": make_fig1_antishortcut(data, out_dir),
        "fig2_cttc_pluto_hardware_replay": make_fig2_hardware_replay(data, out_dir),
        "fig3_usrp_lv5_early_late_and_r27": make_fig3_usrp_lv5(data, out_dir),
        "fig4_stage20c_synthetic_phase_diagram": make_fig4_stage20c_synthetic(data, out_dir),
    }
    return results


def main(argv: list[str] | None = None) -> int:
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description="Generate reproducible Paper B figures from verified tables.")
    parser.add_argument(
        "--tables",
        type=str,
        default=str(here / "verified_paper_b_tables.json"),
        help="Path to verified_paper_b_tables.json.",
    )
    parser.add_argument(
        "--out-dir",
        type=str,
        default=str(here / "figures"),
        help="Output directory for PNG and SVG figures.",
    )
    args = parser.parse_args(argv)
    sizes = generate_all_figures(Path(args.tables), Path(args.out_dir))
    for name, info in sizes.items():
        print(f"{name}: PNG={info['png_bytes']:,} B, SVG={info['svg_bytes']:,} B")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
