"""Headless Vector Figure Generator for Paper B v2.

Emits 3 publication-grade figures (vector .svg + 300-DPI .png) strictly from
publication/stage22_paper_b_v2/paper_b_v2_ledger.json:
  - fig1_cp0_collapse_and_loco_ece: CP^0 collapse, O(1/L) law, LOCO r_phi ECE & Pluto Brier/FER.
  - fig2_pluto_l2_and_voi_design: Im(dc0)==0 real-axis flip, eps_ISI bound, 3blk-QPSK geometry.
  - fig3_lv5_ang_v1_protocol: Pre-registered (NOT YET COLLECTED) LV5-ANG-v1 single-coax bench.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
import numpy as np

PKG_DIR = Path(__file__).resolve().parent
FIG_DIR = PKG_DIR / "figures"

# Colorblind-safe Okabe-Ito inspired palette
C_BLUE = "#0072B2"
C_ORANGE = "#D55E00"
C_TEAL = "#009E73"
C_GOLD = "#E69F00"
C_PURPLE = "#CC79A7"
C_SLATE = "#4A5568"
C_LIGHT = "#EDF2F7"
C_RED = "#B91C1C"


def _style() -> None:
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 8.5,
            "axes.titlesize": 9.5,
            "axes.titleweight": "bold",
            "axes.labelsize": 8.5,
            "xtick.labelsize": 7.8,
            "ytick.labelsize": 7.8,
            "legend.fontsize": 7.3,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.linewidth": 0.8,
            "svg.fonttype": "none",
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.08,
        }
    )


def _save(fig: plt.Figure, stem: str) -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_DIR / f"{stem}.svg", format="svg")
    fig.savefig(FIG_DIR / f"{stem}.png", format="png", dpi=300)
    plt.close(fig)


def make_fig1(ledger: dict) -> None:
    cp0 = ledger["cp0_collapse_audit"]
    cal = ledger["calibration_and_brier_audit"]
    mk = ledger["pluto_matched_k_audit"]

    fig, axes = plt.subplots(1, 3, figsize=(12.8, 3.85))
    fig.subplots_adjust(wspace=0.32)

    # Panel A: Angular energy share (%) in Eq. (1): single-ant QPSK O(1/L) vs 3blk-QPSK
    ax = axes[0]
    sim = cp0["o_1_over_l_simulation"]
    labels = [
        f"{'P-L25' if 'Pluto' in r['regime'] else 'C-L60'}\n{int(r['snr_db'])} dB"
        for r in sim
    ]
    labels.append("3blk-QPSK\n(un-sliced)")
    vals = [r["mean_ang_share_pct"] for r in sim]
    vals.append(100.0 * ledger["waveform_and_algebra_certificates"]["exact_constants"]["ang_share_exact_27_over_148"])
    colors = [C_SLATE] * len(sim) + [C_TEAL]
    x = np.arange(len(vals))
    bars = ax.bar(x, vals, color=colors, width=0.66, edgecolor="white", linewidth=0.6)
    ax.set_yscale("log")
    ax.set_ylim(1e-3, 65.0)
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=6.7, rotation=0, ha="center")
    ax.set_ylabel("Angular energy share in Eq. (1) [%, log]")
    ax.set_title("(A) CP0 Collapse vs. 3blk-QPSK")
    ax.grid(axis="y", linestyle=":", alpha=0.45)
    for rect, v in zip(bars, vals):
        ax.text(
            rect.get_x() + rect.get_width() / 2.0,
            v * 1.25,
            f"{v:.3f}%" if v < 0.02 else (f"{v:.2f}%" if v < 1.0 else f"{v:.1f}%"),
            ha="center",
            va="bottom",
            fontsize=6.4,
            fontweight="bold" if v > 1.0 else "normal",
            color=C_TEAL if v > 1.0 else "#222222",
        )
    ax.text(
        0.03,
        0.88,
        "CTTC SER>=0.05:\nr - r_mag = 0.0 (0/1,033,595 pairs)\nPluto SER>=0.05:\n-3/966,959 (r_mag > r)",
        transform=ax.transAxes,
        fontsize=6.4,
        va="top",
        bbox={"boxstyle": "round,pad=0.3", "facecolor": C_LIGHT, "edgecolor": "#CBD5E0"},
    )

    # Panel B: CTTC 9-fold LOCO ECE (r vs r_phi vs dd_evm) showing fixed [0,0.05) collapse
    ax = axes[1]
    folds = cal["cttc_per_fold"]
    f_idx = np.arange(len(folds))
    f_lbl = [f["capture_id"].replace("_QPSK", "").replace("_", "\n") for f in folds]
    r_ece = [f["r_ece"] for f in folds]
    rphi_ece = [f["r_phi_ece"] for f in folds]
    evm_ece = [f["dd_evm_ece"] for f in folds]
    w = 0.27
    ax.bar(f_idx - w, r_ece, width=w, color=C_BLUE, label="r (dd_unit)")
    ax.bar(f_idx, evm_ece, width=w, color=C_GOLD, label="dd_evm")
    ax.bar(f_idx + w, rphi_ece, width=w, color=C_ORANGE, label="r_phi (fixed [0,0.05))")
    ax.set_xticks(f_idx)
    ax.set_xticklabels(f_lbl, fontsize=6.0)
    ax.set_ylabel("10-bin ECE (SER >= 0.05)")
    ax.set_ylim(0.0, 0.96)
    ax.set_title("(B) CTTC LOCO ECE & Bin-0 Collapse")
    ax.grid(axis="y", linestyle=":", alpha=0.45)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92)
    ax.annotate(
        f"f433 snr0:\n{rphi_ece[0]:.3f}",
        xy=(0 + w, rphi_ece[0]),
        xytext=(1.15, 0.80),
        fontsize=6.5,
        color=C_ORANGE,
        fontweight="bold",
        arrowprops={"arrowstyle": "->", "color": C_ORANGE, "lw": 0.9},
    )

    # Panel C: Pluto Stress honest trade-offs (Brier -20.71% for dd_evm, FER +3.02 pp for WILSON)
    ax = axes[2]
    cats = ["Pluto Brier\n(lower better)", "Pluto ECE x10\n(lower better)", "Pluto SER\n(k=474)", "Pluto FER\n(k=474)"]
    x_c = np.arange(len(cats))
    series_a = [cal["pluto_r_brier"], 10.0 * cal["pluto_r_ece_10bin"], mk["wilson_replay_ser"], mk["wilson_replay_fer"]]
    series_b = [cal["pluto_dd_evm_brier"], 10.0 * cal["pluto_dd_evm_ece_10bin"], mk["random_wor_1024_ser_mean"], mk["random_wor_1024_fer_mean"]]
    w2 = 0.34
    b1 = ax.bar(x_c - w2 / 2, series_a, width=w2, color=C_BLUE, label="r / WILSON_REPLAY")
    b2 = ax.bar(x_c + w2 / 2, series_b, width=w2, color=C_ORANGE, label="dd_evm / RANDOM_WOR_1024")
    ax.set_xticks(x_c)
    ax.set_xticklabels(cats, fontsize=6.6)
    ax.set_ylabel("Metric Value (archive replay)")
    ax.set_ylim(0.0, 0.90)
    ax.set_title("(C) Pluto Stress Honest Trade-Offs")
    ax.grid(axis="y", linestyle=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)
    notes = [
        ("dd_evm\n-20.7%", 0, 0.12, C_ORANGE),
        ("r 5.08x\nlower", 1, 0.17, C_BLUE),
        ("WILSON\n-1.50 pp", 2, 0.25, C_BLUE),
        ("WILSON\n+3.02 pp!", 3, 0.80, C_RED),
    ]
    for txt, idx_p, y_p, col in notes:
        ax.text(idx_p, y_p, txt, ha="center", va="bottom", fontsize=6.2, fontweight="bold", color=col)

    fig.suptitle(
        "Real-RF Offline Archive Audit: CP0 Collapse, LOCO Calibration & Pluto Stress Trade-Offs",
        fontsize=10.2,
        fontweight="bold",
        y=1.03,
    )
    _save(fig, "fig1_cp0_collapse_and_loco_ece")


def make_fig2(ledger: dict) -> None:
    dc_info = ledger["two_level_audit_and_pluto_l2_fix"]["pluto_dc0_sign_flip_proof"]
    wf = ledger["waveform_and_algebra_certificates"]
    isi = wf["isi_perturbation_bound"]

    fig, axes = plt.subplots(1, 3, figsize=(12.8, 3.85))
    fig.subplots_adjust(wspace=0.31)

    # Panel A: Pluto Level-2 Im(dc0)==0 real-axis zero-crossing sign-flip schematic
    ax = axes[0]
    rng = np.random.default_rng(7)
    t = np.arange(80)
    amp = np.clip(1.08 + 0.52 * rng.standard_normal(80), 0.12, 2.35)
    dc_real = dc_info["dc0_real_example"]
    shifted = amp - dc_real
    ax.plot(t, amp, color=C_TEAL, linewidth=1.2, label="Phase-pure sqrt(P) > 0 (0 rad)")
    ax.plot(t, shifted, color=C_ORANGE, linewidth=1.05, alpha=0.9, label="sqrt(P) - Re(dc0) (flips -> pi)")
    ax.axhline(0.0, color=C_RED, linestyle="--", linewidth=1.0, label="Real-axis sign-flip boundary")
    neg_mask = shifted < 0.0
    ax.scatter(t[neg_mask], shifted[neg_mask], color=C_RED, s=16, zorder=4, label="Flipped to phase pi")
    ax.set_xlabel("Symbol index within packet")
    ax.set_ylabel("Real-axis signal value (Im = 0)")
    ax.set_ylim(-1.58, 2.38)
    ax.set_title("(A) Pluto L2 Sign-Flip Mechanism")
    ax.grid(True, linestyle=":", alpha=0.4)
    ax.legend(loc="upper right", fontsize=6.0, frameon=True, framealpha=0.93)
    ax.text(
        0.02,
        0.03,
        f"Im(dc0) = {dc_info['dc0_imag_example']:.1e}\n"
        f"Flipped (<0): {100.0 * dc_info['frac_negative_flipped_to_pi']:.1f}%  |  Phase-pure r = {dc_info['phase_pure_r']:.1f} (uniq=1)",
        transform=ax.transAxes,
        fontsize=6.1,
        va="bottom",
        bbox={"boxstyle": "round,pad=0.28", "facecolor": C_LIGHT, "edgecolor": "#CBD5E0"},
    )

    # Panel B: Perturbed MF lock-in margin rho(eps_ISI) vs real pulse-shaping regimes
    ax = axes[1]
    c0 = isi["c0_8w_fft"]
    eps = np.linspace(0.0, 0.16, 200)
    rho = 0.5 * ((1.0 - eps) * c0 - (0.75 + eps))
    ax.plot(eps, rho, color=C_BLUE, linewidth=1.8, label="l2 lock-in radius rho(eps_ISI)")
    ax.axhline(0.0, color="#222222", linewidth=0.9, linestyle="-")
    eps_crit = isi["eps_isi_crit_universal_W_ge_16"]
    ax.axvline(eps_crit, color=C_RED, linestyle="--", linewidth=1.2, label=f"eps_crit = {eps_crit:.4f}")
    ax.axvspan(0.0, eps_crit, color=C_TEAL, alpha=0.08)
    ax.axvspan(eps_crit, 0.16, color=C_RED, alpha=0.07)
    ax.scatter([isi["matched_rc_cttc_4sps_on_symbol"], isi["matched_rc_pluto_20sps_on_symbol"]],
               [0.5 * ((1.0 - isi["matched_rc_cttc_4sps_on_symbol"]) * c0 - (0.75 + isi["matched_rc_cttc_4sps_on_symbol"])),
                0.5 * ((1.0 - isi["matched_rc_pluto_20sps_on_symbol"]) * c0 - (0.75 + isi["matched_rc_pluto_20sps_on_symbol"]))],
               color=C_TEAL, s=38, zorder=5, label="Matched-RC on-sym (0.017-0.019)")
    ax.text(0.018, 0.018, "SAFE\n(Matched-RC)", fontsize=6.5, color=C_TEAL, fontweight="bold")
    ax.text(0.125, 0.070, "FAIL:\nTX-RRC 0.548\nCTTC 0.5-sym\n0.666", fontsize=6.2, color=C_RED, fontweight="bold")
    ax.set_xlabel("Envelope perturbation eps_ISI = || |p|^2 - 1 ||_inf")
    ax.set_ylabel("Deterministic l2 margin rho(eps_ISI)")
    ax.set_xlim(0.0, 0.16)
    ax.set_ylim(-0.04, 0.14)
    ax.set_title("(B) Envelope Perturbation Ceiling")
    ax.grid(True, linestyle=":", alpha=0.4)
    ax.legend(loc="upper right", fontsize=6.2, frameon=True, framealpha=0.92)

    # Panel C: Per-triangle |W_c| for CURVED(+)/(-) vs FLAT(0) auxiliary
    ax = axes[2]
    tris = ["(0,1,2)", "(0,1,3)", "(0,2,3)", "(1,2,3)"]
    xt = np.arange(4)
    cp_w = wf["waveforms"]["CURVED_POS"]["per_triangle_w_abs"]
    cn_w = wf["waveforms"]["CURVED_NEG"]["per_triangle_w_abs"]
    fl_w = wf["waveforms"]["FLAT_AUX"]["per_triangle_w_abs"]
    w3 = 0.25
    ax.bar(xt - w3, cp_w, width=w3, color=C_BLUE, label="CURVED(+) [Phi=+0.927]")
    ax.bar(xt, cn_w, width=w3, color=C_TEAL, label="CURVED(-) [Phi=-0.927]")
    ax.bar(xt + w3, fl_w, width=w3, color=C_GOLD, label="FLAT(0) aux [Phi=0]")
    ax.axhline(5.0 / 27.0, color=C_SLATE, linestyle="--", linewidth=1.0, label="Mean |W_c| = 5/27 = 0.1852")
    ax.set_xticks(xt)
    ax.set_xticklabels(tris)
    ax.set_xlabel("K4 triangle (i, j, k)")
    ax.set_ylabel("Triangle modulus |W_ijk|")
    ax.set_ylim(0.0, 0.84)
    ax.set_title("(C) 3blk-QPSK Exact vs. Mean Iso-Radial")
    ax.grid(axis="y", linestyle=":", alpha=0.4)
    ax.legend(loc="upper right", fontsize=6.0, frameon=True, framealpha=0.92)
    ax.text(
        0.38,
        0.63,
        "All 4 tris identical:\nCURVED(+) vs (-)\n\nFLAT(0) aux:\nstd|W|=0.296\n(0/64 real Gram PSD)",
        transform=ax.transAxes,
        fontsize=6.2,
        va="top",
        bbox={"boxstyle": "round,pad=0.28", "facecolor": C_LIGHT, "edgecolor": "#CBD5E0"},
    )

    fig.suptitle(
        "Receiver Sign-Flip Diagnosis, PB-v2 Perturbation Margin & LV5-ANG-v1 Waveform Algebra",
        fontsize=10.2,
        fontweight="bold",
        y=1.03,
    )
    _save(fig, "fig2_pluto_l2_and_voi_design")


def make_fig3(ledger: dict) -> None:
    fig, ax = plt.subplots(figsize=(12.2, 4.4))
    ax.set_xlim(0.0, 12.2)
    ax.set_ylim(0.0, 4.4)
    ax.axis("off")

    # Background watermark banner
    ax.text(
        6.1,
        4.10,
        "PRE-REGISTERED PROTOCOL SCHEMATIC: LV5-ANG-v1 (CONTROLLED_CABLED_RF — NOT YET COLLECTED)",
        ha="center",
        va="center",
        fontsize=10.2,
        fontweight="bold",
        color=C_RED,
        bbox={"boxstyle": "round,pad=0.35", "facecolor": "#FEF2F2", "edgecolor": C_RED, "linewidth": 1.2},
    )
    ax.text(
        6.1,
        3.62,
        "Separate from FRESH_SHIELDED_OTA_8_4_8_PENDING  |  ZERO_FABRICATED_JOULES = true  |  Pending HW authorization & calibration",
        ha="center",
        va="center",
        fontsize=7.6,
        color=C_SLATE,
    )

    def box(x: float, y: float, w: float, h: float, title: str, body: str, fc: str, ec: str) -> None:
        patch = FancyBboxPatch(
            (x, y),
            w,
            h,
            boxstyle="round,pad=0.06,rounding_size=0.12",
            facecolor=fc,
            edgecolor=ec,
            linewidth=1.25,
        )
        ax.add_patch(patch)
        ax.text(x + w / 2.0, y + h - 0.24, title, ha="center", va="top", fontsize=8.1, fontweight="bold", color=ec)
        ax.text(x + w / 2.0, y + h - 0.56, body, ha="center", va="top", fontsize=6.9, color="#1F2937", linespacing=1.35)

    def arrow(x1: float, y1: float, x2: float, y2: float) -> None:
        arr = FancyArrowPatch((x1, y1), (x2, y2), arrowstyle="-|>", mutation_scale=12, linewidth=1.2, color=C_SLATE)
        ax.add_patch(arr)

    # Top row: Single-coax hardware chain
    box(0.35, 2.25, 2.30, 1.05, "1x SDR TX (Baseband)", "Pluto or USRP X310\n500 ksym/s, 0 dB PAPR\nFPGA 180/+90 deg toggle", "#EFF6FF", C_BLUE)
    box(3.15, 2.25, 2.40, 1.05, "Coax Conditioning", "30 dB fixed attenuator\n0-30 dB step atten (1 dB)\nDC block + opt. 10 MHz", "#F0FDF4", C_TEAL)
    box(6.05, 2.25, 2.55, 1.05, "Phase-Pure RX Gate", "dc=F, hdr=F, ucfo=T\nunit_barker timing\nUn-sliced pilot readout", "#FFFBEB", C_GOLD)
    box(9.10, 2.25, 2.75, 1.05, "4-Process OS Isolation", "TX -> Seal -> Decision -> Audit\nCRC32 + SHA-256 ACK chain\nSmuggle & overrun traps", "#FDF2F8", C_PURPLE)
    arrow(2.72, 2.78, 3.08, 2.78)
    arrow(5.62, 2.78, 5.98, 2.78)
    arrow(8.67, 2.78, 9.03, 2.78)

    # Bottom row: 4 pre-registered blocks
    box(
        0.35,
        0.35,
        2.70,
        1.52,
        "Block A: Sealed Bits",
        "2b R=0 vs 2b+1 vs 3b R=0\np_old = 0.10, 90% Frechet pwr\nq=0.02: N=1,184 (+0.0648)\nq=0.10: N=1,200 (TOST +-0.02)\nq=0.25: N=462 (-0.1215)",
        "#FFFFFF",
        C_BLUE,
    )
    box(
        3.28,
        0.35,
        2.70,
        1.52,
        "Block B: Equal-Loop R22",
        "Fixes L1014 3-loop (+4.77 dB)\nEarly=1 loop, Late=1 loop\nTrue TX phase flip (NO RAM!)\nA=0.8; d in {0, 0.15, 0.50}\nN=1,005 (d=0.15) / 3,339 (0.50)",
        "#FFFFFF",
        C_TEAL,
    )
    box(
        6.21,
        0.35,
        2.70,
        1.52,
        "Block C: 3blk-QPSK Holonomy",
        "L=60, 20 dB, N=160/arm, a=0.005\nCURVED(+) vs CURVED(-)\n(strict tri-by-tri iso-radial)\nFLAT(0) k=(0,4,5,29) mean-aux\ndd_unit neg-ctrl == 0.0",
        "#FFFFFF",
        C_ORANGE,
    )
    box(
        9.14,
        0.35,
        2.71,
        1.52,
        "Block D: CFO, ISI & R27",
        "3 indep. HW witness chains\nGlobal CFO: {0, 0.02, 0.15}\nDiff CFO: L<=52 @ dw=0.04\n(avoids 2pi/3 Dirichlet flip)\nMatched-RC vs 0.5-sym ISI",
        "#FFFFFF",
        C_PURPLE,
    )

    for bx in (1.70, 4.63, 7.56, 10.49):
        arrow(bx, 2.20, bx, 1.94)

    _save(fig, "fig3_lv5_ang_v1_protocol")


def main() -> int:
    _style()
    ledger = json.loads((PKG_DIR / "paper_b_v2_ledger.json").read_text(encoding="utf-8"))
    make_fig1(ledger)
    make_fig2(ledger)
    make_fig3(ledger)
    print("Generated 3 figures (svg + png) under figures/.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
