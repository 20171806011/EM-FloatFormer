# Stage 10 Step 1B — Strict Causal Real-SDR Replay & Blind Scoring

This directory (`research/stage10/sdr/`) implements Step 1B of Stage 10 across all three SHA-256-verified real SDR corpora (**435 MHz OFDM**, **Pluto 850 MHz QPSK**, and **CTTC X310 QPSK**), under strict causal `visible_view` $\to$ `emit` (with SHA-256 manifest) $\to$ physically isolated `truth` blind scoring, while leaving `research/stage9a/` strictly untouched.

## 1. Strict Data Isolation & Blind Scoring Architecture

- **`visible_views.py`**: Verifies all 30 raw SDR corpus files against read-only `../stage9a/inputs.json` (via `--data-cache` or `EMFF_DATA_CACHE`; zero local paths embedded). Constructs immutable `visible_view` dataclasses exposing **only** `(capture_id, timestamp_or_tti, authorized_visible_pilots, causal_noise_samples, rx_payload_iq, operator_version, decision_cutoff)` and runtime-asserts that zero `truth`, `payoff`, `labels`, or `source_QPSK.dat` payload maps enter any emitter.
- **`u5_operators.py`**: Pure causal emitters consuming only `visible_views` dataclasses. All thresholds, noise margins, and U5 safety bounds are frozen strictly on early `train` / `cal` prefixes before any test record is emitted.
- **`sdr_emit_manifest.json` + `emit_*.jsonl` + `controlled_manifest.json`**: Canonical Stage 10 emit manifest built and validated via `research/stage10/common/contracts.py` (enforcing zero forbidden truth keys and exact per-file SHA-256 digests).
- **`truth_isolated.json`**: Written in a physically separate step and never referenced in `sdr_emit_manifest.json`.
- **`blind_score.py`**: Standalone blind scorer that validates every emit artifact's SHA-256 digest and line-by-line purity **before** opening `truth_isolated.json` and producing `sdr_results.json`.

---

## 2. Natural Unmodified Arm Results

### 2.1 435 MHz OFDM (`OFDM_435`, 742 post-FFT $14 \times 128$ 16-QAM grids)

- **Protocol**: True per-TTI causal replay (`t = 0..741`, no skip-1 pairing). Symbol 2's 14 known pilot subcarriers write/update the frequency-domain diagonal operator; symbol 8 payload (original non-Gray bit 0) is scored on all 101 active non-DC subcarriers (primary ledger) and on the 4-carrier subset `[29, 45, 77, 93]`.
- **Causal Monitors (frozen strictly on `train [0, 340)` + `cal [340, 502)`)**:
  1. Old spectral shape orthogonal residual $Q$ (`tau_q_norm = 0.450`) and intra-TTI even-odd pilot smoothness $S_{\mathrm{eo}}$ (`tau_eo = 0.5124`);
  2. U5 safety cone margin ($s > B_{\mathrm{mis}} / R$, `s_min_cone = 1.0428`) and relative-to-fallback shrinkage $\hat\alpha_{\mathrm{safe}}$;
  3. Explicit complex gain innovation $|c_0 - 1|$, $|\arg(c_0)|$, and causal-noise-normalized $z_{\mathrm{gain}}$ (`tau_gain_mag = 1.0`, `tau_gain_ang = 1.25 rad`, `tau_gain_z = 14.597`) to catch collinear whole-band phase jumps where $Q = 0$.
  4. Causal noise variance strictly from decision-time guard bins (symbols `0..2` of TTI `t` and prior TTI `t-1`) plus the `cal`-frozen pilot cross-validation floor (`sigma2_cv_cal = 0.01006`, zero test-split averaging).
- **Pre-registered Relock Rule**: Requires **2 consecutive independent qualified pilot batches** strictly after the candidate fit TTI (`fit_tti`) before relocking. Abstention emits $p = 1/2$ ($\ln 2 = 0.693147$ nat/bit).

| 435 MHz OFDM Span (Sym 8, 101 active SCs, bit 0) | TTIs | Coverage | `online_u5_relock_fused` NLL / BER | `online_u5_relock_shape` NLL / BER | `frozen_old_preburst` NLL / BER | `same_budget_new_pilot_only` NLL / BER | `constant_abstain` NLL / BER |
|---|---:|---:|---:|---:|---:|---:|---:|
| Full Test (`502–741`) | 240 | 77.92% | **0.2965** / 13.73% | 0.3338 / 14.30% | 0.3834 / 6.89% | 0.5855 / 6.44% | 0.6931 / 50.00% |
| Pre-Burst (`502–654`) | 153 | 84.97% | 0.2686 / 10.53% | 0.2482 / 10.51% | 0.1816 / 3.77% | 0.2123 / 3.89% | 0.6931 / 50.00% |
| Pre-Burst (`635–654`) | 20 | 80.00% | 0.3840 / 13.51% | 0.2705 / 13.27% | 0.1580 / 4.11% | 0.3118 / 4.46% | 0.6931 / 50.00% |
| Known Burst (`655–665`) | 11 | 0.00% | **0.6931** / 50.00% | **0.6931** / 50.00% | 3.7699 / 50.32% | 7.3264 / 49.68% | 0.6931 / 50.00% |
| Post-Burst Transition (`666–671`) | 6 | 16.67% | **0.5809** / 41.83% | 0.6060 / 42.16% | 1.2351 / 24.42% | 2.2657 / 19.14% | 0.6931 / 50.00% |
| **Post-Relock Unseen (`672–741`)** | **70** | **80.00%** | **0.2710** / 12.62% | 0.4412 / 14.61% | 0.2193 / 5.40% | **0.1980** / 4.14% | 0.6931 / 50.00% |
| **Post-Relock Unseen (`672–685`)** | **14** | **78.57%** | **0.2199** / 12.55% | 0.2411 / 12.27% | **0.0994** / 2.33% | 0.1353 / 3.18% | 0.6931 / 50.00% |

- **Accepted-Only Quality & Event Ledger**:
  - Accepted-only full-test (`502–741`): `online_u5_relock_fused` achieves `NLL = 0.1841`, `BER = 3.45%`.
  - Pre-burst false alarm rate: `15.03%` on `502–654` (`20.00%` on `635–654`, including real isolated glitch TTIs and `TTI 654` gain-innovation trigger).
  - Burst detection: `100%` (`11/11`) abstention across `TTI 655–665` (first burst abstention `TTI = 655`).
  - False-recovery rejection: isolated clean `TTI 666` (`eo = 0.022`) fits a candidate while remaining in `ABSTAINING`, then `TTI 667` (`eo = 1.556`) immediately discards the candidate — preventing premature relock.
  - Confirmed relock: `fit_tti = 669`, independent consecutive qualifying batches `[670, 671]`, **`relock_tti = 671`**.
  - **Honest Post-Relock Assessment (`TTI 672–741`)**: On unseen post-relock TTIs, `online_u5_relock_fused` strongly beats `constant_abstain` (`+0.4222 nat/bit`, `-37.38 pp` BER) and beats `frozen_old_pretest` (`+0.0117 nat/bit`), **but does not beat `same_budget_new_pilot_only` (`-0.0730 nat/bit`, `-8.47 pp` BER) or `frozen_old_preburst` (`-0.0516 nat/bit`, `-7.21 pp` BER)**. This honest negative post-relock comparison arises because (a) the post-burst pedestrian channel returns close to the pre-burst spectral shape, (b) U5's conservative certified bound (`B_E = 2.801`) yields `alpha_safe = 0.0` (exact fallback to current pilots on accepted TTIs), and (c) re-abstaining for 3 TTIs on post-relock isolated glitches (`TTI 674`, `704–705`) incurs `ln 2` per abstained TTI. On the **full test stream (`502–741`)**, burst protection still yields the lowest overall full-stream NLL (`0.2965` vs `0.3834` frozen pre-burst and `0.5855` new-pilot-only).

### 2.2 Pluto 850 MHz (`PLUTO_850`, Barker-26 QPSK raw I/Q)

- **Lookahead Audit**: Legacy `x[:2920]` argmax alignment (`offline_upper_bound`) reads past the first scored payload symbol (`32`) on **91.61% (513/560)** of test frames (minimum causal margin `-2,276` samples) and past the last scored payload symbol (`98`) on **40.54% (227/560)** of test frames.
- **Strict Causal Lock (`causal_lock`, Primary Arm)**: Train-calibrated streaming threshold (`tau_lock = 0.8931`, modulo-2520 main-lobe masking on `train [0, 3360)`) with 19-sample local refinement locks **560/560 (100.0%)** test frames with **100.0% strict causality (`lock_sample_index < first_payload_sample_index` on 560/560 frames; min causal margin `+221` samples = `11.05` symbols before symbol 32, median `+226` samples)**, agreeing with offline start on 559/560 frames (the 1 differing column `6073` causally locks an earlier complete periodic copy at `s = 0` rather than `s = 2517`).

| Pluto 850 MHz Mode | `causal_ok` | Min Margin | `frozen_old` Acc / NLL | `new_pilot_only` Acc / NLL | `u5_safe_gated` Acc / NLL | `u5_phase_tracked` Acc / NLL | `position_prior_control` Acc / NLL | `constant_abstain` Acc / NLL |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`causal_lock` (Primary)** | **560/560 (100%)** | **+221 samp** | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 0.4071 / 0.7592 | 0.5000 / 0.6931 |
| `offline_upper_bound` (`x[:2920]`) | 47/560 (8.4%) | `-2276` samp | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 0.4071 / 0.7592 | 0.5000 / 0.6931 |

- **Position-Prior Control**: Train-only per-position priors (`[0.524, 0.378, 0.511, 0.327]`) yield only **40.71% accuracy (`0.7592` NLL)** on test due to repeated-message distribution shift, confirming that 100% RF accuracy reflects genuine physical demodulation.

### 2.3 CTTC X310 (`CTTC_X310`, 9 Captures, Doubly-Disjoint Holdout)

- **Sync Anchor Causality Audit**: Existing `research/stage9a/routing_anchors.json` was calibrated across checkpoints `t = 2, 4, 6, 8, 10 s`, touching test-future samples (`test_loops` begin at `t = 6.197–6.683 s`). Our primary **`causal_sync`** calibrates `(bit_alignment, base, sps_eff)` strictly from `train_loops 0..3` (`cal_max_time <= 5.047 s < test_start_time`) and train preamble symbols `[0, 16384)` inside `CTTC_TRAIN_SRC = [0, 160000)`:
  - Blindly recovers **`9/9` bit alignments** (`1` on `f433_snr0_QPSK` & `f433_snr20_QPSK`, `0` on the remaining 7).
  - Extrapolation timing error at the very end of the test split is `<= 0.100` samples (`<= 0.049` samples on 8/9 captures), producing metrics nearly identical to `offline_upper_bound`.

| CTTC Capture (`causal_sync`, Primary) | Fallback Rate | Mean $\hat\alpha_{\mathrm{safe}}$ | `frozen_old` Acc | `new_pilot_only` Acc / NLL | `u5_safe_gated` Acc / NLL | `ungated_phase_track` Acc / NLL | `swapped_old_control` Acc |
|---|---:|---:|---:|---:|---:|---:|---:|
| `f2450_snr20_QPSK` | 0.00 | 0.74 | 0.1774 | 0.8342 / 5.4298 | **0.9989 / 0.0366** | 1.0000 / 0.0000 | 0.8363 |
| `f2450_snr10_QPSK` | 0.60 | 0.05 | 0.2352 | 0.8512 / 1.7027 | **0.8618 / 1.4741** | 0.9926 / 0.0419 | 0.8485 |
| `f2450_snr0_QPSK` | 1.00 | 0.00 | 0.2760 | 0.7556 / 0.7822 | 0.7556 / 0.7819 | 0.8093 / 0.5746 | 0.7556 |
| `f708_snr20_QPSK` | 0.04 | 0.31 | 0.7262 | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 0.9529 |
| `f708_snr10_QPSK` | 1.00 | 0.00 | 0.7775 | 0.9730 / 0.1313 | 0.9730 / 0.1313 | 0.9767 / 0.1441 | 0.9714 |
| `f708_snr0_QPSK` | 1.00 | 0.00 | 0.5869 | 0.6605 / 0.7046 | **0.6605 / 0.7046** | 0.6276 / 0.7877 | 0.6605 |
| `f433_snr20_QPSK` | 0.00 | 0.00 | 1.0000 | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 0.9869 |
| `f433_snr10_QPSK` | 1.00 | 0.00 | 0.9380 | 0.9979 / 0.0041 | 0.9979 / 0.0041 | 0.9974 / 0.0047 | 0.9958 |
| `f433_snr0_QPSK` | 1.00 | 0.00 | 0.8466 | 0.9148 / 0.2429 | **0.9148 / 0.2429** | 0.8881 / 0.3569 | 0.9148 |
| **Pooled (4,484 pkts / 17,936 bits)** | — | — | **0.6343** (NLL 7.0449) | **0.8911** (NLL 0.9535) | **0.9096** (NLL 0.3617) | **0.9225** (NLL 0.2104) | **0.8840** (NLL 1.1653) |
| **Offline Upper Bound (Pooled)** | — | — | 0.6358 (NLL 7.0229) | 0.8911 (NLL 0.9534) | 0.9097 (NLL 0.3617) | 0.9226 (NLL 0.2106) | 0.8840 (NLL 1.1724) |

- **Zero Negative Transfer & Honest `INCONCLUSIVE` Natural-Arm Verdict ($G = 9$ clusters)**:
  - `u5_safe_gated` eliminates all negative transfer relative to `new_pilot_only` (**`+3/-0` captures on NLL, `+2/-0` captures on accuracy, `0/9` degraded**), whereas `ungated_phase_track` degrades `f708_snr0` (`-3.29 pp`) and `f433_snr0` (`-2.67 pp`).
  - `u5_safe_gated` vs `frozen_old`: **`PASS`** (`mean = +28.87 pp`, Student-$t$ 95% LCB `+10.88 pp`, bootstrap LCB `+14.48 pp`, exact $2^9$ sign-flip $p_1 = 0.00391$, `+8/-0`).
  - `u5_safe_gated` vs `new_pilot_only`: **`INCONCLUSIVE`** (`mean = +1.95 pp`, $t$-LCB `-1.44 pp`, $p_1 = 0.250`; NLL gain `+0.6247`, bootstrap LCB `+0.00004`, $p_1 = 0.125$).
  - `u5_safe_gated` vs `swapped_old_control`: `mean = +2.67 pp`, bootstrap LCB `+0.38 pp`, sign-flip $p_1 = 0.0156$ (`+6/-0`), $t$-LCB `-0.63 pp` $\to$ **`INCONCLUSIVE`** under strict joint Student-$t$ + bootstrap + sign-flip gate.
  - **Overall CTTC Natural Arm Verdict: `INCONCLUSIVE`** (honestly preserved without using the controlled intervention arm to mask natural underpowering).

---

## 3. Physically Separate Controlled Digital Intervention Arm

Defined in `controlled_manifest.json` and scored independently from the Natural Arm, paired 1-to-1 by `mother_record_id` against `identity_sham` reusing real payload ground truth.

> **Physical Frequency-Domain Caveat**: Time-domain CFO multiplication $x[n] \mapsto x[n] e^{j \phi[n]}$ corresponds in the DFT frequency domain to the dense operator $F D_\phi F^*$, which generally induces inter-carrier interference (ICI) and is **never** claimed to act as independent per-bin diagonal scaling.

- **Pluto Controlled (560 mother records × 4 conditions)**:
  - `identity_sham`: `old = new = u5 = trk = 1.0000` (NLL `0.000`).
  - `phase_jump_pi`: `frozen_old` collapses to `0.0000` (NLL `34.539`); `new_pilot_only`, `u5_safe_gated`, and `u5_phase_tracked` all preserve **`1.0000`** (NLL `0.000`).
  - `cfo_ramp_pos` / `cfo_ramp_neg` ($\pm 0.015$ rad/sym): `frozen_old = 0.7460 / 0.6415`, `new_pilot_only = 0.7737 / 0.6964`, `u5_safe_gated = 0.7737 / 0.6964`, `u5_phase_tracked = 0.7750 / 0.6964`.
- **CTTC Controlled (2,242 mother records across all 9 captures × 4 conditions)**:
  - `identity_sham`: `old = 0.6408`, `new = 0.8972`, `u5 = 0.9141`, `ung = 0.9233`, `swp = 0.8907`.
  - `phase_jump_pi`: `frozen_old` collapses to `0.3592` (NLL `14.629`), `ungated_phase_track` collapses to `0.7270` (NLL `5.080`), while `u5_safe_gated` with its Nyquist branch-cut guard holds `0.8785` (NLL `1.542`, vs `new_pilot_only = 0.8972`).
  - `cfo_ramp_pos` (`+0.012` rad/sym): `old = 0.6175`, `new = 0.9106`, `u5 = 0.9160` (NLL `0.283` vs `0.405`), `ung = 0.9218`.
  - `cfo_ramp_neg` (`-0.012` rad/sym): `old = 0.2955` (NLL `16.151`), `new = 0.7743` (NLL `3.580`), `ung = 0.7944` (NLL `3.563`), **`u5_safe_gated = 0.8155` (NLL `2.307`, beating both `new_pilot_only` by `+4.12 pp` and `ungated_phase_track` by `+2.11 pp` via Nyquist aliasing protection!)**.
- **OFDM Controlled Collinear $\pi$-Jump Audit (50 clean test mother TTIs × 2 conditions)**:
  - Under `collinear_pi_jump`: `pure_Q_max = 0.0` (`pure_trig_Q_rate = 0.00%`, confirming the $Q = 0$ collinear blind spot), while **`pure_trig_gain_rate = 1.00` (50/50 = 100% caught by explicit complex gain innovation)**, preventing `old_uncorrected`'s collapse from `98.02%` accuracy (`0.0878` NLL) to `1.98%` (`27.015` NLL). Under `identity_sham`, false alarm is `0.00%` (0/50).

---

## 4. Verification & Reproduction

```sh
# Deterministic self-check (Stage 9A freeze + SHA-256 manifest + blind re-score + zero-leak hygiene)
python -B research/stage10/sdr/verify.py --check

# Standalone blind scorer (verifies emit SHA-256 digests before opening truth_isolated.json)
python -B research/stage10/sdr/blind_score.py

# Full end-to-end replay from a validated local SDR data cache
python -B research/stage10/sdr/run_all.py --data-cache "$EMFF_DATA_CACHE"
python -B research/stage10/sdr/verify.py --check --replay --data-cache "$EMFF_DATA_CACHE"
```
