# Stage 22 GLRT Empirical Calibration & CFO Safe Half-Width Contract

Implements Dot2API #58 Amendment #4 (and Amendment #6 CRT provenance separation) strictly inside `research/stage22_glrt_calib/`. Zero historical directories are modified.

## Contents

| File | Role |
| :--- | :--- |
| `__init__.py` | Package constants (`DEFAULT_WINDOW_LEN = 512`, `DEFAULT_HALF_LEN = 256`, `DEFAULT_FFT_MULT = 8`, `LEGACY_ABS_CFO_ADMISSION_RAD = 0.05`). |
| `glrt_calibrator.py` | Explicit variance/normalization/time conventions, deterministic SHA-256 -> PCG64 Monte Carlo calibration across `{0, 5, 10, 20} dB` x 7 regimes (`n_cal = 512`, `n_eval = 1024`), matched-variance Gaussian control, post-peak-1 conditioning audit, plug-in `sigma2_hat` bias/inflation analysis, calibrated quantile thresholds, and fail-closed `UNCERTIFIED` classifier. |
| `glrt_calibration_table.json` | Pure-LF finite JSON receipt containing all 28 `(SNR, regime)` cells, independent-split calibrated thresholds, effective independent bin audit, and embedded separated CFO/CRT provenance bundle. |
| `cfo_safe_halfwidth.py` | Exact `2*pi/Delta_t` complex period, strict zero-centered `< pi/256` safe half-width for `Delta_t = 256` (period `pi/128`), IEEE-754-safe `[-pi, pi)` principal branch, non-silent Q4 `+-pi` / `+-pi/2` rejection, and strictly disjoint algebraic vs. noisy `CRT(256, 255)` provenance certificates. |
| `tests/test_glrt_calib.py` | 11 unit, contract, poison-pill, and package-hygiene tests (`torch.set_num_threads(1)`). |
| `SHA256SUMS` | POSIX-sorted pure-LF SHA-256 manifest covering every file in this package except `SHA256SUMS`. |

## Explicit Conventions (Locked)

- **Time unit:** `discrete_baseband_samples` ($T_s = 1$, $W = 512$, $H = 256$, centered grid $\tau[t] = t - (W-1)/2$).
- **Complex variance convention:** proper circularly symmetric complex AWGN $n[t] \sim \mathcal{CN}(0, \sigma^2)$ with $\mathrm{Re}(n), \mathrm{Im}(n) \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma^2/2)$, $\mathbb{E}[|n|^2] = \sigma^2$, unit-modulus pilot $E_s = \frac{1}{W}\sum |p[t]|^2 = 1.0$, and $\sigma^2 = 10^{-\mathrm{SNR}_{\mathrm{dB}}/10}$ (not real-component variance $\sigma^2/2$).
- **Normalization & search grid:** $c[t] = \overline{F_u[t]} F_v[t]$, $c^{(q)}[t] = c[t]\,q^{\mathbf{1}_{t \ge W/2}}$ ($q \in \{+1, -1\}$), $S(\nu, q) = \frac{1}{W}\sum_{t=0}^{W-1} c^{(q)}[t] e^{-i\nu\tau[t]}$, `N_fft = 8W = 4096` per branch (`16W = 8192` total bins), 4 safeguarded Newton steps, mainlobe exclusion $|\mathrm{wrap}_{[-\pi,\pi)}(\nu - \hat\nu_1)| > 4\pi/W$.
- **Candidate uncalibrated statistic:** $\tau_{\mathrm{cand}}(\hat\sigma^2, W) = \max\!\left(0.25,\, 3\sqrt{(2\hat\sigma^2 + \hat\sigma^4)\ln(16W)/W}\right)$ with exact quadratic plug-in $\hat\sigma^2 = \max(0, \sqrt{1 + P_{\mathrm{res,adj}}} - 1)$, $P_{\mathrm{res,adj}} = \frac{W}{W-2}\frac{1}{W}\sum |c_{\mathrm{res}}[t]|^2$. **Does NOT carry a nominal level $\alpha$.**

## Key Empirical Findings (`glrt_calibration_table.json`)

### 1. Heuristic vs. Independent-Split Calibrated Thresholds (`valid_single_peak`, `n_cal = 512`)

| SNR | $\sigma^2$ | Expected $R^2 = (1+\sigma^2)^{-2}$ | Heuristic $\tau_{\mathrm{cand}}(\sigma^2)$ | Calibrated $q_{95}$ | Calibrated $q_{99}$ | Calibrated $q_{99.5}$ | Theory Excess Kurtosis | Empirical Excess Kurtosis |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0 dB` | `1.0000` | `0.2500` | `0.68934` | `0.24854` | `0.26381` | `0.27102` | `1.6667` | `1.648` |
| `5 dB` | `0.3162` | `0.5772` | `0.34061` | `0.12228` | `0.13059` | `0.13353` | `0.7632` | `0.774` |
| `10 dB` | `0.1000` | `0.8264` | `0.25000` (floor) | `0.06533` | `0.07123` | `0.07142` | `0.2789` | `0.296` |
| `20 dB` | `0.0100` | `0.9803` | `0.25000` (floor) | `0.02007` | `0.02167` | `0.02186` | `0.0298` | `0.027` |

Pure product noise (`null_noise`) exhibits exact $\mathrm{Laplace}(0, \sigma^2/2)$ marginal excess kurtosis `3.0` (empirical: `2.987`, `3.061`, `3.119`, `3.022` across `0/5/10/20 dB`), and overlapping `8W`-FFT correlation yields `N_eff ≈ 2,397–2,557` vs. nominal `16W = 8,192` (`ratio ≈ 0.293–0.312`).

### 2. Why Single-Statistic GLRT & Plug-In $\hat\sigma^2$ Fail (18 / 28 Cells `UNCERTIFIED`)

- **High-noise `0 dB` masking:** `oracle` threshold `0.68934` already yields `FA = 0.5459` on `dual_peak` and `1.0000` on `witness_C`; plug-in $\hat\sigma^2$ inflation (`1.114x`) pushes $\tau_{\mathrm{plug}}$ to `0.7410`, raising `dual_peak` `FA` to **`0.9443`** (`UNCERTIFIED`).
- **Plug-in variance absorption on `witness_H`:** period-128 comb pilot leaves 127 grating lobes in the residual, inflating plug-in $\hat\sigma^2$ by **`10.45x` (`0 dB`) to `1,033.51x` (`20 dB`)** and forcing `GLRT-only` plug-in `FA = 1.0000` at every SNR (even though `FA_oracle = 0.0`!). Known-template `pilot_flatness_tmpl = 0.0 < 0.80` eliminates `witness_H` completely (`joint FA = 0.0`).
- **Orthogonal gate failures:** `GLRT-only` admits `100%` of `null_noise` (requires primary peak / `|mf_b|` check -> `joint FA = 0.0`) and `100%` of `aliased_pi_128` (requires CFO safe half-width check -> `0%` admitted).
- **Out-of-envelope tagging:** `colored_noise` (AR(1), $\rho = 0.75$) and `aliased_pi_128` are unconditionally tagged `UNCERTIFIED` at all SNRs; `classify_regime_certification(...)` tags any out-of-grid SNR, unknown regime, non-flat pilot, non-finite input, or boundary/out-of-halfwidth CFO `UNCERTIFIED`.

## CFO Safe Half-Width, Q4 Rejection & Separated `CRT(256, 255)` Certificates

- **Exact two-half geometry ($W = 512$, $H = 256$):** centered centroids `tau- = -128.0`, `tau+ = +128.0` -> `Delta_t = 256.0` samples, exact complex period $2\pi/\Delta t = \pi/128 \approx 0.024544\text{ rad/sample}$, strict zero-centered open safe half-width $|\nu| < \pi/256 \approx 0.012272\text{ rad/sample}$ (exact $\pm\pi/256$ antipodally collide on $[-\pi, \pi)$ and are rejected). Legacy `±0.05 rad/sample` spans **`2.0372` periods** (`4.0744x` safe half-width) and is **not** alias-free.
- **Q4 non-silent rejection:** legacy $F^4$ maps $\{0, +\pi/2, \pm\pi, -\pi/2\}$ silently to `0.0`. `reject_q4_silent_alias(...)` explicitly rejects `+-pi` and `+-pi/2` equivalence classes, out-of-branch $|\omega| \ge \pi/4$, Q4-only unverified estimates, cross-check `k*pi/2` mismatches, and block-128 aligned starts (`4 | start`).
- **Strictly separated `CRT(256, 255)` provenance (`provenance_disjoint = True`):**
  - *Algebraic existence certificate:* `gcd(256, 255) = 1`, Bézout `1*256 + (-1)*255 = 1`, noiseless reconstruction error `< 1e-12`, `certifies_noisy_coverage = False`, `min_snr_db_certified = None`.
  - *Empirical noisy coverage certificate (`n_trials = 4096`):* `derived_from_algebraic_crt = False`. Independent-lag analytical margins: `0 dB = 0.196s` (`85.7%` slip), `10 dB = 0.621s` (`53.4%` slip), `20 dB = 1.963s` (`4.57%` slip, `CP95 LB = 0.9486`), `25 dB = 3.492s` (`< 5s`), **`>= 30 dB = 6.209s` (`0/4096` slips in both independent-lag and overlapping-waveform models, `CP95 LB = 0.9993`) -> `HIGH_SNR_ONLY (>=30 dB)`**.

## Reproduction

```bash
python -B -m research.stage22_glrt_calib.glrt_calibrator
python -B -m unittest -v research.stage22_glrt_calib.tests.test_glrt_calib
```
