# UMT-3 Final Closure Report

**Project:** `UMT-3` (Continuous Gauge Symmetries, Quantization–Readability Limits & Multi-Emitter Identifiability)  
**Release Classification:** `SCOPED_RESEARCH_RELEASE` (`unconditional_universal_mission_claimed: false`)  
**Verification Verdict:** `28/28 PASS (100%)` (27 assertion-enabled check scripts + exact monograph build check, 113 input digests, 55 chapters, 70 scope rows, 3 independent AI audit passes)

---

## 1. Handoff Boundary & Provenance

This release was completed across two clearly separated execution phases:

1. **Pre-handoff Codex `persistent` run (`2026-12-29T05:11Z` – `2026-12-29T12:02Z`):**
   - Stopped gracefully at `99%` weekly Codex quota per operator order (`codex_progress.log` final entry `12:02:19Z`).
   - Delivered the baseline audit (`M0_baseline.md`, `M0_sources.json`), core mathematical tracks M1 (`G1–G9`, `J/J0`, `W/W4–W9`, `Q/Q2–Q5`, `O/O3`), M2 (`S1–S9`), and M3 (`H1–H8`, `I1–I16`, `FINITE`), 26 executable verification scripts (`check_archive.py` through `check_trajectory.py`, plus initial `check_contract.py`), Pass 1 and Pass 2 independent audits (`M4_audit_pass1.md`, `M4_audit_pass2.md`), and the three draft Nyquist/delay-range chapters (`stages/M1_nyquist.md`, `stages/M1_delay_range.md`, `stages/M1_delay_growth.md`).
   - At the time of graceful stop, `repro/check_nyquist.py` was queued (`12:02:01Z`) but uncreated, Pass 3 audit did not exist (`rounds_completed=2`), the three new chapters were unregistered in the monograph/ledger/contract files, `STATUS.json["verification"]["reference_result"]` remained `"AWAITING_FINAL_RUN"`, `repro/verification.json`, `UMT3_PORTABLE.zip`, and `REPLAY.json` did not exist, and `codex_final_report.md` was a `0`-byte placeholder.

2. **Post-handoff Closure Pipeline (Milestone 1 -> Milestone 2 -> Milestone 3):**
   - **Milestone 1 (`G10–G12` Certificate):** Created and verified assertion-enabled `repro/check_nyquist.py`, testing `U_n(w)` unitarity and `pi |w - w'|` Lipschitz continuity for odd/even `n`, circular kernel bounds, three-convention interior covariance KL convergence, two-resolution demodulation and `(13ac)` `3m`-halo inversion, Laguerre generating/orthogonality identities, `w = 3s` conditional density-ratio restoration, finite G11 adaptive-tree coupling (`D in {6, 8}`, `k = 2`) with `(13ab4)` variance inequality, `K_0(t) = (3/32) sinc(t/16)^4` partition/interpolation, cross-zero ADC grouped-bin barycentric reweighting, bad-pair bounds `(13ab10)`, list contraction, and `A_n` regime crossovers.
   - **Milestone 2 (Pass 3 Adversarial Red-Team Audit):** Executed three fresh read-only AI subagent referees (`audit3_m1`, `audit3_m2`, `audit3_m3`) synthesized in `stages/M4_audit_pass3.md`. Applied targeted fixes and added regressions (see Section 3).
   - **Milestone 3 (Full Synchronization, Rebuild, Replay & Packaging):** Synchronized all 8 registry/contract/documentation/ledger files (`build_umt3_monograph.py`, `run_all_umt3.py`, `check_contract.py`, `stages/M5_guide.md`, `stages/M5_reproduction.md`, `UMT3_ACCEPTANCE_MATRIX.md`, `STATUS.json`, `README.md`), rebuilt `UMT3_CONTINUOUS_GAUGE_MONOGRAPH.md` (55 chapters) and `UMT3_CONTINUOUS_GAUGE_MONOGRAPH.html` (Pandoc 3.8.3, 6,378 MathML expressions), passed pre-`--record` dry gates, executed `run_all_umt3.py --record` and clean read-only `run_all_umt3.py` replay (`28/28 PASS`), built and CRC-verified `UMT3_PORTABLE.zip` (`114` files), and generated `REPLAY.json`, `FINAL_CLOSURE_REPORT.md`, and `codex_final_report.md`.
   - **Guardrail Compliance:** Zero calls to `codex`, `freehand`, or OpenAI APIs; zero `lake`/`lean` executions; `EM-FloatFormer` untouched; strict UTF-8 without BOM and LF-only (`\n`) across all text deliverables.

---

## 2. Exact Verification & Build Gate Results

Environment recorded in `repro/verification.json` and `REPLAY.json`:
- **Python:** `3.12.7` (`assertions: true`, `offline: true`, `-X utf8 -B`, no `-O`/`PYTHONOPTIMIZE`)
- **Libraries:** `numpy==1.26.4`, `scipy==1.13.1`, `numba==0.60.0`, `sympy==1.14.0`, `mpmath==1.3.0`

| Gate / Command | Result | Summary |
|---|---|---|
| `python -X utf8 -B repro/run_all_umt3.py --record` | **PASS** | `UMT3 PASS 28/28 (100%) \| 27 check scripts + exact monograph \| 113 input digests` |
| `python -X utf8 -B repro/run_all_umt3.py` (read-only replay) | **PASS** | `UMT3 PASS 28/28 (100%) \| 27 check scripts + exact monograph \| 113 input digests` |
| `python -X utf8 -B repro/build_umt3_monograph.py --check` | **PASS** | `PASS monograph \| 55 chapters, 667064 bytes` |
| `python -X utf8 -B repro/build_reader.py --check` | **PASS** | `PASS reader \| 2646020 bytes, 6378 MathML expressions` |
| `python -X utf8 -B repro/package_umt3.py --check` | **PASS** | `PASS portable \| 114 files, 1193971 bytes` |
| `python -X utf8 -B repro/check_nyquist.py` | **PASS** | `unitary err=1.55e-14, cov KL=7.25e-05, Laguerre err=5.68e-13, K0 sum err=1.26e-13, ADC bin err=8.88e-16` |
| `python -X utf8 -B repro/check_contract.py` | **PASS** | `PASS release contract \| 70 scope rows, 55 chapters, 6378 MathML expressions, 3 review ledgers` |

Selected headline numerical checks from the verified 28-step run:
- `check_long_stream.py`: `N=10,000,000`, `8 layers x 2 scales x 2 modes`, `max row drift=0.0013833` (below analytic `0.00508928` / `0.00526904` bounds), `virtual max=0.2940310`.
- `check_stream.py`: `covariance=1.07e-13`, `blind=1.81e-12`, `BF16 storage direct=0.00819`, `compensated=0.00140`, `inactive byte_equal=True`, `max_abs_diff=0.0`.
- `check_separator.py`: `worst relative split error=7.129e-16`; `check_sparse.py`: `2048 vertices, 4096 complex pivots, worst FFT split=1.097e-15`.
- `check_trajectory.py`: `N=1,341,100`, `projector max error=0.03982`, `relative split error=0.05136`.

---

## 3. Pass 3 Independent Adversarial Red-Team Audit Highlights (`stages/M4_audit_pass3.md`)

Three independent read-only AI referees (`audit3_m1`, `audit3_m2`, `audit3_m3`) audited every track (these are AI subagent reviews, not external human peer review or Lean formal proofs):

1. **`audit3_m1` (Archive, Gauge & Nyquist Delay):**
   - Verified `G10–G12` line-by-line: layout-conditional footprint separation ($O_m((1+H)/\sqrt{q})$ collision + $O(1/H)$ cross-covariance), dependent 3-way selector union over $\{d:|u-d|\le 1\}$, `w=3s` Laguerre conditional identity (verified to $<10^{-8}$ via independent 4D Gauss–Hermite quadrature), exact `c=3/32` normalization of $K_0(t)$, $3A+5<T_\Delta$, and cross-zero bracket $([-w_{\mathrm{grp}}, 0), [0, w_{\mathrm{grp}}))$ with zero gap across 200 tested widths.
   - **Strengthened regression:** Because `check_nyquist.py` initially tested `demod_fit` only on periodic `d_shift=0`, an end-to-end `zero-exterior` `(13ac)` `3m`-halo inversion and triple-extrapolation regression with nonzero `d_shift=3` and negative fractional offset `w=-0.65` was added and verified passing.

2. **`audit3_m2` (Streaming & Integer Arithmetic):**
   - Verdict **`PASS`** with zero mathematical, algorithmic, or prose-versus-code defects across `S1–S9`.
   - Verified exact `Fraction` precision budgets (`0.016399834072 < 0.01641` in S4; `0.00508928 < 0.00509` and `0.00526904 < 0.00527` in S9), 3100-bit `mpmath` phase reduction across 204 extreme binary64 pairs (`turn discrepancy 1.25721e-692`), 200-digit `mpmath` oracle agreement (`0.0017422`), S8 fade coefficient `16/81`, and exact `bypass` identity (`byte_equal=True`, `max_abs_diff=0.0`).

3. **`audit3_m3` (Hardware, One-Port & Peeling):**
   - Discovered **1 genuine numerical-boundary bug in `repro/rank2.py`**: when strong-link components were connected by a `1e160`-scale rank-1 weak link `v`, `init_bases` formed `v @ star(v)` before normalizing, overflowing `float64` (`1e320 -> inf + nan*j`) and causing `_pencil`'s `np.linalg.svd` to raise an unhandled `LinAlgError` instead of normalizing `u = v / frob(v)` or raising `rank2.Unresolved`.
   - **Fix & Regression:** Hardened `init_bases`, `_pencil`, and `_full_combination` in `repro/rank2.py` with pre-normalization, scaling before stacking, finiteness guards, and `LinAlgError -> Unresolved` handling; added `scale_and_overflow()` to `repro/check_separator.py` under `-W error` (`RuntimeWarning` treated as error), passing all 11 baseline M3 suites, 120 `I9` differential graphs, 100 `H6` one-port models, and 40 `I14–I16` SymPy peeling checks.

---

## 4. Verified Headline Theorems Across All Tracks

- **M0 (`M0` — Recorded):** 23 normalized EM baseline inputs + 2 binary baseline records pinned by SHA-256 (`stages/M0_sources.json`), with zero unfinished tails.
- **M1 — Archive, Quantization & Continuous Gauges (`G1–G12`, `J/J0`, `W/W4–W9`, `Q/Q2–Q5`, `O/O3`):**
  - **Joint vs Decoder-Only Coding (`J`, `J0`, `W`, `W4–W5`, `W7–W9`):** Joint archiving attains the Gaussian distortion frontier in **1 read**; decoder-only side information requires worst-case adaptive probes $K^* \asymp P\min(\varepsilon,\tau)^{-2}\log(e/\tau)$ at fixed positive gap (`W`, `W4`). `W7–W9` establish edge behavior near $v$ (`\varepsilon\log(e/\varepsilon)` at fixed depth, list achievability, and ordered-packet reverse Gaussian smoothing).
  - **Quantization–Readability Limits (`Q`, `Q2–Q4`, `Q5`):** Distinguishes the 6 iterated limits (`Q2`), leading finite-ADC slope $\Delta^2[1-e^{-R}+e^{-R}/(1+s)^2]/6$, re-centered uniform clearance law `Q4` removing infinities, and uniformity of the leading raw-ADC slope over arbitrary growing square unitaries (`Q5`).
  - **Physical Gauges & Timing (`G1–G9`, `O`, `O3`):** Separates orbit invariance (`O`, `O3`), noisy pilot/blind acquisition (`G2`, `G2s`, `G3`, `G5`), unbounded gain (`G6`), unitary mixing (`G7`), and fractional-delay intersymbol mixing (`G8`, `G9`) adding $\tau^{-1/\alpha}$ reads and shifting the equal-tolerance exponent at $\alpha=1/2$.
  - **Ideal Nyquist Band & Sublinear Delay Range (`G10–G12`):** `G10` proves `U=1` unmarked Nyquist pulses preserve the full endpoint, leading ADC slope, and $m_*$ order across periodic, zero-exterior, and independent-exterior conventions via two-resolution demodulation and `(13ac)` $3m$-halo inversion. `G11–G12` prove the matching two-sided bound $k_n \asymp m_* + \mathcal A_n$ for unknown $U_n=o(n)$, resolving analog regimes ($O(1)$ for $D\le(\log n)^\alpha$, $\log\log\log n$ for $D\asymp\log n$, $\log D$ for $D\gg\log n$) and raw-ADC penalty $\log D / B_\Delta$.
- **M2 — Streaming & Integer Arithmetic (`S1–S9`):** Eight-layer causal complex gated delta streams with constant live state in $N$, uniform contraction, exact rotating cell hold, compensated BF16 residuals (`< 0.01641` in S4; `< 0.00509` / `< 0.00527` to $10^7$ ticks in S9), bit-exact inactive `bypass`, blind triplet CFO/gain cancellation (`S6`), causal gapped invariants (`S7`), and RMS fade bounds (`S8`).
- **M3 — Hardware Deconfounding & Multi-Emitter Identifiability (`H1–H8`, `I1–I16`):** Clean CAF loops and fourth-order ratios cancel frequency-dependent IQ image mixing (`H1–H3`). Complete two-view graph criterion (`I2`: connected + real nullity $\le 2$, `I6`, `I6e`), local Newton and $O(N\log 2N)$ sparse FFT separators (`I3–I5`), signatures (`H4`), angular registration (`I7`), single-trajectory cyclostationary lifting (`H5`, `I8`), unpowered three-way compatibility/design tests (`I9`, `I10`), single-port two-real-emitter criterion & double-root/regular-chart analysis (`H6`, `I11–I13`), device-invariance group characterization (`H7–H8`), and signed-slot peeling closure & $\delta^{-\nu}$ demixing-gain blowup law (`I14–I16`).

---

## 5. Honest Scope Ledger (Proved vs Impossible vs Partial vs Open)

Total `claims` in `STATUS.json` & `UMT3_ACCEPTANCE_MATRIX.md`: **70** (`60 PROVED`, `3 IMPOSSIBLE`, `1 PARTIAL`, `1 RECORDED`, `1 CHECKED`, `3 REVIEW`, `1 ARTIFACT`).

- **Proved Impossibilities (`IMPOSSIBLE`):**
  - `G4`: No unrestricted finite locking budget for vanishing SNR or bursts beyond the aperture.
  - `I1`: One unrestricted complex mixture is not generally separable, even at complete co-channel overlap.
  - `FINITE`: Nonsingular additive Gaussian noise precludes universally correct finite-data binary decisions of population ambiguity.
- **Partial Result (`PARTIAL`):**
  - `W6`: Power exponent $2(1-\alpha)_+$ established in the one-chip critical band $\eta=\varepsilon^\alpha$, without matched logarithmic corrections throughout the band.
- **Explicit Open Frontiers (`STATUS.json["open"]`):**
  1. Sharp logarithmic corrections across the full shrinking `W6` band.
  2. Uniform sharp costs beyond fixed-design `Q4` for general nonflat arrays and unknown-calibration ADC experiments.
  3. Blind identification under further waveform, calibration, or noise priors outside `I1`, `I4`, `I6`, `I8`, and `H6`.
  4. Practical polynomial-time encoder complexity for the `W4` and `G10–G12` spherical/windowed codebooks.
  5. Linear-range aperture regimes where delay uncertainty grows as $U_n = \Theta(n)$ rather than $o(n)$.
  6. Deployment, pretrained host runs, and real over-the-air RF captures remain untested.
- **Brutally Honest Evidence Flags (`STATUS.json["evidence"]`):**
  - `synthetic_cpu: true`
  - `formal_proof_assistant: false`
  - `hardware_experiment: false`
  - `pretrained_host_run: false`
  - `model_training: false`
  - `verified_over_the_air: false`
  - `unrestricted_single_mixture_demixing: false`
  - `unconditional_universal_mission_claimed: false`

---

## 6. Verified Artifact Inventory & SHA-256 Digests

All text files are verified UTF-8 without BOM and strict LF (`\n`).

| Artifact | Size (bytes) | SHA-256 |
|---|---|---|
| `UMT3_CONTINUOUS_GAUGE_MONOGRAPH.md` | 667,064 | `e6692009075b2c02d2035a04bd93b79cb5d929a49aa571da90bbb80001c820b8` |
| `UMT3_CONTINUOUS_GAUGE_MONOGRAPH.html` | 2,646,020 | `bb9d0fef16708d45a2ba393b0eec140cafda6ddf74f99a158e2f853f2a12b320` |
| `UMT3_ACCEPTANCE_MATRIX.md` | 28,103 | `f642c855bf38cc12a76b506c2acd9c179f98fa3c3324842393b1c7ddcfe21430` |
| `STATUS.json` | 32,558 | `f1d766fcd0a3eabc6a9d94ad77fbeb971aca64d870a1f4b9902145c84667f78c` |
| `README.md` | 4,598 | `445420c8bb6989188ea0dedb9f974895863e4f550fa0b74dfc9cf9c3a6270340` |
| `stages/M4_audit_pass3.md` | 10,744 | `992ddb8a2506c14becec444deb7a3b4ac144ac9e63aa4a6b07ee7954df340af2` |
| `repro/check_nyquist.py` | 36,947 | `6503a6aa529c1ca73968e5619bae980909db35a10dca8320c3ef36ea6eb30407` |
| `repro/verification.json` | 17,993 | `f65df8aa0099ca4454e4511af3d41879cd9c659481413ac983ddac2054bb8b68` |
| `UMT3_PORTABLE.zip` | 1,193,971 | `a7a973088c1c7b5611d22d8f1ee7e6f41112bbb61b8ed52499fb88b46bf0d0a1` |
| `REPLAY.json` | 7,955 | `02db65d379d09395580472056cb930141b74ab11a2b3f0129baf5ced7a278e65` |
