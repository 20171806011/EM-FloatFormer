# Stage 9B SDR Soft-Evidence Routing Protocol

## 1. Physical `emit` / `host` / `truth` Separation & Zero-Table Guarantee

- **`routing_host.json` (Scheduler-Only)**: Contains opaque 16-hex row IDs, arm tag (`arm1_natural` or `arm2_cfo_ramp`), opaque 12-hex stratum IDs, and quantized continuous soft-evidence vectors `soft_by_policy` in `[-1, 1]^4`. Forbidden keys (`table`, `codebooks`, `truth`, `correct`, `target_positive_I`, `label`, `capture*`, `acquisition_id`, `fold`, `session`, `corpus`, `device`) are strictly rejected. Never fed to the host model.
- **`streams/sXX_emit.jsonl` (Host Input Only)**: Strict 3-key JSONL whitelist `{"id", "query_id", "soft"}`. Zero `table`, `codebooks`, `truth`, `arm`, `condition`, `stratum`, `donor*`, `capture*`, `fold`, `corpus`, or `device` metadata. Within each stratum, `swap` streams apply a deterministic single-cycle derangement (`sha256("stage9b-swap/" + id)`) identical across policies and independent of truth.
- **`streams/sXX_actions.jsonl` (Frozen Host Output)**: Produced by `host_replay.py run-host` reading **only** `streams/sXX_emit.jsonl` and applying zero-table soft-evidence decoding (`action = 1 if soft[q_idx] >= 0.0 else 0`). Strict 3-key whitelist `{"id", "query", "action"}` with `type(action) is int and action in (0, 1)`.
- **`routing_truth.json` (Physically Separated Scorer Truth)**: Holds `window_order: ["minus", "plus"]`, `questions: ["q0", "q1", "q2", "q3"]`, `correct` potential outcomes, `train_fixed_action`, and acquisition/CFO-regime metadata. Scored exclusively by `blind_score.py` and `scripts/ci/blind_score_stage9b.py`.

## 2. Arm 1 — Unmodified Natural CTTC Main Panel & Controls

- **Query structure (`m = 4`)**: `q0..q3` ensures `0-bit` ($K=1$), `1-bit` ($K=2$), `2-bit` ($K=4$), and `4-bit` ($K=16$) budgets are distinct and non-saturated.
- **CTTC (`G = 9` captures)**:
  - `bit_alignment = 1` on `f433_snr0_QPSK` and `f433_snr20_QPSK`; `0` on the other 7.
  - Doubly-disjoint continuous-time holdout: `train` uses `loops 0..3` and `source_sym in [0, 160_000)`; `test` uses `loops 4..n_loops-1` and `source_sym in [334_096, 455_000)`; `stride = 1024`; `old = [0, 16, 20, 24, 28]`, `new_pilots = [126, 127]`, `targets = [135, 155, 175, 199]`.
  - Train-only M2M4 SNR $(\hat{\gamma}_0, \hat{\gamma}_j)$ and noise-unit normalization (cross-logged against causal `[0.10s, 0.85s]` silent prefix), train-only Ridge advantage calibration, and train-only $1/2/4$-bit codebook quantization.
  - Three-way verdict across $G=9$ captures using Student-$t$ 95% LCB, 10,000-draw cluster bootstrap 95% LCB, and exact $2^9 = 512$ cluster sign-flip $p$-values with Holm-Bonferroni correction: `PASS` requires both `LCB_95(b-bit - 0-bit) > 0` and `LCB_95(matched - swap) > 0` with `p_Holm < 0.05`; `FAIL` if `UCB_95(b-bit - 0-bit) < -0.002`; otherwise `INCONCLUSIVE` honestly.
- **Pluto (`PLUTO_850`)**: Upper-bound sanity control (`old = [0, 31, 53, 75, 97]`, `new_pilots = [6, 19]`, `targets = [32, 54, 76, 98]`).
- **OFDM (`OFDM_435`)**: Frequency-domain control only (`carriers = [29, 45, 77, 93]`, `pairs = [[21, 37], [37, 53], [69, 85], [85, 101]]`, train `[0, 340)`, test `[502, 742)`), reporting both full `[502, 742)` and excluding the `655–665` sync-loss burst.

## 3. Arm 2 — Controlled Paired CFO-Ramp Injection Panel

- Equalized real high-SNR SDR symbols from `f2450_snr20_QPSK` and `f708_snr20_QPSK` combined with uncorrelated stationary `file_1.dat` thermal noise (`[0.10s, 0.85s]`, stride `32`) and paired hidden random CFO ramp $\Omega \sim \text{Unif}[-\omega_{\max}, \omega_{\max}]$ (antithetic $\pm\Omega$) at pilot $t_0 = 0$ and windows $\tau = [1.0, 2.0, 1.0, 2.0]$.
- Evaluates Model A (`a_posterior`) and Model B (`b_posterior`, Gauss-Legendre order 64) with train-only M2M4 SNR estimates across $\alpha = \omega_{\max}\tau_1/\pi \in \{0.0, 0.25, 0.5, 0.75, 0.9, 1.0, 1.1, 1.25, 1.5, 2.0\}$, testing the $\alpha = 1.0$ blind spot and Model B's $\tau_2 = 2\tau_1$ fourth-moment recovery.

## 4. Q2 Benchmark Independence

`research/m2_m3_exact_frontier/` remains completely decoupled (zero imports, zero file edits) and is verified independently.
