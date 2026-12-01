# Stage 9B — Real SDR Continuous Soft-Evidence Routing & Controlled CFO-Ramp Panel

`research/stage9b_sdr_soft_routing/` evaluates Q1 continuous-modulus soft-evidence routing on the three public validated SDR corpora (`CTTC_X310`, `PLUTO_850`, `OFDM_435`) with **zero static `table` or `codebooks` in host inputs or emit streams**, physical `emit` / `host` / `truth` separation scored independently in GitHub Actions, and **Q2 (`research/m2_m3_exact_frontier/`)** maintained completely independent.

## Two Physically Separated Arms

1. **Arm 1 (`arm1_natural`) — Unmodified Natural CTTC Main Panel + Pluto & OFDM Controls**:
   - **CTTC (`CTTC_X310`, $G=9$ acquisitions, $m=4$ queries `q0..q3`)**: Doubly-disjoint continuous-time loop and source-symbol holdout (`train`: loops `0..3`, `source_sym in [0, 160_000)`; `test`: loops `4..n_loops-1`, `source_sym in [334_096, 455_000)`), `bit_alignment = 1` on `f433_snr0_QPSK` & `f433_snr20_QPSK` (`0` on the remaining 7), train-only M2M4 SNR & noise normalization cross-logged with the causal `[0.10s, 0.85s]` silent prefix, and train-only Q1 Model A (`i1e/i0e`) and Model B ($I_0$-sum / $\tanh(\text{LLR}/2)$) $1/2/4$-bit soft-evidence quantizers evaluated against per-capture train-selected `0-bit` fixed windows (`train_fixed_action`). Acquisition-level 95% confidence lower bounds (Student-$t$ + 10,000-draw cluster bootstrap) and exact $2^9 = 512$ cluster sign-flip $p$-values with Holm-Bonferroni correction report **`INCONCLUSIVE`** honestly whenever natural CTTC is underpowered.
   - **Pluto (`PLUTO_850`)**: Upper-bound sanity control (`0bit = 1bit = 2bit = 4bit = oracle = 1.0000`, `matched - swap = 0.0000`).
   - **OFDM (`OFDM_435`)**: Frequency-domain control only (`m=4` carriers `[29, 45, 77, 93]`, train `[0, 340)`, test `[502, 742)`), train-only DMRS pilot-pair SNR calibration, reporting both full `[502, 742)` and excluding the `655–665` sync-loss burst.

2. **Arm 2 (`arm2_cfo_ramp`) — Controlled Hidden Random CFO-Ramp Injection Panel**:
   - Physically separated from Arm 1. Real equalized high-SNR SDR symbols from `CTTC_X310` (`f2450_snr20_QPSK`, `f708_snr20_QPSK`) and real uncorrelated USRP thermal noise from `file_1.dat` silent prefixes (`[0.10s, 0.85s]`) are modulated with a paired hidden random frequency-offset ramp $\Omega \sim \text{Unif}[-\omega_{\max}, \omega_{\max}]$ (antithetic $\pm\Omega$ pairing) before the receiver front-end at pilot $t_0 = 0$ and window geometry $\tau = [1.0, 2.0, 1.0, 2.0]$.
   - Sweeps $\alpha = \omega_{\max}\tau_1 / \pi \in \{0.0, 0.25, 0.5, 0.75, 0.9, 1.0, 1.1, 1.25, 1.5, 2.0\}$ and freezes `[0.0, 0.5, 1.0, 1.35]` into the blind-scored stream bundle, quantifying the exact $\omega_{\max}\tau_1 = \pi$ blind spot and Model B's bi-phase $\tau_2 = 2\tau_1$ fourth-moment recovery ($\mathbb{E}[S_2 Z_2 \overline{Z_1}^2 Z_0] = \sqrt{\gamma_2}\gamma_1\sqrt{\gamma_0}$).

## Artifacts & Reproduction

- Protocol specification: [PROTOCOL.md](PROTOCOL.md)
- Dataset provenance: [DATA.md](DATA.md)
- Core modules: `sdr_data.py`, `soft_features.py`, `routing_engine.py`, `host_replay.py`, `blind_score.py`, `verify_protocol.py`, `test_stage9b_sdr.py`
- Frozen blind-scoring bundle: `routing_host.json` (scheduler-only), `routing_truth.json` (physically separated ground truth), `routing_results.json`, `streams/sXX_emit.jsonl`, `streams/sXX_actions.jsonl`, `SHA256SUMS`

```sh
PYTHONDONTWRITEBYTECODE=1 python -m unittest discover -s research/stage9b_sdr_soft_routing -p "test_*.py" -v
PYTHONDONTWRITEBYTECODE=1 python research/stage9b_sdr_soft_routing/verify_protocol.py
PYTHONDONTWRITEBYTECODE=1 python research/stage9b_sdr_soft_routing/blind_score.py --out /tmp/stage9b_blind.json
```

To regenerate the frozen bundle from a local SDR data cache:

```sh
PYTHONDONTWRITEBYTECODE=1 python research/stage9b_sdr_soft_routing/routing_engine.py --data-cache "$EMFF_DATA_CACHE"
PYTHONDONTWRITEBYTECODE=1 python research/stage9b_sdr_soft_routing/verify_protocol.py --write-manifest
```
