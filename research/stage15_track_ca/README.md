# Stage 15 · Track C (Dual-Exam Segregation & LV5 RF Bridge), Reduced Track A, and C5 First-Round Frozen 0.5B Blind Test

This package operationalizes the joint **Antigravity × GPT-6.3 Astra `persistent`** postmortem ([research/dec16-dot-v42-v50-0p5b-postmortem](https://github.com/20171806011/EM-FloatFormer/tree/research/dec16-dot-v42-v50-0p5b-postmortem/research/dec16-dot-v42-v50-0p5b-postmortem), commit `8ddcbbf5`) and the locked **2026-12-16 C5 Blind Protocol Contract** with **zero new training, zero GPU compute (0 CU), zero private checkpoint substitution, and zero holdout access**.

---

## 1. Item 1 — C5 First-Round Frozen `Qwen2.5-0.5B-Instruct` Byte-Exact Equal-Power Blind Test (`c5_blind/`)

Executes all four contract gates on **32 independent pre-sealed blind mother roots** (`32 × 2 signs × 2 balanced option orders = 128` isolated deterministic CPU FP32 forwards per arm; `SNR = 10 dB`; Burst 1 `[1024, 1536)`, Burst 2 `[5120, 5632)`, `3,584`-sample zero guard `>> 1,024` max Hann STFT window; exact quadrature twin `B_+ = +iU`, `B_- = -B_+` with `+0.0` canonicalization).

- **Host lock**: public `Qwen/Qwen2.5-0.5B-Instruct`, pinned revision `7ae557604adf67be50417f59c2c2f167def9a775`, `model.safetensors` SHA-256 `fdf756fa7fcbe7404d5c60e26bff1a0c8b8aa1f72ced49e7dd0210fe288fb7fe` (`988,097,824 B`), CPU FP32, `weights_byte_unchanged = true` (`param_fingerprint` identical before & after; runner upgraded to full-tensor byte-by-byte SHA-256 `full_tensor_raw_bytes_sha256` across all sorted parameters and buffers, with `prefill_mode = "isolated_per_query"`).
- **Frontend lock**: public `research/stage14_open_signal/iq_frontend.py::ReversibleIQFrontend(hidden_size=896, beta_init=0.015250, learn_beta=False, seed=14001)`, `92` signal tokens/page, `max_isometry_error = 1.37e-6`.
- **Full receipt**: [`results/c5_first_round_0p5b_blind.json`](results/c5_first_round_0p5b_blind.json) (`wall_seconds = 1589.08`, `0 CU`, `0` training steps).

| Gate / Arm | Metric (Independent `n = 32` Roots, `128` Queries/Arm) | Result |
|---|---|---|
| **Gate 0a · Text Direct Physical Relation** | Strict free roots / legal / paired directional logit delta | **`32/32`** (`128/128` legal & correct, `pred_A=64, pred_B=64`, delta median `+5.51`, `64/64` positive) |
| **Gate 0b · Text Numeric `Im(<A, B>)`** | Strict free roots / query correct / paired directional logit delta | **`0/32`** (`65/128` correct, `128/128` legal, `1/64` paired both-correct, delta median `+0.953`, `55/64` positive) |
| **Gate 0c · Text Uninformative Bias** | Strict free roots / predictions | **`0/32`** (`128/128` legal, `pred_A=128, pred_B=0`, delta `0.0`) |
| **Gate 1 · Raw I/Q & Byte-Exact Power** | Raw witness / global rotation / window perturb / `power_only` exact host input bytes & identical outputs | Raw **`32/32`**, rotation **`32/32`**, window perturb **`32/32`**, `power_only` frontend bytes **`32/32`** (`max_abs_diff = 0.0`), full host input bytes **`64/64`** (ZS) & **`64/64`** (ICL), host outputs identical **`64/64`** (ZS) & **`64/64`** (ICL) |
| **Gate 2 · Projected Inverse & Layer Clues** | Analytical inverse directly on `[32, 92, 896]` embeddings / prelocked layers `{0, 6, 12, 18, 23}` L2 diff (read-only, zero probe training) | Inverse witness **`32/32`** (`min Im margin = 484.12`, `power_only` inverse all zero); median L2 diff: `L0 = 0.00172`, `L6 = 0.02632`, `L12 = 0.02774`, `L18 = 0.08095`, `L23 = 1.55437` (`0.533%` rel), while `power_only = 0.0` at every layer |
| **Gate 3 · Primary Zero-Shot `full` I/Q** (`200` tokens) | Strict free roots (forced diag) / legal / paired twin disagreements / directional logit delta | **`0/32`** (`0/32` forced), `128/128` legal (`pred_B=128`), `0/64` disagreements, logit delta mean `+0.00031` (`33/64` positive — noise floor) |
| **Gate 3 · Control Zero-Shot `power_only`** (`200` tokens) | Strict free roots / host input bytes exact / outputs identical | **`0/32`** (`64/64` exact bytes, `64/64` identical outputs, delta `0.0`) |
| **Gate 3 · Separate 2-Shot Continuous ICL `full` I/Q** (`582` tokens) | Strict free roots (forced diag) / legal / paired twin disagreements / directional logit delta | **`0/32`** (`0/32` forced), `128/128` legal (`pred_A=64, pred_B=64` echoing last demo label), `0/64` disagreements, logit delta mean `-0.00521` (`28/64` positive) |
| **Gate 3 · Separate 2-Shot Continuous ICL `power_only`** (`582` tokens) | Strict free roots / host input bytes exact / outputs identical | **`0/32`** (`64/64` exact bytes, `64/64` identical outputs, delta `0.0`) |

- **Locked Binomial Contract Verdict (`p = 0.80, n = 32`, pass `≥ 30`, fail `≤ 21`)**: **`UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE`** *(rectified from round-1 `761f2c2e`'s `GO_TO_4B_DIAGNOSTIC_RECOMMENDED`, which omitted `text_numeric_ok` gating even though Gate 0b scored `0/32`; all measured round-1 observations are preserved untouched in `results/c5_first_round_0p5b_blind.json`)*.
- **Diagnostic Diagnosis**: The public `ReversibleIQFrontend` is exonerated (`32/32` analytical inverse directly on host-entering embeddings, `layer_23` non-collision L2 diff `1.554` vs `0.0` on `power_only`). Meanwhile, frozen unaligned `Qwen2.5-0.5B-Instruct` passes the direct text control (`32/32`) yet exhibits zero directional phase readout on continuous embeddings (both zero-shot `33/64` and 2-shot ICL `28/64`) and also fails plain-text numeric `Im > 0` sign mapping (`0/32` strict roots despite `55/64` positive logit nudge).
- **Runner Hardening (`c5_blind/c5_host_runner.py`, 4 Fixes)**:
  1. **Gate 0a/0c Prompt Independence**: Removed `gate0a_cache` and `gate0c_cache`; Gate 0a builds `128` root-specific independent prompts (`32` roots × `2` signs × `2` option orders) via deterministic per-root phrasing/metadata seeded by `root_index`, and Gate 0c evaluates every query independently without cross-root caching.
  2. **Full-Tensor Byte-by-Byte Weight-Freeze Proof**: Upgraded `_param_fingerprint(model)` to SHA-256 over all sorted `named_parameters()` and `named_buffers()` using raw CPU contiguous `uint8` bytes (`reshape(-1).view(torch.uint8)`), tagged `fingerprint_mode = "full_tensor_raw_bytes_sha256"`.
  3. **Dynamic Binomial Thresholds & `text_numeric_ok` Gating**: Added `compute_binomial_thresholds(n, p=0.80)` (`n=32 -> (30, 21)`, `n=64 -> (57, 45)`, safe `n+1 / -1` fallback for small `n`) and wired `text_numeric_ok` (`gate0b >= k_pass`) into `evaluate_contract_decision`, emitting `UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE` when `not text_numeric_ok` and `primary_k <= k_fail`.
  4. **Accurate Prefill Accounting**: Explicitly records `prefill_mode = "isolated_per_query"` in both `host_lock` and `frontend_lock` (each query performs an independent fresh prefill + greedy decode).

---

## 2. Item 2 — Controlled Same-Input 8 dB Soft-Symbol Comparison (`track_c/same_input_8db_comparison.py`)

Eliminates the cross-input confound between prior Track A (`3/8` at 8 dB) and Exam 1 (`18/18`) by feeding the **exact byte-identical soft-symbol batch** (verified by shared SHA-256 digest, `n = 32` independent Edit-2 QPSK roots, `192` symbols, `384` positives + `192` Edit-2 near-foils + `192` IID foils per panel) into four comparators. Full receipt: [`results/same_input_8db_comparison.json`](results/same_input_8db_comparison.json).

| Panel (`n = 32` Roots, Identical Soft Symbols) | `mean_mse_c4` (Non-Bayes) | `top2_sparse_mse_c4` (Non-Bayes) | `hard_hamming_c4` (Non-Bayes) | `coherent_c4_likelihood` (Bayes) |
|---|---|---|---|---|
| **Panel A** · `8 dB` sample SNR, `sps=4` (`14.02 dB` sym SNR, gain `1.0`) | `13/32` strict · AUROC `0.9856` · `81.3%` near-rej@99% | `28/32` strict · **AUROC `1.0000`** · `100%` near-rej@99% | **`32/32` strict · AUROC `1.0000`** · `100%` near-rej@99% | **`32/32` strict · AUROC `1.0000`** · `100%` near-rej@99% |
| **Panel B** · `8 dB` sample SNR, `sps=4`, gain `0.13 vs 0.21` + RMSNorm | `10/32` strict · AUROC `0.9898` · `75.5%` near-rej@99% | `28/32` strict · **AUROC `1.0000`** · `100%` near-rej@99% | **`32/32` strict · AUROC `1.0000`** · `100%` near-rej@99% | **`32/32` strict · AUROC `1.0000`** · `100%` near-rej@99% |
| **Panel C** · **True `8 dB` symbol SNR**, `sps=1` (4× noise var) | `0/32` strict · AUROC `0.7230` · `27.1%` near-rej@95% | `0/32` strict · AUROC `0.8751` · `65.6%` near-rej@95% | `0/32` strict · AUROC `0.7080` · `17.7%` near-rej@95% | `0/32` strict · **AUROC `0.9891`** · **`95.3%` near-rej@95%** |

- **Scientific Conclusion**: At `8 dB` sample SNR (`sps=4`, `14.02 dB` symbol SNR), **one cannot claim "only a Bayesian receiver solves Edit-2"** — non-Bayesian Hard QPSK Hamming (`32/32`, AUROC `1.0`) and Top-2 Sparse MSE (AUROC `1.0`, zero overlap) solve the identical inputs; `mean_mse_c4` degraded (`10–13/32`) purely from `2/192` global averaging dilution. Coherent C4 soft likelihood genuinely pulls ahead only when per-symbol SNR drops to true `8 dB` (`sps=1`, Panel C: AUROC `0.9891` vs `0.8751` Top-2 MSE and `0.7080` Hard Hamming).

---

## 3. Item 3 — LV5 Strict Bit-Sealed `2-bit` vs `2-bit+1` vs `3-bit` & Replay Control (`track_c/lv5_sealed_bench.py`)

Enforces cryptographic Phase-1 sealing (`SealedBitState` integer code `[0..3]` or `[0..7]` with SHA-256 commit **before** Phase-2 capture opens), quarantining prior soft-MRC combining as a non-2-bit external soft-archive reference (`12,000` trials/regime, `p_old = 0.10`, `all_checks_passed = true`). Full receipt: [`results/lv5_sealed_bench.json`](results/lv5_sealed_bench.json).

| Regime (`p_old = 0.10`, `12,000` trials) | Strict `2-bit` (`R=0`) | Strict `2-bit + 1` Fresh (`R=1`) | Strict `3-bit` (`R=0`) | Replay / Audit Contrast |
|---|---|---|---|---|
| **`q = 0.02`** (fresh cleaner than old) | `J = 0.3991` (≤ `0.50`) | **`J = 0.7983`** (exact `0.7938`, **beats 3-bit**) | `J = 0.7288` (exact `0.729`) | Same-coord strict 2-bit fresh `coord_a = 0.9793` vs old replay `0.9003` (`+0.0790`, zero soft archive) |
| **`q = 0.10`** (canonical equal SNR) | `J = 0.4043` | **`J = 0.7285`** (exact `729/1000 = 0.7290`, `+0.3242` over 2-bit `R=0`) | `J = 0.7282` | Matches 3-bit at equal SNR; soft-MRC quarantined (`strict_bit_compliant = false`) |
| **`q = 0.25`** (fresh noisier than old) | `J = 0.4022` | `J = 0.6005` (exact `0.6075`) | **`J = 0.7347`** | Strict 3-bit beats noisy late read (`+0.1342`) |
| **`q = 0.495`** (post-cutoff `> 89/180`) | `J = 0.4041` | **`J = 0.4123`** (`M = 0.6783`) | `J = 0.7273` | Post-cutoff marginal-optimal collapses to **`J = 0.0000`** (`M = 0.6777`) |
| **`q = 0.10`, common-mode `ρ = 0.95`** | `J = 0.4127` | `J = 0.7549` (independent TX) | `J = 0.7993` | Unsealed old-tape smuggle yields `J = 0.7993` (`+0.0443` divergence from genuine fresh TX) |

---

## 4. Track C Core Suite & Reduced Track A Baseline (`track_c/`, `track_a/`)

- **Track C (`results/track_c_summary.json`)**: Exam 1 independent C4 witness `18/18` roots (`324/324` core, `min |log BF| = 19.47`, `learned_host_evaluated = false`); Exam 2 analytical reference `24/24` roots updated to **exact bitwise quadrature swap (`* +1j` / `* -1j`, `+0.0` canonicalized, `np.array_equal`)** with `24/24` exact `power_only` collisions; LV5 bridge `6/6` exact rational anchors (`q* = 89/180`, with `same_coord_a_mrc_*` explicitly noted as external soft-archive reference only).
- **Reduced Track A (`results/track_a_summary.json`)**: Zero-training 4-arm nested calibration (`6/6` regimes), 192-symbol upstream soft-feature audit (`20 dB`: Arm D `8/8` vs A/B/C `0/8`; `8 dB`: Arm D `3/8` due to global mean dilution, now cleanly paired with Item 2), frozen private checkpoint read-only gate (`BLOCKED_NO_PRIVATE_CHECKPOINT`), 3-stage host decoupler, and 5 autograd/algebraic obstruction checks (`max_grad_res = 1.49e-8`).

---

## 5. Offline Reproduction & Verification

Run from the repository root (CPU-only, zero GPU, deterministic):

```bash
python -B research/stage15_track_ca/c5_blind/c5_host_runner.py --n-roots 32 --snr-db 10.0 --threads 8 --out research/stage15_track_ca/results/c5_first_round_0p5b_blind.json
python -B research/stage15_track_ca/track_c/same_input_8db_comparison.py --n-roots 32 --out research/stage15_track_ca/results/same_input_8db_comparison.json
python -B research/stage15_track_ca/track_c/lv5_sealed_bench.py --n-trials 12000 --out research/stage15_track_ca/results/lv5_sealed_bench.json
python -B research/stage15_track_ca/track_c/run_track_c_suite.py --lv5-trials 12000 --out research/stage15_track_ca/results/track_c_summary.json
python -B research/stage15_track_ca/track_a/run_track_a_suite.py --roots-per-snr 8 --out research/stage15_track_ca/results/track_a_summary.json
python -B -m unittest discover -s research/stage15_track_ca/tests -p "test_*.py" -v
python -B -m unittest discover -s scripts/ci -p "test_*.py" -v
python -B scripts/ci/verify_manifests_and_hygiene.py
```

---

## 6. Strict Scope Boundaries

- Zero new model training, zero GPU usage (`0 CU`), zero opening of sealed holdout splits, and zero modifications to immutable historical directories (`research/stage8_*`–`research/stage14_open_signal`, `.github/workflows`).
- Controlled baseband simulations and calibration fixtures are **not** measured field RF reliability, hardware SDR joule measurements, or replays of unretained private V42–V50 weight snapshots. The rectified round-1 verdict is `UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE`; `GO_TO_4B_DIAGNOSTIC_RECOMMENDED` (when `text_numeric_ok` passes) is a diagnostic recommendation only, not automatic launch authorization.
