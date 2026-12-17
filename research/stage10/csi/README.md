# Stage 10 Step 1A: Intel 5300 Wi-Fi CSI Safe Update & Dual-Endpoint Evaluation

This directory implements the Stage 10 Step 1A protocol on the pinned public Intel 5300 802.11n CSI capture (`log.all_csi.6.7.6`, commit `08ea7cc082c2eb903c0a6fecb0af92d545734673`, SHA-256 `a0f9b73e7532d10a87113f2d276572925ef6070da200742d2a9c61355ccd0e88`, 11,455 bytes, 29 frames, sequence numbers `72..100`, RX antenna A, TX stream 0) and the frozen 85K pretrained ternary sorting GPT (`gpt-nano-sort-model.json`, commit `9da93742382f1bf36c020c38a1ace454e82c4490`, SHA-256 `a38d5f450e0c808305973c587cdd389ca4de92bbf60fa6a4482bf9a03f0a6051`).

A **single shared causal complex predictor** ([predictor.py](predictor.py)) generates per-packet complex predictions consumed bit-identically (verified by SHA-256 across all 85 evaluated `(domain, K, arm)` tensors) by **both** Endpoint 1 (complex relative L2) and Endpoint 2 (frozen 85K pretrained sorting GPT) inside [eval_dual.py](eval_dual.py).

## 1. Frozen Protocol & Pre-Registered Parameters (Zero Test-Set Tuning)

- **Write packets** (one per transmit-stream mode): `72` (1 stream, 9 test packets `73..81`), `82` (2 streams, 8 test packets `83..90`), `91` (3 streams, 9 test packets `92..100`) — 26 test packets total.
- **Frozen zero-based anchor sequence**: `ANCHORS = (15, 4, 25, 9)`, disclosing $A_K = \mathrm{ANCHORS}[:K]$ for $K \in \{1, 2, 3, 4\}$.
- **Scoring domains**:
  - **Primary cross-$K$ common blind domain**: $E_{\mathrm{COMMON}} = \{0,\dots,29\} \setminus A_4$ (26 common blind bins per packet, 676 held-out bin values, 676 balanced 6-bin GPT panels with seed `62048`, reused identically across all $K=1..4$).
  - **Full unseen per $K$**: $U_K = \{0,\dots,29\} \setminus A_K$ (29, 28, 27, 26 bins; $U_4 = E_{\mathrm{COMMON}}$).
  - **Legacy $K=1$ replay**: exact `330c452` reproduction on $U_1$ (29 bins, 754 6-bin GPT panels, seed `62048`).
- **Identifiability ($K=1$ vs $K \ge 2$)**:
  - At $K=1$, $W_{15} \neq 0 \implies \mathrm{span}_{\mathbb{C}}(W_{15}) = \mathbb{C}^1$, so the orthogonal residual $Q = \|y - c_0 x\|_2^2 \equiv 0$ identically (`shape_identifiability = "UNIDENTIFIABLE"`, 0 visible orthogonal complex dims vs 29 unseen).
  - At $K \ge 2$, $Q$ exposes $K-1$ visible orthogonal complex residual dimensions (`shape_identifiability = "IDENTIFIABLE_PARTIAL"`), while whole-band collinear gain/phase jumps ($C = c_* W$) still satisfy $Q=0$.
- **Pre-registered physical/hardware parameters** (fixed strictly from hardware & RF SNR first principles; zero tuning on the 26 test packets):
  - Identity whitening $S_{A_K} = I_{A_K}$ in Intel internal signed-8-bit I/Q units.
  - Signed 8-bit I/Q quantization floor: $\sigma_q^2 = 0.5$ per complex bin ($\pm 0.5$ per I/Q axis).
  - Safe cone: $s = \|W_{A_K}\|_2 > s_{\min}(K) = B_{\mathrm{mis}}/R = 4\sqrt{K}$ ($B_{\mathrm{mis}} = \sqrt{K}$ LSB, $R = 0.25$ / 12 dB anchor SNR).
  - Ridge estimate: $c_\lambda = (x^* y + \lambda \mu) / (s^2 + \lambda)$ with neutral prior $\mu = 0$ and scale-equivariant noise-to-prior ratio $\lambda = B_A^2 / K$ (unit prior gain variance $\tau_c^2 = 1$).
  - Causal perturbation budget for a pre-registered dimensionless fractional distortion prior $\delta$:
    $$B_A(\delta) = \sqrt{\delta^2 \|y\|_2^2 + \tfrac{1}{2} K}, \qquad B_E(\delta) = \sqrt{|E|\left(\delta^2 \frac{\|y\|_2^2}{K} + \tfrac{1}{2}\right)}.$$
  - **Epistemological arm separation**:
    1. `CERTIFIED_STRICT_NO_BE` (`safe_no_external_BE_flat`, `safe_no_external_BE_anchor_interp`): because the Intel 5300 capture supplies no independent external $B_E$ certificate, sets $B_E = +\infty \implies \hat\alpha_{\mathrm{safe}} = 0$ (100% fallback, guaranteed 0 negative transfer).
    2. `CERTIFIED_PHYSICS_BUDGET_PRIMARY` (`u5_safe_flat`, `u5_safe_anchor_interp`): locked primary prior $\delta = 0.25$ (~12 dB coherence SNR, matching $R = 0.25$), exact U5 Theorem 3 relative-to-fallback safe shrinkage:
       $$p = c_\lambda W_E,\quad d = \|p - b_E\|_2,\quad D = B_E + \|W_E\|_2\left(|c_\lambda - c_0| + \frac{\sqrt{B_A^2 - Q}}{s}\right),\quad \hat\alpha_{\mathrm{safe}} = \left(1 - \frac{D}{d}\right)_+.$$
       Also includes `u5_safe_flat_ls` ($\lambda = 0$ ablation at $\delta = 0.25$).
    3. `CERTIFIED_SENSITIVITY_GRID`: declared prior sensitivity grid $\delta \in \{0.10, 0.50, 0.75\}$ complementing $\delta = 0.25$.
    4. `OBSERVATIONAL_UNCERTIFIED` (`obs_empirical_shrink_flat`, `obs_empirical_shrink_anchor_interp`): zero-hyperparameter causal empirical-residual shrinkage ($\hat\sigma_\perp^2 = \max(Q/(K-1), 0.5)$ for $K \ge 2$; forced fallback at $K=1$ since $K-1 = 0$). Explicitly carries no Theorem 3 external certificate.

## 2. Legacy `K=1` (`330c452`) Exact Parity Replay ($U_1$, 29 bins, 754 GPT panels)

| Arm | L2 Mode 1 | L2 Mode 2 | L2 Mode 3 | L2 All | GPT Unsorted | GPT Rank | GPT Full 6-Panel | Mismatches vs Exact Sort |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `old_weights` | 1.2962 | 1.5180 | 1.6446 | 1.5866 | 55.44% | 71.00% | 174/754 (23.08%) | 0 |
| `unregularized_ls_AK` (`late_one_bin`) | 0.4690 | 0.9660 | 1.3807 | 1.2321 | 62.86% | 67.84% | 142/754 (18.83%) | 0 |
| `flat_from_late` | 1.2944 | 1.0821 | 1.1236 | 1.1286 | 41.38% | 41.38% | 10/754 (1.33%) | 0 |
| `zero` (`erased`) | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 45.76% | 45.76% | 22/754 (2.92%) | 0 |
| `halfband_rotated_plus_late` | 0.8283 | 1.2870 | 1.1704 | 1.1770 | 43.77% | 62.91% | 58/754 (7.69%) | 0 |
| `safe_no_external_BE_flat` (`CERTIFIED_STRICT_NO_BE`) | 1.2944 | 1.0821 | 1.1236 | 1.1286 | 41.38% | 41.38% | 10/754 (1.33%) | 0 |
| `u5_safe_flat` ($\delta=0.25$, `K=1 UNIDENTIFIABLE`) | 0.6831 | 0.8968 | 0.9704 | 0.9311 | 46.15% | 50.04% | 40/754 (5.31%) | 0 |

Every legacy baseline reproduces `research/observation_to_operator/real_replay/csi_results.json` to `< 1e-12` and `csi_gpt_results.json` bit-for-bit.

## 3. Primary Cross-$K$ Common Blind Domain `E_COMMON` (26 bins, 676 GPT panels)

Both endpoints consume the exact same complex prediction array per `(K, arm)`. `NT` denotes packets with squared error strictly worse than the arm's declared fallback (`flat_from_late`, or `anchor_interp_from_late` for `*_anchor_interp` arms). `FB` denotes fallback count (`alpha_safe == 0`). `Thm3 Viol` is **0** across every certified arm and every $K$.

### $K = 1$, $A_1 = (15)$ — `UNIDENTIFIABLE` ($Q \equiv 0$, 0 orthogonal residual dims)

| Arm | Class | L2 M1 | L2 M2 | L2 M3 | L2 All | NT | FB (Rate) | Assump Sat | GPT Unsort | GPT Rank | GPT Full (/676) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `old_weights` | `BASELINE` | 1.2969 | 1.5129 | 1.6063 | 1.5593 | 20/26 | 0 (0.0%) | — | 55.62% | 69.60% | 168 (24.85%) |
| `unregularized_ls_AK` | `BASELINE` | 0.4652 | 0.9420 | 1.3559 | 1.2086 | 11/26 | 0 (0.0%) | — | 63.61% | 67.33% | 129 (19.08%) |
| `flat_from_late` | `BASELINE_FALLBACK` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | 0/26 | 26 (100.0%) | — | 42.31% | 42.31% | 24 (3.55%) |
| `anchor_interp_from_late` | `BASELINE_FALLBACK` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | 0/26 | 26 (100.0%) | — | 42.31% | 42.31% | 24 (3.55%) |
| `anchor_mean_AK` | `BASELINE` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | 0/26 | 0 (0.0%) | — | 42.31% | 42.31% | 24 (3.55%) |
| `zero` | `BASELINE` | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 4/26 | 0 (0.0%) | — | 46.30% | 46.30% | 28 (4.14%) |
| `halfband_rotated_plus_late` | `BASELINE_CONTROL` | 0.8459 | 1.2692 | 1.1765 | 1.1776 | 14/26 | 0 (0.0%) | — | 44.82% | 64.50% | 80 (11.83%) |
| `safe_no_external_BE_flat` | `CERTIFIED_STRICT_NO_BE` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | **0/26** | 26 (100.0%) | 26/26 | 42.31% | 42.31% | 24 (3.55%) |
| `u5_safe_flat` ($\delta=0.25$) | `CERTIFIED_PRIMARY` | 0.6830 | 0.8756 | 0.9544 | 0.9150 | **7/26** | 0 (0.0%) | 6/26 | 46.75% | 49.80% | 33 (4.88%) |
| `u5_safe_flat_ls` ($\lambda=0$) | `CERTIFIED_ABLATION` | 0.6089 | 0.8695 | 1.0283 | 0.9609 | 9/26 | 0 (0.0%) | 6/26 | 50.59% | 52.44% | 42 (6.21%) |
| `obs_empirical_shrink_flat` | `OBSERVATIONAL_UNCERTIFIED` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | 0/26 | 26 (100.0%) | — | 42.31% | 42.31% | 24 (3.55%) |

### $K = 2$, $A_2 = (15, 4)$ — `IDENTIFIABLE_PARTIAL` (1 orthogonal residual complex dim)

| Arm | Class | L2 M1 | L2 M2 | L2 M3 | L2 All | NT | FB (Rate) | Assump Sat | GPT Unsort | GPT Rank | GPT Full (/676) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `old_weights` | `BASELINE` | 1.2969 | 1.5129 | 1.6063 | 1.5593 | 20/26 | 0 (0.0%) | — | 55.62% | 69.60% | 168 (24.85%) |
| `unregularized_ls_AK` | `BASELINE` | 0.4802 | 0.9192 | 1.1788 | 1.0743 | 8/26 | 0 (0.0%) | — | 59.17% | 63.54% | 117 (17.31%) |
| `flat_from_late` | `BASELINE_FALLBACK` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | 0/26 | 26 (100.0%) | — | 42.31% | 42.31% | 24 (3.55%) |
| `anchor_interp_from_late` | `BASELINE_FALLBACK` | 1.3487 | 1.0720 | 1.0204 | 1.0646 | 0/26 | 26 (100.0%) | — | 45.71% | 53.75% | 28 (4.14%) |
| `anchor_mean_AK` | `BASELINE` | 1.0906 | 1.0238 | 1.0618 | 1.0546 | 5/26 | 0 (0.0%) | — | 42.46% | 42.46% | 19 (2.81%) |
| `safe_no_external_BE_flat` | `CERTIFIED_STRICT_NO_BE` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | **0/26** | 26 (100.0%) | 26/26 | 42.31% | 42.31% | 24 (3.55%) |
| `u5_safe_flat` ($\delta=0.25$) | `CERTIFIED_PRIMARY` | 0.8704 | 0.9467 | 1.0314 | **0.9978** | **0/26** | 18 (69.2%) | 6/26 | 44.38% | 44.18% | 25 (3.70%) |
| `u5_safe_anchor_interp` ($\delta=0.25$) | `CERTIFIED_PRIMARY` | 0.9145 | 0.9781 | 0.9407 | **0.9483** | **0/26** | 18 (69.2%) | 6/26 | 45.86% | 51.50% | 22 (3.25%) |
| `u5_safe_flat_ls` ($\lambda=0$) | `CERTIFIED_ABLATION` | 0.8479 | 0.9444 | 1.0287 | 0.9938 | **0/26** | 18 (69.2%) | 6/26 | 45.56% | 45.44% | 26 (3.85%) |
| `obs_empirical_shrink_flat` | `OBSERVATIONAL_UNCERTIFIED` | 0.7021 | 0.9386 | 0.9976 | 0.9615 | 1/26 | 14 (53.8%) | 18/26 | 49.56% | 49.41% | 39 (5.77%) |
| `obs_empirical_shrink_anchor_interp` | `OBSERVATIONAL_UNCERTIFIED` | 0.7226 | 0.9695 | 0.9207 | 0.9188 | 1/26 | 14 (53.8%) | 18/26 | 48.67% | 53.60% | 27 (3.99%) |

### $K = 3$, $A_3 = (15, 4, 25)$ — `IDENTIFIABLE_PARTIAL` (2 orthogonal residual complex dims)

| Arm | Class | L2 M1 | L2 M2 | L2 M3 | L2 All | NT | FB (Rate) | Assump Sat | GPT Unsort | GPT Rank | GPT Full (/676) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `unregularized_ls_AK` | `BASELINE` | 0.4032 | 0.9083 | 0.7907 | 0.7987 | 5/26 | 0 (0.0%) | — | 63.31% | 63.98% | 111 (16.42%) |
| `flat_from_late` | `BASELINE_FALLBACK` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | 0/26 | 26 (100.0%) | — | 42.31% | 42.31% | 24 (3.55%) |
| `anchor_interp_from_late` | `BASELINE_FALLBACK` | 1.3852 | 1.0020 | 1.0340 | 1.0598 | 0/26 | 26 (100.0%) | — | 45.27% | 57.91% | 38 (5.62%) |
| `anchor_mean_AK` | `BASELINE` | 1.0949 | 0.9922 | 1.0889 | 1.0655 | 6/26 | 0 (0.0%) | — | 42.90% | 42.90% | 21 (3.11%) |
| `safe_no_external_BE_flat` | `CERTIFIED_STRICT_NO_BE` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | **0/26** | 26 (100.0%) | 26/26 | 42.31% | 42.31% | 24 (3.55%) |
| `u5_safe_flat` ($\delta=0.25$) | `CERTIFIED_PRIMARY` | 0.8540 | 0.9494 | 1.0383 | **1.0020** | **0/26** | 18 (69.2%) | 7/26 | 44.97% | 44.65% | 30 (4.44%) |
| `u5_safe_anchor_interp` ($\delta=0.25$) | `CERTIFIED_PRIMARY` | 0.9150 | 0.9431 | 0.9354 | **0.9357** | **0/26** | 18 (69.2%) | 7/26 | 46.75% | 55.15% | 34 (5.03%) |
| `u5_safe_flat_ls` ($\lambda=0$) | `CERTIFIED_ABLATION` | 0.8395 | 0.9479 | 1.0354 | 0.9986 | **0/26** | 18 (69.2%) | 7/26 | 46.30% | 45.86% | 34 (5.03%) |
| `obs_empirical_shrink_flat` | `OBSERVATIONAL_UNCERTIFIED` | 0.7854 | 0.9487 | 0.9506 | 0.9375 | 0/26 | 16 (61.5%) | 20/26 | 51.92% | 52.00% | 47 (6.95%) |
| `obs_empirical_shrink_anchor_interp` | `OBSERVATIONAL_UNCERTIFIED` | 0.8445 | 0.9424 | 0.8780 | 0.8922 | 0/26 | 15 (57.7%) | 20/26 | 49.56% | 57.27% | 39 (5.77%) |

### $K = 4$, $A_4 = (15, 4, 25, 9)$ — `IDENTIFIABLE_PARTIAL` (3 orthogonal residual complex dims; $U_4 = E_{\mathrm{COMMON}}$)

| Arm | Class | L2 M1 | L2 M2 | L2 M3 | L2 All | NT | FB (Rate) | Assump Sat | GPT Unsort | GPT Rank | GPT Full (/676) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `old_weights` | `BASELINE` | 1.2969 | 1.5129 | 1.6063 | 1.5593 | 20/26 | 0 (0.0%) | — | 55.62% | 69.60% | 168 (24.85%) |
| `unregularized_ls_AK` | `BASELINE` | 0.4108 | 0.9012 | 0.7773 | 0.7882 | 5/26 | 0 (0.0%) | — | 63.02% | 63.56% | 108 (15.98%) |
| `flat_from_late` | `BASELINE_FALLBACK` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | 0/26 | 26 (100.0%) | — | 42.31% | 42.31% | 24 (3.55%) |
| `anchor_interp_from_late` | `BASELINE_FALLBACK` | 1.4039 | 0.9753 | 0.9391 | 0.9950 | 0/26 | 26 (100.0%) | — | 44.97% | 56.63% | 32 (4.73%) |
| `anchor_mean_AK` | `BASELINE` | 1.1215 | 0.9534 | 0.9952 | 0.9959 | 3/26 | 0 (0.0%) | — | 46.30% | 46.30% | 28 (4.14%) |
| `zero` | `BASELINE` | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 4/26 | 0 (0.0%) | — | 46.30% | 46.30% | 28 (4.14%) |
| `halfband_rotated_plus_late` | `BASELINE_CONTROL` | 0.6657 | 0.9897 | 0.9245 | 0.9233 | 5/26 | 0 (0.0%) | — | 48.67% | 58.80% | 70 (10.36%) |
| `safe_no_external_BE_flat` | `CERTIFIED_STRICT_NO_BE` | 1.2466 | 1.0464 | 1.1081 | 1.1050 | **0/26** | 26 (100.0%) | 26/26 | 42.31% | 42.31% | 24 (3.55%) |
| `safe_no_external_BE_anchor_interp` | `CERTIFIED_STRICT_NO_BE` | 1.4039 | 0.9753 | 0.9391 | 0.9950 | **0/26** | 26 (100.0%) | 26/26 | 44.97% | 56.63% | 32 (4.73%) |
| `u5_safe_flat` ($\delta=0.25$) | `CERTIFIED_PRIMARY` | 0.8542 | 0.9442 | 1.0311 | **0.9958** | **0/26** | 18 (69.2%) | 7/26 | 45.41% | 45.09% | 28 (4.14%) |
| `u5_safe_anchor_interp` ($\delta=0.25$) | `CERTIFIED_PRIMARY` | 0.9197 | 0.9029 | 0.8572 | **0.8744** | **0/26** | 18 (69.2%) | 7/26 | 46.89% | 54.17% | 32 (4.73%) |
| `u5_safe_flat_ls` ($\lambda=0$) | `CERTIFIED_ABLATION` | 0.8432 | 0.9433 | 1.0292 | 0.9935 | **0/26** | 18 (69.2%) | 7/26 | 46.30% | 45.98% | 34 (5.03%) |
| `obs_empirical_shrink_flat` | `OBSERVATIONAL_UNCERTIFIED` | 0.7058 | 0.9482 | 0.9779 | 0.9506 | 0/26 | 15 (57.7%) | 17/26 | 50.59% | 50.30% | 41 (6.07%) |
| `obs_empirical_shrink_anchor_interp` | `OBSERVATIONAL_UNCERTIFIED` | 0.7286 | 0.9077 | 0.8407 | 0.8498 | 0/26 | 15 (57.7%) | 17/26 | 50.74% | 56.41% | 34 (5.03%) |

## 4. Pre-Registered Prior Sensitivity Grid on `E_COMMON` (`u5_safe_flat`, $\delta \in \{0.10, 0.25, 0.50, 0.75\}$)

| $K$ | $\delta=0.10$ (L2 / NT / FB) | $\delta=0.25$ primary (L2 / NT / FB) | $\delta=0.50$ (L2 / NT / FB) | $\delta=0.75$ (L2 / NT / FB) | `no_external_BE` (L2 / NT / FB) |
|---:|---|---|---|---|---|
| 1 (`UNIDENTIFIABLE`) | 1.0598 / 11 / 0 | 0.9150 / 7 / 0 | 1.1004 / 5 / 14 | 1.1050 / 0 / 26 | 1.1050 / 0 / 26 |
| 2 (`PARTIAL`) | 1.0865 / **0** / 23 | **0.9978 / 0 / 18** | 1.0406 / **0** / 14 | 1.1050 / **0** / 26 | 1.1050 / **0** / 26 |
| 3 (`PARTIAL`) | 1.0865 / **0** / 23 | **1.0020 / 0 / 18** | 1.0553 / **0** / 17 | 1.1014 / **0** / 25 | 1.1050 / **0** / 26 |
| 4 (`PARTIAL`) | 1.0865 / **0** / 23 | **0.9958 / 0 / 18** | 1.0572 / **0** / 16 | 1.1050 / **0** / 26 | 1.1050 / **0** / 26 |

Full unseen domain $U_K$ ($|U_K| = 29, 28, 27, 26$) exhibits the identical pattern: `u5_safe_flat` achieves `0/26` negative transfer for all $K \in \{2, 3, 4\}$ (`L2 = 1.0053, 1.0191, 0.9958` vs `flat_from_late = 1.1195, 1.1261, 1.1050`), and `u5_safe_anchor_interp` achieves `0/26` negative transfer for all $K \in \{2, 3, 4\}$ (`L2 = 0.9540, 0.9488, 0.8744` vs `anchor_interp_from_late = 1.0756, 1.0751, 0.9950`).

## 5. Theorem 4 Margin-Preserved Classification ($>\epsilon$) & Ordering ($>2\epsilon$) on `E_COMMON`

Across **every** arm, **every** $K \in \{1..4\}$, and **every** $\epsilon$ regime, empirical soundness checks confirm **0** Theorem 4 classification violations, **0** pairwise ordering violations, and **0** full-panel violations whenever actual complex error is within $\epsilon$.

Representative $K=4$ results on `E_COMMON` (676 blind bins, 10,140 within-panel pairs; $\epsilon = \rho(\tau_{m,2} - \tau_{m,1})$ uses strictly causal mode-first-packet threshold gaps):

| Arm ($K=4$) | Causal Per-Bin $\epsilon_j$: Bin Cov / Acc | Causal Per-Bin $\epsilon_j$: Pair Cov / Strict Acc | $\rho=0.50$: Bin Cov / Acc (Full Acc) | $\rho=0.50$: Pair Cov / Strict Acc | $\rho=1.00$: Pair Cov / Strict Acc |
|---|---|---|---|---|---|
| `old_weights` | 0.0% / n/a | 0.0% / n/a | 46.3% / 66.5% (55.6%) | 66.2% / 69.1% | 34.6% / 70.0% |
| `unregularized_ls_AK` | 0.0% / n/a | 0.0% / n/a | 74.9% / 65.4% (63.0%) | 36.1% / 92.5% | 13.5% / 99.6% |
| `flat_from_late` | 0.0% / n/a | 0.0% / n/a | 69.2% / 44.4% (42.3%) | 0.0% / n/a | 0.0% / n/a |
| `anchor_interp_from_late` | 0.0% / n/a | 0.0% / n/a | 69.2% / 51.3% (45.0%) | 56.6% / 59.9% | 34.6% / 60.8% |
| `u5_safe_flat` | 0.1% / **100.0%** | 0.0% / n/a | 61.5% / 49.8% (45.4%) | 21.5% / 66.1% | 13.9% / 67.0% |
| `u5_safe_anchor_interp` | 0.4% / **100.0%** | 0.2% / **100.0%** | 70.3% / 53.7% (46.9%) | 53.4% / 64.6% | 29.4% / 67.1% |
| `obs_empirical_shrink_flat` | 0.4% / **100.0%** | 0.2% / **100.0%** | 60.9% / 56.1% (50.6%) | 23.8% / 80.1% | 11.7% / 89.9% |
| `obs_empirical_shrink_anchor_interp` | 0.7% / **100.0%** | 0.3% / **100.0%** | 67.8% / 57.9% (50.7%) | 52.4% / 71.2% | 24.9% / 74.9% |

## 6. Honest Scientific Interpretation

1. **$K=1$ Unidentifiability Is Real on Measured Wi-Fi CSI**: Because $Q \equiv 0$ at $K=1$, assuming $\delta=0.25$ without an external $B_E$ guarantee fails to reject shape-drifted packets in Modes 2 & 3 and incurs `7/26` negative transfers (`u5_safe_flat`, `0/26` fallback). When no external $B_E$ certificate exists, strict Theorem 3 enforcement requires `safe_no_external_BE_flat` (`100%` fallback, `0/26` negative transfer).
2. **$K \ge 2$ Orthogonal Residual Gating Eliminates Complex Negative Transfer**: Once $K \ge 2$ exposes $K-1 \ge 1$ orthogonal residual dimensions, `u5_safe_flat` ($\delta=0.25$) rejects all 18 severely drifted packets (69.2% fallback), achieves **0/26 negative transfers** across all $K \in \{2, 3, 4\}$ (and across the entire $\delta \in \{0.10, 0.25, 0.50, 0.75\}$ grid!), and improves complex relative L2 over `flat_from_late` in every transmit mode (overall `1.1050 -> 0.9958` at $K=4$). With the secondary zero-old-weight fallback `anchor_interp_from_late`, `u5_safe_anchor_interp` reaches `0.8744` (`0/26` negative transfer vs `0.9950`). Notice also that unregularized LS at $K=3,4$ lowers pooled L2 (`0.7987, 0.7882`) largely by collapsing $|c_0|$ toward `0.25` under destructive phase cancellation on Mode 3, while still suffering `5/26` negative transfers.
3. **Why Complex L2 and Frozen 85K GPT Sorting Diverge on Modes 2 & 3**: Direct inspection of the Intel 5300 capture shows that Mode 1 is genuinely scalar-coherent (median complex cosine `0.984`, magnitude cosine `0.999`), whereas Modes 2 & 3 exhibit strong subcarrier-dependent phase decoherence (median complex cosine `0.408` and `0.316`) while retaining substantial amplitude-shape correlation (median magnitude cosine `0.828` and `0.830`). Consequently:
   - In **complex L2**, phase decoherence destroys `old_weights` (`1.5593`), making complex shrinkage toward `flat_from_late` (`C[15]`) or `anchor_interp_from_late` strongly protective (`0/26` negative transfer).
   - In **magnitude-only ternary sorting GPT**, `old_weights` is invariant to phase decoherence and retains strong magnitude contrast (`168/676 = 24.85%` full panels, `69.60%` rank accuracy). In contrast, falling back to constant `C[15]` on 18/26 packets collapses all 26 bins to a single constant ternary class (`24/676 = 3.55%` full panels), so `u5_safe_flat` only mildly improves GPT over `flat_from_late` (`24 -> 28/676`, unsorted `42.31% -> 45.41%`) and does **not** beat `old_weights` on full-panel GPT sorting.
   - **Theorem 4 margin certification** makes this boundary explicit: under the causal $\delta = 0.25$ per-bin radius, Mode 1's tightly spaced thresholds ($\tau_2 - \tau_1 = 1.44$ units vs $\sigma_{\mathrm{bin}} \approx 3.3$ units) yield conservative `0.0%–0.7%` certified coverage at $K \ge 2$ — with **100.0% empirical accuracy** on every causally certified bin and pair, and **0** violations anywhere.

## 7. Reproduction & Self-Verification

```sh
OPENBLAS_NUM_THREADS=1 python -B research/stage10/csi/eval_dual.py
OPENBLAS_NUM_THREADS=1 python -B research/stage10/csi/verify.py --check
```

Artifacts emitted in this directory:
- [predictor.py](predictor.py): shared strictly causal complex CSI predictor.
- [eval_dual.py](eval_dual.py): shared-predictor dual-endpoint evaluator & manifest builder.
- [verify.py](verify.py): self-verifying test suite (`zero-lookahead`, Theorems 1–4, `330c452` parity, manifest hashes, Stage 9A immutability, zero-leak hygiene).
- `csi_emit_predictions.json`: strictly causal emitted predictions + causal certificates (zero truth keys).
- `csi_results.json`: full dual-endpoint metrics, per-packet certificates, and Theorem 4 margin analysis.
- `csi_emit_manifest.json`: Stage 10 `stage10.emit.v1` signed manifest validated via `research/stage10/common/contracts.py`.
