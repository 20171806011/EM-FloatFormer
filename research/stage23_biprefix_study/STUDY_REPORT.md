# Stage 23 BiPrefix-GDN & Symplectic Attention Deep-Dive Study

> **Classification Tag:** `STAGE23_SYNTHETIC_MICROBENCH_NOT_STAGE22_CLAIM`
> **Architecture Tag:** `STAGE23_NEW_ARCH` (non-comparable to frozen Stage 20/22 baselines)
> **Schema Version:** `stage23_biprefix_study_v1`
> **Scope & Epistemic Boundary:** Controlled, seeded, single-thread CPU synthetic micro-benchmark (`PyTorch 2.12.1+cpu`, `NumPy 1.26.4`, `torch.set_num_threads(1)`). Does **not** evaluate Stage 22 `Wave-B`, `E1`, `pub128`, `confirm128`, or sealed `blind64`, does **not** invoke GPU/Colab/Lean, and makes **zero** deployment or Stage 22 promotion claims.

## 1. Executive Summary

Under the latest Dot2API #59 rulings (`HOLD_WAVE_B_GPU / HOLD_E1 / HOLD_BLIND`), real-host readouts remain gated on Stage 22 `1A -> 1B-T -> E1` evidence and `RuleHost` separation; the Lean 193 count is a formal proof artifact, not GPU/RF verification. This isolated Stage 23 study examines a purely architectural question on synthetic continuous RF embeddings without a 352-token text-table intermediary:

> *Why do symmetric real dot-product attention (`q^T k`) and causal linear real GDN struggle with phase chirality (`Im(W_c)`) and 2-hop addressing (`ERR_A`), and does `q^T J k` + `BiPrefix-GDN` + 4 learnable pause tokens solve both directly?*

**Concise verdict (mixed, honest outcome):**

1. **Task A (Chirality `Im(W_c)` at `|W_c| = 5/27`) — decisively YES:** On 1-layer probes (zero MLP, zero hidden layers), explicit symplectic skew-bilinear attention `q^T J k` (`J = [[0, -I], [I, 0]] = -J_proto`) achieves **`1.0000 +/- 0.0000`** accuracy, **`1.0000`** conjugation odd-parity flip rate, and **`0.0`** odd-parity logit residual on both CFO-rotated edge-pairs (`12` params) and Haar-`U(3)` raw 3-block QPSK triples (`28` params). Equivariant symmetric dot-product attention (`W_K = W_Q`, `W_x = W_y`) stays at chance (`0.5000` edge-pair with `4.37e-11` paired logit gap; `0.4648` raw-block Haar-`U(3)` with `0.0000` conjugation flip rate). An unconstrained dot-product control (`W_Q != W_K`, `99` params) also reaches `1.0000` by absorbing a skew component into `W_Q^T W_K`, but with `3.5x` more parameters, smaller margin (`29.51` vs `42.90`), and large odd-parity leakage (`22.27` vs `0.0`).
2. **Task B (2-hop Indirect Addressing + Mod-4 Sum under CFO) — NO for the combined 2-layer hybrid at matched 83.6k params; unexpected strength of 2x Real Linear GDN:** At `d_model = 64` (parameter parity within `0.12%`, 3 seeds, `350` steps, factored `(s1, s2, y)` supervision), **2-layer `real_linear_gdn`** decisively outperforms both `std_real_attn` and `biprefix_symplectic_gdn`:
   - `real_linear_gdn` (`83,752` params): **`0.7311 +/- 0.0496`** test acc, **`0.6048`** `1<->3` conjugation flip rate.
   - `std_real_attn` (`83,712` params): **`0.5749 +/- 0.0782`** test acc, **`0.5101`** `1<->3` conjugation flip rate.
   - `biprefix_symplectic_gdn` (`83,612` params): **`0.4017 +/- 0.1089`** test acc, **`0.3548`** `1<->3` conjugation flip rate (despite **highest** mean gradient SNR `0.4596` and nonzero step-1 `alpha` saddle-escape gradients `0.0597–0.1213`).
   Diagnostic ablations pinpoint three concrete causes: (i) removing one delta-rule layer in favor of attention, (ii) sharing `Q/K` projections between symmetric addressing and skew phase extraction without NoPE channel slicing, and (iii) unconditioned GDN state decay (`0.881^4 ~= 0.602`) across 4 post-query pause tokens. Separately, removing factored `(s1, s2)` supervision caused **all three** architectures to stall near chance (`0.236–0.265`).

## 2. Mathematical Analysis & Sign Convention

### 2.1 Canonical Symplectic Matrix `J` vs `stage23_nextgen_proto`

This study adopts the canonical matrix `J = [0, -I; I, 0]` (block rows `[0, -I]` and `[I, 0]`). Relative to [`build_symplectic_j_matrix`](../stage23_nextgen_proto/biprefix_gdn_emff.py) in `research/stage23_nextgen_proto`, which defines `J_proto = [0, I; -I, 0]`, the exact relation is `J = -J_proto` (`relation_to_proto_j_max_abs = 0.0` in FP64).

For real-embedded complex vectors `q = [x_i, y_i]` and `k = [x_j, y_j]` (`z_i = x_i + i y_i`, `z_j = x_j + i y_j`):

$$q^T J k = y_i^T x_j - x_i^T y_j = -\operatorname{Im}(z_i^* z_j) = +\operatorname{Im}(z_j^* z_i)$$

Therefore `-(q^T J k) = Im(z_i^* z_j)` and `q^T J_proto k = +Im(z_i^* z_j)`. All algebraic invariants hold identically in FP64 (`study_results.json`):

| Invariant | Formula | Measured Max Abs Error (FP64) |
| :--- | :--- | :---: |
| Skew-symmetry | `J^T + J = 0` | `0.0` |
| Complex structure | `J^2 + I = 0` | `0.0` |
| Self-annihilation | `q^T J q = 0` | `0.0` |
| Conjugation odd parity | `C^T J C + J = 0`, `C = diag(I, -I)` | `0.0` |
| Prototype sign relation | `J + J_proto = 0` | `0.0` |
| Global `U(1)` CFO invariance | `R(theta)^T J R(theta) = J` | `< 1e-15` (unit test) |

### 2.2 Why Symmetric `q^T k` Fails on `3blk-QPSK` `CURVED(+)` vs `CURVED(-)`

For the 3-block QPSK witness `p0 = [1, 1, 1]`, `p1^+ = [1, +i, 1]`, `p1^- = [1, -i, 1]`, `p2 = [1, -1, 1]`:

- Pairwise Hermitian overlaps: `g_01^(+-) = (2 +- i)/3`, `g_12^(+-) = (2 +- i)/3`, `g_20^(+-) = 1/3`.
- 3-point Bargmann / Wilson loop: `W_c^(+-) = g_01 g_12 g_20 = (3 +- 4i)/27`, with identical magnitude `|W_c| = 5/27 = 0.185185...` and identical real part `Re(W_c) = 3/27 = 1/9`, while `Im(W_c) = +-4/27 = +-0.148148...`.
- On the CFO-rotated edge-pair `(z_1, z_2) = (e^{i theta} g_20^*, e^{i theta} g_01 g_12)`, we have `|z_1^* z_2| = |W_c| = 5/27` exactly. Symmetric dot product gives `Re(z_1^* z_2) = 3/27` for both classes (exact gap `5.55e-17` across 64 CFO angles), whereas `-(q^T J k)` recovers `+-4/27` exactly (max error `5.55e-17`, gap `8/27 = 0.296296`, conjugation odd-parity error `0.0`).
- On raw 3-block triples rotated by Haar-random `U in U(3)`, all pairwise real Gram entries are identical (`paired_real_gram_max_diff <= 2.66e-15` in FP64) because `U(3)` embeds into `O(6) cap Sp(6, R)`. Subtlety: a learned complex-linear symmetric projection `q = [W x, W y]` forms `Re(z_i^H (U^H W^T W U) z_j)`. Unless `W^T W = c I`, `U^H W^T W U` is non-scalar Hermitian, causing pointwise logit spread (`0.434`) with **zero mean** across the Haar-`U(3)` orbit (`mean_logit_gap = -0.015`, `test_acc = 0.4648`, `conj_flip = 0.0`). On the 1D `edge_pair`, `W^T W` is scalar automatically, yielding exact pointwise indistinguishability (`max_abs_paired_logit_diff = 4.37e-11`, `test_acc = 0.5000`).
- Gauge caveat: a single 2-point bilinear form `q^T J k` is invariant under **global** `U(1)` CFO (`p_a -> e^{i theta} p_a`), whereas **independent per-block** `U(1)^3` gauge shifts cancel only in the 3-point Bargmann loop product `W_c = g_01 g_12 g_20`.

### 2.3 Why Linear Real Recurrence / Causal Attention Face `ERR_A` and Parity Saddles

Two distinct mechanisms appear in Task B:

1. **Barren parity plateau (supervision bottleneck):** For 2-hop lookup `y = (val[next[u1]] + val[next[u2]]) mod 4` over shuffled records with `u1 != u2` and continuous `theta_cfo ~ U[0, 2 pi)`, every 1-token marginal carries zero mutual information with `y`. Without factored `(s1, s2)` supervision (analogous to Stage 22's `(A, B, S)` targets), all three architectures stalled at `0.236–0.265` accuracy in exploratory runs.
2. **Associative vs symplectic trade-off:** Unlike a pure linear sum, our `RealLinearGDNBlock` includes L2-normalized delta-rule orthogonal writes (`S <- a S + b k (v - S^T k)^T`), `F.silu(z)` output gating, and `SwiGLU`. When `pilot` arrives prior to `query`, 2 layers of `GDN` can store shuffled records orthogonally and synthesize degree-3 real cross terms (`cos * sin_pilot - sin * cos_pilot`) to recover chirality (`1<->3`) without explicit `J`.

## 3. Experimental Setup & Results (`study_results.json`)

All authoritative numbers below come directly from [`study_results.json`](study_results.json) generated deterministically by [`symplectic_chirality_bench.py`](symplectic_chirality_bench.py) (`torch.set_num_threads(1)`).

### 3.1 Task A: 1-Layer Chirality Probes (3 Seeds: `11, 22, 33`, `80` Steps, Zero MLP)

**Edge-pair CFO (`|z_1^* z_2| = 5/27`, `64` train / `64` test pairs):**

| Probe Mode | Params | Mean Test Acc | Std | Mean Logit Gap (`+` minus `-`) | Max Paired Logit Diff | Conj Flip Rate | Max Odd-Parity Err |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `sym_dot_equivariant` | `7` | `0.5000` | `0.0000` | `-4.24e-12` | `4.37e-11` | `0.0000` | `3.11e-4` |
| `symplectic_skew` | `12` | **`1.0000`** | `0.0000` | **`24.0275`** | `24.6893` | **`1.0000`** | **`0.0000`** |

**Raw 3-block QPSK on Haar-`U(3)` (`|W_c| = 5/27`, `128` train / `128` test pairs):**

| Probe Mode | Params | Mean Test Acc | Std | Mean Logit Gap (`+` minus `-`) | Max Paired Logit Diff | Conj Flip Rate | Max Odd-Parity Err |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `sym_dot_equivariant` | `15` | `0.4648` | `0.0166` | `-0.0153` | `0.4345` | `0.0000` | `0.7541` |
| `sym_dot_tied` | `51` | `0.5143` | `0.0097` | `0.0488` | `1.1394` | `0.4010` | `1.8691` |
| `unconstrained_dot` | `99` | **`1.0000`** | `0.0000` | `29.5119` | `48.4910` | **`1.0000`** | `22.2655` |
| `symplectic_skew` | `28` | **`1.0000`** | `0.0000` | **`42.8953`** | `69.5997` | **`1.0000`** | **`0.0000`** |

### 3.2 Task B: 2-Hop Indirect Addressing + Mod-4 Sum under Continuous CFO

Task design: 3-node shuffled table with a strict 3-cycle derangement (`shift in {1, 2}`, zero self-loops so every lookup is strictly 2-hop), `u1 != u2` (uniform eval counts `{0: 126, 1: 116, 2: 122, 3: 148}` over `512` held-out episodes), reference pilot placed **after** the 3 table records (`[rec_0, rec_1, rec_2, pilot, query]`), continuous `theta_cfo ~ U[0, 2 pi)`, factored loss `CE(y) + 0.5 * (CE(s1) + CE(s2))`, `d_model = 64`, `n_heads = 4`, `batch_size = 64`, `steps = 350`, `AdamW(lr=6e-3 -> 5e-4 cosine, wd=1e-4)`, 3 seeds (`101, 202, 303`), `train_pool = 2048`.

To accelerate single-thread CPU execution without changing mathematics, `RealLinearGDNBlock` uses the exact closed-form unitriangular solve `(I + L) u = beta * v` (`parallel_delta_net_solve`), verified to match `sequential_delta_net_recurrence` within `< 1e-5` (`~2.4e-7` typical FP32).

**Parameter Parity Table:**

| Model | `d_model` | `n_heads` | Pause Tokens | Trainable Params | Delta vs `std_real_attn` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `std_real_attn` | `64` | `4` | `0` | `83,712` | `0.00%` |
| `real_linear_gdn` | `64` | `4` | `0` | `83,752` | `+0.05%` |
| `biprefix_symplectic_gdn` | `64` | `4` | `4` | `83,612` | `-0.12%` |

**Held-Out 3-Seed Results (`steps = 350`, `eval_size = 512`):**

| Model | Mean Acc (`y`) | Std | Per-Seed (`101 / 202 / 303`) | Mean `s1` / `s2` | `1<->3` Conj Flip | Chiral Conj Target | Even Conj Inv | Mean Grad SNR | Mean Wall (s/seed) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `std_real_attn` | `0.5749` | `0.0782` | `0.480 / 0.672 / 0.572` | `0.491 / 0.506` | `0.5101` | `0.6667` | `0.4610` | `0.4379` | `9.52` |
| `real_linear_gdn` | **`0.7311`** | **`0.0496`** | `0.801 / 0.703 / 0.689` | **`0.721 / 0.766`** | **`0.6048`** | **`0.7449`** | **`0.5995`** | `0.3815` | `16.61` |
| `biprefix_symplectic_gdn` | `0.4017` | `0.1089` | `0.262 / 0.527 / 0.416` | `0.408 / 0.428` | `0.3548` | `0.5076` | `0.4099` | **`0.4596`** | `21.15` |

**Saddle-escape & optimization dynamics (`biprefix_symplectic_gdn`):**

- `step1_alpha_grad_norm`: `0.0597` (seed `101`), `0.0667` (seed `202`), `0.1213` (seed `303`) — `alpha_logit` and `alpha_val` escape `0.0` immediately at step 1 on all 3 seeds.
- Learned `alpha_val` moved up to `+0.153` (seed `101`), `+0.112` (seed `202`), `+0.229` (seed `303`); `alpha_logit` moved up to `+0.149` (seed `303`).
- In the separate `--fast` early-step snapshot (`steps = 80`, single seed `101`, `8.31s` total wall time), `biprefix_symplectic_gdn` exhibited **`0.2689`** early `1<->3` conjugation flip rate versus `0.0909` (`real_linear_gdn`) and `0.1061` (`std_real_attn`), confirming immediate phase-chirality sensitivity before 2-hop addressing converges.

**Mean Training Trajectory (`test_acc` across seeds `101/202/303`):**

| Step | `std_real_attn` (s101 / s202 / s303) | `real_linear_gdn` (s101 / s202 / s303) | `biprefix_symplectic_gdn` (s101 / s202 / s303) |
| :---: | :---: | :---: | :---: |
| `1` | `0.266 / 0.229 / 0.215` | `0.219 / 0.258 / 0.217` | `0.250 / 0.246 / 0.256` |
| `100` | `0.289 / 0.240 / 0.266` | `0.277 / 0.289 / 0.336` | `0.275 / 0.283 / 0.248` |
| `200` | `0.412 / 0.443 / 0.451` | `0.453 / 0.496 / 0.473` | `0.238 / 0.443 / 0.260` |
| `300` | `0.479 / 0.643 / 0.541` | `0.744 / 0.680 / 0.611` | `0.252 / 0.512 / 0.352` |
| `350` | `0.480 / 0.672 / 0.572` | `0.801 / 0.703 / 0.689` | `0.262 / 0.527 / 0.416` |

## 4. Runtime Disclosure

Full 3-seed deterministic generation of `study_results.json` (`Task A = 7.06s`, `Task B = 143.13s`) took **`150.18s`** total on this single-thread Windows CPU — **above** the ideal `< 15s` target because training 9 separate `83.6k`-param `d_model = 64` runs for `350` steps each is needed to escape the 2-hop parity saddle cleanly (shorter runs stall near `0.25` chance). A separate `--fast` CI smoke profile (`Task A steps = 40`, `Task B single seed steps = 80`) runs in **`8.31s`** (`< 15s`) and verifies pipeline determinism without claiming convergence.

## 5. Key Takeaways & Architectural Next Steps (Stage 23 R&D Only)

1. **Explicit `q^T J k` belongs on an isolated NoPE slice, not coupled to addressing `Q/K`:** Task A proves exact `1`-layer odd-parity chirality recovery with `0.0` leakage and `3.5x` fewer parameters than untied `W_Q != W_K`. Task B shows that sharing the same `Q/K` between discrete addressing and phase extraction hurts optimization speed.
2. **Do not trade away GDN depth for unconditioned pause tokens:** In this matched 2-layer budget, `2x RealLinearGDN` (`0.731`) outperformed `1x BiPrefix-Symp + 1x GDN + 4 pause` (`0.402`). Future Stage 23 prototypes should **stack** an isolated NoPE `q^T J k` branch **alongside** (rather than replacing) multi-layer GDN, and gate or skip forget-decay on pause tokens.
3. **Factored intermediate supervision remains critical:** Without `(s1, s2)` supervision, pure `(s1 + s2) mod 4` stalled near chance across every tested architecture.
4. **Zero Stage 22 claim:** Nothing here alters Stage 22 `Wave-B` / `E1` gating, `blind64` sealing, or Dot2API #59 hold rulings.
