# Conjecture 2 Joint Mathematical Audit & Stage 13 Protocol

- **Subject**: **Conjecture 2** — Frozen-Backbone Curved Numeral Manifold vs. Rank-1 Linear Write Obstruction & Barycentric/Spline Alignment
- **Co-Provers / Audit**: Dedicated Mathematical Critic & Formalizer + GPT-6.2-Astra (`ultra`)
- **Formal Artifact**: [`C2_NumeralManifold.lean`](../formal/C2_NumeralManifold.lean) (`namespace Stage12Math.C2`, targeting Lean 4.36.0 + pinned `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, cloud-verified on GitHub Actions with `-DwarningAsError=true`)
- **Stage 12 Empirical Baseline**: [`STAGE12_A100_ANALYSIS.md`](../../stage12_pilot/results_seed1/STAGE12_A100_ANALYSIS.md), [`bridge_v12.py`](../../stage12_pilot/bridge_v12.py), [`data_loader.py`](../../stage12_pilot/data_loader.py), [`eval_v12.py`](../../stage12_pilot/eval_v12.py)

---

## 1. Executive Verdict: Brutally Honest Triage

**Draft Conjecture 2 is FALSE as stated if read as an implication from manifold curvature (or high effective rank) to rank-1 comparison failure.**

Its **geometric reconstruction obstructions** and **barycentric/piecewise-linear approximation bounds** survive with sharp, machine-checkable constants. Its **readout obstructions** survive **only** under explicit structural constraints on the frozen comparator (or for non-monotone / band queries). Whether any of these mechanisms explains Stage 12 `Arm O`'s paired flip collapse on frozen `Qwen/Qwen3.5-4B` remains a **strictly empirical open question** confounded by metric mismatch, unit mismatch ($\sqrt{E}$ vs. $E$), and layer-depth mismatch (Layer 0 vs. Layers `{14, 22, 30}`).

### 1.1 Three Falsified / Overclaimed Statements in the Original Draft

1. **FALSIFIED — Core Implication ("Curved / High-Rank Numeral Manifold $\implies$ Rank-1 Comparison Failure")**:
   - **Explicit Counterexample** (formalized in `rank1_monotone_threshold_counterexamples`, Part 3):
     On $\mathbb{R}^4$, take the curved helical manifold, rank-1 affine write, and frozen zero-bias threshold readout:
     $$e(x) = \bigl(1,\, x,\, R\cos(\omega x),\, R\sin(\omega x)\bigr), \qquad L(x) = (1, x, 0, 0), \qquad w_\tau = (-\tau, 1, 0, 0).$$
     For every $x, \tau \in \mathbb{R}$, $\|e(x) - L(x)\|_2 = |R|$ identically (and appending $M$ orthogonal Fourier blocks pushes the centered affine rank to $2M + 1$ arbitrarily high), yet the **exact same frozen zero-bias weight** satisfies
     $$\langle w_\tau, e(x) \rangle = \langle w_\tau, L(x) \rangle = x - \tau.$$
   - **Missing Hypothesis**: Reconstruction lower bounds live in ambient hidden space and do **not** imply decision failure when the residual error lies in the readout's nullspace. Any valid implication requires an explicit hypothesis that **the frozen comparison circuit depends causally on the non-affine / curved coordinates** (or an explicit frozen-readout obstruction such as Theorems 5–7 below).

2. **FALSIFIED — Naive Claim ("Rank-1 Affine Write Cannot Represent Monotone Thresholds in Euclidean Space")**:
   - **Counterexample A (Free threshold-dependent bias $b(\tau)$)** (formalized in `rank1_monotone_threshold_counterexamples`, Part 1):
     For **every** $h_0, r \in \mathbb{R}^D$ with $r \neq 0$, choosing a single fixed weight $w = r$ and $b(\tau) = -(\langle r, h_0 \rangle + \tau \|r\|_2^2)$ gives
     $$\langle w, h_0 + x r \rangle + b(\tau) = \|r\|_2^2 (x - \tau),$$
     which realizes **every** forward threshold $\mathbf{1}[x \ge \tau]$ identically (and $(-w, -b(\tau))$ realizes **every** reversed threshold $\mathbf{1}[x \le \tau]$).
   - **Counterexample B (Zero bias $b = 0$, threshold-dependent $w(\tau)$)** (formalized in `rank1_monotone_threshold_counterexamples`, Part 2):
     Whenever $r \neq 0$ **and** $h_0 \notin \operatorname{span}\{r\}$ (note: $r \neq 0$ must be explicit, since $r = 0, h_0 \neq 0$ also satisfies $h_0 \notin \operatorname{span}\{0\}$), explicit Gram–Schmidt orthogonalization
     $$q = h_0 - \frac{\langle h_0, r \rangle}{\|r\|_2^2} r, \qquad w_0 = \frac{q}{\|q\|_2^2}, \qquad w_r = \frac{r}{\|r\|_2^2} - \frac{\langle h_0, r \rangle}{\|r\|_2^2} w_0$$
     gives $\langle w_r - \tau w_0, h_0 + x r \rangle = x - \tau$ with **zero explicit bias**. (By contrast, if $h_0 = c r$, every nonconstant zero-bias score is a scalar multiple of $x + c$, locking every threshold crossing to $-c$.)
   - **Exact Feasibility Boundary for Fixed Affine Readouts**: For fixed $(w_i, b_i)$ with orientation $s_i \in \{+1, -1\}$ and interior thresholds $\tau_i$, a common affine write $h_0 + x r$ realizes all crossings simultaneously iff:
     $$s_i \langle w_i, r \rangle > 0 \quad \text{and} \quad \langle w_i, h_0 \rangle + b_i = -\tau_i \langle w_i, r \rangle \qquad \forall i.$$
   - **Clean Boundary with Conjecture 1 (RMSNorm)**: Unit-gain RMSNorm $N(h) = h / \sqrt{\|h\|_2^2 / D + \epsilon}$ is a separate, conditional mechanism: its positive denominator preserves the sign of any zero-bias linear score after folding fixed gain into $w$; an offset line $h_0 + x r$ still sweeps angles; and with a bias, RMSNorm can even realize a non-monotone central band (e.g., on $h = (1, x)$, coordinate 0 is $1/\sqrt{1 + x^2 + 2\epsilon}$). Radial saturation, precision loss, and actual decision-margin collapse require distinct measurements.

3. **FALSIFIED / CORRECTED — Minor Technical Overclaims Caught During Audit**:
   - **0/1 vs. Signed $\{-1, +1\}$ Band Readout**: With $0/1$ knot labels on a barycentric grid, the piecewise-linear readout is $0$ (not strictly negative) outside the band and its two adjacent transition cells. Strict negative exterior scores require signed $\{-1, +1\}$ knot labels (or thresholding $0/1$ at $1/2$), and in either case continuous zero-crossings occur at cell midpoints between opposite-label knots, not automatically at the labeled endpoint knots unless transition knots are placed explicitly.
   - **Rank $\le 1$ vs. Strictly Rank 1**: In the 3-knot minimax theorem (`rank1_affine_three_knot_minimax_error`), if $e(x_0) = e(x_2)$, the minimax shifted chord has slope $r^* = 0$ (constant). The exact model class is **affine maps of rank $\le 1$** (genuine non-collinearity excludes $e(x_0) = e(x_2)$).
   - **Affineness in Parameter vs. Intrinsic Geometric Curvature**: A nonzero 3-knot chord defect $\kappa > 0$ detects failure of *affineness in the specified parameter $x$* — even 1D $e(x) = x^2$ has $\kappa > 0$. Establishing geometric non-collinearity (invariant to arbitrary nonlinear scalar warps $\phi(x)$) requires the arbitrary-line theorem (`arbitrary_line_quarter_turn_lower_bound`, or the triangle-width bound $\text{Area}(\triangle)/\text{longest side}$).

---

## 2. Stage 12 Empirical Reality Check (Eliminating Confounds)

Audit of the saved Stage 12 A100 Seed 1 artifacts (`stage12_report.json`, `STAGE12_A100_ANALYSIS.md`, `eval_v12.py`, `run_stage12_pilot.py`, `data_loader.py`, `bridge_v12.py`) exposes **four crucial experimental nuances**:

| Measurement | Verified Stage 12 Result | Exact Scoring Denominator & Protocol |
|---|---:|---|
| Zero-Train Text-Num (Legal Candidates, dev) | **`179/256` (`69.9%`) ANS**, **`149/256` (`58.2%`) exact** (`P1=64.0%`, `P2=74.1%`, `P3_S1=64.7%`, `P3_ANS=71.8%`) | Single dev rows; argmax summed token log-prob over legal full strings |
| Zero-Train Text-Num (Free Gen, dev) | **`7/256` (`2.7%`) exact**, **`14/256` (`5.5%`) legal** | Single dev rows; unconstrained generation |
| Arm O (Oracle $p^*$, Free Gen) | **`39.8%` dev exact**, **`28.0%` challenge exact** | Individual rows; unconstrained generation |
| Arm O (Oracle $p^*$, Paired Challenge) | **`1/64` (`1.6%`) thresh-flip**, **`0/32` (`0.0%`) dir-flip** | Paired challenge rows; exact `S1` and `ANS` on **both** original and flipped row |
| Arm A (8-mode basis, Paired Challenge) | **`0/64` (`0.0%`) thresh-flip**, **`0/32` (`0.0%`) dir-flip** | Same paired criterion |

Four confounds prevent jumping directly from `69.9% vs 1.6% / 0.0%` to "curved numeral manifold":
1. **Metric Mismatch**: `69.9%` is *single-row dev legal-candidate log-odds* (on free-gen dev exact, `Arm O` actually beat native text `39.8%` vs `2.7%` due to format failures). Stage 12 recorded **no native-text paired baseline** for `thresh_flip_both` (64 P1/P3 pairs) or `dir_flip_both` (32 P2 pairs).
2. **Coordinate / Unit Mismatch ($\sqrt{E}$ vs. $E$)**: For P1 and P3, `format_text_numerical_prompt` (`data_loader.py:704`) gives frozen Qwen explicit **amplitudes** $\sqrt{E}$ in the same units as $\tau$, whereas `Arm O` (`bridge_v12.py:1163`) injects standardized **energies** $z(E)$. A spline in $E$ could improve P1/P3 simply by approximating the 1D scalar map $E \mapsto \sqrt{E}$ — which must be ruled out by an affine-in-$\sqrt{E}$ and 1D scalar-spline control.
3. **Layer-Depth & Position Mismatch**: Native decimal text enters at **Layer 0** inside the prompt, whereas `Arm O` injects after **Layers `{14, 22, 30}`** on 8 post-prompt carrier tokens (`slot alpha beta gamma delta epsilon zeta eta`).
4. **Single-Site Rank-1 vs. Multi-Layer Forward Pass**: The rank-1 affine model applies strictly to a single controlled scalar write increment at one site. In `Stage12Bridge`, head 0 is replicated over slots `0..3`, head 1 over slots `4..7`, and writes occur after blocks 14, 22, and 30 — so blocks 22 and 30 can already exhibit nonlinear value dependence from earlier writes, and carrier baselines $h_0$ can vary across prompts.

---

## 3. Clean Separation: Falsified vs. Proven in Lean 4 vs. Strictly Empirical

| Claim / Mechanism | Status | Exact Result / Lean Theorem (`Stage12Math.C2`) |
|---|---|---|
| Curvature / high effective rank of $\mathcal{M}_\ell^{\text{num}}$ alone implies rank-1 comparison failure | **FALSIFIED** | `rank1_monotone_threshold_counterexamples` (Part 3: helical error $= \|R\|$, zero readout error) |
| Rank-1 affine write cannot realize monotone thresholds $\mathbf{1}[x \ge \tau]$ / $\mathbf{1}[x \le \tau]$ in flat $\mathbb{R}^D$ | **FALSIFIED** | `rank1_monotone_threshold_counterexamples` (Parts 1–2: free-bias + zero-bias Gram–Schmidt) |
| 0/1 barycentric band readout is strictly negative outside the band | **FALSIFIED / SHARPENED** | Corrected to signed $\{-1, +1\}$ labels (or $1/2$ threshold) in `barycentric_dual_linear_separability_and_band_realization` |
| Exact minimax $L_\infty$ error of any rank-$\le 1$ affine write on 3 knots is $\kappa / 2$ (sharp) | **PROVEN (Lean 4)** | `rank1_affine_three_knot_minimax_error` |
| Circular/helical block of radius $R$ forces affine error $\ge R/2$ (arbitrary pitch/extra coords) | **PROVEN (Lean 4)** | `helical_three_knot_affine_lower_bound` |
| Arbitrary nonlinear scalar warp $\phi(x)$ on **any** 1D line incurs error $\ge R/\sqrt{2}$ on a quarter-turn quartet (sharp on planar quartet; strictly larger for nonzero pitch) | **PROVEN (Lean 4)** | `arbitrary_line_quarter_turn_lower_bound` |
| No single affine readout of $h_0 + x r$ can realize a 2-threshold band indicator on an outside–inside–outside triple (both $\le 0 / > 0$ and $< 0 / \ge 0$ conventions) | **PROVEN (Lean 4)** | `rank1_band_indicator_impossibility` |
| Frozen readout family with nontrivial nonnegative dependence $\sum a_i s_i w_i = 0$ defeats **every** affine write even with arbitrary biases (incl. 3 wrapped tangent normals at $0, 2\pi/3, 4\pi/3$) | **PROVEN (Lean 4)** | `frozen_positive_dependence_readout_obstruction` |
| Fixed zero-bias semicircle tangent readout $w_t = (-\sin t, \cos t)$ on $(0, \pi)$: **every 3** interior thresholds are realizable, **no 4** are realizable | **PROVEN (Lean 4)** | `zero_bias_semicircle_three_yes_four_no` |
| Barycentric hat interpolation: simplex, 2-sparse, cell-choice independent, exact at every knot, sharp pointwise $\frac{L_2}{2}(x-a)(b-x) \le \frac{L_2}{8}\Delta^2$ error (attained by parabola), plus Lipschitz margin-to-decision preservation | **PROVEN (Lean 4)** | `barycentric_knot_interpolation_exact_and_quadratic_bound` |
| Biorthogonal anchor grid: arbitrary knot lookup, exact continuous $x - \tau$ threshold recovery on $[c_0, c_n]$, and exact signed band realization | **PROVEN (Lean 4)** | `barycentric_dual_linear_separability_and_band_realization` |
| Effective SVD rank ($\ge 2$ or $\ge 4$) and helical/Fourier vs. digit-factored geometry of `Qwen/Qwen3.5-4B`'s internal numeric representations | **STRICTLY EMPIRICAL** | Cannot be proved in Lean; tested by Stage 13 Probe B |
| Whether `Qwen/Qwen3.5-4B`'s numeric comparison circuit starts at Layer $\le 14$ vs. $> 14$, and whether curved coordinates are causally used | **STRICTLY EMPIRICAL** | Cannot be proved in Lean; tested by Stage 13 Probe C |
| Whether native-aligned barycentric/spline injection rescues `Arm O` (`>= 0.75` paired flip, `>= 0.80` per-primitive) beyond $\sqrt{E}$ and warped-line controls | **STRICTLY EMPIRICAL** | Cannot be proved in Lean; tested by Stage 13 Experiment D |

---

## 4. Summary of Proven Mathematical Theorems (`Stage12Math.C2`)

1. **Theorem 1 (`rank1_affine_three_knot_minimax_error`)**: For any curve $e : \mathbb{R} \to \mathbb{R}^D$ and knots $x_0 < x_1 < x_2$ with $\lambda = \frac{x_1 - x_0}{x_2 - x_0}$ and chord defect $\delta = e(x_1) - ((1-\lambda)e(x_0) + \lambda e(x_2))$, every affine map $L(x) = h_0 + x r$ satisfies $\max_{i \in \{0,1,2\}} \|e(x_i) - L(x_i)\|_2 \ge \|\delta\|_2 / 2$, and the shifted chord $L^*$ achieves exact equality $\|\delta\|_2 / 2$ at all three knots.
2. **Theorem 2 (`helical_three_knot_affine_lower_bound`)**: If $e$ projects onto an orthonormal 2D plane $(u, v)$ as $(c_u + R\cos(\omega x), c_v + R\sin(\omega x))$ ($R \ge 0, \omega > 0$) with arbitrary helical pitch and arbitrary extra coordinates in $\mathbb{R}^D$, then on $\{0, \frac{\pi}{2\omega}, \frac{\pi}{\omega}\}$ we have $\|\delta\|_2 \ge R$, hence $\max_i \|e(x_i) - L(x_i)\|_2 \ge R/2$ for every affine write. (With approximate pointwise projection error $\le \eta$, the justified lower bound is $R/2 - \eta$.)
3. **Theorem 3 (`arbitrary_line_quarter_turn_lower_bound`)**: Even allowing an **arbitrary nonlinear scalar warp** $\phi(x)$ (arbitrary parameters $t_0, t_1, t_2, t_3 \in \mathbb{R}$) along **any** 1D affine line $h_0 + t r \subset \mathbb{R}^D$, any four states projecting onto the centered orthonormal quartet $(c_u \pm R, c_v), (c_u, c_v \pm R)$ (including any 3D/high-D helix with arbitrary pitch $c \in \mathbb{R}$) satisfy $\max_k \|p_k - (h_0 + t_k r)\|_2 \ge R / \sqrt{2}$. This universal constant is sharp on the planar quartet (attained by the diagonal $u + v$ with $t = (\frac{R}{2}, \frac{R}{2}, -\frac{R}{2}, -\frac{R}{2})$), and strictly larger on a helix with $c \neq 0$. *(Note: model-free three-point generalization without Fourier structure gives minimax line error equal to $\text{Area}(\triangle)/\text{longest side}$.)*
4. **Theorem 4 (`rank1_monotone_threshold_counterexamples`)**: Formally proves all three falsifications: (i) free bias $b(\tau)$ with fixed $w = r \neq 0$ realizes all $\mathbf{1}[x \ge \tau]$ and $\mathbf{1}[x \le \tau]$; (ii) zero bias with Gram–Schmidt $w_r - \tau w_0$ ($r \neq 0, h_0 \notin \operatorname{span}\{r\}$) gives exact $x - \tau$; (iii) curved helical $e(x) = (1, x, R\cos\omega x, R\sin\omega x)$ vs. $L(x) = (1, x, 0, 0)$ has $\|e - L\|_2 = |R|$ everywhere while matching frozen zero-bias $w_\tau = (-\tau, 1, 0, 0)$ identically.
5. **Theorem 5 (`rank1_band_indicator_impossibility`)**: For any $L(x) = h_0 + x r$, any $w \in \mathbb{R}^D$, any $b \in \mathbb{R}$, and $x_1 < x_2 < x_3$, $g(x) = \langle w, L(x) \rangle + b$ satisfies $g(x_1) \le 0 \land g(x_3) \le 0 \implies g(x_2) \le 0$ and $g(x_1) < 0 \land g(x_3) < 0 \implies g(x_2) < 0$. (Does *not* extend to nonlinear scalar warps such as $\phi(x) = -(x - m)^2$.)
6. **Theorem 6 (`frozen_positive_dependence_readout_obstruction`)**: If frozen oriented readout normals $\{s_i w_i\}$ satisfy a nontrivial nonnegative linear dependence $\sum_i a_i s_i w_i = 0$ ($a_i \ge 0$, $\exists j, a_j > 0$), then for **every** affine write $h_0 + x r$ and **every** choice of biases $b_i$, some $i$ has oriented slope $s_i \langle w_i, r \rangle \le 0$ and fails every strict forward crossing $s_i g_i(x_1) < 0 \le s_i g_i(x_2)$ ($x_1 < x_2$). In particular, three wrapped tangent normals at $0, 2\pi/3, 4\pi/3$ sum to $0$ identically. *(Remark: with freely selectable biases on a finite family, simultaneous strict oriented crossings are feasible iff $0 \notin \operatorname{conv}\{s_i w_i\}$.)*
7. **Theorem 7 (`zero_bias_semicircle_three_yes_four_no`)**: For frozen zero-bias semicircle tangent readouts $w_t = (-\sin t, \cos t)$ on $t \in (0, \pi)$ — where $r = (-1, 0)$ gives positive slope $\sin t > 0$ everywhere and free biases would succeed — **every 3** distinct interior thresholds $0 < t_1 < t_2 < t_3 < \pi$ are simultaneously exactly realizable by a rank-1 affine write $L(x) = h_0 + x r$, whereas **no 4** distinct interior thresholds $0 < t_1 < t_2 < t_3 < t_4 < \pi$ are simultaneously realizable (by strict concavity of $\sin$ on $[0, \pi]$ applied to the cross-ratio of $(t_j - t_i)\det(h_0, r) = s_i s_j \sin(t_j - t_i)$).
8. **Theorem 8 (`barycentric_knot_interpolation_exact_and_quadratic_bound`)**: On any strictly increasing knot grid $c_0 < \dots < c_n$, piecewise-linear barycentric (hat) weights are nonnegative, sum to $1$, have 2-adjacent support, are cell-choice independent across shared knots, cover $[c_0, c_n]$, and attain exact zero error at every knot. Under the quadratic Taylor remainder condition $\|e(y) - e(x) - (y - x)v(x)\|_2 \le \frac{L_2}{2}(y - x)^2$ on $[c_m, c_{m+1}]$, the interpolant satisfies $\|\hat{e}(x) - e(x)\|_2 \le \frac{L_2}{2}(x - c_m)(c_{m+1} - x) \le \frac{L_2}{8}(c_{m+1} - c_m)^2$ (both constants sharp on the parabola $\frac{L_2}{2}x^2 u$). Furthermore, for any $C$-Lipschitz frozen decision score $F$ with native margin $|F(e(x))| > C \varepsilon$, $\|h - e(x)\|_2 \le \varepsilon$ guarantees exact sign preservation — closing the sufficiency link to decisions. *(Caveat: decimal-to-token rounding in an LLM can create discrete jumps, so smooth $L_2$ behavior must be tested empirically, not assumed.)*
9. **Theorem 9 (`barycentric_dual_linear_separability_and_band_realization`)**: If anchor embeddings $E_0, \dots, E_n \in \mathbb{R}^D$ admit a biorthogonal dual family $u_0, \dots, u_n$ ($\langle u_i, E_j \rangle = \delta_{ij}$, equivalent to linear independence of $\{E_j\}$), then $w_y = \sum_j y_j u_j$ achieves exact knot lookup $\langle w_y, E_j \rangle = y_j$, convex cell interpolation, **exact continuous affine recovery** $\langle w_\tau, \hat{e}(x) \rangle = x - \tau$ everywhere on $[c_0, c_n]$ for $y_j = c_j - \tau$, and **exact signed band realization** ($+1$ on all interior band cells, $-1$ on all strictly exterior cells, separating the outside–inside–outside triple impossible under Theorem 5).

---

## 5. Narrowed Empirical Conjecture 2' & Falsifiable Stage 13 Protocol

### Narrowed Empirical Conjecture 2'
> At a specified block boundary $\ell$ and token role in frozen `Qwen/Qwen3.5-4B`, a reproducible component of native decimal-value dependence departs from the best affine-in-value fit. Transferring that component into matched oracle carrier states improves held-out frozen comparison scores beyond unit conversion ($\sqrt{E}$), a 1D warped line ($h_0 + \phi(E) r$), and equally expressive unaligned spline controls.

This conjecture is explicitly decomposed so it can **fail independently** on representation geometry, causal transfer, or `Arm O` behavioral gain.

### Phase A: Matched Behavioral Baselines & Unit Controls
1. Use pinned `Qwen/Qwen3.5-4B` (`rev 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`), exact tokenizer, `bfloat16`, chat wrapper, and actual 8 carrier IDs from `build_fixed_carrier_ids` (logging exact decoded spans rather than assuming 1:1 word-to-slot alignment).
2. On the **exact same rows** (existing locked challenge set for replication + a fresh source-group-disjoint confirmation split frozen before tuning, keeping originals, flips, paraphrases, and linked donors grouped), evaluate:
   - Native decimal text,
   - Native decimal text + the 8 carrier tokens,
   - Original `Arm O`,
   - No-energy (`erased_keep_flags`) recipient.
   Score **both** free generation and identical full-string legal-candidate log-odds on every arm; report ANS, exact, legality, signed margin, `thresh_flip_both` (P1/P3), and `dir_flip_both` (P2) with raw counts.
3. **Unit / Coordinate Control**: Cross representation with units — test affine writes in $E$ vs. affine writes in $\sqrt{E}$, plus matched text conditions with explicitly stated units (comparing $E$ vs. $\tau^2$ and $\sqrt{E}$ vs. $\tau$), keeping flags, window identity, head routing, training budget, and templates fixed.

### Phase B: Numeral-Manifold Representation Probe (Layers `0..31`)
- **Controlled Scalar Grid**: $x_j = j / 100$ for $0 \le j \le 256$ (`{x:.4f}`), primary knot grid $j = 0, 16, \dots, 256$ ($M = 17$ knots), intermediate values held out for interpolation, and whole templates / alternate decimal renderings (`1.20` vs. `1.2000`, carries, near-threshold neighbors, equality) held out for generalization.
- **Four Literal Controlled Prompts** (under pinned chat delimiters, supplementing unmodified `format_text_numerical_prompt`):
  1. `Value = {x:.4f}\nRecord end.` *(value-only sentinel; no threshold or answer in causal prefix)*
  2. `Value = {x:.4f}\nRecord end.\nThreshold = {tau:.4f}\nIs the value at least the threshold? Reply YES or NO.`
  3. `Value = {x:.4f}\nRecord end.\nThreshold = {tau:.4f}\nIs the value at most the threshold? Reply YES or NO.`
  4. `Threshold = {tau:.4f}\nValue = {x:.4f}\nRecord end.\nIs the value at least the threshold? Reply YES or NO.`
- **Extraction Sites**: Embedding output, pre- and post-block raw outputs for every zero-based block $\ell \in \{0, \dots, 31\}$, and final RMSNorm output across: full numeral span, last numeral token, fixed sentinel (`Record end.`), every RF carrier slot, and answer-prefix token.
- **Metrics (Training-Centered, Held-Out Evaluated)**:
  - Singular spectrum, $d_{95}$, participation ratio $(\sum \sigma_j^2)^2 / \sum \sigma_j^4$ (undefined if variance $= 0$), and within-value (across templates) vs. between-value variance.
  - Held-out $R^2 = 1 - \sum \|h - \hat{h}\|_2^2 / \sum \|h - \bar{h}_{\text{train}}\|_2^2$, absolute error, and 3-knot chord defects comparing: (i) affine $h + x r$, (ii) training-PCA 1D line distance (reported strictly as geometric distance, never as scalar-to-state predictor), (iii) prespecified $M=17$ piecewise-linear spline, (iv) digit/place-value model, and (v) Fourier model with frequencies fitted strictly on train. *(Claim a Fourier/helical block ONLY if an orthonormal projection and frequency fitted on train predict held-out phase, radius, and errors across contexts.)*

### Phase C: Causal Activation Patching & Before-Layer-14 Localization
1. **Text-to-Text Validation**: On same-template pairs where changing $x \to x'$ flips (or preserves) the answer at fixed $\tau$, patch donor value span / sentinel into recipient; check self-patch identity, swap symmetry, same-value/different-rendering donors, and wrong-value donors; score candidate log-prob margin shifts.
2. **Text-to-Arm-O Carrier Transfer**: Using value-only donor prefixes followed by identical carrier IDs, compare absolute-state patching vs. contrast patching
   $$h^{\text{rec}}_{\ell, s} + \bigl(h^{\text{donor}}_{\ell, s}(x') - h^{\text{donor}}_{\ell, s}(x)\bigr)$$
   at matched depth/role (testing 1 slot, 4 slots for one head, and all 8 slots; cache disabled so downstream GDN/attention recomputes faithfully; with zero, shuffled-value, and norm-matched unrelated-direction controls).
3. **Testing the Before-14 Computation Hypothesis**: Sweep single pre/post boundaries from embedding through block 31, pairing value-only transfers with interventions at a sentinel **after both operands** ($x$ and $\tau$). Test whether disrupting an early block selectively degrades comparison contrast and restoring its matched state rescues it (preserving lexical/format controls), distinguishing an early *information route* from early *comparison computation*, with a same-position output control at block 31.

### Phase D: Native-Aligned Barycentric `Arm O` Adapter (Geometry vs. Capacity Controls)
Freeze `P_k` (oracle $p^*$ only) until `Arm O` clears Gate G3 (`>= 0.75` on every paired flip metric, `>= 0.80` on per-primitive metrics; track `>= 99%` legality separately as a Stage 13 criterion). On sites $\ell \in \{14, 22, 30\}$ and slots $s \in \{0, \dots, 7\}$ ($k = \lfloor s/4 \rfloor$), augment `Arm O` with an $M = 17$ knot linear-hat residual:
$$\Delta h_{\ell, s} = R_{\ell, E} z_k + \sum_{b \in \{\mathrm{old}, \mathrm{safe}\}} \gamma_{\ell b} \sum_{m=0}^{M-1} \bigl[w_{bm}(E_{kb}) - w_{bm}(0)\bigr]\, B_{\ell b m},$$
- **Anchor Estimation & Zero-Energy Invariance**: Estimate $B_{\ell b m}$ offline from value-only native donor carrier contrasts varying one window at a time (live adapter consumes $E_{kb}$ only — zero parser, zero threshold/direction/answer input). Initialize $\gamma_{\ell b} = 0$ (exact `Arm O` initialization) and center at physical $E = 0$ so zero-energy / `ndr` / `erased_keep_flags` behavior is preserved identically. Clamp endpoints and report out-of-range energies separately; test held-out factorial `(old, safe)` combinations to audit additivity.
- **Decisive Seven-Arm Ablation (3 prespecified seeds, source-group cluster bootstrap CIs)**:
  1. Original `Arm O` (affine in $E$)
  2. Affine in $\sqrt{E}$ *(unit-conversion control)*
  3. One-direction scalar spline $h + \phi(E) r$ *(nonlinearity-without-curvature control)*
  4. Native-aligned vector anchors $B_{\ell b m}$ *(proposed mechanism)*
  5. Common orthogonal rotation $Q B_{\ell b m}$ *(preserves every pairwise distance & spline shape while destroying orientation to Qwen)*
  6. Shuffled knot assignment $B_{\ell b \pi(m)}$ *(destroys manifold ordering)*
  7. Freely learned vector anchors *(unrestricted capacity control; report parameter count separately)*
- **Falsification Criteria**: If (2) or (3) matches (4), curvature was unnecessary; if (5) or (7) matches (4) at matched trainable budget, native orientation has not earned credit; if the spline fits native states well in Phase B yet value-only patches in Phase C leave frozen margins unchanged, the measured geometry does not explain readout failure.
