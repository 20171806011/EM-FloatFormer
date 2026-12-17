# Stage 12 Mathematical Audit — Conjecture 3: Spherical-Square Simplex Parametrization vs. Softmax Convexity & $S_8$ Equivariance

- **Status**: Joint mathematical audit & falsification completed with **GPT-6.2-Astra (`ultra`)**
- **Formalization**: [`C3_SimplexSaddleSoftmax.lean`](../formal/C3_SimplexSaddleSoftmax.lean) (`namespace Stage12Math.C3`, Lean 4.36.0 + `mathlib4 @ fc4f59e5`, zero `sorry`, strict 3-axiom whitelist `{propext, Classical.choice, Quot.sound}`)
- **Empirical Grounding**: Stage 12 A100 BF16 Seed 1 (`research/stage12_pilot/bridge_v12.py`, `train_v12.py`, `challenge_set.py`, `results_seed1/stage12_report.json`, `results_seed1/predictions/{B+,B0}_challenge_set.jsonl`)

---

## 0. Executive Summary & Independent Empirical Smoking Gun

**Bottom-line verdict**: Conjecture 3 holds at its mathematical core—the spherical-square simplex map $\hat p_j(u) = u_j^2 / \|u\|_2^2$ suffers $2^m$-fold sign-orthant non-convexity, a zero-coordinate normal derivative wall under smoothed cross-entropy, an exact Gini-impurity Frobenius Jacobian collapse $\|J_{\hat p}(u)\|_F^2 = \frac{4}{\|u\|_2^2}(1 - \|\hat p\|_2^2)$, and unconstrained linear readout non-equivariance—while **four overstated clauses in the original draft are falsified or sharpened**:

1. **Smoothed CE optimum & midpoint witness**: $\hat p = p^*$ is **not** the general minimizer of prediction-smoothed CE $L_\varepsilon(q) = H(p^*, (1-\varepsilon)q + \frac{\varepsilon}{d}\mathbf 1)$. The exact KKT minimizer is thresholded $q_i^{\mathrm{opt}} = (p_i^*/c - \alpha)_+$ ($\alpha = \frac{\varepsilon}{d(1-\varepsilon)}$); hence $q^{\mathrm{opt}} = p^*$ **iff $p^*$ is uniform on its positive support**. Flipping an *arbitrary* active coordinate in the midpoint witness can actually *decrease* $L_\varepsilon$ at large $\varepsilon$ (counterexample: $d=2, \varepsilon=\frac12, p^*=(\frac14, \frac34)$); universal strict non-convexity for every $\varepsilon \in (0,1)$ and every $|\operatorname{supp}(p^*)| \ge 2$ holds when flipping a **maximal-mass** coordinate $b \in \arg\max_i p_i^*$.
2. **The $u_k = 0$ hyperplane under $\varepsilon > 0$ is NOT a width-$\sqrt{\varepsilon}$ dead zone**:
   - At $\varepsilon = 0$ (unsmoothed CE) with $p_k^* > 0$, $\partial_k L_0(u) = \frac{2u_k}{\|u\|_2^2} - \frac{2p_k^*}{u_k} \to \mp\infty$ as $u_k \to 0^\pm$ (logarithmic singularity, no zero-gradient barrier).
   - At $\varepsilon > 0$, $\partial_k L_\varepsilon = 0$ **exactly** on $u_k = 0$, with exact normal Hessian eigenvalue $\lambda_k^\perp = \frac{2}{r^2}(T - p_k^*/\alpha)$, which can be **negative, zero, or positive** (explicit positive-curvature counterexample when $0 < p_k^* < \frac{\alpha}{1+2\alpha}$!). Moreover, $|x_k| = |u_k|/\|u\|_2 = \sqrt{\alpha} \approx 1.118 \times 10^{-3}$ is **not** a dead zone—it is the **peak scale of a massive gradient spike** with exact Stage 12 leading coefficient $\alpha^{-1/2} = \sqrt{d(1-\varepsilon)/\varepsilon} = \mathbf{894.42}$ (i.e. $r|\partial_k L_\varepsilon| = |p_k^*/\sqrt{\alpha} - 2\sqrt{\alpha}\,T|$, correcting the factor-of-2 draft error `447`). The true central band $|r\partial_k L_\varepsilon| \le \tau$ has asymptotic half-width $\frac{\tau\alpha}{2 p_k^*} = O(\varepsilon/d)$. Genuine $O(\sqrt{\eta})$ gradient death occurs under **bounded-gradient** losses (MSE, post-step-32 task loss $\mathcal{L}_{\mathrm{task}}(m^\top \hat p)$), where $r|\partial_k(\Phi \circ \hat p)| \le 2\sqrt{\hat p_k}\operatorname{osc}(\nabla \Phi)$.
3. **Softmax alone does NOT prevent post-auxiliary vertex collapse**: Softmax removes sign-orthant non-convexity and the finite-norm $u_k=0$ wall, and makes supervised CE $H(p^*, \sigma(u))$ globally convex in $(u, P)$ with zero finite saddles. However, its exact Jacobian Frobenius norm squared is $\|J_\sigma(u)\|_F^2 = S_2 - 2 S_3 + S_2^2$, whose **sharp** near-vertex upper bound for $\sigma_{\max} = 1 - \eta$ ($0 \le \eta \le \frac12$) is **$2\eta(1-\eta)$**—explicitly falsifying the draft's $\sqrt{2}\,\eta$ (binary $(1-\eta,\eta)$ attains $2\eta(1-\eta) > \sqrt{2}\,\eta$ for all $0 < \eta < 1 - 1/\sqrt{2}$). Under pure unsupervised affine-energy task loss, Softmax also saturates if logit gaps diverge; preventing vertex collapse requires persistent query supervision or a convex logit-space restoring barrier such as uniform Reverse-KL $D_{\mathrm{KL}}(\mathrm{Unif}\|\sigma(u))$.
4. **$S_d$ equivariance & Stage 12 unseen-mode (`e0`) obstruction**: The linear intertwiner characterization ($P\rho(\pi) = \Pi_\pi P \iff \rho(\pi)^\top w_{\pi(j)} = w_j$) and invariant-input uniform collapse are exact. However, independent rows do **not** make zero-shot `e0` transfer *algebraically impossible* (counterexample: $h = e_j$, $P = I_d$); the real obstruction under `train_safe=True` ($p_0^* \equiv 0$) is **training-data non-identification**. Likewise, a shared-weight scorer $s_j = \Phi_\theta(H, k_j)$ is automatically equivariant only to **reordering its key list** at fixed $H$; equivariance under **prompt text renaming** ($x \mapsto T_\pi x$, fixed canonical anchor list) requires the explicit **feature-key covariance identity** $\Phi_\theta(H(T_\pi x), k_{\pi(j)}) = \Phi_\theta(H(x), k_j)$.

### Verified Empirical Smoking Gun on Stage 12 Challenge Predictions (`0 / 96` Query Equivariance)

Direct inspection of `results_seed1/predictions/B+_challenge_set.jsonl` and `B0_challenge_set.jsonl` (all `768` challenge rows, including all `96` original / `7_symm_perm` pairs) reveals **100% total mode collapse** of every learned query head:

| Arm | Head 0 Argmax (`768` challenge rows) | Head 1 Argmax (`768` challenge rows) | Unique Top-1 Equivariance on `7_symm_perm` (`96` deranged pairs) | `(\hat p, C^*)` Exact | End-to-End `symm_perm_stability` (`96` pairs) |
|---|---:|---:|---:|---:|---:|
| **Arm B+** | `mode 7` (`768 / 768 = 100%`) | `mode 2` (`768 / 768 = 100%`) | **`0 / 96` (`0.0%`)** (both heads) | `52.2%` (`401/768`) | `36.5%` (`35/96`) |
| **Arm B0** | `mode 2` (`768 / 768 = 100%`) | `mode 2` (`768 / 768 = 100%`) | **`0 / 96` (`0.0%`)** (both heads) | `52.2%` (`401/768`) | `42.7%` (`41/96`) |
| **Arm O** (oracle $p^*$) | exact $p^*$ | exact $p^*$ | `96 / 96` (`100%`) | `100.0%` | `55.2%` (`53/96`) |
| **Arm A** (8-mode full) | N/A | N/A | N/A | N/A | `66.7%` (`64/96`) |

Because every challenge `7_symm_perm` permutation (`challenge_set.py:718`) is a derangement ($\pi(j) \neq j$ for all $j \in \{0,\dots,7\}$), a constant-argmax head **cannot** match $\pi(\arg\max \hat p(x))$ on a single pair. This cleanly isolates a catastrophic query-head failure (`0/96` equivariance, `52.2%` comparator accuracy) orthogonal to the Arm O readout/format bottleneck (`55.2%` stability, `(p*, C_theta) = 22.8%`).

---

## 1. Verdict Table

| Clause | Draft Claim | Verdict | Exact Proven / Corrected Statement |
|---|---|---|---|
| **1a. Fibers** | $2^{|\operatorname{supp}(p^*)|}$ sign-symmetric solutions & radial rays | **PROVEN / SHARPENED** | On $S^{d-1}$, the fiber $\{u : \|u\|_2 = 1,\, \hat p(u) = p^*\}$ is in exact bijection with $\{\pm 1\}^{\operatorname{supp}(p^*)}$ of cardinality $2^{|\operatorname{supp}(p^*)|}$, each spanning a positive ray $\{r u : r > 0\}$. (Piecewise fallback at $\|u\|_2 < 10^{-8}$ is separate.) |
| **1b. Midpoint non-convexity** | Strict non-convexity of MSE and $L_\varepsilon$ in $u$ and $P$ | **PROVEN / SHARPENED** | Exact binary witness $u^{(1)}=e_0+e_1, u^{(2)}=e_0-e_1$ yields midpoint squared $L_2$ error $1/2$ (coordinate-mean MSE $1/(2d)$) and exact smoothed-CE Jensen gap $\frac12\log\frac{((A+B)/2)^2}{AB} > 0$ for all $\varepsilon \in (0,1)$, lifting to $P$ via $P_i = u^{(i)} h^\top / \|h\|_2^2$. For general $t$ with $|\operatorname{supp}(t)| \ge 2$, flipping a **maximal-mass** coordinate $b \in \arg\max t$ strictly increases $L_\varepsilon$ for all $\varepsilon \in (0,1)$, whereas flipping a non-maximal active coordinate can **strictly decrease** $L_\varepsilon$ ($d=2, \varepsilon=1/2, t=(1/4,3/4)$). |
| **1c. Smoothed CE optimum** | $\hat p = p^*$ minimizes $L_\varepsilon$ | **FALSIFIED** (in general) | Exact KKT solution is $q^{\mathrm{opt}}_i = (t_i/c - \alpha)_+$ with $\sum_i (t_i/c - \alpha)_+ = 1$; thus $q^{\mathrm{opt}} = t$ **iff** $t$ is uniform on its positive support. Even a positive coordinate $t_i > 0$ can be zeroed out in $q^{\mathrm{opt}}$. |
| **2a. Zero-coordinate wall** | $\partial_k \hat p_j = 0$ and $\partial_k L_\varepsilon = 0$ on $u_k=0$; $\varepsilon=0$ blows up | **PROVEN / SHARPENED** | Exact Jacobian $\partial_k \hat p_j = \frac{2u_k}{r^2}(\delta_{jk}-\hat p_j)$ vanishes on $u_k=0$. Unsmoothed CE ($\varepsilon=0$) has $\partial_k L_0 = \frac{2u_k}{r^2} - \frac{2t_k}{u_k} \to \mp\infty$ for $t_k > 0$. Under $\varepsilon > 0$, $\partial_k L_\varepsilon = 0$ at $u_k=0$, with exact normal Hessian eigenvalue $\lambda_k^\perp = \frac{2}{r^2}(T - t_k/\alpha)$ that can be **negative, zero, or positive** (positive at $u=e_0, t=(1-s,s)$ for $0 < s < \frac{\alpha}{1+2\alpha}$). Points on $u_k=0$ can have nonzero tangential gradient, so the hyperplane is not globally stationary. |
| **2b. Width-$\sqrt{\varepsilon}$ dead zone & A100 spike** | $\varepsilon=10^{-5}$ creates a dead-zone of width $\sqrt{\varepsilon}$ | **FALSIFIED** (as stated) | $|x_k| = \sqrt{\alpha} = 1.118\times 10^{-3}$ is the **peak scale of a massive gradient spike** with leading coefficient $\alpha^{-1/2} = \mathbf{894.42}$ (not $447$): $r|\partial_k L_\varepsilon| = |t_k/\sqrt{\alpha} - 2\sqrt{\alpha}T|$. The central small-gradient band $|r\partial_k L_\varepsilon| \le \tau$ has half-width $\sim \frac{\tau\alpha}{2t_k} = O(\varepsilon/d)$. Genuine $O(\sqrt{\eta})$ gradient attenuation holds for **bounded-gradient** losses ($r|\partial_k(\Phi\circ\hat p)| \le 2\sqrt{q_k}\operatorname{osc}(\nabla\Phi)$). Global gradient clipping (`0.491`, `0.224` multipliers) is verified on A100; per-example spike occupancy & Adam momentum starvation remain unmeasured hypotheses. |
| **3a. Vertex & Jacobian bounds** | Affine extrema at vertices; $\|J_{\hat p}\|_F$ collapse vs Softmax | **PROVEN / FALSIFIED in part** | Affine bounds $\min_j m_j \le m^\top q \le \max_j m_j$ (equality iff supported on $\arg\min/\arg\max m$) and exact spherical identity $\|J_{\hat p}\|_F^2 = \frac{4}{r^2}(1 - \|q\|_2^2)$ with sharp near-vertex bound $\frac{2}{r}\sqrt{2\eta - \frac{d}{d-1}\eta^2}$ ($d\ge 2$) are **PROVEN**. For Softmax, $\|J_\sigma\|_F^2 = S_2 - 2S_3 + S_2^2$, whose sharp near-vertex bound for $0\le\eta\le\frac12$ is **$2\eta(1-\eta)$**, **falsifying** $\sqrt{2}\eta$. Softmax alone still saturates under unsupervised task loss. |
| **3b. Logit-space regularizers** | Shannon entropy vs Uniform Reverse-KL barrier | **PROVEN / SHARPENED** | Shannon penalty $-\lambda H(\sigma(u))$ is non-convex on $\mathbb{R}^d$ ($d\ge 2$) with vanishing vertex gradient $\lambda s_k(\log s_k + H(s)) \to 0$. Uniform Reverse-KL $\lambda(\mathrm{LSE}(u) - \frac1d\sum u_k - \log d)$ is convex in $u$, has non-vanishing restoring gradient $\lambda(s_k - 1/d) \to -\lambda/d$, guarantees denominator positivity $\lambda + v_k - \bar v > 0$ at any stationary point of $v^\top \sigma(u) + \lambda D_{\mathrm{KL}}(\mathrm{Unif}\|\sigma(u))$, yields elementary floor $\frac{\lambda}{d(\lambda + R)}$ and **sharp quadratic floor** $\frac{2\lambda}{d(\lambda + R + \sqrt{(\lambda+R)^2 - 4R\lambda/d})}$, and makes the full logit objective convex for $\lambda \ge R$. |
| **4. Softmax CE convexity & saddles** | Convex in $u$ and $P$, zero finite saddles, non-vanishing on $u_k=0$ | **PROVEN / QUALIFIED** | $\mathrm{LSE}$ is convex on $\mathbb{R}^d$, strictly convex modulo $\mathbb{R}\mathbf 1$ at interior mixing weights; exact first-order gap $C_t(v) - C_t(u) - (\sigma(u)-t)^\top(v-u) = D_{\mathrm{KL}}(\sigma(u)\|\sigma(v)) \ge 0$. For interior $t > 0$, $\nabla C_t = 0 \iff u = \log t + c\mathbf 1$ (global minimizers). For **boundary/sparse $t$**, **no finite stationary logits exist at all** (infimum $H(t)$ approached with $u_j - \max_i u_i \to -\infty$ on $t_j=0$). Convexity lifts to fixed-feature linear heads $P$ and empirical averages, **but** per-example non-stationarity does *not* lift (opposite-sign features can cancel at finite $P$). On $u_k=0$, $\partial_k C_t = \sigma_k(u) - t_k$ has no structural vanishing identity. |
| **5. $S_d$ equivariance obstruction** | Linear row symmetry, unseen `e0` obstruction, shared-key equivariance | **PROVEN / FALSIFIED in part** | Exact linear intertwiner $P\rho(\pi) = \Pi_\pi P \iff \rho(\pi)^\top w_{\pi(j)} = w_j$ (weakened for Softmax probabilities to centered $(I - \frac1d\mathbf 1\mathbf 1^\top)P$) and invariant-input constant-logit collapse are **PROVEN**. "Algebraic impossibility" of unseen `e0` transfer for independent rows is **FALSIFIED** ($h=e_j, P=I_d$); the real obstruction is **training-data non-identification**. Shared scorer $s_j=\Phi(H, k_j)$ guarantees **key-list reindexing** equivariance; **prompt-renaming** equivariance requires the explicit covariance identity $\Phi(H(T_\pi x), k_{\pi(j)}) = \Phi(H(x), k_j)$ (counterexample: $\Phi(H, k_j) = f(k_j)$). |

---

## 2. Stage 12 A100 X-Ray Diagnostics & Reconstructed Global Clipping

From `research/stage12_pilot/results_seed1/stage12_report.json` (`train_v12.py:515–520, 903–928`), `Arm B+` applies auxiliary smoothed CE (`aux_weight = 0.5`, $\varepsilon = 10^{-5}$, $d=8$) ONLY during zero-based steps `0..31` (reported updates `1..32`), with a **single shared global gradient clip** (`clip_norm = 1.0`) applied across `(R_E, P)` *after* logging pre-clip norms:

| Update | B+ `aux` | B+ Pre-Clip $\|G_P\|$ | B+ Pre-Clip $\|G_{R_E}\|$ | Reconstructed Global Clip Multiplier | B+ Post-Clip $\|G_{R_E}\|$ | B+ `p_ent` | B+ `p_max` | B0 `grad_P` | B0 `p_ent` | B0 `p_max` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 (`aux` ON) | `2.052` | `2.0234` | `0.2270` | **`0.49115`** | `0.11149` | `1.796` | `0.272` | `0.266` | `0.410` | `0.907` |
| 32 (`aux` ON) | `1.863` | `4.4559` | `0.3570` | **`0.22370`** | `0.07987` | `1.780` | `0.300` | `0.300` | `0.074` | `0.989` |
| 48 (`aux` OFF) | `0.000` | `0.6747` | `0.6625` | `1.00000` | `0.66254` | `0.744` | `0.778` | `0.058` | `0.046` | `0.994` |
| 64 (`aux` OFF) | `0.000` | `0.0947` | `0.8016` | `1.00000` | `0.80162` | `0.113` | `0.981` | `0.075` | `0.051` | `0.992` |
| 96 (`aux` OFF) | `0.000` | `0.0243` | `0.4498` | `1.00000` | `0.44980` | `0.028` | `0.996` | `0.030` | `0.064` | `0.989` |
| 128 (`aux` OFF) | `0.000` | `0.0158` | `0.3846` | `1.00000` | `0.38462` | `0.027` | `0.9965` | `0.056` | `0.199` | `0.957` |

**Epistemic boundary**:
- **Verified directly from saved logs**: (i) `B+` pre-clip $\|G_P\|$ jumped to `2.02–4.46` while `aux` stayed near $\log 8 \approx 2.08$ (`2.052 -> 1.863`), cutting the raw gradient passed to Adam for `R_E` by `2.04×` (update 16) and `4.47×` (update 32); (ii) the instant `aux` turned off after update 32, `p_ent` collapsed `1.780 -> 0.0269`, `p_max` spiked `0.300 -> 0.9965`, and `grad_P` crashed `4.456 -> 0.0158` (matching `B0`'s immediate collapse by update 32); (iii) at evaluation, all four learned heads were locked onto single constant vertices (`0/96` top-1 equivariance).
- **Not directly verified in saved logs (diagnostic requirements for Stage 13)**: saved diagnostics aggregate task + auxiliary gradients on different minibatches and do not record per-example $|x_k|/\sqrt{\alpha}$, batch gradient alignment $(\nabla L_i \cdot \nabla L_l)(h_i \cdot h_l)$ (note that opposite-sign logits alone do not imply gradient cancellation: flipping both $h \mapsto -h$ and $u \mapsto -u$ produces identical outer products!), $\|u\|_2$ radius trajectories, or Adam moment-normalized step sizes.

---

## 3. Complete Mathematical Analysis & Proofs

Throughout, fix $d \ge 1$, write $t = p^* \in \Delta^{d-1}$ ($\sum_{i=1}^d t_i = 1, t_i \ge 0$), $r = \|u\|_2 = (\sum_{i=1}^d u_i^2)^{1/2} > 0$, $x_k = u_k / r$, $q_j = \hat p_j(u) = u_j^2 / r^2 = x_j^2$, and for $\varepsilon \in (0, 1)$,
$$\alpha := \frac{\varepsilon}{d(1 - \varepsilon)} > 0, \qquad L_\varepsilon(u) := -\sum_{i=1}^d t_i \log\bigl((1-\varepsilon)q_i + \tfrac{\varepsilon}{d}\bigr) = -\log(1-\varepsilon) + F_\alpha(q),$$
where $F_\alpha(q) := -\sum_{i=1}^d t_i \log(q_i + \alpha)$.

### 3.1 Spherical-Square Fibers, KKT Thresholded Optimum, & Strict Midpoint Non-Convexity

1. **Exact Unit-Sphere Fiber Bijection (`sqSimplex_fiber_equiv_signs`)**:
   On $S^{d-1} = \{u \in \mathbb{R}^d : \|u\|_2^2 = 1\}$, $\hat p(u) = t \iff u_i^2 = t_i\ \forall i \iff u_i = 0$ for $t_i = 0$ and $u_i \in \{+\sqrt{t_i}, -\sqrt{t_i}\}$ for $t_i > 0$. This yields an explicit bijection between $\{u \in S^{d-1} : \hat p(u) = t\}$ and $\{\text{Bool}\}^{\{i : t_i > 0\}}$, establishing exact cardinality $2^{|\operatorname{supp}(t)|}$. Each unit solution $u$ generates an open positive ray $\{c u : c > 0\}$ on which $\hat p(cu) = t$. (The Stage 12 implementation `bridge_v12.py:1140` replaces $\hat p$ by uniform $\frac1d\mathbf 1$ when $\|u\|_2 < 10^{-8}$; all analytic statements below apply on the ordinary branch $\|u\|_2 > 10^{-8}$.)

2. **Exact KKT Minimizer of Prediction-Smoothed CE (`smoothCE_min_iff_threshold`, `smoothCE_self_min_iff`)**:
   Since $F_\alpha(q) = -\sum_i t_i \log(q_i + \alpha)$ is convex on $\Delta^{d-1}$ with partial derivatives $\partial_i F_\alpha(q) = -\frac{t_i}{q_i + \alpha}$, the KKT conditions for $q^{\mathrm{opt}} \in \Delta^{d-1}$ state that there exists a Lagrange multiplier $c > 0$ such that
   $$\frac{t_i}{q_i^{\mathrm{opt}} + \alpha} = c \quad (q_i^{\mathrm{opt}} > 0), \qquad \frac{t_i}{\alpha} \le c \quad (q_i^{\mathrm{opt}} = 0).$$
   Equivalently,
   $$q_i^{\mathrm{opt}} = \max\!\left(\frac{t_i}{c} - \alpha,\, 0\right), \qquad \sum_{i=1}^d \max\!\left(\frac{t_i}{c} - \alpha,\, 0\right) = 1.$$
   **Falsification of naive draft**: Setting $q^{\mathrm{opt}} = t$ satisfies KKT iff $t_i / (t_i + \alpha) = c$ for all $i \in \operatorname{supp}(t)$ (since $0/\alpha = 0 \le c$ holds automatically on $t_i = 0$). Because $x \mapsto \frac{x}{x+\alpha}$ is strictly increasing on $(0, \infty)$, all active ratios coincide **if and only if $t$ is uniform on its positive support**. In particular, sparse uniform targets (e.g., $t = \frac12(e_0 + e_1)$ in $d=8$) *do* have $q^{\mathrm{opt}} = t$, while non-uniform targets can even have positive coordinates thresholded to $q_i^{\mathrm{opt}} = 0$!

3. **Exact Binary Midpoint Gap & General Maximal-Coordinate Non-Convexity (`sqCE_midpoint_gap`, `sqCE_flip_argmax_strict`, `linearHead_midpoint_witness`)**:
   - **Binary two-mode witness** ($d \ge 2$, $t = \frac12(e_a + e_b)$ for $a \ne b$): Take $u^{(1)} = e_a + e_b$, $u^{(2)} = e_a - e_b$, midpoint $u^{\mathrm{mid}} = \frac12(u^{(1)} + u^{(2)}) = e_a \ne 0$. Notice the entire segment $(1-\theta)u^{(1)} + \theta u^{(2)} = e_a + (1 - 2\theta)e_b$ has norm $\ge 1$, strictly avoiding $0$.
     - Squared $L_2$ error: $\|\hat p(u^{(1)}) - t\|_2^2 = \|\hat p(u^{(2)}) - t\|_2^2 = 0$, while $\|\hat p(u^{\mathrm{mid}}) - t\|_2^2 = \frac12 > 0$ (coordinate-mean MSE $\frac{1}{2d} > 0$).
     - Smoothed CE ($\varepsilon \in (0,1)$): Writing $A = 1 - \varepsilon + \frac{\varepsilon}{d}$ and $B = \frac{\varepsilon}{d}$, the endpoints predict $\frac{A+B}{2}$ on both $a$ and $b$, while the midpoint predicts $(A, B)$. By strict AM–GM ($A - B = 1 - \varepsilon > 0$),
       $$L_\varepsilon(u^{\mathrm{mid}}) - \frac12\bigl(L_\varepsilon(u^{(1)}) + L_\varepsilon(u^{(2)})\bigr) = \frac12\log\!\frac{((A+B)/2)^2}{AB} > 0.$$
       At Stage 12 parameters ($d=8, \varepsilon=10^{-5}$), the midpoint barrier height is $\frac12\log\bigl(\frac{0.50000125^2}{0.99999125 \times 1.25\times 10^{-6}}\bigr) \approx \mathbf{6.103\text{ nats}}$.
   - **General target ($|\operatorname{supp}(t)| \ge 2$, ALL $\varepsilon \in (0,1)$)**: Let $b \in \arg\max_i t_i$, so $0 < t_b < 1$. Take $u^{(1)}_i = \sqrt{t_i}$ and $u^{(2)}$ with only coordinate $b$ negated. Their midpoint $u^{\mathrm{mid}}$ satisfies $\|u^{\mathrm{mid}}\|_2^2 = 1 - t_b > 0$ and yields $q'_b = 0$, $q'_i = \frac{t_i}{1 - t_b}$ ($i \ne b$). Since $g_i = -\frac{t_i}{t_i+\alpha}$ attains its minimum at $i = b$ and $q'_i - t_i \ge 0$ for $i \ne b$ with $\sum_{i\ne b}(q'_i - t_i) = t_b$, we get
     $$\nabla F_\alpha(t)^\top (q' - t) = \sum_{i\ne b}(g_i - g_b)(q'_i - t_i) \ge 0.$$
     By strict concavity of $\log$ at $i = b$ ($q'_b + \alpha = \alpha \ne t_b + \alpha$, $t_b > 0$), $F_\alpha(q') - F_\alpha(t) > \nabla F_\alpha(t)^\top(q' - t) \ge 0$.
   - **Counterexample for arbitrary non-maximal flip**: Take $d = 2$, $\varepsilon = \frac12$ ($\alpha = \frac12$), $t = (\frac14, \frac34)$, and flip coordinate $0$ ($t_0 = \frac14 < \frac34$). At the endpoints $q = t$, the smoothed prediction is $(\frac38, \frac58)$; at the midpoint $q' = (0, 1)$, the smoothed prediction is $(\frac14, \frac34) = t$, so the midpoint **strictly reduces** $L_\varepsilon$!
   - **Lift to linear weights $P$**: For any fixed feature $h \in \mathbb{R}^D \setminus \{0\}$, setting $P_k = \frac{1}{\|h\|_2^2} u^{(k)} h^\top$ ($k = 1, 2$) maps $h \mapsto u^{(k)}$ and $\frac12(P_1 + P_2) h = u^{\mathrm{mid}}$, proving strict non-convexity of $P \mapsto L_\varepsilon(P h)$ and $P \mapsto \|\hat p(P h) - t\|_2^2$.

---

### 3.2 Exact Jacobian, $\varepsilon = 0$ vs. $\varepsilon > 0$ Zero-Coordinate Wall, Spike Scale (`894.42`), & Stationary Set

1. **Exact Partial Derivative & Radial Nullity (`sqSimplex_partial`, `sqSimplex_radial_null`)**:
   For $u \ne 0$,
   $$\frac{\partial \hat p_j}{\partial u_k}(u) = \frac{2 u_k}{r^2}\bigl(\delta_{jk} - \hat p_j(u)\bigr), \qquad \sum_{k=1}^d \frac{\partial \hat p_j}{\partial u_k}(u)\, u_k = 0.$$
   For any $C^1$ loss $\Phi$ near $q = \hat p(u)$ with $g_j = \partial_j \Phi(q)$,
   $$\frac{\partial (\Phi \circ \hat p)}{\partial u_k}(u) = \frac{2 u_k}{r^2}\left(g_k - \sum_{j=1}^d q_j g_j\right).$$

2. **Unsmoothed CE ($\varepsilon = 0$) vs. Smoothed CE ($\varepsilon > 0$)**:
   - **$\varepsilon = 0$** (finite-loss domain $u_i \ne 0$ for all $i \in \operatorname{supp}(t)$): $L_0(u) = \log r^2 - \sum_{i : t_i > 0} t_i \log u_i^2$, so for $t_k > 0$,
     $$\frac{\partial L_0}{\partial u_k}(u) = \frac{2 u_k}{r^2} - \frac{2 t_k}{u_k} \xrightarrow{u_k \to 0^\pm} \mp \infty.$$
     There is no zero-gradient barrier at $\varepsilon = 0$; the only finite-domain stationary points satisfy $\hat p(u) = t$.
   - **$\varepsilon \in (0, 1)$ (`sqCE_partial`, `sqCE_wall_eigen`, `sqCE_spike_eval`)**: Defining $T(q) := \sum_{i=1}^d \frac{t_i q_i}{q_i + \alpha} \in [0, \frac{1}{1+\alpha}]$,
     $$r\,\frac{\partial L_\varepsilon}{\partial u_k}(u) = 2 x_k T(q) - \frac{2 t_k x_k}{x_k^2 + \alpha}.$$
     - **Exact zero normal derivative**: At $u_k = 0$ ($x_k = 0$), $\partial_k L_\varepsilon(u) = 0$ identically.
     - **Exact normal Hessian eigenvalue**: All mixed entries $\partial^2_{jk} L_\varepsilon$ ($j \ne k$) vanish when $u_k = 0$, so $e_k$ is an exact eigenvector of $\nabla^2 L_\varepsilon(u)$ with eigenvalue
       $$\lambda_k^\perp = \frac{2}{r^2}\left(T(q) - \frac{t_k}{\alpha}\right).$$
       *Counterexample to "always negative curvature for $t_k > 0$"*: for $d = 2$, $u = e_0$ ($q = (1, 0)$), $t = (1-s, s)$, we have $T = \frac{1-s}{1+\alpha}$ and $\lambda_1^\perp = \frac{2}{r^2}\frac{\alpha - s(1+2\alpha)}{\alpha(1+\alpha)} > 0$ whenever $0 < s < \frac{\alpha}{1+2\alpha}$ (positive curvature = local minimum normal to the wall!).
     - **Exact spike evaluation at $x_k^2 = \alpha$ (falsifying width-$\sqrt{\varepsilon}$ dead zone)**: The singular term $\frac{2 t_k |x_k|}{x_k^2 + \alpha}$ attains its maximum at $|x_k| = \sqrt{\alpha}$, where
       $$r\left|\frac{\partial L_\varepsilon}{\partial u_k}(u)\right| = \left|\frac{t_k}{\sqrt{\alpha}} - 2\sqrt{\alpha}\,T(q)\right|.$$
       At Stage 12 parameters ($d = 8, \varepsilon = 10^{-5}$): $\alpha = 1.2500125 \times 10^{-6}$, $\sqrt{\alpha} = 1.11804 \times 10^{-3}$, and $\alpha^{-1/2} = \mathbf{894.42}$ (so for $t_k = 0.5$, the spike reaches $\approx 447 / r$). The central small-gradient band $|r\partial_k L_\varepsilon| \le \tau$ has asymptotic half-width $\frac{\tau\alpha}{2 t_k} = O(\varepsilon/d)$ as $\alpha \downarrow 0$.

3. **Complete Stationary-Set Classification for $L_\varepsilon(u)$ (`sqCE_stationary_iff`)**:
   Let $A = \{i : q_i > 0\}$ be the active support face of $u \ne 0$, and $t(A) = \sum_{i \in A} t_i$. Then $\nabla L_\varepsilon(u) = 0$ iff either:
   - $t(A) = 0$ (all mass on target-zero modes: global maximum of $L_\varepsilon$, flat within $\{u : \operatorname{supp}(u) \subseteq A\}$, negative normal curvature $-\frac{2 t_j}{\alpha r^2}$ on every $t_j > 0$); OR
   - $t(A) > 0$, in which case stationarity holds **if and only if**
     $$c := T(q) = \frac{t(A)}{1 + |A|\alpha}, \qquad q_i = \frac{t_i}{c} - \alpha > 0 \quad (\forall i \in A).$$
   For any stationary point with $t(A) > 0$, the exact Hessian satisfies $\nabla^2 L_\varepsilon(u) = \frac{2}{r^2}\bigl[B - 2(vv^\top B + B vv^\top) + 2 Q W Q\bigr]$ (where $v = u/r$, $Q = I - vv^\top$, $B = \operatorname{diag}(T - \frac{t_i}{q_i+\alpha})$, $W = \operatorname{diag}(\frac{t_i q_i}{(q_i+\alpha)^2})$). On active angular directions $h \perp u$ supported in $A$, the quadratic form is $\frac{4}{r^2}\sum_{i\in A}\frac{t_i q_i}{(q_i+\alpha)^2} h_i^2 > 0$, the radial direction $u$ is null, and each omitted coordinate $j \notin A$ has eigenvalue $\frac{2}{r^2}(c - t_j/\alpha)$. Hence the stationary point is a **global minimum** iff $t_j \le \alpha c$ for all $j \notin A$ (precisely KKT), and a **saddle** (or angular maximum on a singleton face when all omitted normals are strictly negative) whenever any omitted $t_j > \alpha c$.

4. **Bounded-Gradient Losses (`sqLoss_grad_bound`)**:
   For any smooth downstream loss $\Phi(q)$ with gradient oscillation $\operatorname{osc}(g) = \max_i g_i - \min_i g_i$, since $g_k - \sum_j q_j g_j = \sum_j q_j(g_k - g_j)$ satisfies $|g_k - \sum_j q_j g_j| \le (1 - q_k)\operatorname{osc}(g) \le \operatorname{osc}(g)$,
   $$r\left|\frac{\partial (\Phi \circ \hat p)}{\partial u_k}(u)\right| \le 2\sqrt{q_k}\,(1 - q_k)\operatorname{osc}(g) \le 2\sqrt{q_k}\,\operatorname{osc}(g).$$
   On the post-step-32 task loss $\Phi(q) = \mathcal{L}_{\mathrm{task}}(m^\top q)$ (where $g \propto m$ is bounded), this produces genuine $O(\sqrt{\eta})$ gradient death wherever $q_k \le \eta$ ($|x_k| \le \sqrt{\eta}$).

---

### 3.3 Vertex Attractors, Sharp Frobenius Jacobian Bounds, & Regularizer Contrast

1. **Affine-Energy Extreme-Point Theorem (`affine_energy_bounds`)**:
   For any $m \in \mathbb{R}^d$ ($d \ge 1$) and $q \in \Delta^{d-1}$,
   $$\min_j m_j \le \sum_{j=1}^d m_j q_j \le \max_j m_j,$$
   attained at vertices $e_{j^*}$ (and more generally iff $\operatorname{supp}(q) \subseteq \arg\min m$ or $\arg\max m$). For linear energy $m^\top \hat p(u)$, every vertex $e_i$ is stationary with angular Hessian eigenvalues $2(m_k - m_i)/r^2$ ($k \ne i$).

2. **Spherical-Square Exact Frobenius Identity & Sharp Near-Vertex Bound (`sqJac_frob_sq`, `sqJac_vertex_bound`)**:
   For any $u \ne 0$,
   $$\|J_{\hat p}(u)\|_F^2 := \sum_{j=1}^d \sum_{k=1}^d \left(\frac{\partial \hat p_j}{\partial u_k}(u)\right)^2 = \frac{4}{r^2}\left(1 - \sum_{k=1}^d q_k^2\right) = \frac{4}{r^2}\bigl(1 - \|q\|_2^2\bigr).$$
   Near any vertex $q_{j^*} = 1 - \eta$ ($\eta \in [0, 1]$, $d \ge 2$), Cauchy–Schwarz on the $d - 1$ tail coordinates gives $\sum_{k \ne j^*} q_k^2 \ge \frac{\eta^2}{d - 1}$, yielding the **sharp** bound (attained by a uniform tail):
   $$\|J_{\hat p}(u)\|_F^2 \le \frac{4}{r^2}\left(2\eta - \frac{d}{d - 1}\eta^2\right) \le \frac{8\eta}{r^2},$$
   and entrywise $|\partial_k \hat p_j(u)| \le \frac{2\sqrt{q_k}(1 - q_k)}{r}$ (giving $\le \frac{2\sqrt{\eta}}{r}$ for $k \ne j^*$ and $\le \frac{2\eta}{r}$ for $k = j^*$).

3. **Softmax Exact Frobenius Identity & Sharp Near-Vertex Bound (`softmaxJac_frob_sq`, `softmaxJac_vertex_bound`)**:
   Writing $s = \sigma(u)$, $J_\sigma(u)_{jk} = s_k(\delta_{jk} - s_j)$, $S_2 = \sum_k s_k^2$, $S_3 = \sum_k s_k^3$,
   $$\|J_\sigma(u)\|_F^2 = S_2 - 2 S_3 + S_2^2.$$
   - **Falsification of draft's $\sqrt{2}\,\eta$**: On $s = (1-\eta, \eta)$ ($d=2$), $\|J_\sigma\|_F^2 = 4\eta^2(1-\eta)^2$, so $\|J_\sigma\|_F = 2\eta(1-\eta) > \sqrt{2}\,\eta$ for all $0 < \eta < 1 - 1/\sqrt{2} \approx 0.2929$ (and approached arbitrarily closely in $d \ge 3$ by positive softmax tails).
   - **Exact algebraic proof of sharp bound $\|J_\sigma\|_F \le 2\eta(1-\eta)$ for ALL $d \ge 1$ and $0 \le \eta \le \frac12$**:
     Put $s_{j^*} = 1 - \eta$, $T_2 = \sum_{k \ne j^*} s_k^2$, $T_3 = \sum_{k \ne j^*} s_k^3$, $S_2^* = (1-\eta)^2 + \eta^2$, $S_3^* = (1-\eta)^3 + \eta^3$. Then
     $$4\eta^2(1-\eta)^2 - (S_2 - 2 S_3 + S_2^2) = (\eta^2 - T_2)(1 + S_2^* + S_2) - 2(\eta^3 - T_3).$$
     Since
     $$3\eta(\eta^2 - T_2) - 2(\eta^3 - T_3) = \eta^3 - 3\eta T_2 + 2 T_3 = \sum_{j \ne j^*} s_j\left[\left(\sum_{k \ne j^*, j} s_k\right)^2 - \sum_{k \ne j^*, j} s_k^2\right] \ge 0,$$
     and $1 + S_2^* + S_2 - 3\eta \ge (1 - 2\eta)(3 - \eta) + \eta^2 \ge 0$ for $\eta \in [0, \frac12]$ (with $\eta^2 - T_2 \ge 0$), we obtain $\|J_\sigma(u)\|_F^2 \le 4\eta^2(1-\eta)^2$.
   - **Consequence**: Softmax alone does **not** eliminate post-auxiliary vertex gradient death under pure unsupervised task loss if logit gaps diverge.

4. **Shannon Entropy vs. Uniform Reverse-KL Log-Barrier in Logit Space (`uniformKL_logit_grad`, `uniformKL_stationary_floor`)**:
   Compare minimizing $v^\top \sigma(u) + R(u)$ ($R_{\mathrm{osc}} = \operatorname{osc}(v) = v_{\max} - v_{\min}$, $\lambda > 0$):
   - **Shannon penalty** $R_{\mathrm{Sh}}(u) = -\lambda H(\sigma(u)) = \lambda \sum_k s_k \log s_k$:
     - Non-convex in $u \in \mathbb{R}^d$ for $d \ge 2$ (bounded non-constant function on $\mathbb{R}^d$ cannot be convex);
     - Logit gradient $\lambda s_k(\log s_k + H(s)) \to 0$ as $s_k \to 0$ (still vanishes at vertices!);
     - Probability-space Gibbs minimizer $s_k \propto e^{-v_k/\lambda}$ has exponential worst-coordinate floor $\frac{1}{1 + (d-1)e^{R_{\mathrm{osc}}/\lambda}}$.
   - **Uniform Reverse-KL (Uniform Cross-Entropy) barrier** $R_{\mathrm{RKL}}(u) = \lambda D_{\mathrm{KL}}(\mathrm{Unif}\|\sigma(u)) = \lambda\bigl(\mathrm{LSE}(u) - \frac1d\sum_k u_k - \log d\bigr)$:
     - **Convex in $u \in \mathbb{R}^d$** (strictly modulo $\mathbb{R}\mathbf 1$);
     - **Non-vanishing restoring logit gradient** $\partial_k R_{\mathrm{RKL}}(u) = \lambda(s_k - \frac1d) \to -\frac{\lambda}{d} < 0$ as $s_k \to 0$;
     - At any stationary logit vector $u$ of $v^\top \sigma(u) + \lambda D_{\mathrm{KL}}(\mathrm{Unif}\|\sigma(u))$, $\partial_k = s_k(v_k - \bar v) + \lambda(s_k - \frac1d) = 0$ yields
       $$s_k(\lambda + v_k - \bar v) = \frac{\lambda}{d}.$$
       Since $s_k > 0$ and $\lambda/d > 0$, this **automatically proves** $\lambda + v_k - \bar v > 0$! Using $v_k - \bar v \le R_{\mathrm{osc}}(1 - s_k) \le R_{\mathrm{osc}}$ gives both the elementary floor and the **sharp quadratic floor** (attained at $v_k = R_{\mathrm{osc}}$ and $v_j = 0$ for $j \ne k$):
       $$s_k \ge \frac{2\lambda}{d\left(\lambda + R_{\mathrm{osc}} + \sqrt{(\lambda + R_{\mathrm{osc}})^2 - 4 R_{\mathrm{osc}} \lambda / d}\right)} \ge \frac{\lambda}{d(\lambda + R_{\mathrm{osc}})} > 0.$$
     - Moreover, the directional second derivative of $v^\top\sigma(u) + R_{\mathrm{RKL}}(u)$ is $\sum_i s_i(\lambda + v_i - \bar v)(a_i - s^\top a)^2$, proving global convexity in $u$ whenever $\lambda \ge R_{\mathrm{osc}}$.
   - **Tradeoff with $L_2$ logit penalty $\frac{\beta}{2}\|u\|_2^2$**: An $L_2$ penalty removes the common-shift degeneracy $u \mapsto u + c\mathbf 1$ and bounds stationary logits $|u_k| \le \frac{R_{\mathrm{osc}}}{4\beta}$, but penalizes correct margins as well. Uniform Reverse-KL is algebraically identical to **label-smoothed target CE** $\tilde t = (1-\delta)t + \frac{\delta}{d}\mathbf 1$ when paired with persistent query supervision (mixing weight $\delta$ explicitly trades sparse energy bias vs. boundary restoring force). Note also that the per-example stationary floor holds for free logits and linear energy; shared nonlinear parameter stationarity does not enforce it pointwise per example.

---

### 3.4 Softmax Convexity, Exact KL First-Order Gap, & Sparse-Target Qualification

For $d \ge 1$, $\mathrm{LSE}(u) = \log \sum_{k=1}^d e^{u_k}$, $\sigma_j(u) = e^{u_j}/\sum_k e^{u_k}$, and $C_t(u) = \mathrm{LSE}(u) - \sum_k t_k u_k = H(t, \sigma(u))$:

1. **Full Convexity & Strictness Modulo $\mathbb{R}\mathbf 1$ (`lse_convex`, `lse_strict_convex_mod_const`, `softmaxCE_convex`)**:
   For all $u, v \in \mathbb{R}^d$ and $\theta \in [0, 1]$,
   $$\mathrm{LSE}((1-\theta)u + \theta v) \le (1-\theta)\mathrm{LSE}(u) + \theta\,\mathrm{LSE}(v),$$
   with **strict** inequality for $\theta \in (0, 1)$ **if and only if** $u - v$ is not a constant vector ($\exists j, k,\ u_j - v_j \ne u_k - v_k$). Hence $C_t$ is convex in $u$, strictly convex modulo $\mathbb{R}\mathbf 1$, and lifts to any fixed-feature linear head $P \mapsto C_t(P h)$ and any positive-weight empirical average (`softmaxCE_linear_empirical_convex`).

2. **Exact First-Order KL Gap & Zero Finite Interior Saddles (`softmaxCE_partial`, `softmaxCE_firstOrderGap`, `softmaxCE_critical_iff`, `softmaxCE_sparse_no_finite_stationary`)**:
   The exact partial derivative is $\partial_k C_t(u) = \sigma_k(u) - t_k$, and for ALL $u, v \in \mathbb{R}^d$,
   $$C_t(v) - C_t(u) - \sum_{k=1}^d (\sigma_k(u) - t_k)(v_k - u_k) = D_{\mathrm{KL}}\bigl(\sigma(u)\,\|\,\sigma(v)\bigr) \ge 0.$$
   Consequently:
   - Any stationary point ($\sigma(u) = t$) is automatically a **global minimizer** ($C_t(v) \ge C_t(u)\ \forall v$).
   - **Interior targets ($t_k > 0\ \forall k$)**: $\nabla C_t(u) = 0 \iff \exists c \in \mathbb{R},\ \forall k,\ u_k = \log t_k + c$ (unique minimizing line).
   - **Boundary / sparse targets ($\exists k,\ t_k = 0$ — the actual Stage 12 case!)**: Since $\sigma_k(u) > 0$ for all finite $u$, **no finite stationary logit vector exists at all** ($\nabla C_t(u) \ne 0\ \forall u \in \mathbb{R}^d$). The infimum $H(t) = -\sum_{i:t_i>0} t_i \log t_i$ is approached by sequences with $u_j - \max_i u_i \to -\infty$ on $t_j = 0$ and $u_j - u_i \to \log(t_j/t_i)$ on $t_i, t_j > 0$. (Important qualification: this per-example non-stationarity does **not** lift to empirical risk over shared weights $P$—e.g. two examples $h_1 = +e_0, h_2 = -e_0$ with identical sparse targets have cancelling gradients at $P = 0$, a finite global minimizer!)
   - **Coordinate hyperplane contrast (`softmaxCE_coord_zero_nonvanishing`)**: On $u_k = 0$, $\partial_k C_t(u) = \sigma_k(u) - t_k$ never vanishes identically on the hyperplane (for $d \ge 2$, $\partial_k C_t(u) = 0 \iff \sigma_k(u) = t_k$).

---

### 3.5 $S_d$-Permutation Equivariance Obstruction & Shared-Scorer Covariance

Let $\pi \in S_d$ act on $\mathbb{R}^d$ by $(\Pi_\pi z)_i := z_{\pi^{-1}(i)}$ (equivalently $(\Pi_\pi z)_{\pi(j)} = z_j$).

1. **Exact Linear Intertwiner Characterization (`intertwiner_iff_rows`)**:
   For any representation $\rho : S_d \to \mathbb{R}^{D \times D}$ and linear head $P \in \mathbb{R}^{d \times D}$ with rows $w_j = P_{j,\cdot}$,
   $$\forall \pi \in S_d,\ \forall h \in \mathbb{R}^D,\quad P(\rho(\pi) h) = \Pi_\pi(P h) \quad \Longleftrightarrow \quad \forall \pi \in S_d,\ \forall j,\quad \rho(\pi)^\top w_{\pi(j)} = w_j.$$
   Hence $w_0$ is fixed by the dual stabilizer $\mathrm{Stab}_{S_d}(0) \cong S_{d-1}$ and every row $w_j$ lies in the single orbit $w_j = \rho(\tau_j)^{-\top} w_0$ ($\tau_j(0) = j$). For equivariance of **Softmax probabilities** alone (which are invariant under constant shifts $u \mapsto u + c\mathbf 1$), it suffices that the centered matrix $(I - \frac1d\mathbf 1\mathbf 1^\top)P$ intertwines.

2. **Invariant-Input Constant-Logit Collapse (`invariant_input_constant`)**:
   If $P$ is $S_d$-equivariant and $h \in \mathbb{R}^D$ is $S_d$-invariant ($\rho(\pi) h = h\ \forall \pi$), then $(P h)_i = (P h)_j$ for all $i, j$. Therefore $\sigma(P h) = \frac1d\mathbf 1$ unconditionally, and $\hat p(P h) = \frac1d\mathbf 1$ whenever $P h \ne 0$ (and via the Stage 12 fallback at $P h = 0$).

3. **Unseen-Mode (`e0`) Obstruction = Non-Identification, NOT Algebraic Impossibility**:
   - **Falsification of "algebraic impossibility"**: If $h = e_j$ (permuted basis) and $P = I_d$, independent rows transfer zero-shot to mode $0$ with 100% accuracy.
   - **Actual Stage 12 obstruction (`train_safe=True`)**: Every training row has $t_0 = 0$. Under sparse Softmax CE, a single example contributes row-0 gradient $\sigma_0(u) h$, strictly decreasing $w_0^\top h$ along $+h$ (though across multiple examples opposite-sign feature inner products can cancel). Under smoothed spherical CE, $\partial_0 L_\varepsilon = \frac{2 u_0 T}{r^2}$ pulls $u_0$ toward $0$. Without weight tying across modes, the training objective provides zero identification of any positive activation rule for `e0`.

4. **Shared-Weight Key-Reindex vs. Prompt-Rename Equivariance (`sharedScorer_reindex`, `sharedScorer_rename`)**:
   Let $s_j(H, k) = \Phi(H, k_j)$ use a single shared scalar scorer $\Phi$.
   - **Key-list reindexing (automatic)**: Reordering the key tuple $k \mapsto \Pi_\pi k$ at fixed $H$ produces $s(H, \Pi_\pi k) = \Pi_\pi s(H, k)$ and $\sigma(s(H, \Pi_\pi k)) = \Pi_\pi \sigma(s(H, k))$ identically.
   - **Prompt-text renaming (requires explicit covariance)**: On `7_symm_perm`, the prompt changes $x \mapsto T_\pi x$ (changing $H(x) \mapsto H(T_\pi x)$) while the anchor dictionary $(k_0, \dots, k_7)$ stays in canonical order! Exact prompt-rename equivariance $\sigma(s(H(T_\pi x), k)) = \Pi_\pi \sigma(s(H(x), k))$ holds if and only if (up to a common shift) $\Phi$ satisfies the **feature-key covariance identity**
     $$\Phi\bigl(H(T_\pi x),\, k_{\pi(j)}\bigr) = \Phi\bigl(H(x),\, k_j\bigr),$$
     which is guaranteed whenever there exists a symmetry operator $U_\pi$ with $H(T_\pi x) = U_\pi H(x)$, $k_{\pi(j)} = U_\pi k_j$, and $\Phi(U_\pi H, U_\pi k) = \Phi(H, k)$. *Counterexample without covariance*: $\Phi(H, k_j) = f(k_j)$ (ignoring $H$) satisfies key-reindexing identically yet fails prompt renaming completely.

---

## 4. Exact Stage 13 Query-Head Prescription (Zero-Parser, Orthogonal to Arm O Readout)

Consistent with `STAGE12_A100_ANALYSIS.md`, Stage 13 must fix the **Arm O readout representation** (`R_E` non-linear scalar value encoder + syntax preservation) and the **query head** orthogonally, keeping `Arm O` and the 2×2 replacement matrix as mandatory controls:

1. **Prompt-Only, Mode-Shared, Role-Conditioned Cross-Token Softmax Head**:
   - Replace the single prompt-end vector $h_*$ linear map $P \in \mathbb{R}^{2 \times 8 \times D}$ and spherical-square map with a **Softmax head cross-attending over all prompt tokens $H_{1:L}$** (extracted before the RF write; strictly masking padding, RF carrier slots, and teacher-forced answer tokens).
   - **Zero-parser anchor keys $k_0, \dots, k_7$**: Offline, pass `"e0"` through `"e7"` through the pinned Qwen tokenizer and frozen early layers in identical neutral carrier contexts, pooling each by the same rule to obtain frozen anchor representations $k_j \in \mathbb{R}^D$.
   - **Weight-tied role-conditioned scorer**: For each query role $a \in \{1, 2\}$ (binding `(P, P)` for P1/P3 and `(A, B)` for P2; see `data_loader.py:643`), compute a shared mode-role query $q_{a,j} = \psi_\theta(k_j, r_a)$, cross-attend over $H_{1:L}$ with a learned null/absence key-value slot, and map the attended context to a scalar logit $s_{a,j} = \Phi_\theta(H_{1:L}, k_j, r_a)$ with **identical parameters $\theta$ across all 8 modes $j \in \{0,\dots,7\}$**. Output $\hat p_a = \operatorname{Softmax}(s_a) \in \Delta^7$.
2. **Pre-Training Frozen-Anchor Symmetry Diagnostics (Qwen3.5-4B Specific)**:
   - Because Qwen's pinned pretokenizer splits letters from single digits (`"e"` + `"0"`..`"7"`), and digits `0..7` also appear in numerical coefficients and thresholds, frozen anchors $k_j$ are a **testable lexical signal**, not an automatically exact orthogonal $S_8$ representation.
   - Before trusting zero-shot transfer, log: (i) carrier-context tokenization of `"e0".."e7"`, (ii) the $8 \times 8$ anchor Gram matrix $G_{ij} = \langle k_i, k_j \rangle$ (exact orthogonal permutation realization requires constant diagonal and constant off-diagonal), and (iii) rename residuals on complete prompts.
3. **Persistent Tapered Softmax CE + Reverse-KL Barrier Ablation (No Step-32 Cliff)**:
   - Eliminate the abrupt step-32 auxiliary cutoff that triggered `B+`'s collapse.
   - **Recommended schedule**: Softmax log-CE with auxiliary weight `0.5` for steps `1..32`, linear taper `0.5 -> 0.1` over steps `33..64`, and hold at `0.1` through step `128`.
   - **Label-smoothing / Uniform Reverse-KL ablation**: Use target $\tilde t = (1-\delta)t + \frac{\delta}{8}\mathbf 1$ and compare $\delta = 0$ vs. $\delta = 0.005$ at matched budget (implementing persistent target CE plus explicit uniform Reverse-KL pressure while monitoring sparse-energy bias and comparator margins).
   - **Controls**: Include a prompt-end linear Softmax control under the identical supervision schedule to cleanly separate Softmax-vs-spherical gains from cross-token attention gains, and separate gradient clipping for `(R_E)` vs. `(query head)` so query-head spikes never starve readout updates.
4. **Decoupled Evaluation Protocol**:
   - Preserve strict `e0` holdout for zero-shot claims; tune architecture and schedule via leave-one-seen-mode-out dev splits.
   - Score query heads directly (independent of readout): per-head TV equivariance $\frac12\|\hat p(T_\pi x) - \Pi_\pi \hat p(x)\|_1$, unique top-1 equivariance, newly active `e0` probability mass, energy error $|m^\top(\hat p - p^*)|$, and `(\hat p, C^*)` (always pairing equivariance with accuracy, since a uniform head passes equivariance trivially).
   - Add single-factor OOD dev probes decomposing Condition 8 (`8_ood_template`, where `B+` got `5/96` exact, `49/96` legal) into support, term order, decimal precision, multiplication notation, and phrasing.
   - Retain `Arm O` and the 2×2 matrix: passing the end-to-end `symm_perm_stability >= 90%` gate (`>= 87/96` legal agreeing pairs) requires fixing **both** query equivariance and Arm O readout legality/calibration.

---

## 5. Lean 4.36.0 Formalization Map (`Stage12Math.C3`)

All core mathematical theorems and counterexamples above are formalized in [`research/stage12_math/formal/C3_SimplexSaddleSoftmax.lean`](../formal/C3_SimplexSaddleSoftmax.lean) with zero `sorry`, zero extra axioms, and `#print axioms` on every public theorem:

| Lean Public Theorem (`Stage12Math.C3.*`) | Mathematical Content |
|---|---|
| `sqSimplex_mem_simplex` | $\hat p(u) \in \Delta^{d-1}$ and $\hat p_j(u) \le 1$ for all $u \ne 0$ |
| `sqSimplex_sign_scale_invariant` | $\hat p(c \cdot (s \odot u)) = \hat p(u)$ for $c \ne 0$, $s_i^2 = 1$ |
| `sqSimplex_fiber_equiv_signs`, `sqSimplex_fiber_card` | Exact bijection between unit fiber $\{u \in S^{d-1} : \hat p(u) = t\}$ and `({i // 0 < t i} → Bool)`, proving exact cardinality $2^{|\operatorname{supp}(t)|}$ |
| `smoothCE_min_iff_threshold` | KKT optimality: $q \in \Delta^{d-1}$ minimizes $F_\alpha$ iff $\exists c > 0,\ \forall i,\ q_i = \max(t_i/c - \alpha, 0)$ |
| `smoothCE_self_min_iff` | $\hat p = t$ minimizes $F_\alpha$ iff $t$ is uniform on its positive support |
| `sqCE_midpoint_gap` | Exact binary midpoint squared $L_2$ error $1/2 > 0$ and exact smoothed-CE barrier $\frac12\log\frac{((A+B)/2)^2}{AB} > 0$ ($\forall \varepsilon \in (0,1)$) |
| `sqCE_flip_argmax_strict` | General non-convexity: for any $t$ with $|\operatorname{supp}(t)| \ge 2$ and $\varepsilon \in (0,1)$, flipping a maximal-mass coordinate strictly increases $L_\varepsilon$ |
| `sqCE_nonmax_flip_counterexample` | Explicit falsification counterexample ($d=2, \varepsilon=1/2, t=(1/4,3/4)$) where flipping the non-maximal active coordinate strictly *decreases* $L_\varepsilon$ |
| `linearHead_midpoint_witness` | Fixed-$h \ne 0$ lift of strict non-convexity (both squared error and $L_\varepsilon$) to linear weight matrices $P \in \mathbb{R}^{d \times D}$ |
| `sqSimplex_partial`, `sqSimplex_radial_null` | Exact coordinate `HasDerivAt` formula $\partial_k \hat p_j = \frac{2u_k}{r^2}(\delta_{jk} - \hat p_j)$, vanishing on $u_k = 0$, and Euler radial nullity |
| `sqCE_partial`, `sqCE_spike_eval`, `sqCE_wall_second_deriv` | Exact coordinate `HasDerivAt` $r\partial_k L_\varepsilon = 2 x_k T - \frac{2 t_k x_k}{x_k^2 + \alpha}$ (vanishing identically at $u_k=0$), exact spike evaluation $|t_k/\sqrt{\alpha} - 2\sqrt{\alpha}T|$ at $x_k^2=\alpha$, and exact normal second derivative $\lambda_k^\perp = \frac{2}{r^2}(T - t_k/\alpha)$ |
| `sqCE_wall_positive_curv_counterexample` | Explicit counterexample ($d=2, u=e_0, t=(1-s,s), 0 < s < \frac{\alpha}{1+2\alpha}$) where $t_1 > 0$ yet $\lambda_1^\perp > 0$ |
| `sqCE_stationary_iff` | Complete classification of all stationary points of $L_\varepsilon(u)$ ($t(A)=0$ vs. $t(A)>0$ with $c = \frac{t(A)}{1+|A|\alpha}$) |
| `sqLoss_grad_bound` | Bounded-gradient $O(\sqrt{q_k})$ bound $r|\partial_k(\Phi\circ\hat p)| \le 2\sqrt{q_k}(1-q_k)\operatorname{osc}(g)$ |
| `affine_energy_bounds` | $\min_j m_j \le m^\top q \le \max_j m_j$ on $\Delta^{d-1}$, attained at vertices $e_{j^*}$ |
| `sqJac_frob_sq`, `sqJac_vertex_bound` | Exact $\|J_{\hat p}\|_F^2 = \frac{4}{r^2}(1 - \|q\|_2^2)$ and sharp near-vertex bound $\le \frac{4}{r^2}(2\eta - \frac{d}{d-1}\eta^2) \le \frac{8\eta}{r^2}$ |
| `softmaxJac_frob_sq`, `softmaxJac_vertex_bound`, `softmaxJac_binary_counterexample_sqrt2` | Exact $\|J_\sigma\|_F^2 = S_2 - 2S_3 + S_2^2$, sharp bound $\le (2\eta(1-\eta))^2$ for $\eta \in [0,\frac12]$, and binary witness strictly exceeding $(\sqrt{2}\eta)^2$ for all $0 < \eta < 1/4$ |
| `lse_convex`, `lse_strict_convex_mod_const`, `softmaxCE_convex`, `softmaxCE_linear_empirical_convex` | Full convexity of $\mathrm{LSE}$, strictness modulo $\mathbb{R}\mathbf 1$, convexity of $C_t(u)$ and empirical linear-head averages |
| `softmaxCE_partial`, `softmaxCE_firstOrderGap`, `softmaxCE_critical_iff`, `softmaxCE_sparse_no_finite_stationary` | Exact $\partial_k C_t = \sigma_k - t_k$ with $\sigma_k > 0$, exact KL gap $C_t(v) - C_t(u) - (\sigma(u)-t)^\top(v-u) = D_{\mathrm{KL}}(\sigma(u)\|\sigma(v)) \ge 0$, interior minimizing line, and non-existence of finite stationary logits for sparse $t$ |
| `uniformKL_logit_grad`, `uniformKL_stationary_floor` | Exact restoring gradient $\lambda(s_k - 1/d)$, automatic denominator positivity, elementary floor $\frac{\lambda}{d(\lambda+R)}$, and sharp quadratic floor $\frac{2\lambda}{d(\lambda + R + \sqrt{(\lambda+R)^2 - 4R\lambda/d})}$ |
| `intertwiner_iff_rows`, `invariant_input_constant`, `sharedScorer_reindex`, `sharedScorer_rename` | Exact $S_d$-equivariant row orbit characterization, invariant-input uniform collapse, automatic key-reindexing equivariance, and prompt-rename covariance theorem |
