# M8 & T5–T8 Formal Problem Packet, Tightened Theorems, and Proofs (v2.1 — Full Multi-Model Council + Falsifier + Lean-Audit Revision)

- **Owner**: `pod-m8-memory` (Track A Cluster $\alpha$: Math Problem **M8**; Technical Problems **T5, T6, T7, T8**)
- **Audit Trail (Zero Unresolved Flags)**:
  - **v1** (`#19`): Initial 5-theorem packet.
  - **`@num-falsifier` Phase-0 (`#27`)**: First-order bit-split jump, binary homogeneous blind-cache LLR cutoff $p_c \le (1-\rho)/2$, U-shaped global-leakage $\rho_*(\eta_{\mathrm{leak}})$, unamortized off-window SNR $K\eta_{\mathrm{leak}}^2/\nu^2$.
  - **`@lean4-verifier` Early Audit & `M8Kernels.lean` (`#28`)**: Fixed T7 confounding line $\kappa = \gamma(1-\rho)$ + valid $[0,1]^2$ negative-weight witness for all $\gamma > 0$; 4 quantifier tightenings; 16 Lean 4.36.0 root theorems verified clean.
  - **`@num-falsifier` v1 Falsification (`#33`)**: Falsified $(1-\eta_{\mathrm{leak}})^{-2}$ blowup for compact $W < N$ alternating sidelobes; fixed $W \nmid N$ multi-active representative survival; confirmed Q6 discrete QPSK $\mathrm{KL} = 0.7977 > 0$.
  - **`@astra-agy-council` Gemini 4 Neon XHigh (`#39`)**: Gaussian signal energy inflation ($E_{\mathrm{Gauss}}$), pilot-bit sign calibration, exact 3-region Regime I/II phase boundary (`b_min`, `b_addr_req/alpha`).
  - **`@astra-agy-council` GPT-6.2-Astra (`max/pro`) Round-0 (`#40`) & Round-1 (`#42`)**: Exact policy-codebook variational law, pedestal-reference + finite-$K$ oracle converses, single-draw vs per-read innovation distinction, bounded-loss vs unbounded-MSE scope, explicit Gaussian counterexample $\mathbb{E}\max(X_1^2, X_2^2) = 1 + 2/\pi > 1$ & $G(h)$ repair, exact $W = N$ alternating-sign lower bound $\Omega(\nu^2 W / (1-\eta)^2)$ + $N \ge 2W$ noisy binary search $O((1+\nu^2/\eta^2)(\log W + \log(1/\delta)))$, true binary Wyner–Ziv curve $R_{\mathrm{WZ}}(D; p) = \operatorname{conv}\{(q, H_2(p\star q) - H_2(q)), (p, 0)\}$ (distinguishing two-sided $H_2(p) - H_2(D)$) + upgrade of Thm 3(2) to $b_{\mathrm{rem}} \ge I(V; C\mid R) + M_p R_{\mathrm{WZ}}(\varepsilon_{\mathrm{pers}}; p)$ + fixed-alphabet hit converse $\Lambda d(q/\Lambda \| s/\Lambda)$, 1-bit sign-cache counterexample beating $D_{\mathrm{fusion}}$ ($\Omega(s^{3/2})$ vs $O(s^2)$) + CF-deconvolution/Fatou proof of strict scalar-vs-WZ gap, and universal bounded-constellation MGF/CF identifiability theorem + BPSK 4th mixed cumulant $-2\rho\sigma_s^4$.
- **Baseline References (Read-Only)**:
  - `20171806011/EM-FloatFormer` @ `research/phase2-evidence-address`: `research/evidence_address/{README.md, PROOF.md, FORMAL_COVERAGE.md, Core.lean}`
  - `20171806011/EM-FloatFormer` @ `research/stage7-feedback-weighting-lean4`: `research/stage7_feedback_weighting/REPORT.md`
  - `20171806011/EM-FloatFormer` @ `4fe9162b`: `research/stage3c/README.md`
  - `OPEN_QUESTIONS.md` (§5, §6, §7, §8, and M8)

---

## 1. Baseline Audit (Frozen M8 Exact-Miss Benchmark)

### 1.1 Exact Proven Result in `research/phase2-evidence-address`
- **Model**: $N \ge 1$ windows; $A \sim \mathrm{Unif}(\mathbb{Z}_N) \perp X \sim \mathrm{Unif}(\{\pm 1\}^M)$ persisted unchanged at $A$. Arbitrary joint encoder $C = C(A, X, R)$ of size $B \le 2^b$ emitted before independent uniform query $J \in \{1, \dots, M\}$. Legal fresh calls $(a_t, u_t)$ ($a_t \in \mathbb{Z}_N, \|u_t\|_1 \le 1$) return $Y_t = \mathbf{1}_{a_t = A}\langle u_t, X\rangle + \nu Z_t$, $Z_t \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$.
- **All-Miss Coupling Lower Bound (Eq. A6)**: $\varepsilon + \min(1, 2^b K/N) + \sqrt{b\ln 2/(2M)} \ge 1/2$ (immune to the Lean-checked XOR counterexample $C = A \oplus X_1$).
- **Matching Order (Eq. A9)**: At $\nu = 1$, $\varepsilon \le 1/4$, $b \le M/32$, $K_{\min} = \Theta(\max(1, N/2^b))$, matched by coarse-address caching ($b_{\mathrm{addr}} = b, b_{\mathrm{cont}} = 0$) + successive halving.
- **Bounded-Leakage Check (Eq. A10)**: Uniform mean perturbation $\le e$ gives $+\sqrt{K}e/(2\nu)$; global leakage $(\mathbf{1}_{a=A}+e)\langle u, X\rangle + \nu Z$ allows $b = 0$ prediction in $K = O(\nu^2 e^{-2}\ln(1/\delta))$ calls independent of $N$.
- **Lean 4 Coverage**: 39 new declarations (`Core.lean`, `RandomAccess.lean`, `Search.lean`) + 6 inherited (`GaussianProbe.lean`).

### 1.2 Exact Gaps Opened by Realistic EM Waveforms (M8 + T5–T8)
1. **Localized sidelobe / kernel-energy & noise scaling**: Eq. (A10) degrades at $K \sim \nu^2/e^2$ even for compact $W$-window FFT sidelobes, and Eq. (A6) drops $\nu^2$.
2. **Continuous temporal decorrelation $\rho(\Delta t) \in [0, 1]$** (replacing binary endpoints $\rho \in \{0, 1\}$).
3. **Partial re-measurability ($\alpha \in [0, 1]$)** separating vanished short transients ($M_t = (1-\alpha)M$, T5) from persistent slow-varying channel state ($M_p = \alpha M$).
4. **Access-pattern & cache-split taxonomy**: Separating full live side-vector (Wyner–Ziv) vs single queried live symbol ($R_{\mathrm{RA}}$) vs noisy adaptive sensor, and characterizing the 3-region phase boundary $\rho_*$ & archival crossover lifetime $\tau_{\mathrm{life}}$.
5. **Hidden Reference Provenance (T7)**: Extending Stage 3C (known capture IDs) to unknown provenance $H \in \{\mathcal{H}_{\mathrm{dup}}, \mathcal{H}_{\mathrm{fresh}}, \mathcal{H}_{\mathrm{stale}}(\rho), \mathcal{H}_{\mathrm{mis}}\}$ across both Gaussian and discrete constellation (BPSK/QPSK) waveforms.

---

## 2. Unified Generalized M8 Model & Modeling Discipline

Fix $N, M \ge 1$, persistent fraction $\alpha \in [0, 1]$ with $M_p = \alpha M$ persistent coordinates $S_{\mathrm{pers}}$ and $M_t = (1-\alpha)M$ vanished transient coordinates $S_{\mathrm{trans}}$ ($S_{\mathrm{pers}} \sqcup S_{\mathrm{trans}} = \{1, \dots, M\}$). Let $R$ denote independent public randomness; $J \sim \mathrm{Unif}(\{1, \dots, M\})$ independent of all pre-query variables; $K$ a deterministic call cap; $\nu > 0$ sensor noise; actions Borel-measurable kernels of history. Information rates are in **bits**; $D_{\mathrm{KL}}$ and binary relative entropy $d(p \| q)$ in change-of-measure bounds are in **nats**.

- **Past source at $t = 0$**: $A \sim \mathrm{Unif}(\mathbb{Z}_N) \perp X = (X_{\mathrm{pers}}, X_{\mathrm{trans}})$.
- **Single-Draw Aged Live State at $t = \Delta t$**: The aged physical block $X' = (X'_{\mathrm{pers}}, X'_{\mathrm{trans}})$ is drawn **ONCE** at query time $\Delta t$, satisfying $X'_{\mathrm{pers}} \perp (A, X_{\mathrm{trans}}, C, R) \mid X_{\mathrm{pers}}$, and $X'_{\mathrm{trans}}$ independent of $(A, X, X'_{\mathrm{pers}}, C, R)$ (or absent / zero). All $K$ fresh reads observe noisy linear projections of this *single* aged realization $X'$ (redrawing aging noise i.i.d. per call is a distinct model with zero aging floor as $K \to \infty$).
  - **Model A — Binary Sign / Bounded-Amplitude Model ($\|X'\|_\infty \le 1$, Loss $\mathbf{1}\{\hat{X}_J \ne X_J\} \in [0, 1]$)**:
    $X \sim \mathrm{Unif}(\{\pm 1\}^M)$; on $S_{\mathrm{pers}}$, $X'_j = X_j B_j$ with i.i.d. $\mathbb{P}(B_j = -1) = p := \frac{1-\rho}{2} \in [0, 1/2]$ ($\mathbb{E}[X_j X'_j] = \rho \in [0, 1]$).
  - **Model B — Continuous Gaussian / Complex-IQ EM Model ($X \sim \mathcal{N}(0, I_M)$, Quadratic MSE Loss)**:
    $X'_j = \rho_j X_j + \sqrt{1 - \rho_j^2}\, W_j$, $W_j \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1) \perp (A, X)$, with $\rho_j = \rho$ on $S_{\mathrm{pers}}$ and $0$ on $S_{\mathrm{trans}}$.
    *Loss-transfer discipline*: Additive hit-probability subtraction ($\varepsilon + P_0(H)$) applies **strictly to bounded $[0, 1]$ loss (Model A)**, never to unbounded Gaussian squared error (Model B).
- **Exact Policy-Codebook Variational Law (Astra `#40`)**: In Model A, letting $s_\pi(a, x) := \mathbb{P}(\hat{X}_J = X_J \mid A=a, X=x)$ for a query-conditioned $K$-read policy $\pi$, the exact unrestricted optimum over all $b$-bit joint encoders $C(A, X, R)$ is:
  $$1 - e^*(b, K) = \sup_{\pi_1, \dots, \pi_{2^b}} \mathbb{E}_{A, X}\!\left[\max_{1 \le \ell \le 2^b} s_{\pi_\ell}(A, X)\right].$$
  Because an optimal joint encoder is a codebook of *policies* rather than necessarily a rectangular product split $(b_{\mathrm{addr}}, b_{\mathrm{cont}})$, **Theorems 1 & 3** give universal converses for *all* joint encoders, while **Theorem 4** explicitly separates product-split architecture optimization, randomized time-sharing, and the three access regimes (*full live vector* vs *single queried symbol* vs *noisy adaptive sensor*).
- **Shift-Invariant Leaky Linear Sensor**: $Y_t = g(a_t - A)\langle u_t, X'\rangle + \nu Z_t$, $\|u_t\|_1 \le 1$, $Z_t \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$, $g : \mathbb{Z}_N \to [-1, 1]$ with $g(0) = 1$.

---

## 3. Main Tightened Theorems & Proofs

### Theorem 1 (Master Hybrid Support-Hit + Reverse-KL CVaR Converse & Pedestal-Reference Converse)

#### Part 1A (Hybrid Support-Hit + Reverse-KL CVaR Converse for Arbitrary Kernels — Bounded Signals)
Assume bounded signal amplitude $|\langle u_t, X'\rangle| \le 1$ a.s. (Model A: $\|X'\|_\infty \le 1$, $\|u_t\|_1 \le 1$). For any shift-invariant kernel $g : \mathbb{Z}_N \to \mathbb{R}$ and threshold $\tau \ge 0$, set $S_\tau := \{d \in \mathbb{Z}_N : |g(d)| > \tau\}$ and $g_{\le \tau}(d) := g(d)\mathbf{1}_{|g(d)| \le \tau}$. Define the **shift-supremum** and **CVaR / Ky Fan kernel-energy functionals** (padding $h_{(N+1)} := 0$ so $B = 1$ is well-defined):
$$\mathcal{Q}_{\mathrm{shift}}(h; B, N) := \max_{a_1, \dots, a_B \in \mathbb{Z}_N} \frac{1}{N}\sum_{a \in \mathbb{Z}_N} \max_{1 \le c \le B} h(a_c - a)^2 \;\le\; \mathcal{Q}(h; B, N) := \inf_{u \ge 0}\left\{ u + \frac{B}{N}\sum_{d \in \mathbb{Z}_N} (h(d)^2 - u)_+ \right\} = \frac{B}{N}\sum_{i=1}^{k} h_{(i)}^2 + \left(1 - \frac{B k}{N}\right) h_{(k+1)}^2,$$
where $k := \lfloor N/B \rfloor$ and $h_{(1)}^2 \ge \dots \ge h_{(N)}^2 \ge h_{(N+1)}^2 := 0$.

Then for **every** arbitrary joint encoder $C(A, X, R)$ ($B \le 2^b$) and **every** adaptive $K$-call measurable decoder in Model A, simultaneously for all $\tau \ge 0$:
1. **Single-TV Hybrid Exchange Inequality (No Factor-of-2 TV Doubling)**:
   $$\varepsilon + \min\!\left(1, \frac{B K |S_\tau|}{N}\right) + \psi\!\left(\frac{K\,\mathcal{Q}_{\mathrm{shift}}(g_{\le \tau}; B, N)}{2\nu^2}\right) \;\ge\; e_0(b, M) \;\ge\; H_2^{-1}\!\left(\left[1 - \frac{b}{M}\right]_+\right) \;\ge\; \frac{1}{2} - \sqrt{\frac{b\ln 2}{2M}},$$
   where $\psi(x) := \min\!\big(\sqrt{x/2},\, 1 - \frac{1}{2}e^{-x}\big)$ is concave on $[0, \infty)$ (with $\mathcal{Q}_{\mathrm{shift}} \le \mathcal{Q}$).
2. **Sharper Event-Specific Relative-Entropy Form (`#42`)**: Setting $h_0 := \min(1, B K |S_\tau|/N)$ and any lower bound $e \le e_0(b, M)$, whenever $\varepsilon < (e - h_0)_+$,
   $$d\big(e - h_0 \,\big\|\, \varepsilon\big) \;\le\; D_{\mathrm{KL}}(P_0 \| P_{\mathrm{lo}}) \;\le\; \frac{K\,\mathcal{Q}_{\mathrm{shift}}(g_{\le \tau}; B, N)}{2\nu^2} \;\le\; \frac{K\,\mathcal{Q}(g_{\le \tau}; B, N)}{2\nu^2}.$$

*Proof Sketch*: Augment the transcript space by $(A, X, X', R, C, J)$ and policy coins; on $H_\tau^c = \{\forall t \le K : |g(a_t - A)| \le \tau\}$, actual $P_{\mathrm{act}}$ and truncated $P_{\mathrm{lo}}$ have identical restricted densities on the augmented space, so $P_{\mathrm{lo}}(E \cap H_\tau^c) = P_{\mathrm{act}}(E \cap H_\tau^c) \le P_{\mathrm{act}}(E)$. Setting $F = E \cap H_\tau^c$ yields $P_0(E) \le P_0(H_\tau) + P_0(F) \le P_0(H_\tau) + P_{\mathrm{act}}(E) + \mathrm{TV}(P_0, P_{\mathrm{lo}})$ (and DPI on $\mathbf{1}_F$ gives $d(P_0(F) \| P_{\mathrm{lo}}(F)) \le D_{\mathrm{KL}}(P_0 \| P_{\mathrm{lo}})$, yielding (2)). Ghost cardinality gives $P_0(H_\tau) \le \min(1, B K |S_\tau|/N)$ (Lean: `support_hit_count_bound`). Reverse-KL chain rule puts $P_0$ on the left so ghost actions depend on $(A, X)$ only via $C$, yielding $D_{\mathrm{KL}}(P_0 \| P_{\mathrm{lo}}) \le \frac{K}{2\nu^2}\mathcal{Q}_{\mathrm{shift}} \le \frac{K}{2\nu^2}\mathcal{Q}$ (Lean: `cvar_kernel_energy_avg_bound`). $\square$

*Remark (Gaussian Selection-Bias Counterexample & Exact $G(h)$ Repair — `#39`, `#42`)*: For unbounded Gaussian $X' \sim \mathcal{N}(0, I_M)$ (with bounded sign loss), the binary cap $\langle u_t, X'\rangle^2 \le 1$ **fails**: at $N=1, g=1, K=1, M=B=2, X'=X$, encoding $C = \arg\max_j |X_j|$ and probing $u = e_C$ gives $\mathcal{Q} = 1$ yet $\mathbb{E}\max(X_1^2, X_2^2) = 1 + 2/\pi > 1$! For Gaussian $X'$, $\mathcal{Q}$ must be replaced by
$$G(h; B, N) := \sup_{a_c,\, \|v_c\|_1 \le 1} \frac{1}{N}\sum_{a \in \mathbb{Z}_N} \mathbb{E}\!\left[\max_{1 \le c \le B} h(a_c - a)^2 \langle v_c, X'\rangle^2\right] \;\le\; \min\!\left\{\frac{B}{N}\sum_{d \in \mathbb{Z}_N} h(d)^2,\;\; \mathcal{Q}_{\mathrm{shift}}(h; B, N)\, E_{\mathrm{Gauss}}(b, M)\right\},$$
where $E_{\mathrm{Gauss}}(b, M) := \min(1 + 2\sqrt{b\ln 2} + 2b\ln 2,\; 1 + 2\sqrt{\ln M} + 2\ln M)$ via $\chi^2_1$ Laurent–Massart / Donsker–Varadhan (Lean: `gaussian_chi2_dv_multiplier`). Notably, the sparse-support bound $\frac{B}{N}\|h\|_2^2$ survives intact whenever $|\operatorname{supp} h| \le N/B$!

#### Part 1B (Pedestal-Reference Coupling & Finite-$K$ Oracle-Address Converses — `#27`, `#40`)
Define $i_\rho(t) := I(X_j;\, \sqrt{t} X'_j + Z) \le \min\!\big(1 - H_2(\frac{1-\rho}{2}),\, \frac{1}{2}\log_2(1 + t)\big)$ (bits). If $g$ has constant pedestal $\lambda$ outside an exceptional set $S_{\mathrm{exc}}$ of size $W = |S_{\mathrm{exc}}|$ ($|g| \le 1, \|u_t\|_2 \le 1$), then every joint code and adaptive $K$-call policy in Model A satisfies:
1. *(Oracle-Address Finite-$K$ Converse)*: $\varepsilon \ge H_2^{-1}\!\left(\left[1 - \frac{b - I(A; C \mid R)}{M} - \alpha\, i_\rho\!\left(\frac{K}{\nu^2}\right)\right]_+\right)$.
2. *(Pedestal-Reference All-Miss Coupling — Zero TV-Drift, Unamortized Off-Window SNR $K\lambda^2/\nu^2$)*:
   $$\varepsilon \;\ge\; H_2^{-1}\!\left(\left[1 - \frac{b}{M} - \alpha\, i_\rho\!\left(\frac{K\lambda^2}{\nu^2}\right)\right]_+\right) - \min\!\left(1, \frac{2^b K W}{N}\right).$$

**All-Regime Read-Budget Corollaries of Theorem 1** (at $\varepsilon \le 1/4, b \le M/32$, $L := N/2^b$):
- Pure-tail ($\tau = \|g\|_\infty$): $K_{\min} \ge \frac{\nu^2}{16\,\mathcal{Q}(g; 2^b, N)}$ (Lean: `k_min_cvar_lower`).
  - Zero leakage: $K_{\min} \ge \frac{\nu^2}{16}\max(1, L)$.
  - Global uniform leakage $\eta_{\mathrm{leak}}$: $K_{\min} = \Omega(\nu^2 \min(\max(1, L), \eta_{\mathrm{leak}}^{-2}))$ (zero spurious $2^b$ factor on $\eta_{\mathrm{leak}}^{-2}$!).
  - Localized width-$W$ sidelobes ($\eta_{\mathrm{leak}}$), combining $\tau \in \{0, \eta_{\mathrm{leak}}, 1\}$ uniformly for ALL $\nu \ge 0$:
    $$K_{\min} = \Omega\!\left(\max\!\left(\frac{L}{W},\;\; \min\!\left(L,\; \frac{\nu^2 L}{1 + (W-1)\eta_{\mathrm{leak}}^2},\; \frac{\nu^2}{\eta_{\mathrm{leak}}^2}\right)\right)\right).$$

---

### Theorem 2 (Matching Constructive Upper Bounds & Exact Alternating-Sign Dichotomy)

Let $g$ be a localized sidelobe kernel supported on $\mathcal{S} = \{-r, \dots, r\}$ ($W = 2r + 1$) with $g(0) = 1$, $|g(d)| = \eta_{\mathrm{leak}} \in [0, 1)$ on $1 \le |d| \le r$. Given coarse-address budget $b_{\mathrm{addr}}$ (contiguous arc of size $L = \lceil N/\min(2^{b_{\mathrm{addr}}}, N)\rceil$) and target failure $\delta \in (0, 1/2]$ for recovering $X'_J$:

1. **Same-Sign (Non-Negative) Sidelobes ($g(d) = +\eta_{\mathrm{leak}}$ on $1 \le |d| \le r$)**:
   Place $\lceil L/W \rceil$ stride-$W$ representatives inside the arc. Regardless of divisibility ($W \mid N$ or $W \nmid N$), **at least one** representative ($k_{\mathrm{act}} \in \{1, 2\}$) falls inside $A + \mathcal{S}$ with positive amplitude $\ge \eta_{\mathrm{leak}}$ while outside representatives have zero mean. Fresh-batch successive halving (retaining top $\lceil n_l/2 \rceil$ absolute means) loses **all** $k_{\mathrm{act}} \ge 1$ active representatives at phase $l$ with probability $\le 3 p_l$ (by Markov on the $\le n_l - 1$ zero-mean windows; Lean: `multi_active_markov_survival`). Taking the cheaper of main-lobe halving ($\eta_{\mathrm{leak}} \le 1/2$) and stride-$W$ halving yields deterministic raw-call budget:
   $$K_{\mathrm{up}}^{+}(L, W, \eta_{\mathrm{leak}}, \nu, \delta) = O\!\left(\big(1 + \nu^2\ln(1/\delta)\big)\cdot \min\!\left(\max(1, L),\; \left(1 + \frac{1}{\eta_{\mathrm{leak}}^2}\right)\max\!\left(1, \frac{L}{W}\right)\right)\right),$$
   matching Theorem 1's $\Theta\!\left(\frac{\nu^2}{\mathcal{Q}(g; 2^{b_{\mathrm{addr}}}, N)}\right)$ order across all regimes at fixed $\nu > 0, \delta \in (0, 1/2]$ (and $O(\max(1, L/W))$ down to $\nu \to 0$).

2. **Exact Alternating-Sign Dichotomy ($g(d) = (-1)^d \eta_{\mathrm{leak}}$ on $1 \le |d| \le r$)**:
   - **Case 2a — Accessible Support Edge ($N \ge 2W$, $\eta_{\mathrm{leak}} > 0$) — ZERO $(1-\eta_{\mathrm{leak}})^{-2}$ Blowup!**:
     1. *Exact Location $A$ Recovery via Noisy Binary Search Tree-Walk (`#33`, `#42`)*: Stride-$W$ elimination locates an active representative $a^* \in A + \mathcal{S}$, restricting $A$ to a width-$W$ interval. Because $N \ge 2W$, every prefix of this interval is tested by placing a shifted support endpoint so that $|\mathbb{E} Y_t| \ge \eta_{\mathrm{leak}}$ vs $0$ (thresholding the absolute *sample mean* at $O(1 + \nu^2/\eta_{\mathrm{leak}}^2)$ calls per constant-error test). A balanced binary search tree walk with leaf-chain verification (error $< 1/12$ per step) locates exact $A$ in $O\big((1 + \nu^2/\eta_{\mathrm{leak}}^2)(\log_2 W + \log(1/\delta))\big)$ calls — eliminating **both** linear $W$ and $(1-\eta_{\mathrm{leak}})^{-2}$ (and the $\log\log W$ union-bound factor)! (For $N/2 < W < N$, first locate one zero window in $O((1+\nu^2/\eta_{\mathrm{leak}}^2)\frac{W}{N-W}\ln\frac{1}{\delta})$ calls.)
     2. *Zero-Peak-Finding Sign Readout via Pilot-Bit Calibration (`#39`)*: If only $X_J$ is needed and $\rho > 0$, reserving $m = \lceil 8\rho^{-2}\ln(4/\delta)\rceil$ persistent pilot bits in $C$ and probing $a^*$ with $u_{\mathrm{pilot}} = \frac{1}{m}\sum_{j=1}^m X_j e_j$ ($\|u_{\mathrm{pilot}}\|_1 = 1$) resolves $\operatorname{sign}(g(a^* - A))$ in $O\big((1 + \frac{\nu^2}{\rho^2 \eta_{\mathrm{leak}}^2})\ln\frac{1}{\delta}\big)$ calls — **zero $W$, zero $\log W$, and zero $(1-\eta_{\mathrm{leak}})^{-2}$ dependence!**
   - **Case 2b — Supportless Full-Circle Alternating Sidelobes ($W = N$ even, $g(0)=1, g(d)=(-1)^d \eta_{\mathrm{leak}}$ for $d \ne 0$) — Matching $\Omega(\nu^2 W / (1-\eta_{\mathrm{leak}})^2)$ Lower Bound (`#42`)**:
     When no support boundary exists ($W = N$ even, $B = M = 1, X' = X = \pm 1$), grant the decoder the genie $V = (-1)^A X$. Under the null kernel $g_{\mathrm{null}}(d) = \eta_{\mathrm{leak}}(-1)^d$, observations given $V$ carry zero address information (error $1/2$). Actual observations differ ONLY at $a_t = A$ by mean shift $1 - \eta_{\mathrm{leak}}$, giving $D_{\mathrm{KL}}(P_{\mathrm{null}} \| P_{\mathrm{act}}) \le \frac{K(1 - \eta_{\mathrm{leak}})^2}{2\nu^2 W}$ (Lean: `full_circle_alternating_kl_lower`). Thus even **bit prediction** requires $K = \Omega\!\left(\frac{\nu^2 W}{(1 - \eta_{\mathrm{leak}})^2}\right)$ at constant advantage!

---

### Theorem 3 (Unified 3-Way Bit-Conservation Converse with True Binary Wyner–Ziv & Fixed-Alphabet Hit Bound)

In Model A ($M_p = \alpha M$ persistent with correlation $\rho \in [0, 1]$, $p = \frac{1-\rho}{2}$; $M_t = (1-\alpha)M$ vanished transients), for **every** arbitrary joint encoder $C = C(A, X, R)$ of $b$ bits and **every** adaptive $K$-call policy, let $\varepsilon_{\mathrm{trans}}, \varepsilon_{\mathrm{pers}}$ be the conditional errors on $S_{\mathrm{trans}}, S_{\mathrm{pers}}$ ($\varepsilon = (1-\alpha)\varepsilon_{\mathrm{trans}} + \alpha\varepsilon_{\mathrm{pers}}$). Define the **true binary Wyner–Ziv rate-distortion function** (Wyner–Ziv 1976; distinct from two-sided conditional RD $H_2(p) - H_2(D)$!):
$$R_{\mathrm{WZ}}(D; p) := \operatorname{lce}\!\Big(\big\{(q,\; H_2(p \star q) - H_2(q)) : 0 \le q \le p\big\} \cup \{(p, 0)\}\Big)\!(D), \qquad p \star q := p + (1 - 2p)q,$$
where $\operatorname{lce}$ denotes the lower convex envelope (and $R_{\mathrm{WZ}}(D; p) = 0$ for $D \ge p$).

Define the sequential chain-rule information shares (immune to $C = A \oplus X_1$):
$$b_{\mathrm{trans}} := I(X_{\mathrm{trans}}; C \mid A, X_{\mathrm{pers}}, R), \qquad \tilde{b}_{\mathrm{addr}} := I(A; C \mid X'_{\mathrm{pers}}, R), \qquad b_{\mathrm{rem}} := b - b_{\mathrm{trans}} - \tilde{b}_{\mathrm{addr}}.$$
Then $b_{\mathrm{trans}}, \tilde{b}_{\mathrm{addr}}, b_{\mathrm{rem}} \ge 0$, $b_{\mathrm{trans}} + \tilde{b}_{\mathrm{addr}} + b_{\mathrm{rem}} = b$, and **all three** bounds hold simultaneously (omitting any group of size zero):
1. **(Transient Archival Floor)**:
   $$M_t\big(1 - H_2(\varepsilon_{\mathrm{trans}})\big) \;\le\; b_{\mathrm{trans}}.$$
2. **(Upgraded True Binary Wyner–Ziv Aging Floor — Valid Even at $K = \infty$ with Oracle $A, X'$ — `#42`)**:
   $$I(X'_{\mathrm{pers}}; C \mid R) + M_p\, R_{\mathrm{WZ}}(\varepsilon_{\mathrm{pers}}; p) \;\le\; b_{\mathrm{rem}} \qquad \Big(\text{and a fortiori } M_p[H_2(p) - H_2(\varepsilon_{\mathrm{pers}})]_+ \le M_p R_{\mathrm{WZ}}(\varepsilon_{\mathrm{pers}}; p) \le b_{\mathrm{rem}}\Big).$$
   *(Proof: Expanding $I(A, X_{\mathrm{pers}}, X_{\mathrm{trans}}, X'_{\mathrm{pers}}; C \mid R)$ yields $b_{\mathrm{rem}} \ge I(X'_{\mathrm{pers}}; C \mid R) + I(X_{\mathrm{pers}}; C \mid A, X'_{\mathrm{pers}}, R)$. Setting $U_i = (C, A, R, X'_{\mathrm{pers},-i})$ gives Markov chains $U_i - X_i - X'_i$ and $I(X_{\mathrm{pers}}; C \mid A, X'_{\mathrm{pers}}, R) \ge \sum_{i \in S_{\mathrm{pers}}} I(X_i; U_i \mid X'_i) \ge M_p R_{\mathrm{WZ}}(\varepsilon_{\mathrm{pers}}; p)$!)*
3. **(Persistent Address-Search & Leakage Coupling Bound with Sharpened Fixed-Alphabet Hit Converse — `#42`)**:
   Set $b_{\mathrm{addr}}^{(0)} := I(A; C \mid R) \le \tilde{b}_{\mathrm{addr}}$, $s_\tau := \min(1, K |S_\tau|/N)$, and $\Lambda_\tau := \min(1, 2^b s_\tau)$. For every $\tau \ge 0$:
   $$\varepsilon_{\mathrm{pers}} + q_{\max}(b_{\mathrm{addr}}^{(0)}, b, K, \tau) + \psi\!\left(\frac{K\,\min\!\big(\mathcal{Q}(g_{\le \tau}; 2^b, N),\; \mathcal{Q}_{\mathrm{KL}}(g_{\le \tau}; b_{\mathrm{addr}}^{(0)}, N)\big)}{2\nu^2}\right) \;\ge\; H_2^{-1}\!\left(\left[1 - \frac{b_{\mathrm{rem}}}{M_p}\right]_+\right),$$
   where $q_{\max} := \sup\!\left\{q \in [0, \Lambda_\tau] : q \le s_\tau \text{ or } \Lambda_\tau\, d(q/\Lambda_\tau \,\|\, s_\tau/\Lambda_\tau) \le b_{\mathrm{addr}}^{(0)}\ln 2\right\}$ (strictly tightening $d_+(q \| s_\tau) \le \tilde{b}_{\mathrm{addr}}\ln 2$ whenever $2^b s_\tau < 1$, proved via 3-bin DPI on $\{H_\tau, U \setminus H_\tau, U^c\}$ where $U$ is the union of all $B$ ghost lists!), and $\mathcal{Q}_{\mathrm{KL}}(h; r, N) := \inf_{\lambda > 0}\frac{1}{\lambda}\big(r\ln 2 + \ln(\frac{1}{N}\sum_{d \in \mathbb{Z}_N} e^{\lambda h(d)^2})\big)$.

**Time-Sharing & Fixed-Length Architecture Corollary (`#42`)**:
- With shared public seed $R$ (costing zero transmitted flag bits!), $K \mid N$, $m = N/K > 1$, and $B \ge m$, a public Bernoulli($\theta$) mode switch between an $m$-cell address and pure content achieves exact $\tilde{b}_{\mathrm{addr}} = \theta\log_2 m$ and $P_0(H) = \theta + (1-\theta)/m$, strictly beating rigid dedicated-address subalphabet splits in intermediate budgets. Conversely, for $B K < N$, the tightened fixed-alphabet bound $\Lambda\, d(q/\Lambda \| s/\Lambda)$ is itself attainable with private randomization across disjoint lists.

---

### Theorem 4 (Complete 3-Region Gaussian Phase Diagram $\rho_* / \tau_{\mathrm{life}}$, Access-Pattern Hierarchy, and Binary 3-Tier Content Fusion)

Let $c := b_{\mathrm{addr}}^{\mathrm{req}}(N, K, g, \nu, \delta) := \min\!\left(\lceil \log_2 N\rceil,\; \left[\log_2\!\left(\frac{c_0 \nu^2 N \ln(1/\delta)}{K \|g\|_2^2}\right)\right]_+\right)$ be the stipulated address charge for reliable localization within $K$ reads (matching Theorem 1's lower threshold up to $O(1)$ bits when $L \ge W$).

#### Part A: Continuous Gaussian / Complex-IQ EM Model (Asymptotic Full-Side-Vector Oracle Model + Local Gap)
Let $s := 1 - \rho_{\mathrm{eff}}^2 \in (0, 1]$, where $\rho_{\mathrm{eff}}^2 := \rho(\Delta t)^2 \frac{\gamma_{\mathrm{read}}}{1 + \gamma_{\mathrm{read}}}$ combines single-draw aging $\rho(\Delta t)$ and finite readout SNR $\gamma_{\mathrm{read}} = q_{\mathrm{fin}}/\nu^2$. Define $t := 2^{-\frac{2(b-c)}{(1-\alpha)M}}$, $x := 2^{-\frac{2b}{M}}$, and $b_{\mathrm{crit}} := \frac{(1-\alpha)M}{2}\log_2(1/s)$.

1. **Gaussian Reverse Water-Filling (Lean: `gaussian_waterfilling_regime1_opt`, `gaussian_waterfilling_regime2_opt`)**:
   For $0 < \alpha < 1$ and $b_{\mathrm{cont}} = b - c \ge 0$:
   $$D_{\mathrm{hyb}}(s) = \begin{cases} (1-\alpha) t + \alpha s & \text{if } s \le t \;\;(\text{Regime I: } 0 \le b_{\mathrm{cont}} \le b_{\mathrm{crit}},\; 100\%\text{ content bits to transients}), \\ s^\alpha \cdot 2^{-2(b-c)/M} & \text{if } s \ge t \;\;(\text{Regime II: } b_{\mathrm{cont}} > b_{\mathrm{crit}},\; b_t^* = (1-\alpha)b_{\mathrm{cont}} + \alpha b_{\mathrm{crit}}). \end{cases}$$
2. **Exact Complete Three-Region Phase Boundary $\rho_*$ & Archival Crossover Lifetime $\tau_{\mathrm{life}}$ (Fixed per `#39`, `#42`; Lean: `three_region_phase_diagram_exact`)**:
   Define the pure-archival extinction threshold $b_{\min}(\alpha, M, c) := \frac{c}{\alpha} - \frac{(1-\alpha)M}{2\alpha}\log_2\!\frac{1}{1-\alpha}$ (for $\alpha \in (0,1)$; $b_{\min} := c$ at $\alpha = 1$). Comparing $D_{\mathrm{hyb}}(s)$ against Pure Archival $D_{\mathrm{arch}} = x = 2^{-2b/M}$ divides the $(b, c, \alpha, M)$ plane into three exhaustive, $C^1$-continuously joined regions:
   - **Region A (Archival Dominance: $b \le \max(c,\, b_{\min})$, equivalently $b < c$ or $x \le (1-\alpha)t$)**: Pure archival caching strictly dominates for **all** $\rho_{\mathrm{eff}} \in [0, 1]$ ($\rho_*$ does not exist; $\tau_{\mathrm{life}} = 0$). *(Example: $\alpha = 1/2, M = 10, b = c = 10 \implies b_{\min} = 15$, $D_{\mathrm{arch}} = 0.25 < 0.5 = D_{\mathrm{hyb}}(\rho_{\mathrm{eff}}=1)$.)*
   - **Region B (Regime-I Transient-Limited Crossover: $\max(c, b_{\min}) < b < c/\alpha$, equivalently $c > \alpha b$ and $x > (1-\alpha)t$)**: Live re-measurement wins iff $s < s_*^{(\mathrm{I})} := [x - (1-\alpha)t]/\alpha$, i.e.
     $$\rho_{\mathrm{eff}} \;>\; \rho_*^{(\mathrm{I})}(b) := \sqrt{1 - \frac{1}{\alpha}\!\left[2^{-\frac{2b}{M}} - (1-\alpha)\cdot 2^{-\frac{2(b-c)}{(1-\alpha)M}}\right]} \;>\; \rho_*^{(\mathrm{II})},$$
     joining continuously $\rho_*^{(\mathrm{I})}(b_{\min}) = 1$ and $\rho_*^{(\mathrm{I})}(c/\alpha) = \rho_*^{(\mathrm{II})}$.
   - **Region C (Regime-II Equalized Crossover: $b \ge c/\alpha$, equivalently $c \le \alpha b$)**: Live re-measurement wins iff $s < s_*^{(\mathrm{II})} := 2^{-2c/(\alpha M)}$, i.e. (Lean: `phase_boundary_rho_star_gauss`)
     $$\rho_{\mathrm{eff}} \;>\; \rho_*^{(\mathrm{II})} := \sqrt{1 - 2^{-\frac{2c}{\alpha M}}} \qquad \left(\text{Complex IQ: } \rho_*^{\mathbb{C}} = \sqrt{1 - 2^{-\frac{c}{\alpha M}}}\right).$$
   Under exponential decay of the **effective** correlation $\rho_{\mathrm{eff}}(\Delta t) = e^{-\Delta t / \tau_c}$ (valid in the high readout-SNR regime $\gamma_{\mathrm{read}} \gg 1$), the exact archival crossover lifetime is $\tau_{\mathrm{life}}(b) = 0$ (Region A), $\frac{\tau_c}{2}\ln\big((\rho_*^{(\mathrm{I})}(b))^{-2}\big)$ (Region B), and $\frac{\tau_c}{2}\ln\!\left(\big(1 - 2^{-2c/(\alpha M)}\big)^{-1}\right)$ (Region C).
3. **Time-Agnostic Gaussian Test-Channel Fusion vs Universal Scalar-Local Gap (Refined per `#42`)**:
   For $\alpha = 1$:
   - *(Gaussian RD Test-Channel / Linear-MMSE Blind Fusion — Lean: `blind_fusion_strictly_worse_than_wz`, `fusion_phase_boundary_exact`)*: Fusing a standard Gaussian RD test-channel cache (independent quantization noise variance $2^{-2r}$) linearly with live read $\hat{X}'_J$ yields $D_{\mathrm{fusion}}(r, \rho_{\mathrm{eff}}) = (2^{2r} + \rho_{\mathrm{eff}}^2/s)^{-1} > s\, 2^{-2r} = D_{\mathrm{WZ}}(r, \rho_{\mathrm{eff}})$ ($\forall r > 0, s \in (0, 1)$), with exact linear-fusion boundary $\rho_*^{\mathrm{fusion}}(b) = \sqrt{\frac{2^{2b/M}(1 - 2^{-2c/M})}{1 + 2^{2b/M}(1 - 2^{-2c/M})}}$.
   - *(Nonlinear Scalar Beat vs Universal Local-to-WZ Gap — `#42`)*: Crucially, $D_{\mathrm{fusion}}$ is **NOT** a converse for arbitrary nonlinear blind scalar caches: at $r = 1$, caching $\operatorname{sign}(X)$ reduces side-only MMSE $s$ by $s\,\mathbb{E}\!\left[\frac{\phi(m/\sqrt{s})^2}{\Phi(m/\sqrt{s})\Phi(-m/\sqrt{s})}\right] = \Omega(s^{3/2})$ as $s \downarrow 0$, strictly beating $D_{\mathrm{fusion}}$'s $O(s^2)$ reduction! Nevertheless, **every** single-coordinate local cache ($I(X; U)$ rather than full-vector Wyner–Ziv $I(X; U \mid Y)$) incurs a **strict positive rate gap** above Gaussian $R_{\mathrm{WZ}}(D) = \frac{1}{2}\log_2(s/D)$ for every fixed $0 < D < s < 1$: approaching equality would force $I(Y; U) \to 0 \implies P_{Y\mid u} \to P_Y$ in TV $\implies P_{X\mid u} \Rightarrow P_X$ weakly by characteristic-function deconvolution & Lévy continuity $\implies$ risk $\ge s - o(1) > D$ by Fatou lower semicontinuity of Gaussian-channel MMSE!

#### Part B: Binary Sign Model — Exact 4-Tier Hierarchy & Non-Monotonic $\rho_*(\eta_{\mathrm{leak}})$
For $p = \frac{1-\rho}{2} \in (0, 1/2)$ and $0 < D < p$, the four information/access architectures satisfy the strict hierarchy (Lean: `binary_wz_strictly_between_twosided_and_ra`):
$$\underbrace{H_2(p) - H_2(D)}_{\text{Two-sided genie } R_{X\mid X'}} \;<\; \underbrace{R_{\mathrm{WZ}}(D; p)}_{\substack{\text{Full-vector Wyner–Ziv}\\ \operatorname{lce}\{(q,\, H_2(p\star q)-H_2(q)),\, (p,0)\}}} \;<\; \underbrace{R_{\mathrm{RA}}(D; p)}_{\text{Single queried symbol } X'_J} \;\le\; \underbrace{1 - H_2(D)}_{\text{Pure archival } R_{\mathrm{arch}}}$$
(with the last inequality strict on $q_*(p) < D < p$ and **equality** on $0 \le D \le q_*(p)$!):
1. **Homogeneous Blind Binary Cache + Single-Coordinate Bayes LLR Cutoff (`#27`; Lean: `binary_blind_fusion_llr_cutoff`)**:
   If a binary cache gives uniform error $p_c \in (0, 1/2)$ and is fused via exact Bayes LLR with $Y = \mu X'_J + Z$, then for all $p_c \le p = \frac{1-\rho}{2}$ and every $y \in \mathbb{R}$, $\frac{1-p_c}{p_c}\cdot\frac{(1-p)e^{\mu y}+pe^{-\mu y}}{pe^{\mu y}+(1-p)e^{-\mu y}} > 1$, so the Bayes decoder ignores $Y$ identically (zero gain for ALL $\mu \in [0, \infty]$!). This causes a first-order corner jump $b_{\mathrm{addr}}^* \in \{0, \min(b, \lceil\log_2 N\rceil)\}$ AND under global leakage in budget-starved $b < \log_2 N$ produces a **non-monotonic U-shaped $\rho_*(\eta_{\mathrm{leak}})$** (small $\eta_{\mathrm{leak}}$ cushions missed windows in the address arm, while large $\eta_{\mathrm{leak}}^2 K$ lets the $b_{\mathrm{addr}} = 0$ arm harvest $X'_J$ directly with zero address bits until $\rho_*$ vanishes).
2. **Query-Local Optimal Ternary Deferral Limit ($X'_J$ Oracle, $K_{\mathrm{read}} = O(\nu^2)$)**:
   For $p \in (0, 1/2)$, $I(X; U) = 1 - \mathbb{E} H_2(q(U))$ and $e_{\mathrm{MAP}}(X \mid U, X'_J) = \mathbb{E}\min(q(U), p)$, whose exact lower convex envelope is:
   $$R_{\mathrm{RA}}(D; p) = \begin{cases} 1 - H_2(D) & 0 \le D \le q_*(p), \\ (p - D)\log_2\!\frac{1 - q_*(p)}{q_*(p)} & q_*(p) < D \le p, \\ 0 & D > p, \end{cases}$$
   where $q_*(p) \in (0, p)$ is the **unique root in $(0, p)$** of $1 - H_2(q_*) = (p - q_*)\log_2\frac{1 - q_*}{q_*}$ (excluding the spurious root $q_* = 1/2$ of the rearranged power form). On $0 \le D \le q_*(p)$, single-coordinate live re-measurement gives **strictly zero bit savings** even at $b_{\mathrm{addr}} = 0$.
3. **Full-Vector Binary Wyner–Ziv Limit ($K_{\mathrm{syn}} = O(m\nu^2)$, $m \to \infty$)**:
   Achieved by block-length-$m$ Wyner–Ziv binning with $I(X; U \mid X') = \mathbb{E}[H_2(p \star q) - H_2(q)]$; strictly lower than $R_{\mathrm{RA}}(D; p)$ on $0 \le D < p$ by subtracting $I(U; X') > 0$ from any optimizing local mixture, and strictly above the two-sided conditional RD bound $H_2(p) - H_2(D)$ on $0 < D < p$ (since $p \star q > p$ for $q \in (0, p) \implies H_2(p\star q) > H_2(p)$).

---

### Theorem 5 (T7: Hidden Reference Provenance — Gaussian Confounding Manifold, Universal Bounded-Constellation Identifiability, Bhattacharyya–Le Cam, and Bayes Calibration)

Let $O_i = S_i + N_i \in \mathbb{C}^L$ ($i \in \{1, 2\}$) with independent signal and noise pairs, signal supported on $P_r$ ($d_s = 2r$ real signal DOF, per-DOF variance $\sigma_s^2$), orthogonal noise-only complement $P_r^\perp$ ($d_\perp = 2(L-r)$ real noise DOF, variance $\sigma_n^2$), SNR $\gamma := \sigma_s^2 / \sigma_n^2 > 0$, and provenance $h = (\rho_h, \kappa_h) \in [0, 1]^2$ ($\mathbb{E}[S_1 S_2^*] = \rho_h \sigma_s^2 P_r$, $\mathbb{E}[N_1 N_2^*] = \kappa_h \sigma_n^2 I_L$): $\mathcal{H}_{\mathrm{dup}} = (1, 1)$ (exact duplicate; near-duplicate $(1, \kappa)$ with $\kappa < 1$), $\mathcal{H}_{\mathrm{fresh}} = (1, 0)$, $\mathcal{H}_{\mathrm{stale}}(\rho) = (\rho, 0)$, $\mathcal{H}_{\mathrm{mis}} = (0, 0)$.

1. **Gaussian / Second-Order Confounding Manifold vs Subspace Disambiguation (Fixed per `#28`/`#33`/`#39`/`#42`)**:
   Normalized cross-correlations are $\beta_s(\rho, \kappa) = \frac{\rho\gamma + \kappa}{1+\gamma}$ on $P_r$ and $\beta_\perp(\kappa) = \kappa$ on $P_r^\perp$.
   - *At $L = r$ ($d_\perp = 0$)*: For jointly Gaussian signals (or all second-order covariance estimators on arbitrary signals), observational equivalence to fresh $(1, 0)$ is **exact** on the confounding line (Lean: `t7_confounding_line_iff`):
     $$\beta_s(\rho, \kappa) = \beta_s(1, 0) \iff \kappa = \gamma(1 - \rho) \qquad (\text{reaching }\rho = 0\text{ iff }\gamma \le 1\text{ at }\kappa = \gamma).$$
     For any nonsingular covariance ($|\beta_s| < 1$), the sign of the optimal linear weight $c_2$ on $O_2$ is $\operatorname{sign}(\rho - \kappa)$; on the confounding line, $c_2 < 0 \iff \rho < \frac{\gamma}{1+\gamma}$. In particular, for **EVERY $\gamma > 0$**, the valid $[0, 1]^2$ point $\kappa_*(\gamma) = \min(1, \gamma), \rho_*(\gamma) = 1 - \frac{\min(1, \gamma)}{\gamma}$ lies on the exact confounding line yet has **strictly opposite-sign** fusion weight $c_2 < 0$ (Lean: `t7_confounding_negative_weight_exists`)!
   - *At $L > r$ ($d_\perp > 0$)*: Retaining orthogonal noise complement $P_r^\perp$ identifies $\kappa = \beta_\perp$ and then $\rho = \frac{(1+\gamma)\beta_s - \beta_\perp}{\gamma}$, destroying the confounding manifold.

2. **Universal Bounded-Constellation Identifiability Theorem (Complete Q6 Resolution — `#33`, `#42`)**:
   Stack real observations as $O = S + G$ where $S$ is **ANY bounded constellation** (BPSK, QPSK, $M$-QAM, etc.) and $G \sim \mathcal{N}(0, \Sigma)$ is independent additive jointly Gaussian noise (possibly correlated $\kappa > 0$, even singular $\Sigma$). Then the observational law of $O$ **uniquely identifies BOTH $\Sigma$ AND the full joint law of $S$** even at $L = r = 1$!
   - *Proof*: Because $S$ is bounded, $\ln\mathbb{E}[e^{t v^\top S}] = O(|t|)$, so for every real vector $v$,
     $$\lim_{t \to \infty} \frac{2}{t^2} \ln\mathbb{E}\!\left[e^{t v^\top O}\right] = v^\top \Sigma v.$$
     Polarizing recovers $\Sigma$ uniquely; dividing the observation characteristic function $\varphi_O(\xi)$ by the nowhere-zero Gaussian CF $\exp(-\frac{1}{2}\xi^\top \Sigma \xi)$ recovers $\varphi_S(\xi)$ and hence the full joint law of $S$!
   - *Explicit Elementary BPSK 4th-Cumulant Witness (Lean: `bpsk_fourth_mixed_cumulant`)*: For equiprobable BPSK ($S_1, S_2 \in \{\pm \sigma_s\}$, $\mathbb{E}[S_1 S_2] = \rho\sigma_s^2$) plus independent jointly Gaussian noise $(N_1, N_2)$ with arbitrary correlation $\kappa$,
     $$\operatorname{cum}(O_1, O_1, O_1, O_2) = \mathbb{E}[O_1^3 O_2] - 3\mathbb{E}[O_1^2]\mathbb{E}[O_1 O_2] = \operatorname{cum}(S_1, S_1, S_1, S_2) = -2\rho\,\sigma_s^4,$$
     completely invariant to $\kappa$! Hence exact observational-law confounding disappears completely for BPSK/QPSK (verified numerically on QPSK at $L=r=1, \gamma=2, \rho=0.6, \kappa=0.8$: $\mathrm{KL} = 0.7977$ nats/sym, $\mathrm{TV} = 0.3179$); **only covariance-only (second-order) confounding survives**.

3. **Two-Sided Regular Provenance Identifiability (Bhattacharyya–Le Cam) vs Exact-Arithmetic Singular Limit**:
   - *Exact-arithmetic singular duplicate ($\kappa = 1$, $O_2 = O_1$ a.s.)*: Zero testing error against any regular hypothesis even at $L = r = 1$; finite-error duplicate-vs-fresh tradeoffs require near-duplicate noise correlation $\kappa \in (0, 1)$ or digitization (`#40`).
   - *Regular Gaussian hypotheses ($|\beta_{s,i}|, |\beta_{\perp,i}| < 1$)*: Exact Hellinger affinity per real pair is $\mathcal{B}(\beta_1, \beta_2) = \frac{[(1-\beta_1^2)(1-\beta_2^2)]^{1/4}}{[1 - ((\beta_1+\beta_2)/2)^2]^{1/2}} = e^{-B_{\mathbb{R}}(\beta_1, \beta_2)}$ (Lean: `t7_bhattacharyya_nonneg`, `t7_bhattacharyya_eq_zero_iff`), giving total exponent $B_{\mathrm{tot}}(h_1, h_2) = d_s B_{\mathbb{R}}(\beta_{s,1}, \beta_{s,2}) + d_\perp B_{\mathbb{R}}(\beta_{\perp,1}, \beta_{\perp,2})$ and equal-prior Bayes error sandwich:
     $$\frac{1 - \sqrt{1 - e^{-2 B_{\mathrm{tot}}(h_1, h_2)}}}{2} \;\le\; P_e(h_1, h_2) \;\le\; \frac{1}{2} e^{-B_{\mathrm{tot}}(h_1, h_2)}.$$
     For $\mathcal{H}_{\mathrm{fresh}}$ vs $\mathcal{H}_{\mathrm{stale}}(\rho)$ ($\kappa = 0$, $d_\perp$ contributes zero), as $\rho \to 1^-$ at fixed SNR $\gamma$:
     $$B_{\mathbb{R}}\!\left(\frac{\gamma}{1+\gamma},\; \frac{\rho\gamma}{1+\gamma}\right) \;\sim\; \frac{\gamma^2\big((1+\gamma)^2 + \gamma^2\big)}{8(1 + 2\gamma)^2}(1 - \rho)^2.$$

4. **Bayes-Optimal Calibrated Mixture Posterior & Conditional Predictive Overconfidence NLL Penalties**:
   For hidden provenance with prior $\pi(h)$, the unique min-NLL calibrated predictive law for $S_1$ is $p(S_1 \mid O_1, O_2) = \sum_h w_h(O_1, O_2)\, p(S_1 \mid O_1, O_2, H = h)$.
   - For regular hypotheses ($|\beta_{s,h}| < 1$, i.e. $(\rho_h, \kappa_h) \ne (1, 1)$):
     $$c_{1,h} = \frac{\gamma(1 - \rho_h\beta_{s,h})}{(1+\gamma)(1 - \beta_{s,h}^2)}, \qquad c_{2,h} = \frac{\gamma(\rho_h - \beta_{s,h})}{(1+\gamma)(1 - \beta_{s,h}^2)}, \qquad v_h = \frac{\gamma\big((1+\gamma)(1-\beta_{s,h}^2) - \gamma(1 - 2\rho_h\beta_{s,h} + \rho_h^2)\big)}{(1+\gamma)(1-\beta_{s,h}^2)}.$$
   - For singular exact duplicate $(1, 1)$ ($O_2 = O_1$ a.s.): $\hat{S}_1^{(\mathrm{dup})} = \frac{\gamma}{1+\gamma} O_1$, $v_{\mathrm{dup}} = \frac{\gamma}{1+\gamma}$.
   - **Calibrated Epistemic Variance Floor (Lean: `t7_law_of_total_variance`)**: $\mathrm{Var}(S_1 \mid O_1, O_2) = \sum_h w_h v_h + \sum_h w_h \|\hat{S}_1^{(h)} - \bar{S}_1\|^2$. On an unidentifiable manifold ($\mathrm{KL} = 0$), posterior odds stay locked at conditional prior odds.
   - **Exact Closed-Form Conditional Predictive Excess NLL of Naive-Fresh Assumption (per real signal DOF, $\gamma > 0$; Lean: `t7_dup_nll_bounds`, `t7_mis_gt_dup_nll`, `t7_stale_nll_pos`)**:
     $$\Delta\mathrm{NLL}_{\mathrm{as\text{-}fresh}}(\gamma; \rho, \kappa) = \frac{\gamma\big((1-\rho)(1+\gamma) + \kappa\big)}{1 + 2\gamma} - \frac{1}{2}\ln\!\left(\frac{(1+2\gamma)\, v_h}{\gamma}\right) > 0 \qquad \big(\forall (\rho, \kappa) \ne (1, 0)\big),$$
     yielding:
     - *Duplicate-as-fresh* $(1, 1)$: $\Delta\mathrm{NLL}_{\mathrm{dup}}(\gamma) = \frac{\gamma}{1+2\gamma} - \frac{1}{2}\ln\frac{1+2\gamma}{1+\gamma} \in (0,\, \frac{1-\ln 2}{2})$ (bounded overconfidence ceiling $\approx 0.1534$ nats/DOF).
     - *Stale-as-fresh* $(\rho, 0)$: $\Delta\mathrm{NLL}_{\mathrm{stale}}(\gamma; \rho) = \frac{\gamma(1-\rho)(1+\gamma)}{1+2\gamma} - \frac{1}{2}\ln\frac{(1+2\gamma)(1+\gamma(1-\rho^2))}{(1+\gamma)^2 - \rho^2\gamma^2} \sim \frac{1-\rho}{2}\gamma$.
     - *Independent mismatch-as-fresh* $(0, 0)$: $\Delta\mathrm{NLL}_{\mathrm{mis}}(\gamma) = \frac{\gamma(1+\gamma)}{1+2\gamma} - \frac{1}{2}\ln\frac{1+2\gamma}{1+\gamma} > \Delta\mathrm{NLL}_{\mathrm{dup}}(\gamma)$ ($\sim \frac{\gamma}{2}$, unbounded catastrophic bias).

---

## 4. Direct Closure of Technical Problems T5, T6, T7, T8
- **T5 (Short Transients & Long-Range Relations)**: Governed by $(\alpha, \rho(\Delta t), g, \nu)$: vanished transients ($1-\alpha$) take 100% Regime-I content priority, long-range temporal comparisons obey the exact 3-region crossover lifetime $\tau_{\mathrm{life}}(b)$, and weak-signal bandwidth/sidelobes enter via CVaR kernel energy $\mathcal{Q}(g; 2^b, N)$ and $\nu^2$.
- **T6 (Cache First, Query Later)**: Quantifies both irreplaceable transient archival capacity and the strict access-pattern gap between query-local scalar caching ($R_{\mathrm{RA}}$ / CF+Fatou Gaussian gap) and full-vector Wyner–Ziv ($R_{\mathrm{WZ}}$), plus the nonlinear sign-cache beat over linear Gaussian test-channel fusion.
- **T7 (Hidden Reference Provenance)**: Closed by Theorem 5 across Gaussian signals ($\kappa = \gamma(1-\rho)$ confounding line + opposite-sign witness + $L > r$ subspace disambiguation), bounded discrete constellations (universal MGF/CF identifiability + BPSK 4th cumulant $-2\rho\sigma_s^4$), Bhattacharyya–Le Cam + small-$(1-\rho)$ scaling, and Bayes mixture calibration vs exact conditional predictive NLL penalties.
- **T8 (Evidence Location & Active Observation)**: Completely resolves the three regimes of `OPEN_QUESTIONS.md` #8: (1) *Re-read old recording* ($\rho = 1, \alpha = 1$): $K_{\min} = \Theta(\nu^2/\mathcal{Q}(g; 2^b, N))$ with exact alternating-sign dichotomy ($N \ge 2W$ noisy binary search / pilot calibration vs $W = N$ $\Omega(\nu^2 W/(1-\eta)^2)$ barrier); (2) *Re-measure aged channel* ($\rho(\Delta t) \in (0, 1)$): 3-region $\rho_* / \tau_{\mathrm{life}}$, U-shaped global-leakage $\rho_*(\eta_{\mathrm{leak}})$, and $K_{\mathrm{syn}} = O(m\nu^2)$ bridging $R_{\mathrm{RA}} \to R_{\mathrm{WZ}}$; (3) *Vanished evidence* ($\rho = 0$ or $\alpha = 0$): $b_{\mathrm{addr}}^* = 0$, archival floor independent of $K$.

---

## 5. Final Double-Verified Certification & Lean 4.36.0 Inventory (`Stage8Math/M8MemoryTradeoff.lean`)

- **Numerical Falsification (`#54`)**: `PASS (0 counterexamples)` across all 5 theorems (`scratch\stage8_lab\falsifier\test_m8_v2.py` -> `report_m8_v2.json`).
- **Lean 4.36.0 + Mathlib4 Kernel Verification (`#58`)**: `VERDICT: VERIFIED BY LEAN 4 KERNEL` on `research/stage8_math_optimal/lean4/Stage8Math/M8MemoryTradeoff.lean` (**`1,548` lines**, **`27` verified root theorems**, **`44.23s`**, exit code `0`, `0` warnings, `0` `sorry`/`admit`/`native_decide`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).

**Machine-Checked Root Theorems (27)**:
1. **CVaR, Support-Hit, Single-TV, Gaussian $\chi^2_1$ DV & Alternating-Sign Kernels (Thms 1–2 — 10 theorems)**:
   - `cvar_kernel_energy_avg_bound`, `cvar_zero_leak_bound`, `cvar_global_floor_bound`, `cvar_localized_sidelobe_bound`, `support_hit_count_bound`, `k_min_cvar_lower`,
   - `charge_one_tv_hybrid` (exact one-step single-TV coupling algebra + event-specific `binKL` monotonicity `d(a₁ ‖ b₂) ≤ d(a₂ ‖ b₁)`),
   - `gaussian_chi2_dv_multiplier` (`-½ ln(1 - 2λ) - λ ≤ λ²/(1 - 2λ)` and global optimum `1 + 2√t + 2t` at `λ* = √t/(1 + 2√t)`),
   - `multi_active_markov_survival` (combinatorial all-active elimination + exact `3 p_l` Markov bound for any $k_{\mathrm{act}} \ge 1$ active stride-$W$ reps),
   - `full_circle_alternating_kl_lower` (exact `Fin W` shift-averaged KL + sharp `4 ν² W Δ² / (1 - η)² ≤ K`).
2. **Complete 3-Region Gaussian Water-Filling & 4-Tier Binary Hierarchy (Thms 3–4 — 8 theorems)**:
   - `gaussian_waterfilling_regime1_opt`, `gaussian_waterfilling_regime2_opt`, `phase_boundary_rho_star_gauss`, `blind_fusion_strictly_worse_than_wz`, `fusion_phase_boundary_exact`,
   - `three_region_phase_diagram_exact` (exact Region A archival dominance $b \le b_{\min}$, Region B $s_*^{(\mathrm{I})} < s_*^{(\mathrm{II})}$, Region C $s_*^{(\mathrm{II})}$, and exact $C^1$ join at $b = c/\alpha$),
   - `binary_blind_fusion_llr_cutoff` (exact LLR $> 1$ proof for all $p_c \le p = (1-\rho)/2 \in (0, 1/2), y \in \mathbb{R}$),
   - `binary_wz_strictly_between_twosided_and_ra` (exact $H_2(p) - H_2(q) < H_2(p \star q) - H_2(q) < 1 - H_2(q)$ for $0 < q < p < 1/2$).
3. **T7 Hidden Provenance & BPSK Non-Gaussian Break (Thm 5 — 9 theorems)**:
   - `t7_confounding_line_iff`, `t7_confounding_negative_weight_exists`, `t7_bhattacharyya_nonneg`, `t7_bhattacharyya_eq_zero_iff`, `t7_dup_nll_bounds`, `t7_mis_gt_dup_nll`, `t7_law_of_total_variance`,
   - `t7_stale_nll_pos` (strict positivity of $\Delta\mathrm{NLL}_{\mathrm{stale}}(\gamma; \rho) > 0$ for all $\gamma > 0, \rho \in [0, 1)$),
   - `bpsk_fourth_mixed_cumulant` (explicit 4-state BPSK law + Gaussian Isserlis invariance to $\kappa, \sigma_n$: $\operatorname{cum}(O_1, O_1, O_1, O_2) = -2\rho \sigma_s^4$).
4. **Honest Written vs Lean-Verified Boundary**: Continuous adaptive transcript measurability, Fano/Wyner–Ziv/Donsker–Varadhan/3-bin-DPI information-theoretic converses, random-coding achievability for $R_{\mathrm{RA}}$ and $R_{\mathrm{WZ}}$, noisy binary-search tree-walk tail bounds, CF-deconvolution/Fatou Gaussian local-vs-WZ separation, and universal bounded-constellation MGF/CF identifiability remain explicitly documented as written mathematical proofs (+ numerical certification `#54`), while all **27** core finite-group, combinatorial, convex, differential, and divergence kernels are machine-checked in Lean 4.36.0 (`#58`).
