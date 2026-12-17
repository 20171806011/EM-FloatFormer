# Track U4: Multi-Source Birth–Death Cross-Window Association & Minimal Spatial–Polarimetric Identifiability (Closing Question 17)

This document provides the complete mathematical framework and rigorous proofs resolving **Question 17** of `docs/OPEN_QUESTIONS.md`:

> *"17. **Multi-source scenes and spatial relations.** When multiple civilian signals overlap, vanish, or reappear, can we separate events, maintain cross-window component association, and express uncertainty? When direction, multipath, and polarization are involved, what are the minimal spatial observations and calibrations required?"*

Every core algebraic, combinatorial, rank, and gauge-invariance pillar proved below is independently machine-checked in Lean 4.36.0 (`MultisourcePolarimetry.lean`, zero `sorry`, zero warnings, standard axioms only) and empirically certified via deterministic CPU simulations (`verify.py`, `results.json`).

---

## Summary Closure Matrix

| Question 17 Dimension | Theorem | Exact Result | Machine-Checked Core | Numerical Verification |
|---|---|---|---|---|
| Intermittent overlap, vanishing, reappearance & calibrated uncertainty | **Theorem 1a** | Degenerate cluster of $r \ge 2$ sources has exact $S_r$-invariant likelihood, uniform posterior $1/r!$, marginal link probability $1/r$, pair-assignment error floor $\ge 1 - 1/r$ (whole-permutation floor $\ge 1 - 1/r!$), minimum permutation cross-entropy $\ln(r!)$, and Brier-risk doubling under hard matching | `sr_uniform_perm_error_floor`, `sr_minimax_pair_error_floor`, `uniform_entropy_optimal_log`, `brier_risk_hard_vs_uniform` | `verify.py` Exp (a): 4-source birth–death, degenerate $S_2$ cluster yields exact `0.50 / 0.50` |
| Cross-window association & minimum window length | **Theorem 1b** | Profile-ML optimal decoder is Maximum-Weight Bipartite Matching (Linear Sum Assignment); single-link confusion $\Phi(-\|\xi_u-\xi_v\|_{\Sigma^{-1}}/(2\sqrt{2}))$; 2-source LSA swap $\langle x_u-x_v, y_u-y_v \rangle_{\Sigma^{-1}} < 0$; matching Assouad/Fano & union-bound scaling $L_{\min}^{(\mathrm{sp})} \asymp \frac{\sigma^2 \ln K}{P_s \Delta_{\mathrm{sp},\min}^2}$ ($L^{-1}$ variance) vs $L_{\min}^{(\omega)} \asymp \left(\frac{\sigma^2 \ln K}{P_s \Delta\omega_{\min}^2}\right)^{1/3}$ ($L^{-3}$ Rife–Boorstyn variance) | `profile_ml_quadratic_identity`, `lsa_two_source_swap_iff`, `lsa_ball_separation_guarantees_id`, `rife_boorstyn_centered_sum_sq` | `verify.py` Exp (a): distinct-CFO Hungarian matching `0.0%` (`< 0.5%`) error + $L^{-3.02}$ vs $L^{-0.95}$ CRLB check |
| Minimal spatial & polarimetric array degrees of freedom | **Theorem 2a** | Scalar ULA needs $M_{\min} = K + 1$ ($K \le M - 1$); single co-located dual-pol pair ($M_{\mathrm{pos}}=1$) identifies $(\gamma,\eta)$ for $K=1$ with **zero DoA aperture**; $M_{\mathrm{pos}} \ge 2$ dual-pol array ($d \le \lambda/2$) achieves full steering rank up to $K \le 2M_{\mathrm{pos}} - 1$ non-collinear polarized sources (blind polarimetric MUSIC & block-Toeplitz ULA covariance require $K \le 2M_{\mathrm{pos}} - 2$), and separates 2 co-directional orthogonally polarized waves ($\theta_1=\theta_2$) where any scalar array ($M \to \infty$) suffers rank-1 collapse | `colocated_dualpol_zero_doa_aperture`, `scalar_codirectional_rank_le_one`, `dualpol_kronecker_inner_and_indep`, `dualpol_music_spurious_null_at_dperp_one` | `verify.py` Exp (b): 16-sensor scalar ULA `0%` separation vs 2-pair dual-pol ULA `100%` separation |
| Coherent multipath rank collapse & subarray restoration | **Theorem 2b** | $P$ fully coherent rays collapse raw covariance $\mathbf{A}\boldsymbol{\alpha}\boldsymbol{\alpha}^H\mathbf{A}^H$ to **rank 1** for any $P, M$; forward-only spatial smoothing restores rank $\min(L_{\mathrm{sub}}, K_{\mathrm{sub}}, P)$ requiring $M_{\min}^f = 2P$; forward-backward smoothing requires $M_{\min}^{fb} = \lceil 3P/2 \rceil$ (exact non-resonance conditions derived) | `coherent_outer_product_rank_one`, `hankel_subarray_vandermonde_restoration`, `smoothing_min_array_sizes`, `fb_rank3_exact_criterion` | `verify.py` Exp (c): 3-ray coherent multipath rank-1 collapse vs forward ($M=6$) & forward-backward ($M=5$) restoration |
| Unknown gain-phase calibration nullspace & minimal anchors | **Theorem 2c** | Diagonal gain-phase $\mathbf{G}$ on a ULA admits exact continuous shift gauge $\psi_m \mapsto \psi_m + m\delta\omega,\ \omega_k \mapsto \omega_k - \delta\omega$ leaving likelihood invariant even at $\mathrm{SNR}=\infty, T=\infty$; absolute DoA is unidentifiable blindly and uniquely resolved by **1 known-direction beacon** or **2 adjacent phase-referenced elements** (plus 1 non-axial polarized beacon for H/V gain-phase imbalance) | `ula_phase_slope_gauge_equiv`, `ula_anchors_and_polarimetric_hv_cal` | `verify.py` Exp (d): exact blind likelihood invariance + 1-beacon & 2-anchor collapse to `< 10^{-15}` error |

---

## 1. Theorem 1: Intermittent Birth–Death Cross-Window Association & Exact Permutation-Entropy Uncertainty Floor

### 1.1 Observation Model and Phase-Coherence Regimes

Consider $K \ge 1$ narrowband civilian emitter sources indexed by $\{1, \dots, K\}$ observed across two separated observation windows of equal length $L \in \mathbb{N}$ (sample period $T_s = 1/f_s$, normalized to $T_s = 1$ without loss of generality):

$$W_1 = \{0, 1, \dots, L - 1\}, \qquad W_2 = \{\Delta T, \Delta T + 1, \dots, \Delta T + L - 1\},$$

separated by an intermittent silence / vanishing gap $\Delta T \gg L$. Let $S_1 \subseteq \{1, \dots, K\}$ and $S_2 \subseteq \{1, \dots, K\}$ denote the unknown subsets of sources active in $W_1$ and $W_2$, respectively, with cardinalities $m_1 = |S_1|$ and $m_2 = |S_2|$. The source population partitions into three disjoint event classes:

- **Persisting / reappearing sources:** $S_{\cap} = S_1 \cap S_2$ with $K_{\cap} = |S_{\cap}|$;
- **Vanishing (death) sources:** $S_{\mathrm{death}} = S_1 \setminus S_2$;
- **Newly appearing (birth) sources:** $S_{\mathrm{birth}} = S_2 \setminus S_1$.

Each source $k \in \{1, \dots, K\}$ carries an intrinsic persistent observable signature tuple

$$\xi_k = (\omega_k,\, R_{\mathrm{sym}, k},\, \mathbf{a}_k) \in \mathbb{R} \times \mathbb{R}_{>0} \times \mathbb{C}^{d_{\mathrm{sp}}},$$

comprising its baseband carrier frequency offset $\omega_k$ (rad/sample), its symbol rate / cyclostationary signature $R_{\mathrm{sym}, k}$, and its normalized spatial–polarimetric steering vector $\mathbf{a}_k$ (optionally augmented with stationary power or bandwidth parameters). Within window $w \in \{1, 2\}$, intra-window detection/separation exposes an **unlabeled** multiset of $m_w$ component observations ordered by arbitrary local slot indices $i \in \{1, \dots, m_1\}$ in $W_1$ and $j \in \{1, \dots, m_2\}$ in $W_2$. The ground-truth cross-window association is an injective partial matching

$$\pi : A_1 \xrightarrow{\;\sim\;} A_2, \qquad A_1 \subseteq \{1, \dots, m_1\},\quad A_2 \subseteq \{1, \dots, m_2\},\quad |A_1| = |A_2| = K_{\cap}.$$

**Phase-Coherence Regimes Across the Gap $\Delta T$.** Between $W_1$ and $W_2$, the carrier phase $\phi_k^{(w)}$ of a reappearing source $k \in S_{\cap}$ obeys one of two physical regimes:

1. *Independent Phase Reset / Coherence Loss:* If the transmitter re-keys after silence, or oscillator phase-noise variance satisfies $\sigma_\phi^2(\Delta T) \gg \pi^2$, then $\phi_k^{(1)}, \phi_k^{(2)} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}[0, 2\pi)$ carry zero cross-window identity information; all identity information resides strictly in $\xi_k$.
2. *Coherent Evolution & Extrapolation Breakdown Threshold:* Even if the oscillator remains perfectly coherent across the gap so that $\phi_k^{(2)} = \phi_k^{(1)} + \omega_k \Delta T \pmod{2\pi}$, the carrier-frequency estimate $\hat{\omega}_k^{(1)}$ from $W_1$ has Rife–Boorstyn Cramér–Rao variance $\mathrm{Var}(\hat{\omega}_k^{(1)}) \ge \frac{6\sigma^2}{P_k L(L^2 - 1)} = \Theta(\mathrm{SNR}_k^{-1} L^{-3})$. Propagating $\hat{\omega}_k^{(1)}$ across $\Delta T$ produces an extrapolated phase uncertainty

$$\mathrm{Std}\!\left(\hat{\omega}_k^{(1)} \Delta T\right) = \Delta T \cdot \mathrm{Std}(\hat{\omega}_k^{(1)}) \gtrsim \frac{\sqrt{6}\,\Delta T}{\sqrt{\mathrm{SNR}_k}\, L^{3/2}}.$$

Whenever $\Delta T \gg \Delta T_{\mathrm{loss}} := \pi \sqrt{\mathrm{SNR}_k / 6}\, L^{3/2}$, the extrapolated phase wraps completely around $[0, 2\pi)$ and converges exponentially fast in total variation to $\mathrm{Unif}[0, 2\pi)$ (by Jacobi theta decay $e^{-\frac{1}{2}\mathrm{Var}(\hat{\omega}\Delta T)}$), reducing coherent evolution operationally to the independent phase-reset regime.

---

### 1.2 Theorem 1a (Exact Symmetric-Group $S_r$ Indistinguishability & Calibrated Posterior Entropy)

**Theorem 1a.** *Suppose a subset $C \subseteq S_{\cap}$ of $r = |C| \ge 2$ reappearing sources shares identical observable signature parameters within the statistical model, i.e. $\xi_u = \xi_v$ for all $u, v \in C$ (equivalently $\max_{u,v \in C} \|\xi_u - \xi_v\|_{\mathcal{I}} = 0$, e.g., $r$ single-antenna co-frequency equal-baud QPSK bursts after phase coherence is lost across $\Delta T$). Let $C_1 \subseteq \{1, \dots, m_1\}$ and $C_2 \subseteq \{1, \dots, m_2\}$ be the window-local slots occupied by $C$, let $\Pi \in S_r$ denote the true latent bijection $C_1 \xrightarrow{\sim} C_2$, and let $\mathbf{Y} = (Y^{(1)}, Y^{(2)})$ be the complete joint observation across both windows. Then:*

1. **Exact $S_r$ Likelihood Invariance & Uniform Posterior:** *For every $\pi \in S_r$, $p(\mathbf{Y} \mid \Pi = \pi) = p(\mathbf{Y} \mid \Pi = \mathrm{id})$. Under any $S_r$-invariant (in particular uniform) prior $P(\Pi = \pi) = 1/r!$, the exact Bayes posterior is uniform:*
   $$P(\Pi = \pi \mid \mathbf{Y}) = \frac{1}{r!} \quad (\forall \pi \in S_r), \qquad P(\Pi(i) = j \mid \mathbf{Y}) = \frac{1}{r} \quad (\forall i \in C_1,\ j \in C_2).$$

2. **Exact Pair-Assignment & Whole-Permutation Error Floors:** *For **any** measurable association rule $\hat{\pi}(\mathbf{Y}) \in S_r$ (deterministic or randomized):*
   - *Whole-permutation Bayes & minimax error:*
     $$\mathbb{P}(\hat{\pi}(\mathbf{Y}) \ne \Pi) = 1 - \frac{1}{r!} \ge 1 - \frac{1}{r}, \qquad \inf_{\hat{\pi}} \max_{\pi \in S_r} \mathbb{P}_\pi(\hat{\pi}(\mathbf{Y}) \ne \pi) \ge 1 - \frac{1}{r!}.$$
   - *Per-slot and average pair-assignment (Hamming) Bayes & minimax error:*
     $$\mathbb{P}(\hat{\pi}(\mathbf{Y})(i) \ne \Pi(i)) = 1 - \frac{1}{r} \quad (\forall i \in C_1), \qquad \inf_{\hat{\pi}} \max_{\pi \in S_r} \frac{1}{r}\sum_{i \in C_1} \mathbb{P}_\pi(\hat{\pi}(\mathbf{Y})(i) \ne \pi(i)) \ge 1 - \frac{1}{r}.$$

3. **Exact Minimum Permutation Cross-Entropy & Strict Calibration Optimality:** *For any predicted joint permutation distribution $q(\cdot \mid \mathbf{Y}) \in \Delta(S_r)$ and any row-stochastic marginal link matrix $Q(\mathbf{Y}) \in [0,1]^{r \times r}$ ($\sum_{j=1}^r Q_{ij} = 1$):*
   $$H(p^*, q) := -\mathbb{E}_{\Pi \mid \mathbf{Y}}[\ln q(\Pi \mid \mathbf{Y})] = \ln(r!) + D_{\mathrm{KL}}\!\left(\mathrm{Unif}(S_r) \,\|\, q(\cdot \mid \mathbf{Y})\right) \ge \ln(r!),$$
   $$H_{\mathrm{marg}}(i; Q) := -\mathbb{E}_{\Pi \mid \mathbf{Y}}[\ln Q_{i, \Pi(i)}(\mathbf{Y})] = \ln r + D_{\mathrm{KL}}\!\left(\mathrm{Unif}_r \,\|\, Q_{i,\cdot}(\mathbf{Y})\right) \ge \ln r,$$
   *with equality **if and only if** $q(\pi \mid \mathbf{Y}) = 1/r!$ for all $\pi \in S_r$ and $Q_{ij}(\mathbf{Y}) = 1/r$ for all $i, j \in \{1, \dots, r\}$. Moreover, under proper quadratic (Brier) scoring $\mathrm{BS}(Q) := \frac{1}{r}\sum_{i=1}^r \mathbb{E}_{\Pi \mid \mathbf{Y}}\!\left[\sum_{j=1}^r (Q_{ij} - \mathbf{1}\{\Pi(i) = j\})^2\right]$, the unique minimizer is $Q_{ij}^* = 1/r$ with $\mathrm{BS}(Q^*) = 1 - 1/r$, whereas any deterministic hard-matching rule $Q^{\mathrm{hard}}_{ij} = \mathbf{1}\{\hat{\pi}(i) = j\}$ incurs $\mathrm{BS}(Q^{\mathrm{hard}}) = 2(1 - 1/r)$ — **strictly doubling** the Brier risk — and infinite log-loss ($+\infty$).*

#### Proof of Theorem 1a

**Step 1 ($S_r$ invariance & posterior uniformity).** Because the intra-window signal models for sources $u \in C$ are conditionally independent across $W_1, W_2$ given their persistent signatures $\{\xi_u\}_{u \in C}$ (after phase coherence is lost, or conditioned on independent phase resets $\phi_u^{(1)}, \phi_u^{(2)}$), the joint density of the cluster observations factors as

$$p(\mathbf{Y}_C \mid \Pi = \pi) = p_1\big(Y_C^{(1)} \mid (\xi_u)_{u \in C_1}\big)\, p_2\big(Y_C^{(2)} \mid (\xi_{\pi^{-1}(j)})_{j \in C_2}\big).$$

Because $\xi_u = \xi_0$ is identical for every $u \in C$, we have $(\xi_{\pi^{-1}(j)})_{j \in C_2} = (\xi_0, \dots, \xi_0)$ independently of $\pi \in S_r$. Hence $p(\mathbf{Y} \mid \Pi = \pi) = p(\mathbf{Y} \mid \Pi = \mathrm{id}) =: p_0(\mathbf{Y})$ for all $\pi \in S_r$. Under the uniform prior $P(\Pi = \pi) = 1/r!$, Bayes' theorem gives

$$P(\Pi = \pi \mid \mathbf{Y}) = \frac{(1/r!)\, p_0(\mathbf{Y})}{\sum_{\sigma \in S_r} (1/r!)\, p_0(\mathbf{Y})} = \frac{1}{r!}.$$

For any fixed $(i, j) \in C_1 \times C_2$, the stabilizer coset $\{\pi \in S_r : \pi(i) = j\}$ is in bijection with $S_{r-1}$ and therefore has exact cardinality $(r-1)!$. Summing the uniform posterior over this set gives the exact marginal link probability

$$P(\Pi(i) = j \mid \mathbf{Y}) = \sum_{\pi \in S_r : \pi(i) = j} \frac{1}{r!} = \frac{(r-1)!}{r!} = \frac{1}{r}.$$

**Step 2 (Error floors).** For any measurable (possibly randomized, using auxiliary randomness $U \perp (\Pi, \mathbf{Y})$) decision rule $\hat{\pi}(\mathbf{Y}, U)$, conditioning on $(\mathbf{Y}, U)$ yields

$$\mathbb{P}(\hat{\pi}(\mathbf{Y}, U) = \Pi \mid \mathbf{Y}, U) = \sum_{\sigma \in S_r} \mathbf{1}\{\hat{\pi}(\mathbf{Y}, U) = \sigma\}\, P(\Pi = \sigma \mid \mathbf{Y}) = \frac{1}{r!},$$

so taking expectation gives $\mathbb{P}(\hat{\pi} \ne \Pi) = 1 - 1/r!$. Similarly, for any slot $i \in C_1$,

$$\mathbb{P}(\hat{\pi}(\mathbf{Y}, U)(i) = \Pi(i) \mid \mathbf{Y}, U) = \sum_{j \in C_2} \mathbf{1}\{\hat{\pi}(\mathbf{Y}, U)(i) = j\}\, P(\Pi(i) = j \mid \mathbf{Y}) = \frac{1}{r},$$

giving $\mathbb{P}(\hat{\pi}(i) \ne \Pi(i)) = 1 - 1/r$ and average Hamming error $\frac{1}{r}\sum_{i=1}^r \mathbb{P}(\hat{\pi}(i) \ne \Pi(i)) = 1 - 1/r$. Since the maximum over $\pi \in S_r$ is at least the uniform average over $\pi \in S_r$, the minimax lower bounds follow immediately:

$$\max_{\pi \in S_r} \frac{1}{r}\sum_{i=1}^r \mathbb{P}_\pi(\hat{\pi}(i) \ne \pi(i)) \ge \frac{1}{r!} \sum_{\pi \in S_r} \frac{1}{r}\sum_{i=1}^r \mathbb{P}_\pi(\hat{\pi}(i) \ne \pi(i)) = 1 - \frac{1}{r}.$$

Notice also that for $r \ge 2$, $r! \ge r \implies 1 - 1/r! \ge 1 - 1/r$.

**Step 3 (Cross-entropy & Brier optimality).** Let $p^*(\pi) = 1/r!$. For any $q \in \Delta(S_r)$ (taking $0 \ln(0/q) = 0$ and $\ln 0 = -\infty$),

$$H(p^*, q) - \ln(r!) = \sum_{\pi \in S_r} \frac{1}{r!} \ln\!\left(\frac{1/r!}{q(\pi)}\right) = D_{\mathrm{KL}}\!\left(p^* \,\|\, q\right) \ge 0$$

by Gibbs' inequality ($\ln x \le x - 1$, with strict inequality for $x \ne 1$, applied to $x = r!\, q(\pi)$), with equality iff $r!\, q(\pi) = 1$ for all $\pi \in S_r$. The identical derivation for row $i$ of $Q$ gives $H_{\mathrm{marg}}(i; Q) = \ln r + D_{\mathrm{KL}}(\mathrm{Unif}_r \| Q_{i,\cdot}) \ge \ln r$ with equality iff $Q_{ij} = 1/r$.

For the Brier score on row $i$, expanding the square using $\mathbb{E}[\mathbf{1}\{\Pi(i) = j\}] = 1/r$:

$$\mathbb{E}_{\Pi \mid \mathbf{Y}}\!\left[\sum_{j=1}^r \left(Q_{ij} - \mathbf{1}\{\Pi(i) = j\}\right)^2\right] = \sum_{j=1}^r Q_{ij}^2 - \frac{2}{r}\underbrace{\sum_{j=1}^r Q_{ij}}_{=1} + 1 = \left(1 - \frac{1}{r}\right) + \sum_{j=1}^r \left(Q_{ij} - \frac{1}{r}\right)^2.$$

The excess penalty $\sum_{j=1}^r (Q_{ij} - 1/r)^2 \ge 0$ vanishes **iff** $Q_{ij} = 1/r$, achieving $\mathrm{BS}(Q^*) = 1 - 1/r$. For any hard match ($Q_{i, \hat{\pi}(i)} = 1$, other entries $0$), $\sum_{j=1}^r (Q_{ij} - 1/r)^2 = (1 - 1/r)^2 + (r - 1)(1/r)^2 = 1 - 1/r$, yielding $\mathrm{BS}(Q^{\mathrm{hard}}) = 2(1 - 1/r)$. For an $\epsilon$-smoothed overconfident rule ($Q_{i,\hat{\pi}(i)} = 1 - \epsilon$, others $\epsilon/(r-1)$), the marginal cross-entropy is

$$-\frac{1}{r}\ln(1 - \epsilon) - \frac{r - 1}{r}\ln\!\left(\frac{\epsilon}{r - 1}\right) \xrightarrow{\epsilon \to 0^+} +\infty.$$

Thus any properly calibrated uncertainty representation **must** output exact uniform $1/r$ marginal link probabilities (and $1/r!$ permutation posteriors) on degenerate clusters. $\blacksquare$

---

### 1.3 Theorem 1b (Sharp Minimax Signature Separation Law for Cross-Window Re-Identification)

Now suppose the $K_{\cap}$ reappearing sources (for clarity of indexing, let $K = K_{\cap}$ on the matched set, and handle births/deaths via augmented dummy slots below) have noisy window-level signature estimates in $\mathbb{R}^p$:

$$\hat{\xi}_i^{(1)} = \xi_i + \Sigma_1^{1/2} Z_i^{(1)}, \qquad \hat{\xi}_j^{(2)} = \xi_{\pi^{-1}(j)} + \Sigma_2^{1/2} Z_j^{(2)}, \qquad Z_i^{(1)}, Z_j^{(2)} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, I_p),$$

where $\Sigma_1, \Sigma_2 \succ 0$ are symmetric positive-definite estimation covariance matrices (with equal-window special case $\Sigma_1 = \Sigma_2 = \Sigma$). Write $\|v\|_W^2 := v^\top W v$ and $\langle u, v \rangle_W := u^\top W v$ for $W \succ 0$, and let $\delta_{uv} := \|\xi_u - \xi_v\|_{\Sigma^{-1}}$ and $\delta_{\min} := \min_{u \ne v} \|\xi_u - \xi_v\|_{\Sigma^{-1}}$.

**Theorem 1b.** *Under the noisy cross-window signature model above:*

1. **Optimal Profile-ML Decoder = Maximum-Weight Bipartite Matching (Linear Sum Assignment):** *When the true persistent signatures $\{\xi_k\}$ are unknown nuisance parameters, maximizing the joint Gaussian log-likelihood over $(\pi, \{\xi_k\})$ reduces exactly to the Linear Sum Assignment (Hungarian) problem:*
   $$\hat{\pi}_{\mathrm{ML}} = \arg\min_{\pi \in S_K} \sum_{i=1}^K \left\|\hat{\xi}_i^{(1)} - \hat{\xi}_{\pi(i)}^{(2)}\right\|_{(\Sigma_1 + \Sigma_2)^{-1}}^2 = \arg\max_{\pi \in S_K} \sum_{i=1}^K \left\langle \hat{\xi}_i^{(1)},\, (\Sigma_1 + \Sigma_2)^{-1} \hat{\xi}_{\pi(i)}^{(2)} \right\rangle.$$
   *For general birth–death scenes ($m_1 \ne m_2$ or partial overlap), introducing a match log-likelihood threshold $\tau > 0$ (determined by survival probability $p_s$ and birth/death rate $\lambda_b$) yields an exact $(m_1 + m_2) \times (m_1 + m_2)$ Maximum-Weight Bipartite Matching with real-pair weights $w_{ij} = \tau - \frac{1}{2}\|\hat{\xi}_i^{(1)} - \hat{\xi}_j^{(2)}\|_{(\Sigma_1 + \Sigma_2)^{-1}}^2$ and dummy birth/death weights $0$.*

2. **Exact Pairwise Confusion & 2-Source Swap Laws ($\Sigma_1 = \Sigma_2 = \Sigma$):**
   - **(i) Single-Link Binary Confusion (Cross-Window Displacement Test):** *Testing a true cross-window link $d_{uu} = \hat{\xi}_u^{(2)} - \hat{\xi}_u^{(1)} \sim \mathcal{N}(0, 2\Sigma)$ against a mismatched link $d_{uv} = \hat{\xi}_v^{(2)} - \hat{\xi}_u^{(1)} \sim \mathcal{N}(\xi_v - \xi_u, 2\Sigma)$ achieves exact Neyman–Pearson Bayes error:*
     $$P_{e,\mathrm{link}}(u, v) = \Phi\!\left(-\frac{\|\xi_u - \xi_v\|_{(2\Sigma)^{-1}}}{2}\right) = \Phi\!\left(-\frac{\|\xi_u - \xi_v\|_{\Sigma^{-1}}}{2\sqrt{2}}\right).$$
   - **(ii) Joint 2-Source LSA Swap Criterion & Exact Probability:** *For two sources $(u, v)$, the LSA decoder swaps $(u, v)$ if and only if*
     $$\left\langle \hat{\xi}_u^{(1)} - \hat{\xi}_v^{(1)},\; \hat{\xi}_u^{(2)} - \hat{\xi}_v^{(2)} \right\rangle_{\Sigma^{-1}} < 0.$$
     *In dimension $p = 1$, this has the exact closed form $P_{\mathrm{swap}}^{\mathrm{LSA}, p=1}(\delta_{uv}) = 2\,\Phi\!\left(-\frac{\delta_{uv}}{\sqrt{2}}\right)\!\left(1 - \Phi\!\left(-\frac{\delta_{uv}}{\sqrt{2}}\right)\right)$. In general dimension $p \ge 1$, $P_{\mathrm{swap}}^{\mathrm{LSA}, p}(\delta_{uv}) = \mathbb{P}(\chi'^2_p(\delta_{uv}^2) < \chi^2_p)$, satisfying the exact oracle lower bound $\ge \Phi(-\delta_{uv}/\sqrt{2})$ and the Chernoff upper bound $\le (1 - 4t^2)^{-p/2} \exp\!\left(-\frac{t}{1+2t}\delta_{uv}^2\right)$ for all $t \in (0, 1/2)$.*

3. **Matching Necessary & Sufficient Separation Thresholds and Window-Length Scaling Laws:** *For target whole-permutation error $\mathbb{P}(\hat{\pi} \ne \Pi) \le \epsilon \in (0, 1/4)$ with $K \ge 2$ sources in fixed dimension $p = O(1)$:*
   - **(Sufficiency — Union Bound):** *If $\delta_{\min} \ge 4\left(\sqrt{p} + \sqrt{2\ln(2K/\epsilon)}\right)$, then $\mathbb{P}(\hat{\pi}_{\mathrm{ML}} \ne \Pi) \le \epsilon$. (In 1D, the exact pairwise swap union bound tightens the leading constant to $\delta_{\min}^2 \ge 4\ln(2K/\epsilon)$.)*
   - **(Necessity — Product-of-Pairs Assouad & Fano Simplex):** *There exist configurations with minimum separation $\delta_{\min}$ such that **any** estimator $\hat{\pi}$ achieving $\mathbb{P}(\hat{\pi} \ne \Pi) \le \epsilon$ must satisfy $\delta_{\min}^2 \ge 4\ln K - O(\ln\ln K + \ln(1/\epsilon))$ (and via Fano's inequality on a regular $(K-1)$-simplex, $\delta_{\min}^2 \ge 4(1 - \epsilon)\ln(K/e)$).*
   - **Window-Length Scaling Dichotomy ($L^{-3}$ vs $L^{-1}$):** *In complex AWGN of per-sample variance $\sigma^2$ and per-source signal power $P_s$:*
     - *For **spatial / power / steering-vector** separation $\Delta_{\mathrm{sp},\min}$ ($\Sigma_{\mathrm{sp}}(L) \asymp \frac{\sigma^2}{P_s L} I$, scaling as **$L^{-1}$**):*
       $$L_{\min}^{(\mathrm{sp})} \asymp \frac{\sigma^2 \ln K}{P_s \, \Delta_{\mathrm{sp},\min}^2}.$$
     - *For **carrier-frequency offset** separation $\Delta\omega_{\min}$ (exact Rife–Boorstyn CRLB $\Sigma_\omega(L) = \frac{6\sigma^2}{P_s L(L^2 - 1)} \asymp \frac{\sigma^2}{P_s L^3}$, scaling as **$L^{-3}$**):*
       $$L_{\min}^{(\omega)} \asymp \left(\frac{\sigma^2 \ln K}{P_s \, \Delta\omega_{\min}^2}\right)^{1/3}.$$

#### Proof of Theorem 1b

**Step 1 (Profile-ML reduction to Linear Sum Assignment).** Fix a candidate permutation $\pi \in S_K$, and abbreviate $x_i := \hat{\xi}_i^{(1)}$, $y_j := \hat{\xi}_j^{(2)}$, $A := \Sigma_1^{-1}$, $B := \Sigma_2^{-1}$. Up to additive constants independent of $(\pi, \{\xi_i\})$, the negative log-likelihood is

$$\mathcal{L}(\pi, \{\xi_i\}) = \frac{1}{2} \sum_{i=1}^K \left[(x_i - \xi_i)^\top A (x_i - \xi_i) + (y_{\pi(i)} - \xi_i)^\top B (y_{\pi(i)} - \xi_i)\right].$$

Minimizing the $i$-th summand over $\xi_i \in \mathbb{R}^p$ yields the first-order optimality condition $A(\xi_i - x_i) + B(\xi_i - y_{\pi(i)}) = 0$, hence $\hat{\xi}_i = (A + B)^{-1}(A x_i + B y_{\pi(i)})$. Substituting $x_i - \hat{\xi}_i = (A + B)^{-1} B (x_i - y_{\pi(i)})$ and $y_{\pi(i)} - \hat{\xi}_i = -(A + B)^{-1} A (x_i - y_{\pi(i)})$, and noting the symmetric precision-harmonic identity

$$M := A(A+B)^{-1}B = B(A+B)^{-1}A = \left(B^{-1}(A+B)A^{-1}\right)^{-1} = \left(A^{-1} + B^{-1}\right)^{-1} = (\Sigma_1 + \Sigma_2)^{-1},$$

the quadratic form simplifies cleanly to

$$B(A+B)^{-1}\underbrace{A(A+B)^{-1}B}_{=M} + A(A+B)^{-1}\underbrace{B(A+B)^{-1}A}_{=M} = (B+A)(A+B)^{-1}M = (\Sigma_1 + \Sigma_2)^{-1}.$$

Therefore, the exact profile negative log-likelihood is

$$\min_{\{\xi_i\}} \mathcal{L}(\pi, \{\xi_i\}) = \frac{1}{2} \sum_{i=1}^K \|x_i - y_{\pi(i)}\|_{(\Sigma_1 + \Sigma_2)^{-1}}^2.$$

Expanding $\|x_i - y_{\pi(i)}\|_W^2 = \|x_i\|_W^2 + \|y_{\pi(i)}\|_W^2 - 2\langle x_i, W y_{\pi(i)} \rangle$ with $W = (\Sigma_1 + \Sigma_2)^{-1}$, the first two sums $\sum_i \|x_i\|_W^2 + \sum_j \|y_j\|_W^2$ are invariant under $\pi \in S_K$, so minimizing the profile negative log-likelihood is algebraically identical to solving the Maximum-Weight Bipartite Matching $\max_{\pi \in S_K} \sum_{i=1}^K \langle x_i, W y_{\pi(i)} \rangle$. For partial birth–death matching, each matched pair $(i, j)$ adds log-likelihood ratio $\tau - \frac{1}{2}\|x_i - y_j\|_W^2$ relative to leaving $i$ as a death and $j$ as a birth (each assigned dummy weight $0$ in the $(m_1+m_2)\times(m_1+m_2)$ assignment matrix), yielding the exact MAP partial matcher.

**Step 2 (Exact single-link confusion & 2-source LSA swap).**
- *Single-link test:* For $\Sigma_1 = \Sigma_2 = \Sigma$, $d_{uu} = y_u - x_u \sim \mathcal{N}(0, 2\Sigma)$ and $d_{uv} = y_v - x_u \sim \mathcal{N}(\Delta, 2\Sigma)$ with $\Delta = \xi_v - \xi_u$. By the Neyman–Pearson lemma for equal-covariance Gaussians, the optimal binary test thresholds the log-likelihood ratio $\Lambda(d) = \langle \Delta, d \rangle_{(2\Sigma)^{-1}} - \frac{1}{2}\|\Delta\|_{(2\Sigma)^{-1}}^2$ at $0$. Under $H_0$, $\Lambda(d_{uu}) \sim \mathcal{N}\!\left(-\frac{1}{2}\|\Delta\|_{(2\Sigma)^{-1}}^2,\, \|\Delta\|_{(2\Sigma)^{-1}}^2\right)$, giving exact error probability
  $$P_{e,\mathrm{link}}(u, v) = \Phi\!\left(-\frac{\|\Delta\|_{(2\Sigma)^{-1}}}{2}\right) = \Phi\!\left(-\frac{\|\xi_u - \xi_v\|_{\Sigma^{-1}}}{2\sqrt{2}}\right).$$

- *Joint 2-source LSA swap:* Comparing the swapped cost to the true cost under weight $W = (2\Sigma)^{-1}$:
  $$\big(\|x_u - y_v\|_W^2 + \|x_v - y_u\|_W^2\big) - \big(\|x_u - y_u\|_W^2 + \|x_v - y_v\|_W^2\big) = 2\langle x_u - x_v,\, y_u - y_v \rangle_W.$$
  Thus LSA swaps $(u, v)$ iff $\langle x_u - x_v, y_u - y_v \rangle_{\Sigma^{-1}} < 0$. Define the whitened differences $U := \Sigma^{-1/2}(x_u - x_v) = d + \sqrt{2} G_1$ and $V := \Sigma^{-1/2}(y_u - y_v) = d + \sqrt{2} G_2$, where $d := \Sigma^{-1/2}(\xi_u - \xi_v)$ ($\|d\|_2 = \delta_{uv}$) and $G_1, G_2 \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, I_p)$.
  - For $p = 1$, $U, V \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(\delta_{uv}, 2)$, so $\mathbb{P}(UV < 0) = \mathbb{P}(U < 0, V > 0) + \mathbb{P}(U > 0, V < 0) = 2\Phi(-\delta_{uv}/\sqrt{2})(1 - \Phi(-\delta_{uv}/\sqrt{2}))$.
  - For general $p \ge 1$, apply the orthogonal rotation $G_+ := (G_1 + G_2)/\sqrt{2}$, $G_- := (G_1 - G_2)/\sqrt{2}$, which are i.i.d. $\mathcal{N}(0, I_p)$. Since $\frac{U+V}{2} = d + G_+$ and $\frac{U-V}{2} = G_-$, the parallelogram identity gives
    $$\langle U, V \rangle = \left\|\frac{U+V}{2}\right\|_2^2 - \left\|\frac{U-V}{2}\right\|_2^2 = \|d + G_+\|_2^2 - \|G_-\|_2^2.$$
    Hence $P_{\mathrm{swap}}^{\mathrm{LSA}, p}(\delta_{uv}) = \mathbb{P}(\chi'^2_p(\delta_{uv}^2) < \chi^2_p)$. For any $t \in (0, 1/2)$, Markov's inequality on $\exp(t(\|G_-\|_2^2 - \|d + G_+\|_2^2))$ using the exact $\chi^2$ MGFs gives
    $$P_{\mathrm{swap}}^{\mathrm{LSA}, p}(\delta_{uv}) \le (1 - 2t)^{-p/2}(1 + 2t)^{-p/2}\exp\!\left(-\frac{t\,\delta_{uv}^2}{1 + 2t}\right) = (1 - 4t^2)^{-p/2}\exp\!\left(-\frac{t\,\delta_{uv}^2}{1 + 2t}\right).$$
    Conversely, an oracle that knows $(\xi_u, \xi_v)$ exactly only needs to test $H_0: (y_u, y_v) \sim \mathcal{N}((\xi_u,\xi_v), \mathrm{blkdiag}(\Sigma,\Sigma))$ vs $H_1: (y_u, y_v) \sim \mathcal{N}((\xi_v,\xi_u), \mathrm{blkdiag}(\Sigma,\Sigma))$, whose Mahalanobis separation is $\sqrt{2}\,\delta_{uv}$, yielding the exact oracle lower bound $\Phi(-\delta_{uv}/\sqrt{2})$.

**Step 3 (Sufficient union bound & matching Assouad/Fano lower bounds).**
- *Sufficiency:* Suppose every window estimate falls inside the whitened ball of radius $r = \delta_{\min}/4$: $\|x_k - \xi_k\|_{\Sigma^{-1}} < \delta_{\min}/4$ and $\|y_k - \xi_k\|_{\Sigma^{-1}} < \delta_{\min}/4$ for all $k \in \{1, \dots, K\}$. Then by the triangle inequality, every true pair satisfies $\|x_k - y_k\|_{\Sigma^{-1}} < \delta_{\min}/2$, whereas every mismatched pair $u \ne v$ satisfies $\|x_u - y_v\|_{\Sigma^{-1}} \ge \delta_{\min} - \|x_u - \xi_u\|_{\Sigma^{-1}} - \|y_v - \xi_v\|_{\Sigma^{-1}} > \delta_{\min}/2$. Consequently, for **every** non-identity $\pi \in S_K$, every displaced index $i$ with $\pi(i) \ne i$ strictly increases the objective, so $\hat{\pi}_{\mathrm{ML}} = \mathrm{id}$ deterministically! By the Laurent–Massart $\chi^2_p$ upper tail ($\mathbb{P}(\|Z\|_2 \ge \sqrt{p} + \sqrt{2u}) \le e^{-u}$), a union bound over all $2K$ independent Gaussians $Z_k^{(w)}$ with $u = \ln(2K/\epsilon)$ yields $\mathbb{P}(\hat{\pi}_{\mathrm{ML}} \ne \mathrm{id}) \le \epsilon$ whenever $\delta_{\min}/4 \ge \sqrt{p} + \sqrt{2\ln(2K/\epsilon)}$.

- *Necessity (Method A — Product of Independent Adjacent-Pair Swaps / Assouad):* Place $K$ sources on a 1D line $\xi_k = k \Delta_{\min}$ ($k = 1, \dots, K$) with $\delta_{\min} = \Delta_{\min}/\sigma$, and partition $\{1, \dots, 2m\}$ ($m = \lfloor K/2 \rfloor$) into $m$ disjoint adjacent pairs $(2j-1, 2j)$. Consider the subgroup $\mathcal{H} \subset S_K$ of size $2^m$ generated by independently swapping or preserving each pair, with uniform prior over $\mathcal{H}$. Grant any decoder an oracle revealing the exact values $\{\xi_1, \dots, \xi_K\}$ and exact pair memberships $\{2j-1, 2j\}$ in both windows. This strictly lowers error and decomposes the task into $m$ statistically independent binary hypothesis tests, each with optimal Bayes error $p_0 = \Phi(-\delta_{\min}/\sqrt{2})$. Therefore, the probability of zero errors across all $m$ pairs satisfies
  $$\mathbb{P}(\hat{\pi} = \Pi) \le (1 - p_0)^m \le \exp(-m p_0).$$
  Achieving $\mathbb{P}(\hat{\pi} \ne \Pi) \le \epsilon$ requires $1 - \epsilon \le e^{-m p_0}$, i.e., $\Phi(-\delta_{\min}/\sqrt{2}) \le \frac{1}{m}\ln\frac{1}{1-\epsilon}$. Using the Mills ratio lower bound $\Phi(-z) \ge \frac{z}{\sqrt{2\pi}(z^2+1)} e^{-z^2/2}$ at $z = \delta_{\min}/\sqrt{2}$ yields
  $$\frac{\delta_{\min}^2}{4} \ge \ln m - O(\ln\ln m + \ln(1/\epsilon)) \implies \delta_{\min}^2 \ge 4\ln K - O(\ln\ln K + \ln(1/\epsilon)).$$

- *Necessity (Method B — Fano's Inequality on a Regular Simplex):* Place $\xi_1, \dots, \xi_K$ at the vertices of a regular $(K-1)$-simplex in $\mathbb{R}^{K-1}$ centered at $0$ with pairwise distance $\|\xi_u - \xi_v\|_2 = \Delta_{\min}$ (hence $\|\xi_k\|_2^2 = \frac{K-1}{2K}\Delta_{\min}^2 < \frac{1}{2}\Delta_{\min}^2$). With $\Sigma = \sigma^2 I_{K-1}$ and uniform $\Pi \in S_K$, the Gaussian channel capacity bound for $Y^{(2)}$ given $\{\xi_k\}$ yields
  $$I(\Pi; Y^{(2)} \mid \{\xi_k\}) = \sum_{k=1}^K \big(h(Y_k^{(2)}) - h(Z_k^{(2)})\big) \le \frac{K}{2} \cdot \frac{\frac{1}{K}\sum_{k=1}^K \|\xi_k\|_2^2}{\sigma^2} \le \frac{K \Delta_{\min}^2}{4\sigma^2} = \frac{K \delta_{\min}^2}{4}$$
  (using $h(Y_k^{(2)}) - h(\mathcal{N}(0,\sigma^2 I)) \le \frac{1}{2\sigma^2}\mathbb{E}[\|\xi_{\Pi^{-1}(k)}\|_2^2]$ via the Gaussian entropy maximum and $\ln(1+x) \le x$). By Fano's inequality, $H(\Pi \mid Y) \le h_2(\epsilon) + \epsilon \ln(K!)$, while $H(\Pi) = \ln(K!) \ge K\ln(K/e)$, yielding
  $$(1 - \epsilon) K \ln(K/e) - \ln 2 \le I(\Pi; Y) \le \frac{K \delta_{\min}^2}{4} \implies \delta_{\min}^2 \ge 4(1 - \epsilon)\ln(K/e) - \frac{4\ln 2}{K}.$$

**Step 4 (CRLB substitution: $L^{-1}$ vs $L^{-3}$ scaling).**
- *Spatial / power / steering-vector separation:* For $L$ independent snapshots of a narrowband signal $y_n = a s_n + w_n$ ($w_n \sim \mathcal{CN}(0, \sigma^2)$, $\mathbb{E}[|s_n|^2] = P_s$), Fisher information is additive across snapshots: $\mathcal{I}_{\mathrm{sp}}(L) = L \cdot \mathcal{I}_{\mathrm{sp}}(1) \propto \frac{L P_s}{\sigma^2}$, giving $\Sigma_{\mathrm{sp}}(L) \asymp \frac{\sigma^2}{P_s L} I$. Solving $\Delta_{\mathrm{sp},\min}^2 / \Sigma_{\mathrm{sp}}(L) \asymp \ln K$ gives $L_{\min}^{(\mathrm{sp})} \asymp \frac{\sigma^2 \ln K}{P_s \Delta_{\mathrm{sp},\min}^2}$.
- *Carrier-frequency offset separation:* For a complex tone $y_n = \sqrt{P_s}\, e^{i(\omega n + \phi)} + w_n$ ($n = 0, \dots, L-1$, $w_n \sim \mathcal{CN}(0, \sigma^2)$), the $2\times 2$ Fisher information matrix for $(\omega, \phi)$ is
  $$\mathcal{I}(\omega, \phi) = \frac{2 P_s}{\sigma^2} \begin{bmatrix} \sum_{n=0}^{L-1} n^2 & \sum_{n=0}^{L-1} n \\ \sum_{n=0}^{L-1} n & L \end{bmatrix}.$$
  Taking the Schur complement to profile out the nuisance phase $\phi$ gives the exact effective frequency Fisher information
  $$\mathcal{I}_{\mathrm{eff}}(\omega) = \frac{2 P_s}{\sigma^2} \sum_{n=0}^{L-1} \left(n - \frac{L-1}{2}\right)^2 = \frac{2 P_s}{\sigma^2} \cdot \frac{L(L^2 - 1)}{12} = \frac{P_s L(L^2 - 1)}{6\sigma^2},$$
  where we used the exact algebraic identity $\sum_{n=0}^{L-1} (2n - (L-1))^2 = \frac{L(L^2 - 1)}{3}$. Inverting yields the Rife–Boorstyn CRLB $\Sigma_\omega(L) = \frac{6\sigma^2}{P_s L(L^2 - 1)} \asymp \frac{\sigma^2}{P_s L^3}$. Solving $\Delta\omega_{\min}^2 / \Sigma_\omega(L) \asymp \ln K$ yields $L_{\min}^{(\omega)} \asymp \left(\frac{\sigma^2 \ln K}{P_s \Delta\omega_{\min}^2}\right)^{1/3}$. $\blacksquare$

---

## 2. Theorem 2: Minimal Spatial–Polarimetric Array Degrees of Freedom, Multipath Coherent Rank Collapse, & Gain–Phase Calibration Nullspace

### 2.1 Spatial–Polarimetric Array Observation Model

Consider either an $M$-sensor scalar isotropic array or an array of $M_{\mathrm{pos}}$ dual-polarized crossed-dipole pairs (total $2 M_{\mathrm{pos}}$ scalar channels) observing $K$ narrowband far-field polarized plane waves / multipath rays:

$$\mathbf{Y}(t) = \mathbf{A}(\boldsymbol{\theta}, \boldsymbol{\gamma}, \boldsymbol{\eta})\, \mathbf{S}(t) + \mathbf{N}(t), \qquad t = 1, \dots, T,$$

where $\mathbf{N}(t) \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ is spatially and temporally white noise, and each ray $k \in \{1, \dots, K\}$ is parameterized by:
- **Direction-of-Arrival (DoA)** $\theta_k \in (-\pi/2, \pi/2)$, mapping on a Uniform Linear Array (ULA) with element spacing $d \le \lambda/2$ (non-aliased) injectively to spatial frequency $\omega_k := \frac{2\pi d}{\lambda}\sin\theta_k \in (-\pi, \pi)$ and unit-circle generator $z_k := e^{i\omega_k} \in \mathbb{T}$, with spatial steering vector $\mathbf{v}(\theta_k) = (1, z_k, z_k^2, \dots, z_k^{M_{\mathrm{pos}}-1})^\top \in \mathbb{C}^{M_{\mathrm{pos}}}$;
- **Jones polarization state**
  $$\mathbf{p}(\gamma_k, \eta_k) = \begin{bmatrix} \cos\gamma_k \\ \sin\gamma_k \, e^{i\eta_k} \end{bmatrix} \in \mathbb{C}^2, \qquad \gamma_k \in [0, \pi/2],\ \eta_k \in [-\pi, \pi),$$
  representing a point $[\mathbf{p}_k] \in \mathbb{CP}^1 \cong S^2$ (the Poincaré sphere), satisfying $\|\mathbf{p}_k\|_2 = 1$;
- **Joint spatial–polarimetric steering vector** (column-wise Khatri–Rao product $\mathbf{A}_{\mathrm{pol}} = \mathbf{V} \odot \mathbf{P} \in \mathbb{C}^{2 M_{\mathrm{pos}} \times K}$):
  $$\mathbf{a}_{\mathrm{pol}}(\theta_k, \gamma_k, \eta_k) = \mathbf{v}(\theta_k) \otimes \mathbf{p}(\gamma_k, \eta_k) \in \mathbb{C}^{2 M_{\mathrm{pos}}}.$$

The exact population covariance is $\mathbf{R} = \mathbb{E}[\mathbf{Y}(t)\mathbf{Y}(t)^H] = \mathbf{A}\mathbf{R}_S\mathbf{A}^H + \sigma^2 \mathbf{I}$, where $\mathbf{R}_S = \mathbb{E}[\mathbf{S}(t)\mathbf{S}(t)^H]$.

---

### 2.2 Theorem 2a (Uncorrelated Subspace, Kruskal-Rank, & Polarimetric Identifiability Thresholds)

**Theorem 2a.** *Assume uncorrelated (or non-coherent full-rank) sources, $\operatorname{rank}(\mathbf{R}_S) = K$ ($\mathbf{R}_S \succ 0$).*

1. **Scalar Isotropic ULA ($M$ sensors, $d \le \lambda/2$, no polarization diversity):** *The steering matrix $\mathbf{A} = [\mathbf{v}(\theta_1), \dots, \mathbf{v}(\theta_K)] \in \mathbb{C}^{M \times K}$ has full Kruskal rank $k(\mathbf{A}) = \min(M, K)$ for distinct DoAs. Subspace/covariance identifiability (separating the signal subspace $\mathcal{R}(\mathbf{A})$ from a non-trivial noise subspace $\mathcal{R}(\mathbf{A})^\perp$ and uniquely identifying $\sigma^2 = \lambda_{\min}(\mathbf{R})$ and $\{\theta_k\}$ via MUSIC/ESPRIT) holds **if and only if** $K \le M - 1$, i.e., **$M_{\min} = K + 1$**.*

2. **Single Co-Located Dual-Polarized Pair ($M_{\mathrm{pos}} = 1$, $2$ channels):** *Here $\mathbf{v}(\theta) = [1]$ is constant in $\theta$, so $\mathbf{a}_{\mathrm{pol}}(\theta, \gamma, \eta) = \mathbf{p}(\gamma, \eta) \in \mathbb{C}^2$. For $K = 1$ source, the principal eigenvector of $\mathbf{R} = P_1 \mathbf{p}\mathbf{p}^H + \sigma^2 \mathbf{I}_2$ uniquely identifies the polarization state $(\gamma, \eta) \in \mathbb{CP}^1$, **but the array has strictly zero DoA aperture**: $\mathbf{a}_{\mathrm{pol}}(\theta_1, \gamma, \eta) = \mathbf{a}_{\mathrm{pol}}(\theta_2, \gamma, \eta)$ for all $\theta_1, \theta_2$, hence $\mathcal{I}_{\theta\theta} \equiv 0$ (complete blindness to $\theta$).*

3. **Multi-Position Dual-Polarized Array ($M_{\mathrm{pos}} \ge 2$, $d \le \lambda/2$, $2 M_{\mathrm{pos}}$ scalar channels):**
   - **(i) Co-Directional Orthogonal Polarization Resolution vs Scalar Rank-1 Collapse:** *For two co-directional waves at identical $\theta_1 = \theta_2 = \theta_*$ with linearly independent polarizations $\mathbf{p}_1 \nparallel \mathbf{p}_2$ (and maximally separated when $\langle \mathbf{p}_1, \mathbf{p}_2 \rangle = 0$, e.g. H/V or RHCP/LHCP):*
     - *On **any** single-polarized scalar array of arbitrary size $M \to \infty$ (polarization response $c_k = \mathbf{e}_{\mathrm{ant}}^H \mathbf{p}_k \in \mathbb{C}$), the steering matrix suffers irreducible rank-1 collapse:*
       $$\operatorname{rank}\!\big[c_1 \mathbf{v}(\theta_*),\, c_2 \mathbf{v}(\theta_*)\big] \le 1 < 2,$$
       *making linear spatial separation and subspace separation strictly impossible.*
     - *On a dual-polarized array with $M_{\mathrm{pos}} \ge 2$, the Kronecker inner product obeys*
       $$\big\langle \mathbf{v}(\theta_*) \otimes \mathbf{p}_1,\; \mathbf{v}(\theta_*) \otimes \mathbf{p}_2 \big\rangle = \|\mathbf{v}(\theta_*)\|_2^2 \, \langle \mathbf{p}_1, \mathbf{p}_2 \rangle.$$
       *Hence $\operatorname{rank}[\mathbf{v}(\theta_*)\otimes\mathbf{p}_1,\, \mathbf{v}(\theta_*)\otimes\mathbf{p}_2] = 2$ (orthogonal columns when $\langle \mathbf{p}_1, \mathbf{p}_2 \rangle = 0$), with noise-subspace dimension $2 M_{\mathrm{pos}} - 2 \ge 2$. Polarimetric MUSIC uniquely identifies $\theta_*$, linear zero-forcing separates both streams with zero cross-talk, and when $P_1 \ne P_2$ (or via non-Gaussian/temporal structure) the $2 \times 2$ polarimetric eigenspace uniquely recovers both $(\gamma_1, \eta_1)$ and $(\gamma_2, \eta_2)$. (Remark: when $\theta_1 = \theta_2$, $\langle \mathbf{p}_1, \mathbf{p}_2 \rangle = 0$, and $P_1 = P_2$ under circularly symmetric Gaussian waveforms, $\mathbf{R}_{\mathrm{sig}} = P\,\mathbf{v}(\theta_*)\mathbf{v}(\theta_*)^H \otimes \mathbf{I}_2$ identifies $\theta_*$ and the full 2D signal subspace while leaving the orthonormal polarization basis invariant under $U(2)$ unless $P_1 \ne P_2$ or temporal/non-Gaussian diversity is exploited.)*
   - **(ii) Sharp Multi-Source Identifiability Capacity ($K \le 2 M_{\mathrm{pos}} - 1$ vs $K \le 2 M_{\mathrm{pos}} - 2$):**
     - *Linear steering capacity & noise-subspace threshold:* Up to **$K \le 2 M_{\mathrm{pos}} - 1$** generic non-collinear polarized sources (subject to the necessary structural caps: at most $M_{\mathrm{pos}}$ sources sharing any single polarization and at most $2$ sources sharing any single DoA) yield full column rank $\operatorname{rank}(\mathbf{A}_{\mathrm{pol}}) = K$ and a non-empty noise subspace $\dim \mathcal{R}(\mathbf{A}_{\mathrm{pol}})^\perp = 2 M_{\mathrm{pos}} - K \ge 1$ (uniquely identifying $\sigma^2 = \lambda_{\min}(\mathbf{R})$, enabling full-rank linear separation, and achieving full local covariance identifiability of all $4K$ parameters $(\theta_k, \gamma_k, \eta_k, P_k)$ on non-redundant / non-Toeplitz dual-polarized arrays, as well as under known-polarization or temporally separated columns on a ULA).
     - *Blind subspace-only polarimetric MUSIC & block-Toeplitz ULA covariance bound:* Let $\mathbf{U}_N \in \mathbb{C}^{2 M_{\mathrm{pos}} \times d_\perp}$ ($d_\perp = 2 M_{\mathrm{pos}} - K$) span $\mathcal{R}(\mathbf{A}_{\mathrm{pol}})^\perp$, and define $\mathbf{Q}(\theta) := \mathbf{U}_N^H (\mathbf{v}(\theta) \otimes \mathbf{I}_2) \in \mathbb{C}^{d_\perp \times 2}$. Blind polarimetric MUSIC searches for zeros of $\det(\mathbf{Q}(\theta)^H \mathbf{Q}(\theta)) = 0$ (i.e., $\operatorname{rank}\mathbf{Q}(\theta) \le 1$). When $d_\perp = 1$ ($K = 2 M_{\mathrm{pos}} - 1$), $\mathbf{Q}(\theta) \in \mathbb{C}^{1 \times 2}$ has a nontrivial null vector $\mathbf{p}(\theta)$ for **every** $\theta$, producing a 1-parameter continuum of spurious nulls; thus blind polarimetric MUSIC requires $d_\perp \ge 2 \iff \mathbf{K \le 2 M_{\mathrm{pos}} - 2}$. Moreover, for a **uniform (block-Toeplitz) dual-polarized ULA**, $\mathbf{R}_{\mathrm{sig}}$ has only $4 + 8(M_{\mathrm{pos}} - 1) = 8 M_{\mathrm{pos}} - 4$ real block-Toeplitz entries; at $K = 2 M_{\mathrm{pos}} - 1$, rank deficiency enforces the real constraint $\det(\mathbf{R}_{\mathrm{sig}}) = 0$, leaving $8 M_{\mathrm{pos}} - 5 < 4K = 8 M_{\mathrm{pos}} - 4$ independent real equations (a 1D covariance-only gauge that vanishes for $K \le 2 M_{\mathrm{pos}} - 2$ or upon breaking uniform Toeplitz spacing).

#### Proof of Theorem 2a

**Part 1 (Scalar ULA).** For distinct $\theta_1, \dots, \theta_K \in (-\pi/2, \pi/2)$ with $d \le \lambda/2$, $\omega_k = \frac{2\pi d}{\lambda}\sin\theta_k \in (-\pi, \pi)$ are pairwise distinct, so $z_k = e^{i\omega_k}$ are pairwise distinct. Every $\min(M, K) \times \min(M, K)$ contiguous submatrix of the Vandermonde matrix $\mathbf{A}$ has nonzero determinant $\prod_{a < b}(z_b - z_a) \ne 0$, proving $k(\mathbf{A}) = \min(M, K)$. If $K \le M - 1$, $\operatorname{rank}(\mathbf{A}\mathbf{R}_S\mathbf{A}^H) = K < M$, so $\lambda_{\min}(\mathbf{R}) = \sigma^2$ with multiplicity $M - K \ge 1$ and $\mathcal{R}(\mathbf{A})^\perp = \ker(\mathbf{R} - \sigma^2 \mathbf{I}_M)$ is uniquely determined. For any $\theta \notin \{\theta_1, \dots, \theta_K\}$, the $M \times (K + 1)$ Vandermonde matrix $[\mathbf{A}, \mathbf{v}(\theta)]$ has full column rank $K + 1 \le M$, so $\mathbf{v}(\theta) \notin \mathcal{R}(\mathbf{A})$, proving $\mathbf{U}_N^H \mathbf{v}(\theta) = \mathbf{0} \iff \theta \in \{\theta_1, \dots, \theta_K\}$. Conversely, if $K \ge M$, $\mathcal{R}(\mathbf{A}) = \mathbb{C}^M$ has empty noise subspace ($\mathcal{R}(\mathbf{A})^\perp = \{0\}$), so neither $\sigma^2$ (shiftable by any $c \in (0, \lambda_{\min}(\mathbf{A}\mathbf{R}_S\mathbf{A}^H))$) nor the steering columns can be separated by subspace projection.

**Part 2 ($M_{\mathrm{pos}} = 1$).** Since $\mathbf{v}(\theta) = [1] \in \mathbb{C}^1$ for all $\theta$, $\mathbf{a}_{\mathrm{pol}}(\theta, \gamma, \eta) = \mathbf{p}(\gamma, \eta)$ is independent of $\theta$, so $\frac{\partial \mathbf{a}_{\mathrm{pol}}}{\partial \theta} \equiv \mathbf{0}$ and the Fisher information $\mathcal{I}_{\theta\theta} \equiv 0$. For $K = 1$, $\mathbf{R} = P_1 \mathbf{p}\mathbf{p}^H + \sigma^2 \mathbf{I}_2$ has eigenvalues $P_1 + \sigma^2 > \sigma^2$; the unit eigenvector $\mathbf{u}_1 = e^{i\phi}\mathbf{p}$ uniquely determines $(\gamma, \eta)$ via $\cos\gamma = |u_{1,1}|$, $\sin\gamma = |u_{1,2}|$, and $e^{i\eta} = \frac{u_{1,2}}{|u_{1,2}|}\cdot \frac{|u_{1,1}|}{u_{1,1}}$ (when $0 < \gamma < \pi/2$).

**Part 3 ($M_{\mathrm{pos}} \ge 2$).**
- *Co-directional waves:* On a scalar array of any size $M$, both columns $c_1 \mathbf{v}(\theta_*), c_2 \mathbf{v}(\theta_*)$ lie in the 1D subspace $\operatorname{span}\{\mathbf{v}(\theta_*)\}$, so $\operatorname{rank}[c_1 \mathbf{v}(\theta_*), c_2 \mathbf{v}(\theta_*)] \le 1$. On the dual-polarized array, by bilinearity of the Kronecker product,
  $$(\mathbf{v}(\theta_*) \otimes \mathbf{p}_1)^H (\mathbf{v}(\theta_*) \otimes \mathbf{p}_2) = (\mathbf{v}(\theta_*)^H \mathbf{v}(\theta_*))(\mathbf{p}_1^H \mathbf{p}_2) = M_{\mathrm{pos}} \langle \mathbf{p}_1, \mathbf{p}_2 \rangle.$$
  Suppose $\beta_1 (\mathbf{v}(\theta_*) \otimes \mathbf{p}_1) + \beta_2 (\mathbf{v}(\theta_*) \otimes \mathbf{p}_2) = \mathbf{v}(\theta_*) \otimes (\beta_1 \mathbf{p}_1 + \beta_2 \mathbf{p}_2) = \mathbf{0}$. Since $v_0(\theta_*) = 1 \ne 0$, the first $2$-entry block reads $\beta_1 \mathbf{p}_1 + \beta_2 \mathbf{p}_2 = \mathbf{0}$, forcing $\beta_1 = \beta_2 = 0$ whenever $\mathbf{p}_1 \nparallel \mathbf{p}_2$. Thus $\operatorname{rank}(\mathbf{A}_{\mathrm{pol}}) = 2$, and for $M_{\mathrm{pos}} \ge 2$, $\dim \mathcal{R}(\mathbf{A}_{\mathrm{pol}})^\perp = 2 M_{\mathrm{pos}} - 2 \ge 2$. Moreover, $\mathcal{R}(\mathbf{A}_{\mathrm{pol}}) = \operatorname{span}\{\mathbf{v}(\theta_*)\} \otimes \mathbb{C}^2$, so for any $\theta \ne \theta_*$, $\mathbf{v}(\theta) \nparallel \mathbf{v}(\theta_*)$ implies $(\mathbf{v}(\theta) \otimes \mathbf{p}) \notin \mathcal{R}(\mathbf{A}_{\mathrm{pol}})$ for every nonzero $\mathbf{p} \in \mathbb{C}^2$, hence $\det(\mathbf{Q}(\theta)^H \mathbf{Q}(\theta)) = 0 \iff \theta = \theta_*$.
- *Capacity up to $K \le 2 M_{\mathrm{pos}} - 1$:* Reorder the rows of $\mathbf{A}_{\mathrm{pol}}$ into an H-channel block of size $M_{\mathrm{pos}}$ over a V-channel block of size $M_{\mathrm{pos}}$:
  $$\mathbf{P}_{\mathrm{perm}} \mathbf{A}_{\mathrm{pol}} = \begin{bmatrix} \mathbf{V}\,\operatorname{diag}(p_{1,1}, \dots, p_{K,1}) \\ \mathbf{V}\,\operatorname{diag}(p_{1,2}, \dots, p_{K,2}) \end{bmatrix}.$$
  To prove that generic non-collinear configurations achieve full rank $K$ for every $K \le 2 M_{\mathrm{pos}} - 1$, partition $K = K_1 + K_2$ with $K_1 \le M_{\mathrm{pos}}$ and $K_2 \le M_{\mathrm{pos}}$ (possible since $K \le 2 M_{\mathrm{pos}} - 1 < 2 M_{\mathrm{pos}}$), set the first $K_1$ sources to $\mathbf{p}_k = (1, 0)^\top$ at distinct directions and the remaining $K_2$ sources to $\mathbf{p}_k = (0, 1)^\top$ at distinct directions. Then $\mathbf{P}_{\mathrm{perm}}\mathbf{A}_{\mathrm{pol}} = \operatorname{blkdiag}(\mathbf{V}_1, \mathbf{V}_2)$ is block-diagonal with two full-column-rank Vandermonde blocks, so $\operatorname{rank}(\mathbf{A}_{\mathrm{pol}}) = K_1 + K_2 = K$. Because the $K \times K$ minor is a non-identically-zero real-analytic function of $(\theta_k, \gamma_k, \eta_k)$, its zero locus has Lebesgue measure zero; hence generic configurations of $K \le 2 M_{\mathrm{pos}} - 1$ sources have $\operatorname{rank}(\mathbf{A}_{\mathrm{pol}}) = K$ and noise-subspace dimension $2 M_{\mathrm{pos}} - K \ge 1$.
- *Exact blind MUSIC and block-Toeplitz ULA constraint at $K = 2 M_{\mathrm{pos}} - 1$:* If $d_\perp = 1$, $\mathbf{Q}(\theta) = [q_1(\theta),\, q_2(\theta)] \in \mathbb{C}^{1 \times 2}$ satisfies $\mathbf{Q}(\theta)\mathbf{p}(\theta) = 0$ for $\mathbf{p}(\theta) = (-q_2(\theta), q_1(\theta))^\top \ne 0$ at every $\theta$ (except isolated common roots where $\mathbf{Q}(\theta) = 0$), so blind polarimetric MUSIC requires $d_\perp \ge 2 \iff K \le 2 M_{\mathrm{pos}} - 2$. For a uniform dual-polarized ULA, $\mathbf{R}_{\mathrm{sig}}$ consists of $2\times 2$ blocks $\mathbf{R}_{m - m'} = \sum_{k=1}^K P_k z_k^{m - m'} \mathbf{p}_k \mathbf{p}_k^H$ determined entirely by $\mathbf{R}_0 = \mathbf{R}_0^H$ ($4$ real params) and $\mathbf{R}_1, \dots, \mathbf{R}_{M_{\mathrm{pos}}-1}$ ($8(M_{\mathrm{pos}}-1)$ real params), totaling $8 M_{\mathrm{pos}} - 4$ real coordinates. When $K = 2 M_{\mathrm{pos}} - 1$, $\operatorname{rank}(\mathbf{R}_{\mathrm{sig}}) \le 2 M_{\mathrm{pos}} - 1$ constrains $\mathbf{R}_{\mathrm{sig}}$ to the real hypersurface $\det(\mathbf{R}_{\mathrm{sig}}) = 0$, which reduces the real dimension of the image manifold to at most $8 M_{\mathrm{pos}} - 5 < 4K = 8 M_{\mathrm{pos}} - 4$. $\blacksquare$

---

### 2.3 Theorem 2b (Coherent Multipath Rank Collapse & Spatial-Smoothing Restoration Laws)

Consider $P \ge 1$ fully coherent multipath rays of a single narrowband source $s_0(t)$ ($\mathbb{E}[|s_0(t)|^2] = P_0 > 0$) impinging on an $M$-element scalar ULA ($d \le \lambda/2$) from pairwise distinct directions $\theta_1, \dots, \theta_P$ (pairwise distinct $z_p = e^{i\omega_p} \in \mathbb{T}$) with non-zero complex path gains $\alpha_1, \dots, \alpha_P \in \mathbb{C} \setminus \{0\}$:

$$\mathbf{S}(t) = \boldsymbol{\alpha}\, s_0(t), \qquad \mathbf{Y}(t) = \mathbf{A}\boldsymbol{\alpha}\, s_0(t) + \mathbf{N}(t).$$

Partition the $M$-element ULA into $K_{\mathrm{sub}} := M - L_{\mathrm{sub}} + 1$ overlapping contiguous subarrays of length $L_{\mathrm{sub}}$ ($\mathbf{y}^{(\ell)}(t) := (Y_\ell(t), \dots, Y_{\ell + L_{\mathrm{sub}} - 1}(t))^\top$, $\ell = 0, \dots, K_{\mathrm{sub}} - 1$), and define the forward-only and forward-backward spatially smoothed covariances:

$$\mathbf{R}^f := \frac{1}{K_{\mathrm{sub}}} \sum_{\ell=0}^{K_{\mathrm{sub}}-1} \mathbb{E}\!\left[\mathbf{y}^{(\ell)}(t) \mathbf{y}^{(\ell)}(t)^H\right], \qquad \mathbf{R}^{fb} := \frac{1}{2}\left(\mathbf{R}^f + \mathbf{J}_{L_{\mathrm{sub}}} (\mathbf{R}^f)^* \mathbf{J}_{L_{\mathrm{sub}}}\right),$$

where $\mathbf{J}_{L_{\mathrm{sub}}}$ is the $L_{\mathrm{sub}} \times L_{\mathrm{sub}}$ anti-diagonal exchange matrix ($(\mathbf{J})_{r,c} = \delta_{r+c, L_{\mathrm{sub}}-1}$).

**Theorem 2b.** *Under the $P$-ray coherent multipath model:*

1. **Coherent Rank-1 Collapse:** *The raw signal covariance collapses to rank at most $1$ regardless of $P$ and $M$:*
   $$\mathbf{R}_{\mathrm{sig}} = P_0 (\mathbf{A}\boldsymbol{\alpha})(\mathbf{A}\boldsymbol{\alpha})^H \implies \operatorname{rank}(\mathbf{R}_{\mathrm{sig}}) \le 1 \quad (= 1 \text{ whenever } \mathbf{A}\boldsymbol{\alpha} \ne \mathbf{0}).$$

2. **Forward-Only Spatial Smoothing & Exact Hankel Rank Restoration ($M_{\min}^f = 2P$):** *Let $\mathbf{A}_1 \in \mathbb{C}^{L_{\mathrm{sub}} \times P}$ be the subarray Vandermonde steering matrix, $\mathbf{V}_{K_{\mathrm{sub}}} \in \mathbb{C}^{K_{\mathrm{sub}} \times P}$ have entries $(\mathbf{V}_{K_{\mathrm{sub}}})_{\ell, p} = z_p^\ell$, and $\mathbf{B}_f := \operatorname{diag}(\boldsymbol{\alpha}) \mathbf{V}_{K_{\mathrm{sub}}}^\top \in \mathbb{C}^{P \times K_{\mathrm{sub}}}$. Then $\mathbf{H} := \mathbf{A}_1 \mathbf{B}_f \in \mathbb{C}^{L_{\mathrm{sub}} \times K_{\mathrm{sub}}}$ is the exact Hankel matrix $H_{r, \ell} = (\mathbf{A}\boldsymbol{\alpha})_{r + \ell}$,*
   $$\mathbf{R}_{\mathrm{sig}}^f = \frac{P_0}{K_{\mathrm{sub}}}\, \mathbf{H}\mathbf{H}^H = \frac{P_0}{K_{\mathrm{sub}}}\, \mathbf{A}_1 \mathbf{B}_f \mathbf{B}_f^H \mathbf{A}_1^H, \qquad \operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^f) = \min(L_{\mathrm{sub}},\, K_{\mathrm{sub}},\, P).$$
   *Consequently, full subspace resolution of all $P$ coherent rays requires BOTH $L_{\mathrm{sub}} \ge P + 1$ (non-empty noise subspace) and $K_{\mathrm{sub}} = M - L_{\mathrm{sub}} + 1 \ge P$ (full rank-$P$ smoothed source covariance), yielding the exact minimum array size*
   $$M_{\min}^f = L_{\mathrm{sub}} + K_{\mathrm{sub}} - 1 \ge (P + 1) + P - 1 = 2P.$$

3. **Forward-Backward Spatial Smoothing ($M_{\min}^{fb} = \lceil 3P/2 \rceil$):** *Define the unit-modulus conjugate-phase factors $\gamma_p := z_p^{-(M-1)} (\alpha_p^* / \alpha_p) = e^{-i((M-1)\omega_p + 2\arg\alpha_p)} \in \mathbb{T}$ and the $P \times 2 K_{\mathrm{sub}}$ matrix $\tilde{\mathbf{B}}_{fb} := [\mathbf{V}_{K_{\mathrm{sub}}}^\top,\, \operatorname{diag}(\boldsymbol{\gamma})\mathbf{V}_{K_{\mathrm{sub}}}^\top]$. Then*
   $$\mathbf{R}_{\mathrm{sig}}^{fb} = \frac{P_0}{2 K_{\mathrm{sub}}}\, \mathbf{A}_1 \operatorname{diag}(\boldsymbol{\alpha})\, \tilde{\mathbf{B}}_{fb} \tilde{\mathbf{B}}_{fb}^H \operatorname{diag}(\boldsymbol{\alpha})^H \mathbf{A}_1^H, \qquad \operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^{fb}) \le \min(L_{\mathrm{sub}},\, 2 K_{\mathrm{sub}},\, P).$$
   *Full rank-$P$ restoration with a non-empty noise subspace ($L_{\mathrm{sub}} \ge P + 1$) requires $2 K_{\mathrm{sub}} \ge P \iff K_{\mathrm{sub}} \ge \lceil P/2 \rceil$, giving the exact minimum array size*
   $$M_{\min}^{fb} = (P + 1) + \lceil P/2 \rceil - 1 = \left\lceil \frac{3P}{2} \right\rceil.$$
   *For every $P \ge 1$, whenever $L_{\mathrm{sub}} \ge P + 1$ and $K_{\mathrm{sub}} \ge \lceil P/2 \rceil$, $\operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^{fb}) = P$ holds for almost every multipath phase vector $\boldsymbol{\alpha}$ (off a proper measure-zero algebraic hypersurface in $\mathbb{T}^P$); in particular:*
   - *For $P = 2$, $M_{\min}^{fb} = 3$ ($L_{\mathrm{sub}} = 3, K_{\mathrm{sub}} = 1$): $\operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^{fb}) = 2 \iff \gamma_1 \ne \gamma_2$.*
   - *For $P = 3$, $M_{\min}^{fb} = 5$ ($L_{\mathrm{sub}} = 4, K_{\mathrm{sub}} = 2$): $\operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^{fb}) = 3 \iff \neg(\gamma_1 = \gamma_2 = \gamma_3)$.*

#### Proof of Theorem 2b

**Part 1 (Rank-1 collapse).** Setting $\mathbf{u} := \mathbf{A}\boldsymbol{\alpha} \in \mathbb{C}^M$, we have $\mathbf{R}_{\mathrm{sig}} = P_0 \mathbf{u}\mathbf{u}^H$. For any $\mathbf{x} \in \mathbb{C}^M$, $\mathbf{R}_{\mathrm{sig}}\mathbf{x} = (P_0 \mathbf{u}^H \mathbf{x}) \mathbf{u} \in \operatorname{span}\{\mathbf{u}\}$, so $\dim \mathcal{R}(\mathbf{R}_{\mathrm{sig}}) \le 1$, with equality iff $\mathbf{u} \ne \mathbf{0}$.

**Part 2 (Forward-only smoothing).** By the ULA shift invariance, the subarray-$\ell$ steering matrix is $\mathbf{A}^{(\ell)} = \mathbf{A}_1 \mathbf{D}^\ell$ where $\mathbf{D} = \operatorname{diag}(z_1, \dots, z_P)$. Hence the noiseless subarray-$\ell$ vector is $\mathbf{u}^{(\ell)} = \mathbf{A}_1 \mathbf{D}^\ell \boldsymbol{\alpha}$, whose $r$-th entry is $\sum_{p=1}^P \alpha_p z_p^{r + \ell} = u_{r + \ell}$. Stacking $\mathbf{u}^{(0)}, \dots, \mathbf{u}^{(K_{\mathrm{sub}}-1)}$ as columns forms the $L_{\mathrm{sub}} \times K_{\mathrm{sub}}$ Hankel matrix $\mathbf{H} = \mathbf{A}_1 \mathbf{B}_f$, where column $\ell$ of $\mathbf{B}_f$ is $\mathbf{D}^\ell \boldsymbol{\alpha}$, i.e., $\mathbf{B}_f = \operatorname{diag}(\boldsymbol{\alpha}) \mathbf{V}_{K_{\mathrm{sub}}}^\top$. Averaging $\mathbf{u}^{(\ell)} (\mathbf{u}^{(\ell)})^H$ gives

$$\mathbf{R}_{\mathrm{sig}}^f = \frac{P_0}{K_{\mathrm{sub}}} \sum_{\ell=0}^{K_{\mathrm{sub}}-1} \mathbf{u}^{(\ell)} (\mathbf{u}^{(\ell)})^H = \frac{P_0}{K_{\mathrm{sub}}} \mathbf{H}\mathbf{H}^H.$$

Since $\mathbf{H}\mathbf{H}^H$ and $\mathbf{H}$ have identical rank over $\mathbb{C}$ (as $\ker(\mathbf{H}\mathbf{H}^H) = \ker(\mathbf{H}^H)$), $\operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^f) = \operatorname{rank}(\mathbf{A}_1 \mathbf{B}_f)$. Both $\mathbf{A}_1 \in \mathbb{C}^{L_{\mathrm{sub}} \times P}$ and $\mathbf{V}_{K_{\mathrm{sub}}} \in \mathbb{C}^{K_{\mathrm{sub}} \times P}$ are Vandermonde matrices with pairwise distinct generators $z_1, \dots, z_P$, and $\operatorname{diag}(\boldsymbol{\alpha})$ is invertible ($\alpha_p \ne 0$). Thus $\operatorname{rank}(\mathbf{A}_1) = \min(L_{\mathrm{sub}}, P)$ and $\operatorname{rank}(\mathbf{B}_f) = \min(K_{\mathrm{sub}}, P)$.
- If $L_{\mathrm{sub}} \ge P$ and $K_{\mathrm{sub}} \ge P$, $\mathbf{A}_1$ is injective and $\mathbf{B}_f$ is surjective onto $\mathbb{C}^P$, so $\operatorname{rank}(\mathbf{A}_1 \mathbf{B}_f) = P$.
- If $L_{\mathrm{sub}} < P$ or $K_{\mathrm{sub}} < P$: let $r = \min(L_{\mathrm{sub}}, K_{\mathrm{sub}}) < P$; then $\operatorname{rank}(\mathbf{A}_1 \mathbf{B}_f) \le r$, and in fact $\operatorname{rank}(\mathbf{A}_1 \mathbf{B}_f) = r$ (actually even cleaner: for subspace restoration we only need the exact threshold $L_{\mathrm{sub}} \ge P + 1$ and $K_{\mathrm{sub}} \ge P \implies \operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^f) = P$, whereas if $K_{\mathrm{sub}} < P$ then $\operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^f) \le K_{\mathrm{sub}} < P$! Note that when $r < P$, specific cancellations of $\alpha_p$ could drop Hankel rank below $r$ on a measure-zero set, whereas for $L_{\mathrm{sub}} \ge P$ and $K_{\mathrm{sub}} \ge P$, $\operatorname{rank}(\mathbf{A}_1 \mathbf{B}_f) = P$ holds **unconditionally** for ALL nonzero $\alpha_p$!). Let us emphasize this exact precision:
  - Unconditional upper bound: $\operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^f) \le \min(L_{\mathrm{sub}}, K_{\mathrm{sub}}, P)$.
  - Unconditional exact restoration: whenever $L_{\mathrm{sub}} \ge P$ and $K_{\mathrm{sub}} \ge P$, $\operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^f) = P$ for **every** $\boldsymbol{\alpha} \in (\mathbb{C} \setminus \{0\})^P$.
  - Requiring a non-empty noise subspace ($L_{\mathrm{sub}} \ge P + 1$) and full rank $P$ ($K_{\mathrm{sub}} \ge P$) yields $M = L_{\mathrm{sub}} + K_{\mathrm{sub}} - 1 \ge 2P$.

**Part 3 (Forward-backward smoothing).** Because $|z_p| = 1$ implies $z_p^* = z_p^{-1}$, reversing and conjugating subarray $\ell$ yields for row $r \in \{0, \dots, L_{\mathrm{sub}} - 1\}$:

$$\big(\mathbf{J}_{L_{\mathrm{sub}}} (\mathbf{u}^{(\ell)})^*\big)_r = \sum_{p=1}^P \alpha_p^* z_p^{-(L_{\mathrm{sub}} - 1 - r + \ell)} = \sum_{p=1}^P \big(\alpha_p^* z_p^{-(M - 1)}\big) z_p^r z_p^{K_{\mathrm{sub}} - 1 - \ell},$$

using $L_{\mathrm{sub}} - 1 + \ell = (M - 1) - (K_{\mathrm{sub}} - 1 - \ell)$. Setting $\tilde{\ell} := K_{\mathrm{sub}} - 1 - \ell \in \{0, \dots, K_{\mathrm{sub}} - 1\}$ and $\beta_p := \alpha_p^* z_p^{-(M-1)} = \alpha_p \gamma_p$, the reversed subarray vectors are $\mathbf{A}_1 \operatorname{diag}(\boldsymbol{\alpha})\operatorname{diag}(\boldsymbol{\gamma})\mathbf{D}^{\tilde{\ell}}\mathbf{1}$. Since $\mathbf{J}_{L_{\mathrm{sub}}} \mathbf{I}^* \mathbf{J}_{L_{\mathrm{sub}}} = \mathbf{I}$, averaging forward and backward covariances yields

$$\mathbf{R}_{\mathrm{sig}}^{fb} = \frac{P_0}{2 K_{\mathrm{sub}}}\, \mathbf{A}_1 \operatorname{diag}(\boldsymbol{\alpha})\, \tilde{\mathbf{B}}_{fb} \tilde{\mathbf{B}}_{fb}^H \operatorname{diag}(\boldsymbol{\alpha})^H \mathbf{A}_1^H.$$

Since $\tilde{\mathbf{B}}_{fb} \in \mathbb{C}^{P \times 2 K_{\mathrm{sub}}}$, $\operatorname{rank}(\mathbf{R}_{\mathrm{sig}}^{fb}) \le \min(L_{\mathrm{sub}}, 2 K_{\mathrm{sub}}, P)$. Thus $L_{\mathrm{sub}} \ge P + 1$ and $2 K_{\mathrm{sub}} \ge P$ are necessary, giving $K_{\mathrm{sub}} \ge \lceil P/2 \rceil$ and $M = L_{\mathrm{sub}} + K_{\mathrm{sub}} - 1 \ge P + \lceil P/2 \rceil = \lceil 3P/2 \rceil$.

To prove generic full rank $P$ for **every** $P \ge 1$ when $K_{\mathrm{sub}} = \lceil P/2 \rceil$: construct the explicit witness $\gamma_1 = \dots = \gamma_{K_{\mathrm{sub}}} = +1$ and $\gamma_{K_{\mathrm{sub}}+1} = \dots = \gamma_P = -1$ (all in $\mathbb{T}$!). Post-multiplying $\tilde{\mathbf{B}}_{fb} = [\mathbf{V}_{K_{\mathrm{sub}}}^\top,\, \operatorname{diag}(\boldsymbol{\gamma})\mathbf{V}_{K_{\mathrm{sub}}}^\top]$ by the invertible column transformation $\frac{1}{2}\begin{bmatrix} I & I \\ I & -I \end{bmatrix}$ transforms $\tilde{\mathbf{B}}_{fb}$ into the block-diagonal matrix

$$\begin{bmatrix} \mathbf{V}_{K_{\mathrm{sub}}, 1}^\top & \mathbf{0} \\ \mathbf{0} & \mathbf{V}_{K_{\mathrm{sub}}, 2}^\top \end{bmatrix},$$

where $\mathbf{V}_{K_{\mathrm{sub}}, 1}^\top \in \mathbb{C}^{K_{\mathrm{sub}} \times K_{\mathrm{sub}}}$ is an invertible square Vandermonde matrix and $\mathbf{V}_{K_{\mathrm{sub}}, 2}^\top \in \mathbb{C}^{(P - K_{\mathrm{sub}}) \times K_{\mathrm{sub}}}$ is Vandermonde with $P - K_{\mathrm{sub}} = \lfloor P/2 \rfloor \le K_{\mathrm{sub}}$ rows, hence full row rank $P - K_{\mathrm{sub}}$. Thus $\operatorname{rank}(\tilde{\mathbf{B}}_{fb}) = K_{\mathrm{sub}} + (P - K_{\mathrm{sub}}) = P$ at this witness! Consequently, the sum of squared moduli of the $P \times P$ minors of $\tilde{\mathbf{B}}_{fb}$ is a non-identically-zero real-analytic function on $\mathbb{T}^P$, so $\operatorname{rank}(\tilde{\mathbf{B}}_{fb}) = P$ holds off a measure-zero algebraic hypersurface.

Finally, for the exact small-$P$ criteria:
- *$P = 2, K_{\mathrm{sub}} = 1$:* $\tilde{\mathbf{B}}_{fb} = \begin{bmatrix} 1 & \gamma_1 \\ 1 & \gamma_2 \end{bmatrix}$, whose determinant is $\gamma_2 - \gamma_1 \ne 0 \iff \gamma_1 \ne \gamma_2$.
- *$P = 3, K_{\mathrm{sub}} = 2$:* $\mathbf{c}^\top \tilde{\mathbf{B}}_{fb} = \mathbf{0}$ iff both $\mathbf{c}$ and $\mathbf{c} \odot \boldsymbol{\gamma}$ lie in $\ker(\mathbf{V}_2^\top) = \ker\begin{bmatrix} 1 & 1 & 1 \\ z_1 & z_2 & z_3 \end{bmatrix}$. Since $z_1, z_2, z_3$ are pairwise distinct, this kernel is 1-dimensional, spanned by $\mathbf{c}_0 = (z_2 - z_3,\, z_3 - z_1,\, z_1 - z_2)^\top$, every entry of which is nonzero. Hence $\mathbf{c}_0 \odot \boldsymbol{\gamma} \in \operatorname{span}\{\mathbf{c}_0\} \iff \gamma_1 = \gamma_2 = \gamma_3$. Therefore $\operatorname{rank}(\tilde{\mathbf{B}}_{fb}) = 3 \iff \neg(\gamma_1 = \gamma_2 = \gamma_3)$. $\blacksquare$

---

### 2.4 Theorem 2c (Unknown Diagonal Sensor Gain–Phase Calibration Nullspace & Minimal Anchor Theorem)

Consider an $M$-element ULA ($v_m(\omega_k) = e^{i m \omega_k}$, $m = 0, \dots, M - 1$) with unknown complex diagonal gain–phase sensor calibration matrix

$$\mathbf{G} = \operatorname{diag}\!\big(g_0 e^{i\psi_0},\, g_1 e^{i\psi_1},\, \dots,\, g_{M-1} e^{i\psi_{M-1}}\big), \qquad g_m > 0,\ \psi_m \in \mathbb{R},$$

producing observations $\mathbf{Y}(t) = \mathbf{G}\mathbf{A}(\boldsymbol{\omega})\mathbf{S}(t) + \mathbf{N}(t)$.

**Theorem 2c.** *Under unknown diagonal sensor gain–phase calibration $\mathbf{G}$:*

1. **Exact Linear Phase-Slope Gauge Nullspace (Infinite-SNR / Infinite-Sample Blind Unidentifiability):** *For every real shift $\delta\omega \in \mathbb{R}$, global phase $\phi_0 \in \mathbb{R}$, and global positive gain $\rho > 0$, define the gauge-transformed parameters*
   $$\tilde{g}_m := \rho g_m, \qquad \tilde{\psi}_m := \psi_m + \phi_0 + m\,\delta\omega, \qquad \tilde{\omega}_k := \omega_k - \delta\omega, \qquad \tilde{\mathbf{S}}(t) := \rho^{-1} e^{-i\phi_0} \mathbf{S}(t).$$
   *Then for **every** $m \in \{0, \dots, M-1\}$, **every** $k \in \{1, \dots, K\}$, and **every** snapshot $t$:*
   $$\tilde{\mathbf{G}}\, \mathbf{A}(\tilde{\boldsymbol{\omega}})\, \tilde{\mathbf{S}}(t) \equiv \mathbf{G}\, \mathbf{A}(\boldsymbol{\omega})\, \mathbf{S}(t).$$
   *Consequently, the entire noiseless signal, the full likelihood $p(\mathbf{Y}_{1:T} \mid \mathbf{G}, \boldsymbol{\omega}, \mathbf{S}_{1:T})$, and all moments/cumulants of every order are **identically invariant** along the continuous orbit $\delta\omega \in \mathbb{R}$. No blind data-only calibration algorithm — even at $\mathrm{SNR} = \infty$ and $T = \infty$ — can identify absolute DoAs $\{\omega_k\}$ (only relative separations $\omega_j - \omega_k$ and nonlinear phase residuals $\psi_m - \psi_0 - m(\psi_1 - \psi_0)$ are accessible blindly).*

2. **Minimal Spatial Calibration Anchors:** *Collapsing the continuous phase-slope ambiguity $\delta\omega = 0$ across the entire non-aliased ULA band $(-\pi, \pi)$ requires at least one of:*
   - **(i) One known-direction calibration beacon $\omega_0$:** *Fixing $\tilde{\omega}_0 = \omega_0$ forces $\delta\omega = 0$ immediately; moreover, observing the single beacon directly ($\mathbf{y}_{\mathrm{cal}} = s_0 \mathbf{G}\mathbf{v}(\omega_0)$) simultaneously resolves all $M - 1$ relative gains $g_m / g_0$ and all $M - 1$ relative phases $\psi_m - \psi_0$ up to $\pmod{2\pi}$.*
   - **(ii) Two phase-referenced anchor elements $m_1 \ne m_2$:** *Fixing $\psi_{m_1}$ (global phase reference) and $\psi_{m_2}$ (second calibrated element) restricts $\delta\omega$ to $(m_2 - m_1)\,\delta\omega \equiv 0 \pmod{2\pi}$. This uniquely pins $\delta\omega = 0$ on $(-\pi, \pi)$ **if and only if** $|m_2 - m_1| = 1$ (two adjacent calibrated elements, e.g. $m = 0, 1$); if $|m_2 - m_1| = q \ge 2$, an exact discrete $q$-fold phase-slope ambiguity $\delta\omega \in \frac{2\pi}{q}\mathbb{Z}$ persists.*

3. **Polarimetric Calibration Corollary (H/V Cross-Channel Imbalance):** *On a dual-polarized sensor pair with unknown H/V gain–phase imbalance $\mathbf{G}_{\mathrm{pol}} = \operatorname{diag}(g_H e^{i\psi_H}, g_V e^{i\psi_V})$ ($g_H, g_V > 0$), the effective Jones state transforms projectively on $\mathbb{CP}^1$ as*
   $$\mathbf{G}_{\mathrm{pol}}\, \mathbf{p}(\gamma, \eta) = \lambda\, \mathbf{p}(\tilde{\gamma}, \tilde{\eta}), \qquad \tan\tilde{\gamma} = \frac{g_V}{g_H}\tan\gamma, \qquad \tilde{\eta} = \eta + (\psi_V - \psi_H) \pmod{2\pi},$$
   *creating a 2-parameter continuous Poincaré-sphere distortion $(g_V / g_H,\, \psi_V - \psi_H)$ that leaves blind observations indistinguishable from shifted source polarizations. Resolving this imbalance requires **1 known-polarization beacon with strictly non-axial polarization** ($\gamma_0 \in (0, \pi/2)$, optimally $\gamma_0 = \pi/4$, e.g. $45^\circ$-linear or circular polarization); purely H-polarized ($\gamma_0 = 0$) or V-polarized ($\gamma_0 = \pi/2$) beacons leave $(g_V/g_H, \psi_V - \psi_H)$ completely unobservable.*

#### Proof of Theorem 2c

**Part 1 (Gauge invariance).** Let $\mathbf{T}(\delta\omega) := \operatorname{diag}(1, e^{i\delta\omega}, \dots, e^{i(M-1)\delta\omega})$. For every $(m, k)$,

$$\big(\tilde{\mathbf{G}}\mathbf{A}(\tilde{\boldsymbol{\omega}})\big)_{m, k} = \rho g_m e^{i(\psi_m + \phi_0 + m\delta\omega)} e^{i m(\omega_k - \delta\omega)} = \rho e^{i\phi_0}\, g_m e^{i\psi_m} e^{i m\omega_k} = \rho e^{i\phi_0} \big(\mathbf{G}\mathbf{A}(\boldsymbol{\omega})\big)_{m, k}.$$

Multiplying on the right by $\tilde{\mathbf{S}}(t) = \rho^{-1} e^{-i\phi_0} \mathbf{S}(t)$ cancels $\rho e^{i\phi_0}$ identically, yielding $\tilde{\mathbf{G}}\mathbf{A}(\tilde{\boldsymbol{\omega}})\tilde{\mathbf{S}}(t) = \mathbf{G}\mathbf{A}(\boldsymbol{\omega})\mathbf{S}(t)$ pointwise for every $t$ and every realization of $\mathbf{S}(t)$ and $\mathbf{N}(t)$. Thus the map $(\mathbf{G}, \boldsymbol{\omega}, \mathbf{S}) \mapsto (\tilde{\mathbf{G}}, \tilde{\boldsymbol{\omega}}, \tilde{\mathbf{S}})$ leaves the entire joint law of $\mathbf{Y}_{1:T}$ invariant for every $\sigma \ge 0$ (including $\sigma = 0$, i.e. $\mathrm{SNR} = \infty$) and every $T \in \mathbb{N} \cup \{\infty\}$. Note that for uncorrelated sources on a ULA, $[\mathbf{A}\mathbf{R}_S\mathbf{A}^H]_{m,m} = \sum_k P_k$ is independent of $m$, so relative gains $g_m/g_0$ can be recovered blindly from the diagonal of $\mathbf{R} - \sigma^2 \mathbf{I}_M$, and relative spatial frequencies $\tilde{\omega}_j - \tilde{\omega}_k = \omega_j - \omega_k$ are gauge-invariant; however, the common shift $\delta\omega$ lies strictly in the nullspace.

**Part 2 (Minimal anchors).**
- *One known beacon $\omega_0$:* Imposing $\tilde{\omega}_0 = \omega_0$ gives $\omega_0 - \delta\omega = \omega_0 \implies \delta\omega = 0$ immediately. Moreover, from $\mathbf{y}_{\mathrm{cal}} = s_0 \mathbf{G}\mathbf{v}(\omega_0)$ ($s_0 \ne 0$), dividing entry $m$ by entry $0$ gives $y_{\mathrm{cal},m}/y_{\mathrm{cal},0} = (g_m/g_0) e^{i(\psi_m - \psi_0 + m\omega_0)}$; multiplying by $e^{-im\omega_0}$ directly yields $(g_m/g_0) e^{i(\psi_m - \psi_0)}$ for all $m = 1, \dots, M-1$.
- *Two phase-referenced elements $m_1, m_2$:* Pinning $\tilde{\psi}_{m_1} \equiv \psi_{m_1} \pmod{2\pi}$ and $\tilde{\psi}_{m_2} \equiv \psi_{m_2} \pmod{2\pi}$ yields $\phi_0 + m_1 \delta\omega \equiv 0$ and $\phi_0 + m_2 \delta\omega \equiv 0 \pmod{2\pi}$. Subtracting gives $(m_2 - m_1)\delta\omega \equiv 0 \pmod{2\pi}$. If $|m_2 - m_1| = 1$, then $\delta\omega \in 2\pi \mathbb{Z}$, which leaves $e^{im\tilde{\omega}_k} = e^{im\omega_k}$ and pins $\tilde{\omega}_k = \omega_k$ uniquely on $(-\pi, \pi)$. If $|m_2 - m_1| = q \ge 2$, $\delta\omega = 2\pi / q$ satisfies both anchor constraints while shifting every spatial frequency by $-2\pi/q \not\equiv 0 \pmod{2\pi}$.

**Part 3 (Polarimetric calibration).** Direct multiplication gives

$$\mathbf{G}_{\mathrm{pol}}\mathbf{p}(\gamma, \eta) = \begin{bmatrix} g_H e^{i\psi_H} \cos\gamma \\ g_V e^{i\psi_V} \sin\gamma \, e^{i\eta} \end{bmatrix} = e^{i\psi_H} \sqrt{g_H^2 \cos^2\gamma + g_V^2 \sin^2\gamma} \begin{bmatrix} \cos\tilde{\gamma} \\ \sin\tilde{\gamma} \, e^{i(\eta + \psi_V - \psi_H)} \end{bmatrix},$$

where $\cos\tilde{\gamma} = \frac{g_H \cos\gamma}{\sqrt{g_H^2 \cos^2\gamma + g_V^2 \sin^2\gamma}}$ and $\sin\tilde{\gamma} = \frac{g_V \sin\gamma}{\sqrt{g_H^2 \cos^2\gamma + g_V^2 \sin^2\gamma}}$, giving $\tan\tilde{\gamma} = \frac{g_V}{g_H}\tan\gamma$ and $\tilde{\eta} = \eta + (\psi_V - \psi_H)$. If $\gamma_0 \in (0, \pi/2)$, both $\cos\gamma_0 \ne 0$ and $\sin\gamma_0 \ne 0$, so the complex channel ratio $y_V / y_H = (g_V / g_H) e^{i(\psi_V - \psi_H)} \tan\gamma_0\, e^{i\eta_0}$ uniquely determines both $g_V/g_H$ and $\psi_V - \psi_H \pmod{2\pi}$. If $\gamma_0 = 0$ (or $\pi/2$), the V-channel (or H-channel) signal is identically $0$, giving zero information on the ratio $g_V/g_H$ or phase offset $\psi_V - \psi_H$. $\blacksquare$

---

## 3. Formalization & Verification Boundary Ledger

To maintain full epistemological transparency across written proofs, Lean 4 kernel certificates, and numerical checks:

| Layer | Exact Scope Covered | Files |
|---|---|---|
| **Lean 4.36.0 Kernel-Verified Core** | All 18 finite-dimensional algebraic, combinatorial, rank, quadratic-optimality, entropy/Brier, Vandermonde/Kronecker, Hankel/smoothing, and complex gauge-equivalence theorems (strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings) | `MultisourcePolarimetry.lean`, `LEAN_CHECK.txt` |
| **Written Analytic Bridges** | Standard Gaussian tail $\Phi$ / Neyman–Pearson binary error, Laurent–Massart $\chi^2_p$ concentration, Assouad product-of-pairs & Fano simplex measure-theoretic lower bounds, Rife–Boorstyn Fisher inversion, and real-analytic zero-locus measure-zero arguments | `THEORY.md` (§1.2–§2.4) |
| **Deterministic CPU Simulation Suite** | End-to-end quantitative certification of all four physical regimes (4-source birth–death $S_2$ calibration & distinct-CFO Hungarian matching + $L^{-3}$ vs $L^{-1}$ CRLB; 16-sensor scalar vs 2-pair dual-pol co-directional MUSIC; 3-ray coherent multipath rank-1 collapse vs $M=6$ forward & $M=5$ forward-backward smoothing; ULA phase-slope blind gauge invariance & 1-beacon/2-anchor resolution) | `verify.py`, `results.json` |
