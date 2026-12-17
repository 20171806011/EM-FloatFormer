# Deconfounded Physical Self-Supervised Learning, Three-Way Adaptation Decomposition, and Minimax-Safe Feedback Transfer under Nonparametric Device Distortion

**Scope**: Rigorous mathematical closure for `docs/OPEN_QUESTIONS.md` **Question 14** (shortcut-free scalable physical SSL objectives), **Question 18** (distinguishing packet memorization, device calibration, and transferable physical operator learning), and the **M9 Open Core** (safe generalization of finite calibration feedback under unknown nonparametric device distortion and incomplete candidate models, extending `research/stage8_math_optimal/theory/M9_M5_FEEDBACK_IDENT.md`).

**Companion Artifacts in `research/deconfounded_ssl_and_safe_transfer/`**:
- Formal verification: `DeconfoundedSafeTransfer.lean` + `LEAN_CHECK.txt` (Lean 4.36.0 + Mathlib4, zero `sorry`, zero warnings, standard axioms only).
- Numerical verification & CTTC $\leftrightarrow$ Pluto bidirectional transfer falsification suite: `verify.py` + `results.json`.
- Chinese executive overview: `README.md`.

---

## 0. Problem Context & Structural Bridge from Stage 8 (`M9`)

In `research/stage8_math_optimal/theory/M9_M5_FEEDBACK_IDENT.md`, the linearized 7-parameter complex baseband calibration operator $\mathcal{O}_{\mathrm{cal}} \in \mathbb{R}^{2K \times 7}$ characterizes parametric ambiguity across $(\alpha_{\mathrm{agc}}, \phi_{\mathrm{prop}}, \omega_{\mathrm{cfo}}, \tau_g, \Delta\phi_{\mathrm{sym}}, \gamma_r, \gamma_i)$ and establishes finite-sample transfer cones when the true physical system lies strictly inside the parametric model class $\theta_* \in \mathbb{R}^d$. Three fundamental questions remain open for scalable real-SDR deployment (e.g., Ettus USRP X310 `CTTC_X310` and ADALM-Pluto AD9363 `PLUTO_850`):

1. **Question 14 (Deconfounded Physical SSL)**: Why do naive cross-window contrastive and predictive SSL objectives achieve near-`100%` mismatch accuracy across capture files while collapsing onto static session confounders (AGC power floor, DC/LO leakage, thermal noise color, frame counter drift, language templates) with `0%` excess sensitivity to same-file physical swaps — and what minimal objective uniquely recovers the true physical state $Z_{\mathrm{phys}}$ while annihilating nuisance mutual information?
2. **Question 18 (Three-Way Adaptation Identifiability)**: Given a finite parameter or representation update $\Delta\theta$ after feedback on packet $X$ from device $D$, what exact experimental design and algebraic contrasts separate (i) packet memorization, (ii) device-specific calibration, (iii) non-equivariant dataset-prior bias, and (iv) genuine transferable physical operator learning?
3. **M9 Open Core (Nonparametric Misspecification & Safe Transfer Cone)**: When calibration observations suffer an arbitrary bounded unmodeled hardware/channel distortion $\delta_{\mathrm{unmod}}$ ($\|\delta_{\mathrm{unmod}}\|_2 \le B_{\mathrm{mis}}$) and target tasks may also suffer unmodeled bias $|b_{\mathrm{new}}(\delta_{\mathrm{unmod}})| \le L_{\mathrm{new}} \|\delta_{\mathrm{unmod}}\|_2$, why does unregularized least-squares/GLS feedback blow up as $\sigma_{\min}^{-1} B_{\mathrm{mis}}$, which target directions admit strictly safe positive transfer over `0-feedback`, what is the exact minimax-optimal linear operator, and how does an observable residual gate certify runtime violations of $B_{\mathrm{mis}}$?

Theorems 1–3 below resolve all three questions with exact necessary-and-sufficient characterizations.

---

## 1. Theorem 1 — Spurious-Shortcut Dominance in Naive Cross-Window SSL & Exact Deconfounded Physical Identifiability (Question 14)

### 1.1 Structured Multi-Session Paired-Window Physical Channel

Consider paired waveform windows $(W_1, W_2)$ sampled from capture sessions $E \sim P_E$. Each session $E$ carries:
- **Static gauge parameters** $g_E = (\alpha_E, \mu_E, \phi_E) \in \mathbb{R} \times \mathbb{C} \times [0, 2\pi)$ representing static AGC gain $e^{\alpha_E}$, static DC/LO leakage $\mu_E \mathbf{1}$, and session-constant reference LO phase $e^{i\phi_E}$.
- **Persistent non-gauge session confounders** $C_{\mathrm{spur}} \in \mathbb{R}^{d_s}$ (e.g., thermal noise spectral color, fixed multipath/filter coloration, slow frame-index baseline, capture-file background, or prompt/template style) shared persistently across windows within session $E$ with within-session persistence $\rho_{s,j} \in (0, 1]$ (in particular $\rho_{s,j} = 1$ for static file-level confounders).
- **Physical latent state** $Z_1 = Z_{\mathrm{phys}} \in \mathbb{R}^{d_p}$ evolving across windows under a known/observed physical relation or action $A \in \mathcal{A}$ (such as time lag $\Delta t$ under CFO, frequency shift $\Delta\omega$, or phase/channel transport operator $M_A \in \mathbb{R}^{d_p \times d_p}$):
  $$Z_2 = M_A Z_1 + \eta_2, \qquad \eta_2 \sim \mathcal{N}(0, \Sigma_\eta), \quad \eta_2 \perp (Z_1, C_{\mathrm{spur}}, A).$$

In ambient observation space $\mathbb{R}^D$ ($D \ge d_p + d_s$), let $U_p \in \mathbb{R}^{D \times d_p}$ and $U_s \in \mathbb{R}^{D \times d_s}$ have mutually orthonormal columns ($U_p^\top U_p = I_{d_p}$, $U_s^\top U_s = I_{d_s}$, $U_p^\top U_s = 0$, spanning $\mathcal{V}_p \perp \mathcal{V}_s$). Pre-gauge linearized observations follow:
$$W_1 = U_p Z_1 + U_s C_{\mathrm{spur}}^{(1)} + \xi_1, \qquad W_2 = U_p (M_A Z_1 + \eta_2) + U_s C_{\mathrm{spur}}^{(2)} + \xi_2,$$
with zero-mean Gaussian coordinates $Z_1 \sim \mathcal{N}(0, \Sigma_p)$, $C_{\mathrm{spur}}^{(1)}, C_{\mathrm{spur}}^{(2)}$ jointly Gaussian with marginal covariance $\Sigma_s$ and cross-covariance $\operatorname{Cov}(C_{\mathrm{spur}}^{(1)}, C_{\mathrm{spur}}^{(2)}) = R_s \Sigma_s$ ($R_s = \operatorname{diag}(\rho_{s,1}, \dots, \rho_{s,d_s})$, $\rho_{s,j} \in (0, 1]$; $R_s = I_{d_s}$ when $C_{\mathrm{spur}}^{(1)} = C_{\mathrm{spur}}^{(2)} = C_{\mathrm{spur}}$), and independent isotropic observation noise $\xi_1, \xi_2 \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_\xi^2 I_D)$ ($\sigma_\xi > 0$). Working in the eigenbasis of the signal and nuisance coordinates, write $\Sigma_p = \operatorname{diag}(\lambda_{p,1}, \dots, \lambda_{p,d_p})$ ($\lambda_{p,i} > 0$), $\Sigma_s = \operatorname{diag}(\lambda_{s,1}, \dots, \lambda_{s,d_s})$ ($\lambda_{s,j} > 0$), and assume for Theorem 1a's unconditioned diagonal benchmark that $M_A = \operatorname{diag}(\alpha_1(A), \dots, \alpha_{d_p}(A))$ (or general $M_A$ via singular values of the whitened cross-covariance $K_p$; both yield the identical Eckart–Young spectrum).

For any coordinate (or canonical mode) with squared canonical correlation $r^2 \in [0, 1)$, define its **effective cross-window persistence SNR**:
$$\gamma := \frac{r^2}{1 - r^2} \in [0, \infty) \quad \Longleftrightarrow \quad r^2 = \frac{\gamma}{1 + \gamma}, \quad I_{\mathrm{Gauss}} = -\frac{1}{2}\ln(1 - r^2) = \frac{1}{2}\ln(1 + \gamma).$$
In the unconditioned joint distribution of $(W_1, W_2)$ (marginalizing over $A$):
- On spurious coordinate $j \in \{1, \dots, d_s\}$:
  $$r_{\mathrm{spur}, j}^2 = \left(\frac{\rho_{s,j} \lambda_{s,j}}{\lambda_{s,j} + \sigma_\xi^2}\right)^2, \qquad \gamma_{\mathrm{spur}, j} = \frac{r_{\mathrm{spur}, j}^2}{1 - r_{\mathrm{spur}, j}^2}.$$
  For static session confounders ($\rho_{s,j} = 1$) with $\mathrm{SNR}_{s,j} := \lambda_{s,j}/\sigma_\xi^2$, $\gamma_{\mathrm{spur}, j} = \frac{\mathrm{SNR}_{s,j}^2}{1 + 2\,\mathrm{SNR}_{s,j}}$.
- On physical coordinate $i \in \{1, \dots, d_p\}$, letting $\bar{\alpha}_i := \mathbb{E}_A[\alpha_i(A)]$ and $m_{2,i} := \mathbb{E}_A[\alpha_i(A)^2]$ (and generally replacing $\bar{M} := \mathbb{E}_A[M_A]$ in the matrix cross-covariance $\Sigma_{12,p} = \Sigma_p \bar{M}^\top$):
  $$r_{\mathrm{phys}, i}^2 = \frac{\bar{\alpha}_i^2 \lambda_{p,i}^2}{(\lambda_{p,i} + \sigma_\xi^2)(m_{2,i}\lambda_{p,i} + \sigma_{\eta,i}^2 + \sigma_\xi^2)}, \qquad \gamma_{\mathrm{phys}, i} = \frac{r_{\mathrm{phys}, i}^2}{1 - r_{\mathrm{phys}, i}^2}.$$

Order both spectra descending: $\gamma_{\mathrm{spur}, 1} \ge \dots \ge \gamma_{\mathrm{spur}, d_s} > 0$ and $\gamma_{\mathrm{phys}, 1} \ge \dots \ge \gamma_{\mathrm{phys}, d_p} \ge 0$.

---

### 1.2 Theorem 1a (Shortcut Capture Theorem for Unconditioned Cross-Window Contrastive & Predictive SSL)

**Theorem 1a (Spurious-Shortcut Dominance & Same-File Mismatch Collapse).**
Consider any rank-$r$ linear representation bottleneck $h_1 = P W_1 \in \mathbb{R}^r$, $h_2 = Q W_2 \in \mathbb{R}^r$ with $1 \le r < d_p + d_s$, trained under either:
- **(O1) Whitened Cross-Window Reduced-Rank Prediction**:
  $$\min_{\operatorname{rank}(B) \le r} \mathbb{E}\Big[\big\|\Sigma_{22}^{-1/2} W_2 - B \Sigma_{11}^{-1/2} W_1\big\|_2^2\Big],$$
- **(O2) Asymptotic Unconditioned InfoNCE / Gaussian Information Bottleneck** (cross-file / marginal negatives $W_2^- \sim P_{W_2}$ independent of $W_1$, $N \to \infty$):
  $$\max_{\operatorname{rank}(P), \operatorname{rank}(Q) \le r} \sup_{\psi} \lim_{N \to \infty} \Big(\ln N - \mathcal{L}_{\mathrm{InfoNCE}}^{(N)}(P, Q, \psi)\Big) = \max_{\operatorname{rank}(P), \operatorname{rank}(Q) \le r} I(P W_1; Q W_2).$$

Let $\{r_{(1)} \ge r_{(2)} \ge \dots \ge r_{(d_p+d_s)}\}$ and $\{\gamma_{(1)} \ge \dots \ge \gamma_{(d_p+d_s)}\}$ denote the combined sorted canonical correlations and effective SNRs of the block-diagonal whitened cross-covariance $K := \Sigma_{22}^{-1/2} \Sigma_{21} \Sigma_{11}^{-1/2}$. Then:

1. **Exact Dual Optimality (Eckart–Young & Cauchy Interlacing)**:
   Both (O1) and (O2) attain their exact global optimum at the same top-$r$ canonical subspace of $K$, with optimal values:
   $$\mathcal{L}_{\mathrm{pred}}^\star(r) = D - \sum_{k=1}^r r_{(k)}^2 = D - \sum_{k=1}^r \frac{\gamma_{(k)}}{1 + \gamma_{(k)}}, \qquad I^\star(r) = -\frac{1}{2}\sum_{k=1}^r \ln(1 - r_{(k)}^2) = \frac{1}{2}\sum_{k=1}^r \ln(1 + \gamma_{(k)}).$$
2. **Strict Shortcut Preference (Partial Capture)**:
   Whenever $\gamma_{\mathrm{spur}, 1} > \gamma_{\mathrm{phys}, r}$ (with $r \le d_p$; equivalently $r_{\mathrm{spur}, 1}^2 > r_{\mathrm{phys}, r}^2$), every globally optimal rank-$r$ encoder for (O1) and (O2) strictly allocates at least one bottleneck slot to $C_{\mathrm{spur}}$ and strictly drops at least the $r$-th physical mode. In particular, for any single-slot substitution replacing a physical mode of SNR $\gamma_p$ by a spurious mode of SNR $\gamma_s > \gamma_p$, the strict objective gains are:
   $$\Delta \mathcal{L}_{\mathrm{pred}} = \frac{\gamma_s}{1 + \gamma_s} - \frac{\gamma_p}{1 + \gamma_p} = \frac{\gamma_s - \gamma_p}{(1 + \gamma_s)(1 + \gamma_p)} > 0, \qquad \Delta I = \frac{1}{2}\ln\frac{1 + \gamma_s}{1 + \gamma_p} > 0.$$
3. **Action-Averaging Annihilation of Rotating Physical Modes**:
   Whenever the action distribution satisfies $\bar{M} = \mathbb{E}_A[M_A] = 0$ (e.g., uniform relative phase $\Delta\phi_A \sim \mathrm{Unif}[0, 2\pi)$ or symmetric polarity flip), $r_{\mathrm{phys}, i} = \gamma_{\mathrm{phys}, i} = 0$ for all $i \in \{1, \dots, d_p\}$ regardless of physical SNR $\lambda_{p,i}/\sigma_\xi^2$!
4. **Total Physical Erasure & The Cross-File vs. Same-File Mismatch Paradox**:
   Whenever $d_s \ge r$ and $\gamma_{\mathrm{spur}, r} > \gamma_{\mathrm{phys}, 1}$, the unique globally optimal rank-$r$ representation satisfies $\operatorname{row}(P^\star), \operatorname{row}(Q^\star) \subseteq \mathcal{V}_s$ ($P^\star U_p = 0$, $Q^\star U_p = 0$), yielding:
   - **Cross-file mismatch detection**: On random cross-file negatives $(W_1, W_2')$ ($E' \perp E$), the Bayes-optimal representation critic achieves $\mathrm{KL}(P_{h_1, h_2} \| P_{h_1} \otimes P_{h_2}) = \frac{1}{2}\sum_{k=1}^r \ln(1 + \gamma_{\mathrm{spur}, k})$, driving balanced cross-file detection accuracy to **$100\%$** as $\gamma_{\mathrm{spur}, k} \to \infty$ (with exact Chernoff/Bhattacharyya error bound $\le \frac{1}{2}\prod_{k=1}^r (1 + \frac{1}{4}\gamma_{\mathrm{spur},k})^{-1/2}$).
   - **Same-file physical mismatch blindness**: On same-file physically mismatched pairs $(W_1, W_2^\pi)$ sharing the same session confounder $C_{\mathrm{spur}}$ ($\rho_{s,j}=1$) but independent physical states ($Z_2^\pi \perp Z_1 \mid C_{\mathrm{spur}}$), the joint distributions of $(h_1, h_2)$ under valid and swapped pairs are **identically equal**:
     $$\mathcal{L}(h_1, h_2 \mid \text{valid same-file pair}) \;=\; \mathcal{L}(h_1, h_2 \mid \text{swapped same-file pair}).$$
     Consequently, $\mathrm{TV} = 0$, $\mathrm{AUROC} = 0.50$, and **every** measurable classifier built on $(h_1, h_2)$ has exact **$0\%$ sensitivity** (chance accuracy $50.0\%$ on balanced swaps).

**Proof of Theorem 1a.**
1. *Block structure of $K$*: Since $U_p^\top U_s = 0$ and $(Z_1, Z_2) \perp (C_{\mathrm{spur}}^{(1)}, C_{\mathrm{spur}}^{(2)})$, the marginal and cross covariances decompose orthogonally over $\mathcal{V}_p \oplus \mathcal{V}_s \oplus (\mathcal{V}_p \oplus \mathcal{V}_s)^\perp$:
   $$\Sigma_{11} = U_p(\Sigma_p + \sigma_\xi^2 I)U_p^\top + U_s(\Sigma_s + \sigma_\xi^2 I)U_s^\top + \sigma_\xi^2 P_\perp, \qquad \Sigma_{21} = U_p(\bar{M}\Sigma_p)U_p^\top + U_s(R_s \Sigma_s)U_s^\top.$$
   Hence the whitened cross-covariance $K = \Sigma_{22}^{-1/2} \Sigma_{21} \Sigma_{11}^{-1/2}$ is block-diagonal with singular values $\{r_{\mathrm{phys}, i}\}_{i=1}^{d_p} \cup \{r_{\mathrm{spur}, j}\}_{j=1}^{d_s} \cup \{0\}^{D - d_p - d_s}$ and left/right singular vectors strictly partitioned between $\mathcal{V}_p$ and $\mathcal{V}_s$.
2. *(O1) Reduced-rank prediction*: Expanding the Frobenius expectation gives
   $$\mathbb{E}\big[\|\Sigma_{22}^{-1/2} W_2 - B \Sigma_{11}^{-1/2} W_1\|_2^2\big] = \operatorname{tr}(I_D) - 2\operatorname{tr}(B K^\top) + \operatorname{tr}(B B^\top) = D - \|K\|_F^2 + \|B - K\|_F^2.$$
   By the **Eckart–Young–Mirsky theorem**, $\min_{\operatorname{rank}(B) \le r} \|B - K\|_F^2 = \sum_{k > r} r_{(k)}^2$, attained precisely by truncating the SVD of $K$ to its top $r$ singular triples; the resulting loss is $D - \sum_{k=1}^r r_{(k)}^2$.
3. *(O2) Asymptotic InfoNCE & Gaussian CCA*: For any $(P, Q)$ of rank $r$, the optimal InfoNCE critic is $\psi^\star(h_1, h_2) = \ln\frac{p(h_1, h_2)}{p(h_1)p(h_2)} + c(h_1)$, and by the strong law of large numbers for $\frac{1}{N-1}\sum_{j=1}^{N-1} e^{\psi^\star(h_1, h_{2,j}^-)} \to 1$, $\lim_{N\to\infty}(\ln N - \mathcal{L}_{\mathrm{InfoNCE}}^{(N)}(P, Q, \psi^\star)) = I(P W_1; Q W_2)$. Without loss of generality, replace $P, Q$ by full-row-rank matrices and write $\tilde{P} = (P \Sigma_{11} P^\top)^{-1/2} P \Sigma_{11}^{1/2} \in \mathbb{R}^{r \times D}$ ($\tilde{P}\tilde{P}^\top = I_r$) and $\tilde{Q} = (Q \Sigma_{22} Q^\top)^{-1/2} Q \Sigma_{22}^{1/2} \in \mathbb{R}^{r \times D}$ ($\tilde{Q}\tilde{Q}^\top = I_r$). The compressed cross-covariance is $\tilde{Q} K \tilde{P}^\top \in \mathbb{R}^{r \times r}$ with singular values $\rho_1 \ge \dots \ge \rho_r \ge 0$, and Gaussian mutual information satisfies $I(P W_1; Q W_2) = -\frac{1}{2}\sum_{k=1}^r \ln(1 - \rho_k^2)$. By the **Poincaré separation / multiplicative singular-value interlacing inequality** for contractions $\tilde{P}, \tilde{Q}$, $\rho_k(\tilde{Q} K \tilde{P}^\top) \le r_{(k)}(K)$ for every $k = 1, \dots, r$. Since $t \mapsto -\frac{1}{2}\ln(1 - t^2) = \frac{1}{2}\ln(1 + \frac{t^2}{1-t^2})$ is strictly increasing on $[0, 1)$, $I(P W_1; Q W_2) \le -\frac{1}{2}\sum_{k=1}^r \ln(1 - r_{(k)}^2)$, with equality if and only if the singular values match identically (which, whenever $r_{(r)} > r_{(r+1)}$, uniquely forces $\operatorname{row}(\tilde{P}), \operatorname{row}(\tilde{Q})$ to equal the top-$r$ right/left singular subspaces of $K$).
4. *Parts 2–4*: Direct consequences of the strict monotonicity of $r^2 = \frac{\gamma}{1+\gamma}$ and $\frac{1}{2}\ln(1 + \gamma)$ in $\gamma$: if $\gamma_{\mathrm{spur}, 1} > \gamma_{\mathrm{phys}, r}$, the $r$-th physical mode cannot belong to the top-$r$ set while $s_1$ is excluded; if $d_s \ge r$ and $\gamma_{\mathrm{spur}, r} > \gamma_{\mathrm{phys}, 1}$, the strict gap $r_{(r)} = r_{\mathrm{spur}, r} > r_{\mathrm{phys}, 1} = r_{(r+1)}$ forces the unique optimal subspace to lie strictly inside $\mathcal{V}_s$. Then $P^\star W_1 = P^\star(U_s C_{\mathrm{spur}} + \xi_1)$ and $Q^\star W_2 = Q^\star(U_s C_{\mathrm{spur}} + \xi_2)$ are invariant to replacing $Z_2$ by any independent same-file state $Z_2^\pi$, so the valid and same-file-swapped joint laws coincide identically ($\mathrm{TV} = 0$, accuracy $\equiv 50\%$). $\square$

---

### 1.3 Theorem 1b (Three-Part Deconfounded Physical Objective — Exact Identifiability & Shortcut Annihilation)

To break both gauge confounders $g_E = (\alpha_E, \mu_E, \phi_E)$ and persistent additive confounders $C_{\mathrm{spur}}$ while recovering dynamic/rotating physical states $Z_{\mathrm{phys}}$, construct the **Three-Part Deconfounded Physical Objective**:

1. **Part 1 — Canonical Gauge Projection $\Pi_{\mathrm{gauge}}$**:
   For raw complex baseband windows $(W_1^{\mathrm{raw}}, W_2^{\mathrm{raw}}) \in (\mathbb{C}^L)^2$ affected by static session DC offset $\mu_E \mathbf{1}$, AGC gain $e^{\alpha_E}$, and common reference LO phase $e^{i\phi_E}$:
   $$\Pi_{\mathrm{DC},\mathrm{pow}}(W) := \frac{P_{\mathbf{1}^\perp} W}{\|P_{\mathbf{1}^\perp} W\|_2}, \qquad \Pi_{\mathrm{gauge}}(W_1^{\mathrm{raw}}, W_2^{\mathrm{raw}}) := \Big(e^{-i\psi(W_1^{\mathrm{raw}})}\Pi_{\mathrm{DC},\mathrm{pow}}(W_1^{\mathrm{raw}}),\; e^{-i\psi(W_1^{\mathrm{raw}})}\Pi_{\mathrm{DC},\mathrm{pow}}(W_2^{\mathrm{raw}})\Big),$$
   where $P_{\mathbf{1}^\perp} := I_L - \frac{1}{L}\mathbf{1}\mathbf{1}^\top$ and $\psi(W_1) := \arg\langle u_{\mathrm{ref}}, P_{\mathbf{1}^\perp} W_1\rangle$ anchors the shared pair phase while preserving exact cross-window relative phase $\Delta\phi_{12}$ (for single-window gauge-invariant internal observables, $e^{-i\psi(W_k)}$ strips per-window phase identically).
2. **Part 2 — Within-Capture Time-Permuted Counterfactual Negatives $(W_1, W_2^\pi)$**:
   Denote the gauge-projected windows by $(\tilde{W}_1, \tilde{W}_2)$ from session $E$ under action $A$. Draw $N - 1$ negative windows $\{\tilde{W}_{2, j}^\pi\}_{j=1}^{N-1}$ from **different physical windows inside the exact same capture session $E$** (sharing identical session nuisance $C_{\mathrm{spur}}$ while $Z_{2,j}^\pi \perp Z_1 \mid C_{\mathrm{spur}}$), and optimize the action-conditioned within-session InfoNCE objective:
   $$\mathcal{L}_{\mathrm{InfoNCE}}^{\mathrm{within}}(g, \psi) := -\mathbb{E}_{E, A}\mathbb{E}\left[\ln \frac{\exp(\psi(g(\tilde{W}_1), g(\tilde{W}_2), A))}{\exp(\psi(g(\tilde{W}_1), g(\tilde{W}_2), A)) + \sum_{j=1}^{N-1} \exp(\psi(g(\tilde{W}_1), g(\tilde{W}_{2,j}^\pi), A))}\right].$$
3. **Part 3 — Action-Conditioned Differential Operator Prediction $\mathcal{L}_{\mathrm{op}}$**:
   With shared encoder $g : \mathbb{R}^D \to \mathbb{R}^{d_p}$ and learned linear operators $\{\widehat{M}_A\}_{A \in \mathcal{A}}$, minimize:
   $$\mathcal{L}_{\mathrm{op}}(g, \{\widehat{M}_A\}) := \mathbb{E}_{E, A}\Big[\big\|\widehat{M}_A g(\tilde{W}_1) - g(\tilde{W}_2)\big\|_2^2\Big].$$
   Combine Parts 2 & 3 on gauge-projected inputs (with weight $\lambda_{\mathrm{op}} > 0$):
   $$\mathcal{J}_{\mathrm{deconf}}(g, \{\widehat{M}_A\}, \psi) := \lim_{N \to \infty}\big(\mathcal{L}_{\mathrm{InfoNCE}}^{\mathrm{within}}(g, \psi) - \ln N\big) + \lambda_{\mathrm{op}}\, \mathcal{L}_{\mathrm{op}}(g, \{\widehat{M}_A\}).$$

**Theorem 1b (Exact Deconfounded Physical Identifiability).**
Suppose post-gauge observations follow $\tilde{W}_1 = U_p Z_1 + U_s C_{\mathrm{spur}} + \xi_1$, $\tilde{W}_2 = U_p(M_A Z_1 + \eta_2) + U_s C_{\mathrm{spur}} + \xi_2$ with $Z_1 \perp C_{\mathrm{spur}}$, $\Sigma_p \succ 0$, $\Sigma_s \succ 0$, $\xi_1, \xi_2 \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_\xi^2 I_D)$, and consider linear encoders $g(\tilde{W}) = G \tilde{W} = G_p(Z + \xi_p) + G_s(C_{\mathrm{spur}} + \xi_s) + G_\perp \xi_\perp \in \mathbb{R}^{d_p}$ (bottleneck rank $r = d_p$). Assume:
- **(A1) Action-Conditioned Physical Observability**: $\mathbb{P}_A(\operatorname{rank}(M_A) = d_p) > 0$ (or more generally $\operatorname{rank}(\mathbb{E}_A[M_A^\top M_A]) = d_p$ with non-degenerate conditional correlation across $A$).
- **(A2) Action Diversity**: $\bigcap_{A \in \operatorname{supp}(P_A)} \ker(M_A - I_{d_p}) = \{0\}$ (equivalently $\mathbb{E}_A[(M_A - I_{d_p})^\top (M_A - I_{d_p})] \succ 0$).

Then:
1. **Exact Gauge Annihilation**: For every $(\alpha_E, \mu_E, \phi_E) \in \mathbb{R} \times \mathbb{C} \times [0, 2\pi)$ and non-constant $W_1, W_2$,
   $$\Pi_{\mathrm{gauge}}\big(e^{\alpha_E + i\phi_E} W_1 + \mu_E \mathbf{1},\; e^{\alpha_E + i\phi_E} W_2 + \mu_E \mathbf{1}\big) = \Pi_{\mathrm{gauge}}(W_1, W_2),$$
   so $I(\Pi_{\mathrm{gauge}}(W_1, W_2); (\alpha_E, \mu_E, \phi_E)) = 0$ identically.
2. **Exact Within-Session Permutation Nuisance Annihilation**:
   - The counterfactual cross-covariance difference cancels the session confounder identically:
     $$\operatorname{Cov}(\tilde{W}_1, \tilde{W}_2 \mid A) - \operatorname{Cov}(\tilde{W}_1, \tilde{W}_2^\pi \mid A) = U_p (\Sigma_p M_A^\top) U_p^\top.$$
   - For every encoder $g$ and measurable critic $\psi$, the asymptotic within-session InfoNCE reward satisfies the exact conditional variational upper bound:
     $$\sup_{\psi} \lim_{N \to \infty}\big(\ln N - \mathcal{L}_{\mathrm{InfoNCE}}^{\mathrm{within}}(g, \psi)\big) \;\le\; I\big(g(\tilde{W}_1);\, g(\tilde{W}_2) \;\big|\; A, C_{\mathrm{spur}}\big),$$
     which equals **$0$** for any pure-shortcut encoder ($G_p = 0$), and is **strictly attained** by a $C_{\mathrm{spur}}$-agnostic critic whenever $G_s = 0$.
   - **Strict Nuisance Penalty for $\sigma_\xi > 0$**: Whenever $\sigma_\xi > 0$ and $\operatorname{rank}(G_p) = d_p$, any nonzero leakage $G_s \neq 0$ or $G_\perp \neq 0$ **strictly increases** the conditional covariance $\operatorname{Cov}(G\tilde{W}_k \mid C_{\mathrm{spur}}) = G_p(\Sigma_p + \sigma_\xi^2 I)G_p^\top + \sigma_\xi^2(G_s G_s^\top + G_\perp G_\perp^\top)$ in Loewner order while leaving the conditional cross-covariance $G_p \Sigma_p M_A^\top G_p^\top$ unchanged, hence **strictly decreases** $I(G\tilde{W}_1; G\tilde{W}_2 \mid A, C_{\mathrm{spur}})$!
3. **Exact Action-Diversity Annihilation (Even at $\sigma_\xi = 0$) & Operator Equivariance**:
   Under conditional covariance normalization $\operatorname{Cov}(G\tilde{W}_1 \mid C_{\mathrm{spur}}) = I_{d_p}$, the action-prediction loss decomposes orthogonally as:
   $$\mathcal{L}_{\mathrm{op}}(G, \{\widehat{M}_A\}) = \mathbb{E}_A\Big[\big\|(\widehat{M}_A G_p - G_p M_A)\Sigma_p^{1/2}\big\|_F^2 + \big\|(\widehat{M}_A - I_{d_p}) G_s \Sigma_s^{1/2}\big\|_F^2\Big] + \text{noise terms}.$$
   If $G_p \in GL(d_p, \mathbb{R})$ and $\widehat{M}_A = G_p M_A G_p^{-1}$ (in the $\sigma_\xi \to 0$ limit), then $\bigcap_A \ker(\widehat{M}_A - I_{d_p}) = G_p \big(\bigcap_A \ker(M_A - I_{d_p})\big) = \{0\}$ by (A2), so $\mathbb{E}_A[\|(\widehat{M}_A - I_{d_p}) G_s \Sigma_s^{1/2}\|_F^2] = 0 \iff G_s = 0$!
4. **Unique Physical Subspace Recovery up to Invertible Isomorphism**:
   Every global minimizer $(G^\star, \{\widehat{M}_A^\star\})$ of $\mathcal{J}_{\mathrm{deconf}}$ (with $\sigma_\xi > 0$, or under whitening with (A2)) satisfies:
   - $G_s^\star = 0$ and $G_\perp^\star = 0$, hence $\hat{Z} := G^\star \tilde{W} = G_p^\star(Z_{\mathrm{phys}} + \xi_p)$ satisfies **$I(\hat{Z}; C_{\mathrm{spur}}) = 0$** identically;
   - $G_p^\star \in GL(d_p, \mathbb{R})$ is invertible (unique up to invertible linear/gauge isomorphism);
   - The optimal linear action operator satisfies the exact similarity/shrinkage relation:
     $$\widehat{M}_A^\star = G_p^\star M_A \Sigma_p (\Sigma_p + \sigma_\xi^2 I_{d_p})^{-1} (G_p^\star)^{-1} \;\xrightarrow{\sigma_\xi \to 0}\; G_p^\star M_A (G_p^\star)^{-1},$$
     preserving operator composition ($\widehat{M}_{A_2 \circ A_1}^\star \approx \widehat{M}_{A_2}^\star \widehat{M}_{A_1}^\star$) and achieving non-vanishing same-file physical mismatch residual $\mathbb{E}[\|\widehat{M}_A^\star \hat{Z}_1 - \hat{Z}_2^\pi\|_2^2] - \mathbb{E}[\|\widehat{M}_A^\star \hat{Z}_1 - \hat{Z}_2\|_2^2] = 2\operatorname{tr}(G_p^\star M_A \Sigma_p (\Sigma_p + \sigma_\xi^2 I)^{-1} \Sigma_p M_A^\top (G_p^\star)^\top) > 0$!

**Proof of Theorem 1b.**
1. *Gauge invariance*: $P_{\mathbf{1}^\perp}(e^{\alpha_E + i\phi_E} W + \mu_E \mathbf{1}) = e^{\alpha_E + i\phi_E} P_{\mathbf{1}^\perp} W$ because $P_{\mathbf{1}^\perp} \mathbf{1} = 0$. Taking the norm divides out $e^{\alpha_E} > 0$, leaving $e^{i\phi_E} \Pi_{\mathrm{DC},\mathrm{pow}}(W)$. The anchor phase shifts as $\psi(e^{\alpha_E + i\phi_E} W_1 + \mu_E \mathbf{1}) = \psi(W_1) + \phi_E \pmod{2\pi}$, so multiplying both windows by $e^{-i\psi}$ cancels $e^{i\phi_E}$ identically.
2. *Within-session conditional MI and strict Loewner penalty*: Conditioned on $(A, C_{\mathrm{spur}} = c)$, the positive pair is drawn from $p(\tilde{w}_1, \tilde{w}_2 \mid A, c)$ while each negative $\tilde{w}_{2,j}^\pi$ is drawn i.i.d. from the conditional marginal $p(\tilde{w}_2 \mid c)$. As $N \to \infty$, by SLLN and Jensen's inequality (Donsker–Varadhan variational representation of KL divergence),
   $$\ln N - \mathcal{L}_{\mathrm{InfoNCE}}^{\mathrm{within}}(g, \psi) \to \mathbb{E}_{A, c}\Big[\mathbb{E}_{p(h_1, h_2 \mid A, c)}[\psi(h_1, h_2, A)] - \mathbb{E}_{p(h_1 \mid A, c)}\big[\ln \mathbb{E}_{p(h_2' \mid c)} e^{\psi(h_1, h_2', A)}\big]\Big] \le \mathbb{E}_{A, c}[I(h_1; h_2 \mid A, C_{\mathrm{spur}} = c)] = I(h_1; h_2 \mid A, C_{\mathrm{spur}}).$$
   For linear $h_k = G \tilde{W}_k$, conditioned on $C_{\mathrm{spur}} = c$, $G_s c$ is a deterministic mean vector, so
   $$A_1(G) := \operatorname{Cov}(h_1 \mid C_{\mathrm{spur}}) = G_p(\Sigma_p + \sigma_\xi^2 I)G_p^\top + \sigma_\xi^2(G_s G_s^\top + G_\perp G_\perp^\top) \;\succeq\; A_1^0(G_p) := G_p(\Sigma_p + \sigma_\xi^2 I)G_p^\top,$$
   with strict Loewner inequality (at least one strictly larger eigenvalue) whenever $\sigma_\xi > 0$ and $(G_s, G_\perp) \neq (0, 0)$. Similarly $A_2(G; A) \succeq A_2^0(G_p; A)$, while $C_{12}(G; A) := \operatorname{Cov}(h_1, h_2 \mid A, C_{\mathrm{spur}}) = G_p \Sigma_p M_A^\top G_p^\top$ is independent of $(G_s, G_\perp)$. By the Schur-complement determinant formula,
   $$I(h_1; h_2 \mid A, C_{\mathrm{spur}}) = -\frac{1}{2}\ln\det\Big(I_{d_p} - A_1^{-1/2} C_{12} A_2^{-1} C_{12}^\top A_1^{-1/2}\Big).$$
   Since $X \mapsto X^{-1}$ is operator-strictly-antitone on $\mathbb{S}_{++}^{d_p}$ and $\det(I - S)$ is strictly decreasing on $0 \preceq S \prec I$, any $(G_s, G_\perp) \neq (0, 0)$ with $\operatorname{rank}(C_{12}) > 0$ strictly increases $\det(I - A_1^{-1/2} C_{12} A_2^{-1} C_{12}^\top A_1^{-1/2})$ and strictly decreases $I(h_1; h_2 \mid A, C_{\mathrm{spur}})$. Setting $G_s = 0, G_\perp = 0$ makes $p(h_1, h_2 \mid A, c)$ independent of $c$, so a $c$-agnostic critic attains the exact upper bound $I(Z_1 + \xi_{1,p}; M_A Z_1 + \eta_2 + \xi_{2,p} \mid A)$ for every invertible $G_p \in GL(d_p, \mathbb{R})$ (by invariance of MI under bijections).
3. *Action-differential operator loss*: Since $Z_1, C_{\mathrm{spur}}, \eta_2, \xi_1, \xi_2$ are mutually independent zero-mean, cross terms in $\mathbb{E}[\|\widehat{M}_A G \tilde{W}_1 - G \tilde{W}_2\|_2^2]$ vanish identically:
   $$\mathcal{L}_{\mathrm{op}} = \mathbb{E}_A\Big[\|(\widehat{M}_A G_p - G_p M_A)\Sigma_p^{1/2}\|_F^2 + \|(\widehat{M}_A - I) G_s \Sigma_s^{1/2}\|_F^2 + \|G_p \Sigma_\eta^{1/2}\|_F^2 + \sigma_\xi^2(\|\widehat{M}_A G\|_F^2 + \|G\|_F^2)\Big].$$
   At $G_s = 0, G_\perp = 0$ and invertible $G_p$, differentiating with respect to $\widehat{M}_A$ gives $\widehat{M}_A G_p (\Sigma_p + \sigma_\xi^2 I) G_p^\top = G_p M_A \Sigma_p G_p^\top$, yielding the closed-form $\widehat{M}_A^\star = G_p M_A \Sigma_p (\Sigma_p + \sigma_\xi^2 I)^{-1} G_p^{-1}$. Conversely, at $\sigma_\xi = 0$, minimizing the first term forces $\widehat{M}_A = G_p M_A G_p^{-1}$ on $\operatorname{supp}(P_A)$, and the second term vanishes iff $G_s \Sigma_s^{1/2}$ maps into $\bigcap_A \ker(G_p M_A G_p^{-1} - I) = G_p \bigcap_A \ker(M_A - I) = \{0\}$; since $\Sigma_s \succ 0$, this forces $G_s = 0$.
4. *Same-file swap separation*: For independent $Z_2^\pi$ from the same session, $\mathbb{E}[\langle \widehat{M}_A^\star \hat{Z}_1, \hat{Z}_2^\pi \rangle] = 0$, whereas for the true pair $\mathbb{E}[\langle \widehat{M}_A^\star \hat{Z}_1, \hat{Z}_2 \rangle] = \operatorname{tr}(\widehat{M}_A^\star G_p^\star \Sigma_p M_A^\top (G_p^\star)^\top) = \operatorname{tr}(G_p^\star M_A \Sigma_p (\Sigma_p + \sigma_\xi^2 I)^{-1} \Sigma_p M_A^\top (G_p^\star)^\top) > 0$. Subtracting yields the exact $2\times$ residual gap. $\square$

---

## 2. Theorem 2 — Exact Three-Way Experimental Decomposition: Packet Memorization vs. Device Calibration vs. Operator Learning (Question 18)

### 2.1 Factorial Evaluation Protocol & Microscopic Update Decomposition

Given a baseline model $\theta_0$ and an adapted model $\theta_1 = \theta_0 + \Delta\theta$ obtained from finite feedback on packet payload $X$ recorded over hardware device $D$, evaluate the **observed risk drop** relative to baseline:
$$G(p, d) := R(\theta_0; p, d) - R(\theta_1; p, d)$$
across the **$2 \times 2$ factorial matrix** over **(Packet Payload: Seen $X$ vs. Unseen $X'$)** $\times$ **(Hardware Device: Calibrated $D$ vs. Unseen $D'$)**, augmented by a **physical gauge-transformed probe** $(g \cdot X', D')$ ($g \in \mathcal{G}_{\mathrm{phys}}$, e.g., random phase rotation, CFO sign flip, or carrier shift transforming input $x \mapsto \rho_{\mathrm{in}}(g) x$ and physical target $y \mapsto \rho_{\mathrm{out}}(g) y$):

| Cell | Packet | Device | Physical Meaning |
|---|---|---|---|
| $(X, D)$ | Seen $X$ | Calibrated $D$ | Training-point improvement (all 3 effects + interaction) |
| $(X', D)$ | Unseen $X'$ | Calibrated $D$ | Same-device generalization (device calibration + operator, minus memorization penalty) |
| $(X, D')$ | Seen $X$ | Unseen $D'$ | Cross-device seen-payload probe (payload memorization + operator, minus device/interaction penalty) |
| $(X', D')$ | Unseen $X'$ | Unseen $D'$ | Full out-of-packet, out-of-device transfer (operator + prior bias, minus device & memorization penalties) |
| $(g \cdot X', D')$ | Gauge-transformed $X'$ | Unseen $D'$ | Equivariant physical operator certificate (strips non-equivariant dataset-prior bias) |

Model the residual prediction error across orthogonal feature/parameter blocks $\mathcal{H} = \mathcal{H}_{\mathrm{op}}^{\mathrm{eq}} \oplus \mathcal{H}_{\mathrm{op}}^{\mathrm{non\text{-}eq}} \oplus \mathcal{H}_{\mathrm{dev}} \oplus \mathcal{H}_{\mathrm{pkt}} \oplus \mathcal{H}_{\mathrm{int}}$ with parameter update
$$\Delta\theta = \underbrace{\Delta\theta_{\mathrm{op}}^{\mathrm{eq}} + \Delta\theta_{\mathrm{op}}^{\mathrm{non\text{-}eq}}}_{\Delta\theta_{\mathrm{op}}} + \Delta\theta_{\mathrm{dev}}(D) + \underbrace{\Delta\theta_{\mathrm{pkt}}(X) + \Delta\theta_{\mathrm{int}}(X, D)}_{\Delta\theta_{\mathrm{mem}}(X, D)},$$
and true cell-dependent target shift $\delta^*(p, d) = (\delta_{\mathrm{op}}^{\mathrm{eq},*},\, \delta_{\mathrm{op}}^{\mathrm{non\text{-}eq},*},\, \delta_{\mathrm{dev}}^*(d),\, \delta_{\mathrm{pkt}}^*(p),\, \delta_{\mathrm{int}}^*(p, d))$, where:
- Unseen device $D'$ has independent zero-mean device shift $\mathbb{E}[\delta_{\mathrm{dev}}^*(D') \mid \delta_{\mathrm{dev}}^*(D)] = 0$;
- Unseen packet $X'$ has independent zero-mean payload shift $\mathbb{E}[\delta_{\mathrm{pkt}}^*(X') \mid \delta_{\mathrm{pkt}}^*(X)] = 0$;
- Any cell $(p, d) \neq (X, D)$ has independent zero-mean interaction shift $\mathbb{E}[\delta_{\mathrm{int}}^*(p, d) \mid \delta_{\mathrm{int}}^*(X, D)] = 0$;
- Under Haar-averaged physical gauge action $g \sim \mathrm{Haar}(\mathcal{G}_{\mathrm{phys}})$, $\delta_{\mathrm{op}}^{\mathrm{eq},*}$ is invariant while the non-equivariant prior-bias block averages to zero ($\mathbb{E}_g[\rho_{\mathrm{out}}(g)^{-1}\delta_{\mathrm{op}}^{\mathrm{non\text{-}eq},*}] = 0$).

For each block $b \in \{\mathrm{op\text{-}eq}, \mathrm{op\text{-}neq}, \mathrm{dev}, \mathrm{pkt}, \mathrm{int}\}$ with block Gram inner product $\langle \cdot, \cdot \rangle_b$ and norm $\|\cdot\|_b$, define the **matched inner-product gain**, **variance penalty**, and **matched net risk drop**:
$$c_b := 2\langle \Delta\theta_b, \delta_b^* \rangle_b, \qquad v_b := \|\Delta\theta_b\|_b^2 \ge 0, \qquad g_b^+ := c_b - v_b.$$
(Note the exact quadratic risk-drop identity on any matched block: $\|\delta_b^*\|_b^2 - \|\delta_b^* - \Delta\theta_b\|_b^2 = 2\langle \Delta\theta_b, \delta_b^*\rangle_b - \|\Delta\theta_b\|_b^2 = c_b - v_b = g_b^+$; on any unmatched zero-mean block: $\mathbb{E}[\|\delta_b'\|_b^2 - \|\delta_b' - \Delta\theta_b\|_b^2] = -\|\Delta\theta_b\|_b^2 = -v_b \le 0$.)

---

### 2.2 Theorem 2 (Exact Orthogonal Risk-Drop ANOVA & Necessary-and-Sufficient Regime Identifiability)

**Theorem 2 (Three-Way Adaptation Decomposition & Equivariant Operator Certification).**
Under the orthogonal block decomposition above, let $G_{XD} := G(X, D)$, $G_{X'D} := G(X', D)$, $G_{XD'} := G(X, D')$, $G_{X'D'} := G(X', D')$, and $\bar{G}_{\mathrm{gauge}} := \mathbb{E}_{g \sim \mathrm{Haar}}[G(g \cdot X', D')]$. Then:

1. **Exact Cell Risk-Drop Formulas**:
   $$\begin{aligned}
   G_{XD} &= g_{\mathrm{op}}^{\mathrm{eq},+} + g_{\mathrm{op}}^{\mathrm{neq},+} + g_{\mathrm{dev}}^+ + g_{\mathrm{pkt}}^+ + g_{\mathrm{int}}^+, \\
   G_{X'D} &= g_{\mathrm{op}}^{\mathrm{eq},+} + g_{\mathrm{op}}^{\mathrm{neq},+} + g_{\mathrm{dev}}^+ - v_{\mathrm{pkt}} - v_{\mathrm{int}}, \\
   G_{XD'} &= g_{\mathrm{op}}^{\mathrm{eq},+} + g_{\mathrm{op}}^{\mathrm{neq},+} - v_{\mathrm{dev}} + g_{\mathrm{pkt}}^+ - v_{\mathrm{int}}, \\
   G_{X'D'} &= g_{\mathrm{op}}^{\mathrm{eq},+} + g_{\mathrm{op}}^{\mathrm{neq},+} - v_{\mathrm{dev}} - v_{\mathrm{pkt}} - v_{\mathrm{int}}, \\
   \bar{G}_{\mathrm{gauge}} &= g_{\mathrm{op}}^{\mathrm{eq},+} - v_{\mathrm{op}}^{\mathrm{neq}} - v_{\mathrm{dev}} - v_{\mathrm{pkt}} - v_{\mathrm{int}}.
   \end{aligned}$$
2. **Exact Contrast Recovery & Bijective Inversion**:
   Define the five observable diagnostic contrasts:
   $$\begin{aligned}
   \widehat{\Delta}_{\mathrm{int}} &:= (G_{XD} - G_{X'D}) - (G_{XD'} - G_{X'D'}) = c_{\mathrm{int}} = 2\langle \Delta\theta_{\mathrm{int}}, \delta_{\mathrm{int}}^*(X, D)\rangle_{\mathrm{int}}, \\
   \widehat{\Delta}_{\mathrm{pkt}} &:= G_{XD'} - G_{X'D'} = c_{\mathrm{pkt}} = 2\langle \Delta\theta_{\mathrm{pkt}}, \delta_{\mathrm{pkt}}^*(X)\rangle_{\mathrm{pkt}}, \\
   \widehat{\Delta}_{\mathrm{mem}} &:= G_{XD} - G_{X'D} = \widehat{\Delta}_{\mathrm{pkt}} + \widehat{\Delta}_{\mathrm{int}} = c_{\mathrm{pkt}} + c_{\mathrm{int}}, \\
   \widehat{\Delta}_{\mathrm{dev}} &:= G_{X'D} - G_{X'D'} = c_{\mathrm{dev}} = 2\langle \Delta\theta_{\mathrm{dev}}, \delta_{\mathrm{dev}}^*(D)\rangle_{\mathrm{dev}}, \\
   \widehat{\Delta}_{\mathrm{bias}} &:= G_{X'D'} - \bar{G}_{\mathrm{gauge}} = c_{\mathrm{op}}^{\mathrm{neq}} = 2\langle \Delta\theta_{\mathrm{op}}^{\mathrm{neq}}, \delta_{\mathrm{op}}^{\mathrm{neq},*}\rangle_{\mathrm{op\text{-}neq}}.
   \end{aligned}$$
   All quadratic variance penalties $v_b$ cancel identically in every contrast! Moreover, the $4 \times 4$ map $(G_{XD}, G_{X'D}, G_{XD'}, G_{X'D'})^\top \mapsto (G_{X'D'}, \widehat{\Delta}_{\mathrm{dev}}, \widehat{\Delta}_{\mathrm{pkt}}, \widehat{\Delta}_{\mathrm{int}})^\top$ has unit determinant ($\det = 1$) and exact inverse:
   $$G_{XD} = G_{X'D'} + \widehat{\Delta}_{\mathrm{dev}} + \widehat{\Delta}_{\mathrm{pkt}} + \widehat{\Delta}_{\mathrm{int}}, \quad G_{X'D} = G_{X'D'} + \widehat{\Delta}_{\mathrm{dev}}, \quad G_{XD'} = G_{X'D'} + \widehat{\Delta}_{\mathrm{pkt}}.$$
3. **Orthogonal Walsh–Hadamard $2 \times 2$ ANOVA Parseval Identity**:
   With orthogonal matrix $H_4 = \frac{1}{2}\begin{pmatrix} 1 & 1 & 1 & 1 \\ 1 & -1 & 1 & -1 \\ 1 & 1 & -1 & -1 \\ 1 & -1 & -1 & 1 \end{pmatrix}$ ($H_4^\top H_4 = I_4$), the grand mean $\mu_G$, packet main effect $\alpha_{\mathrm{pkt}}$, device main effect $\alpha_{\mathrm{dev}}$, and interaction effect $\alpha_{\mathrm{int}}$ satisfy:
   $$G_{XD}^2 + G_{X'D}^2 + G_{XD'}^2 + G_{X'D'}^2 = \mu_G^2 + \alpha_{\mathrm{pkt}}^2 + \alpha_{\mathrm{dev}}^2 + \alpha_{\mathrm{int}}^2,$$
   with $\alpha_{\mathrm{pkt}} = c_{\mathrm{pkt}} + \frac{1}{2} c_{\mathrm{int}}$, $\alpha_{\mathrm{dev}} = c_{\mathrm{dev}} + \frac{1}{2} c_{\mathrm{int}}$, and $\alpha_{\mathrm{int}} = \frac{1}{2} c_{\mathrm{int}}$. When no packet-device interaction is present ($c_{\mathrm{int}} = 0$), $\alpha_{\mathrm{int}} = 0$, $\alpha_{\mathrm{pkt}} = c_{\mathrm{pkt}}$, and $\alpha_{\mathrm{dev}} = c_{\mathrm{dev}}$ recover the exact pure memorization and device-calibration effects orthogonally.
4. **Necessary and Sufficient Testable Regime Separation**:
   - **Pure Packet Memorization** ($\Delta\theta_{\mathrm{op}} = 0, \Delta\theta_{\mathrm{dev}} = 0$, positive fit $g_{\mathrm{pkt}}^+ + g_{\mathrm{int}}^+ > 0$):
     $$G_{XD} > 0, \qquad G_{X'D} = G_{X'D'} = -(v_{\mathrm{pkt}} + v_{\mathrm{int}}) < 0, \qquad \widehat{\Delta}_{\mathrm{dev}} = 0, \qquad \widehat{\Delta}_{\mathrm{mem}} > 0.$$
     (Pure $(X, D)$ interaction memorization further satisfies $G_{XD'} = -v_{\mathrm{int}} < 0$, so gain occurs **strictly and solely** on $(X, D)$.)
   - **Pure Device Calibration** ($\Delta\theta_{\mathrm{op}} = 0, \Delta\theta_{\mathrm{mem}} = 0$, positive fit $g_{\mathrm{dev}}^+ > 0$):
     $$G_{XD} = G_{X'D} = g_{\mathrm{dev}}^+ > 0, \qquad G_{XD'} = G_{X'D'} = -v_{\mathrm{dev}} < 0, \qquad \widehat{\Delta}_{\mathrm{mem}} = 0, \qquad \widehat{\Delta}_{\mathrm{dev}} = g_{\mathrm{dev}}^+ + v_{\mathrm{dev}} > 0.$$
   - **Genuine Equivariant Operator Learning**:
     - *Sufficiency*: Observing $\bar{G}_{\mathrm{gauge}} > 0$ guarantees $g_{\mathrm{op}}^{\mathrm{eq},+} = \bar{G}_{\mathrm{gauge}} + v_{\mathrm{op}}^{\mathrm{neq}} + v_{\mathrm{dev}} + v_{\mathrm{pkt}} + v_{\mathrm{int}} \ge \bar{G}_{\mathrm{gauge}} > 0$ (hence $\Delta\theta_{\mathrm{op}}^{\mathrm{eq}} \neq 0$). Similarly, $G_{X'D'} > 0$ guarantees $g_{\mathrm{op}}^{\mathrm{eq},+} + g_{\mathrm{op}}^{\mathrm{neq},+} > 0$.
     - *Necessity*: Whenever $\Delta\theta_{\mathrm{op}}^{\mathrm{eq}} = 0$ (any arbitrary mixture of packet memorization, device calibration, and non-equivariant prior bias), $\bar{G}_{\mathrm{gauge}} = -(v_{\mathrm{op}}^{\mathrm{neq}} + v_{\mathrm{dev}} + v_{\mathrm{pkt}} + v_{\mathrm{int}}) \le 0$ unconditionally!
     - *Calibration-Nullspace Invariance*: If unseen device $D'$ differs from $D$ solely along the gauge-invariant nullspace $\mathcal{K}_{\mathrm{gauge}}$ stripped by $\Pi_{\mathrm{gauge}}$ (so $\Delta\theta_{\mathrm{dev}}$ acts trivially on $D' \ominus D$), then $v_{\mathrm{dev}} = 0$ on that nullspace and genuine operator gain $g_{\mathrm{op}}^{\mathrm{eq},+} > 0$ transfers without loss across $D'$ up to the complement of $\mathcal{K}_{\mathrm{gauge}}$.

**Proof of Theorem 2.**
Every cell identity follows immediately from orthogonality of the five subspaces: $R(\theta_0; p, d) - R(\theta_0 + \Delta\theta; p, d) = \sum_b \mathbb{E}[\|\delta_b^*(p, d)\|_b^2 - \|\delta_b^*(p, d) - \Delta\theta_b\|_b^2] = \sum_b (2\langle \Delta\theta_b, \mathbb{E}[\delta_b^*(p, d)]\rangle_b - \|\Delta\theta_b\|_b^2)$. On matched blocks $\mathbb{E}[\delta_b^*(p, d)] = \delta_b^*$ gives $g_b^+ = c_b - v_b$; on unmatched zero-mean blocks $\mathbb{E}[\delta_b^*(p, d)] = 0$ gives $-v_b$. Taking the listed linear combinations cancels $v_b$ algebraically because $g_b^+ - (-v_b) = (c_b - v_b) + v_b = c_b$. The Walsh–Hadamard Parseval identity holds since $H_4^\top H_4 = I_4$ preserves Euclidean norms. The sufficiency and necessity inequalities follow directly from $v_b = \|\Delta\theta_b\|_b^2 \ge 0$ for every block $b$. $\square$

---

## 3. Theorem 3 — Safe Feedback Transfer Cone under Nonparametric Unmodeled Device Distortion & Misspecified Models (Closing the M9 Open Core)

### 3.1 Semiparametric Misspecified Calibration & Target Model

Extend M9's parametric 7-dimensional model to a **semiparametric misspecified physical truth**:
$$y_{\mathrm{cal}} = \mathcal{O} \theta_* + \delta + \varepsilon \;\in\; \mathbb{R}^m, \qquad T_{\mathrm{new}} = v^\top \theta_* + b_{\mathrm{new}}(\delta) \;\in\; \mathbb{R},$$
where:
- $\mathcal{O} := \mathcal{O}_{\mathrm{cal}} \in \mathbb{R}^{m \times d}$ is the nominal calibration Jacobian with compact SVD $\mathcal{O} = U_r \Sigma_r V_r^\top$ ($r = \operatorname{rank}(\mathcal{O}) \ge 1$, singular values $\sigma_1 \ge \dots \ge \sigma_r > 0$), $\mathcal{R} := \operatorname{rowspan}(\mathcal{O}) = \operatorname{col}(V_r)$, $\mathcal{K} := \ker(\mathcal{O}) = \mathcal{R}^\perp$;
- $\theta_* \in \mathbb{R}^d$ is the unknown modeled parameter shift relative to baseline $\theta_0 = 0$;
- $\delta := \delta_{\mathrm{unmod}} \in \mathbb{R}^m$ is an **arbitrary unknown nonparametric device/channel distortion** (e.g., PA AM-AM/AM-PM compression, frequency-dependent I/Q skew, coherent hardware spurs, ADC quantization/clipping) bounded only by energy $\|\delta\|_2 \le B_{\mathrm{mis}}$ ($B_{\mathrm{mis}} \ge 0$);
- $b_{\mathrm{new}}(\delta) \in \mathbb{R}$ is an unknown unmodeled target bias satisfying $|b_{\mathrm{new}}(\delta)| \le L_{\mathrm{new}} \|\delta\|_2$ ($L_{\mathrm{new}} \ge 0$; note $L_{\mathrm{new}} = 0$ corresponds to predicting a pure modeled physical parameter $T_{\mathrm{new}} = v^\top \theta_*$);
- $\varepsilon := \varepsilon_{\mathrm{cal}} \in \mathbb{R}^m$ is zero-mean observation noise independent of $(\theta_*, \delta)$ with $\mathbb{E}[\varepsilon] = 0$, $\operatorname{Cov}(\varepsilon) = \sigma^2 I_m$ ($\sigma \ge 0$).

For any linear feedback estimator $\hat{T}_w := w^\top y_{\mathrm{cal}}$ ($w \in \mathbb{R}^m$), the exact conditional MSE given $(\theta_*, \delta, b_{\mathrm{new}})$ is:
$$R(w; \theta_*, \delta, b_{\mathrm{new}}) := \mathbb{E}_\varepsilon\Big[\big(w^\top y_{\mathrm{cal}} - T_{\mathrm{new}}\big)^2\Big] = \Big((\mathcal{O}^\top w - v)^\top \theta_* + w^\top \delta - b_{\mathrm{new}}\Big)^2 + \sigma^2 \|w\|_2^2,$$
with `0-feedback` baseline risk $R(0; \theta_*, \delta, b_{\mathrm{new}}) = (v^\top \theta_* + b_{\mathrm{new}})^2$.

---

### 3.2 Theorem 3a (Naive Least-Squares / Unregularized GLS Feedback Catastrophe)

**Theorem 3a (Unbounded Distortion Amplification of Pseudoinverse / GLS Feedback).**
Let $w_{\mathrm{LS}} := (\mathcal{O}^\dagger)^\top v = \sum_{j=1}^r \frac{v_j^\top v}{\sigma_j} u_j \in \mathbb{R}^m$ be the standard minimum-norm least-squares / GLS feedback estimator ($\hat{T}_{\mathrm{LS}} = v^\top \mathcal{O}^\dagger y_{\mathrm{cal}}$). Then:

1. **Exact Distortion Amplification Norm**:
   $$\|w_{\mathrm{LS}}\|_2 = \|(\mathcal{O}^\dagger)^\top v\|_2 = \left(\sum_{j=1}^r \frac{(v_j^\top v)^2}{\sigma_j^2}\right)^{1/2}.$$
   In particular, for $v = v_r$ (the unit singular vector at $\sigma_{\min}^+ := \sigma_r > 0$), $\|w_{\mathrm{LS}}\|_2 = \sigma_r^{-1}$.
2. **Exact Worst-Case Risk Blowup**:
   Over $\|\theta_*\|_2 \le R$, $\|\delta\|_2 \le B_{\mathrm{mis}}$, $|b_{\mathrm{new}}| \le L_{\mathrm{new}} \|\delta\|_2$:
   $$R_{\mathrm{wc}}(w_{\mathrm{LS}}) = \Big(R\|P_{\mathcal{K}} v\|_2 + \big(\|(\mathcal{O}^\dagger)^\top v\|_2 + L_{\mathrm{new}}\big) B_{\mathrm{mis}}\Big)^2 + \sigma^2 \|(\mathcal{O}^\dagger)^\top v\|_2^2.$$
3. **Arbitrarily Severe Negative Transfer (Even at $\sigma = 0$ and Full Rank $\mathcal{K} = \{0\}$)**:
   Whenever $R\|P_{\mathcal{K}} v\|_2 + \|(\mathcal{O}^\dagger)^\top v\|_2 B_{\mathrm{mis}} > R\|v\|_2$ (in particular, for $v = v_r$ whenever $\sigma_r < B_{\mathrm{mis}}/R$), naive LS strictly worsens worst-case risk relative to `0-feedback` ($R_{\mathrm{wc}}(0) = (R\|v\|_2 + L_{\mathrm{new}} B_{\mathrm{mis}})^2$):
   $$R_{\mathrm{wc}}(w_{\mathrm{LS}}) - R_{\mathrm{wc}}(0) \;\ge\; \big(\|(\mathcal{O}^\dagger)^\top v\|_2^2 B_{\mathrm{mis}}^2 + \sigma^2 \|(\mathcal{O}^\dagger)^\top v\|_2^2\big) - R^2 \|v\|_2^2 \;=\; \Omega\big(\sigma_r^{-2}(B_{\mathrm{mis}}^2 + \sigma^2)\big) \;\xrightarrow{\sigma_r \to 0^+}\; +\infty.$$
   Similarly, under prior $\mathbb{E}[\theta_*\theta_*^\top] = p_0 I_d$ and adversarial $\|\delta\|_2 \le B_{\mathrm{mis}}$ ($L_{\mathrm{new}} = 0$), $\sup_{\|\delta\|\le B_{\mathrm{mis}}} \Delta R_{P_0}(w_{\mathrm{LS}}; \delta) = -p_0 \|P_{\mathcal{R}} v\|_2^2 + (B_{\mathrm{mis}}^2 + \sigma^2)\|(\mathcal{O}^\dagger)^\top v\|_2^2 > 0$ whenever $\sigma_r^2 < (B_{\mathrm{mis}}^2 + \sigma^2)/p_0$ along $v = v_r$.

**Proof of Theorem 3a.**
Since $\mathcal{O}^\top w_{\mathrm{LS}} = P_{\mathcal{R}} v$, we have $\mathcal{O}^\top w_{\mathrm{LS}} - v = -P_{\mathcal{K}} v$. By Cauchy–Schwarz and simultaneous sign alignment ($\theta_* = -R P_{\mathcal{K}} v / \|P_{\mathcal{K}} v\|_2$, $\delta = B_{\mathrm{mis}} w_{\mathrm{LS}} / \|w_{\mathrm{LS}}\|_2$, $b_{\mathrm{new}} = -L_{\mathrm{new}} B_{\mathrm{mis}}$), $\sup |(-P_{\mathcal{K}} v)^\top \theta_* + w_{\mathrm{LS}}^\top \delta - b_{\mathrm{new}}| = R\|P_{\mathcal{K}} v\|_2 + (\|w_{\mathrm{LS}}\|_2 + L_{\mathrm{new}}) B_{\mathrm{mis}}$. Squaring and adding $\sigma^2 \|w_{\mathrm{LS}}\|_2^2$ gives $R_{\mathrm{wc}}(w_{\mathrm{LS}})$, and evaluating at $v = v_r$ yields $\|w_{\mathrm{LS}}\|_2 = \sigma_r^{-1}$, giving unbounded $\Omega(\sigma_r^{-2}(B_{\mathrm{mis}}^2 + \sigma^2))$ negative transfer as $\sigma_r \to 0^+$. $\square$

---

### 3.3 Theorem 3b-I (Exact Minimax-Safe Absolute-Risk Cone & Closed-Form 1D Ridge-Curve Optimality)

Define the **worst-case absolute risk** over the deterministic uncertainty set $\mathcal{U}(R, B_{\mathrm{mis}}, L_{\mathrm{new}}) := \{(\theta_*, \delta, b) : \|\theta_*\|_2 \le R,\; \|\delta\|_2 \le B_{\mathrm{mis}},\; |b| \le L_{\mathrm{new}} \|\delta\|_2\}$ (which coincides identically with coupled linear functional uncertainty $b = h^\top \delta$, $\|h\|_2 \le L_{\mathrm{new}}$):
$$R_{\mathrm{wc}}(w) := \sup_{(\theta_*, \delta, b) \in \mathcal{U}} R(w; \theta_*, \delta, b) = \Big(R\|\mathcal{O}^\top w - v\|_2 + (\|w\|_2 + L_{\mathrm{new}}) B_{\mathrm{mis}}\Big)^2 + \sigma^2 \|w\|_2^2.$$
*(In particular, when $L_{\mathrm{new}} = 0$, $R_{\mathrm{wc}}(w) = R^2 \|\mathcal{O}^\top w - v\|_2^2 + (B_{\mathrm{mis}}^2 + \sigma^2)\|w\|_2^2 + 2 R B_{\mathrm{mis}} \|\mathcal{O}^\top w - v\|_2 \|w\|_2$, and $R_{\mathrm{wc}}(0) = R^2 \|v\|_2^2$.)*

**Theorem 3b-I (Misspecification-Safe Absolute-Risk Transfer Cone & Ridge-Curve Minimax Operator).**
Assume $R > 0$, $B_{\mathrm{mis}} \ge 0$, $L_{\mathrm{new}} \ge 0$, $\sigma \ge 0$, and $v \in \mathbb{R}^d \setminus \{0\}$. Define the **Misspecification-Safe Transfer Cone**:
$$\mathcal{C}_{\mathrm{wc}}^{\mathrm{abs}}(\mathcal{O}; R, B_{\mathrm{mis}}) \;:=\; \left\{ v \in \mathbb{R}^d \;:\; \|\mathcal{O} v\|_2 > \frac{B_{\mathrm{mis}}}{R} \|v\|_2 \right\}.$$
Then:

1. **Exact Necessary-and-Sufficient Equivalence**:
   The following three statements are **strictly equivalent**:
   - **(i)** $\inf_{w \in \mathbb{R}^m} R_{\mathrm{wc}}(w) < R_{\mathrm{wc}}(0) = (R\|v\|_2 + L_{\mathrm{new}} B_{\mathrm{mis}})^2$;
   - **(ii)** $\exists w \in \mathbb{R}^m$ such that $R\|\mathcal{O}^\top w - v\|_2 + B_{\mathrm{mis}}\|w\|_2 < R\|v\|_2$;
   - **(iii)** $v \in \mathcal{C}_{\mathrm{wc}}^{\mathrm{abs}}(\mathcal{O}; R, B_{\mathrm{mis}})$, i.e.,
     $$\frac{\|\mathcal{O} v\|_2}{\|v\|_2} \;=\; \left(\frac{\sum_{j=1}^r \sigma_j^2 (v_j^\top v)^2}{\|v\|_2^2}\right)^{1/2} \;>\; \frac{B_{\mathrm{mis}}}{R}.$$
2. **Exact Fallback Safety Outside the Cone**:
   Whenever $v \notin \mathcal{C}_{\mathrm{wc}}^{\mathrm{abs}}$ ($\|\mathcal{O} v\|_2 \le \frac{B_{\mathrm{mis}}}{R} \|v\|_2$), every $w \in \mathbb{R}^m$ satisfies:
   $$R_{\mathrm{wc}}(w) \;\ge\; R_{\mathrm{wc}}(0) + \sigma^2 \|w\|_2^2 \;\ge\; R_{\mathrm{wc}}(0),$$
   so the zero-feedback fallback $w_* = 0$ is minimax-optimal and guarantees **zero negative transfer** ($R_{\mathrm{wc}}(w_*) - R_{\mathrm{wc}}(0) = 0$).
3. **Exact Reduction of the Nonsmooth SOCP to the 1D Ridge Curve**:
   For every $v \in \mathbb{R}^d$, the global minimizer $w_* \in \arg\min_{w \in \mathbb{R}^m} R_{\mathrm{wc}}(w)$ lies on the **1-dimensional ridge curve**
   $$w(\lambda) := \big(\mathcal{O}\mathcal{O}^\top + \lambda I_m\big)^{-1} \mathcal{O} v = \sum_{j=1}^r \frac{\sigma_j (v_j^\top v)}{\sigma_j^2 + \lambda} u_j, \qquad \lambda \in [0, \infty],$$
   partitioned into three mutually exclusive exact regimes (setting $r(\lambda) := \|\mathcal{O}^\top w(\lambda) - v\|_2$, $n(\lambda) := \|w(\lambda)\|_2$, $f(\lambda) := R r(\lambda) + (n(\lambda) + L_{\mathrm{new}}) B_{\mathrm{mis}}$):
   - **Regime I (Outside Cone, $\lambda_* = \infty$)**: $\|\mathcal{O} v\|_2 \le \frac{B_{\mathrm{mis}}}{R}\|v\|_2 \implies w_* = 0$.
   - **Regime II (Exact-Interpolation Corner, $\lambda_* = 0$)**: $v \in \mathcal{R}$ and $\left(\frac{B_{\mathrm{mis}}}{\|w_{\mathrm{LS}}\|_2} + \frac{\sigma^2}{(\|w_{\mathrm{LS}}\|_2 + L_{\mathrm{new}})B_{\mathrm{mis}}}\right)\|(\mathcal{O}^\top \mathcal{O})^\dagger v\|_2 \le R$ (with $\frac{0}{0}:=0$ when $B_{\mathrm{mis}} = \sigma = 0$) $\implies w_* = w_{\mathrm{LS}} = (\mathcal{O}^\dagger)^\top v$.
   - **Regime III (Interior Minimax Ridge Shrinkage, $\lambda_* \in (0, \infty)$)**: Otherwise (always true whenever $v \in \mathcal{C}_{\mathrm{wc}}^{\mathrm{abs}}$ and $P_{\mathcal{K}} v \neq 0$, or whenever $v \in \mathcal{R}$ violates the Regime II corner test), $w_* = w(\lambda_*)$ where $\lambda_* > 0$ is the **unique** positive solution of the 1D fixed-point equation:
     $$\lambda_* = \frac{r(\lambda_*)}{R}\left(\frac{B_{\mathrm{mis}}}{n(\lambda_*)} + \frac{\sigma^2}{f(\lambda_*)}\right),$$
     and $R_{\mathrm{wc}}(w(\lambda_*)) < R_{\mathrm{wc}}(0)$ strictly!

**Proof of Theorem 3b-I.**
1. *Exact worst-case formula (coupled = decoupled)*: By triangle inequality and Cauchy–Schwarz, $|(\mathcal{O}^\top w - v)^\top \theta_* + w^\top \delta - b| \le R\|\mathcal{O}^\top w - v\|_2 + B_{\mathrm{mis}}\|w\|_2 + L_{\mathrm{new}} B_{\mathrm{mis}}$. Attainment is simultaneous via $\theta_* = R(\mathcal{O}^\top w - v)/\|\mathcal{O}^\top w - v\|_2$ (or $0$), $\delta = B_{\mathrm{mis}} w / \|w\|_2$ (or $0$, or arbitrary unit vector times $B_{\mathrm{mis}}$ if $w = 0$), and $b = -L_{\mathrm{new}} B_{\mathrm{mis}}$ (realized in the coupled case $b = h^\top \delta$ by $h = -L_{\mathrm{new}} \delta / B_{\mathrm{mis}}$).
2. *(i) $\Rightarrow$ (ii) $\Rightarrow$ (iii) and Part 2*: Clearly (i) implies $f(w)^2 \le R_{\mathrm{wc}}(w) < f(0)^2$, hence $f(w) < f(0)$, which is (ii) since $L_{\mathrm{new}} B_{\mathrm{mis}}$ cancels. For ANY $w \in \mathbb{R}^m$ and $v \neq 0$, Cauchy–Schwarz gives
   $$\|\mathcal{O}^\top w - v\|_2 \ge \frac{\langle v, v - \mathcal{O}^\top w \rangle}{\|v\|_2} = \|v\|_2 - \frac{\langle \mathcal{O} v, w \rangle}{\|v\|_2} \ge \|v\|_2 - \frac{\|\mathcal{O} v\|_2}{\|v\|_2}\|w\|_2.$$
   Multiplying by $R$ and adding $B_{\mathrm{mis}}\|w\|_2 + L_{\mathrm{new}} B_{\mathrm{mis}}$ yields:
   $$f(w) \;\ge\; f(0) + \left(B_{\mathrm{mis}} - R \frac{\|\mathcal{O} v\|_2}{\|v\|_2}\right)\|w\|_2.$$
   Thus if $\|\mathcal{O} v\|_2 \le \frac{B_{\mathrm{mis}}}{R}\|v\|_2$, then $f(w) \ge f(0) > 0$ for all $w$, whence $R_{\mathrm{wc}}(w) = f(w)^2 + \sigma^2 \|w\|_2^2 \ge f(0)^2 + \sigma^2 \|w\|_2^2 = R_{\mathrm{wc}}(0) + \sigma^2 \|w\|_2^2$, proving both Part 2 and (ii) $\Rightarrow$ (iii).
3. *(iii) $\Rightarrow$ (i) via exact global square-completion witness*: Suppose $\|\mathcal{O} v\|_2 > \frac{B_{\mathrm{mis}}}{R}\|v\|_2$. Then $b := \|\mathcal{O} v\|_2 > 0$, $a := \|v\|_2 > 0$, $\hat{u} := \mathcal{O} v / b$ has $\|\hat{u}\|_2 = 1$, $c := \|\mathcal{O}^\top \hat{u}\|_2 > 0$ (since $b = \langle v, \mathcal{O}^\top \hat{u}\rangle \le a c$), and cone margin $\Delta := R b / a - B_{\mathrm{mis}} > 0$. Take $w = t \hat{u}$ ($t > 0$). By the exact identity:
   $$\left(a - \frac{b}{a} t + \frac{c^2}{2a} t^2\right)^2 - \big(a^2 - 2 b t + c^2 t^2\big) = \frac{t^2}{a^2}\left(b - \frac{c^2}{2} t\right)^2 \;\ge\; 0,$$
   and since $b^2 \le a^2 c^2$ ensures $a - \frac{b}{a} t + \frac{c^2}{2a} t^2 > 0$ for all $t \in \mathbb{R}$, taking square roots yields $\|\mathcal{O}^\top(t \hat{u}) - v\|_2 \le a - \frac{b}{a} t + \frac{c^2}{2a} t^2$ for ALL $t \ge 0$. Hence
   $$f(t\hat{u}) \;\le\; f(0) - \Delta t + \frac{R c^2}{2a} t^2.$$
   Restricting to $0 < t \le t_1 := \min\!\left(\frac{a\Delta}{R c^2},\, \frac{2 f(0)}{\Delta}\right)$ gives $0 \le f(t\hat{u}) \le f(0) - \frac{\Delta}{2} t$, so
   $$R_{\mathrm{wc}}(t \hat{u}) \;\le\; f(0)^2 - f(0) \Delta t + \left(\frac{\Delta^2}{4} + \sigma^2\right) t^2 \;<\; f(0)^2 = R_{\mathrm{wc}}(0)$$
   for every $0 < t < \min\!\left(t_1,\, \frac{f(0)\Delta}{\Delta^2/4 + \sigma^2}\right)$, proving (iii) $\Rightarrow$ (i) constructively!
4. *Part 3 (1D ridge-curve optimality)*: Since $f(w)$ is convex and non-negative, $R_{\mathrm{wc}}(w) = f(w)^2 + \sigma^2 \|w\|_2^2$ is convex and coercive on $\mathbb{R}^m$ (coercive on $\mathbb{R}^m$ whenever $B_{\mathrm{mis}} > 0$ or $\sigma > 0$; for $B_{\mathrm{mis}} = \sigma = 0$, minimum-norm minimizer is $w_{\mathrm{LS}} = w(0)$). Any global minimizer $w_*$ satisfies $0 \in \partial R_{\mathrm{wc}}(w_*)$:
   - If $w_* = 0$: $0 \in \partial R_{\mathrm{wc}}(0) \iff R\|\mathcal{O} v\|_2 / \|v\|_2 \le B_{\mathrm{mis}}$ (Regime I).
   - If $w_* \neq 0$ and $r(w_*) = 0$: then $\mathcal{O}^\top w_* = v$ requires $v \in \mathcal{R}$; minimizing $\|w\|_2$ subject to $\mathcal{O}^\top w = v$ uniquely forces $w_* = w_{\mathrm{LS}} = \mathcal{O}(\mathcal{O}^\top \mathcal{O})^\dagger v$. Subdifferential stationarity $0 \in 2 f(w_{\mathrm{LS}})(R \mathcal{O} \mathbb{B}_d + \frac{B_{\mathrm{mis}}}{\|w_{\mathrm{LS}}\|_2} w_{\mathrm{LS}}) + 2\sigma^2 w_{\mathrm{LS}}$ holds iff there exists $z \in \mathbb{B}_d$ with $\mathcal{O} z = -\frac{1}{R}(\frac{B_{\mathrm{mis}}}{\|w_{\mathrm{LS}}\|_2} + \frac{\sigma^2}{f(w_{\mathrm{LS}})}) \mathcal{O}(\mathcal{O}^\top \mathcal{O})^\dagger v$; the minimum-norm solution is $z_{\min} = -\frac{1}{R}(\frac{B_{\mathrm{mis}}}{\|w_{\mathrm{LS}}\|_2} + \frac{\sigma^2}{f(w_{\mathrm{LS}})})(\mathcal{O}^\top \mathcal{O})^\dagger v$, giving the exact Regime II inequality $\|z_{\min}\|_2 \le 1$.
   - If $w_* \neq 0$ and $r(w_*) > 0$: $R_{\mathrm{wc}}$ is differentiable at $w_*$, so $\nabla R_{\mathrm{wc}}(w_*) = 0$ gives
     $$2 f(w_*)\left(\frac{R}{r(w_*)}\mathcal{O}(\mathcal{O}^\top w_* - v) + \frac{B_{\mathrm{mis}}}{n(w_*)} w_*\right) + 2\sigma^2 w_* = 0 \;\Longleftrightarrow\; \big(\mathcal{O}\mathcal{O}^\top + \lambda_* I_m\big) w_* = \mathcal{O} v,$$
     with $\lambda_* = \frac{r(w_*)}{R}(\frac{B_{\mathrm{mis}}}{n(w_*)} + \frac{\sigma^2}{f(w_*)}) > 0$. Along the curve $w(\lambda)$, differentiating yields
     $$\frac{d}{d\lambda} R_{\mathrm{wc}}(w(\lambda)) = 2 \left(\sum_{j=1}^r \frac{\sigma_j^2 (v_j^\top v)^2}{(\sigma_j^2 + \lambda)^3}\right) f(\lambda) \left(\frac{R\lambda}{r(\lambda)} - \frac{B_{\mathrm{mis}}}{n(\lambda)} - \frac{\sigma^2}{f(\lambda)}\right).$$
     Since $R_{\mathrm{wc}}$ is convex (strictly convex along the curve whenever $\sigma > 0$ or $r(\lambda) > 0$ and $B_{\mathrm{mis}} > 0$ with non-degenerate singular spectrum), every stationary point $\lambda_* \in (0, \infty)$ satisfies $\nabla R_{\mathrm{wc}}(w(\lambda_*)) = 0$ and hence achieves the unique global minimum. $\square$

---

### 3.4 Theorem 3b-II (Exact Uniform Dominance over Prior $P_0$ against Adversarial Distortion)

Now suppose $\theta_*$ is drawn from a zero-mean prior with covariance $\mathbb{E}[\theta_* \theta_*^\top] = P_0 \succ 0$ (independent of $\varepsilon$), while the unmodeled distortion $(\delta, b_{\mathrm{new}})$ remains **fully adversarial** with $\|\delta\|_2 \le B_{\mathrm{mis}}$ and $|b_{\mathrm{new}}| \le L_{\mathrm{new}} \|\delta\|_2$. Define the pointwise-in-$(\delta, b)$ prior-averaged excess risk relative to `0-feedback`:
$$\Delta R_{P_0}(w; \delta, b) := \mathbb{E}_{\theta_*, \varepsilon}\Big[(w^\top y_{\mathrm{cal}} - T_{\mathrm{new}})^2 - T_{\mathrm{new}}^2\Big].$$

**Theorem 3b-II (Prior-Averaged Adversarial-Distortion Uniform Dominance & Exact Shrinkage Operator).**
Define the positive-definite misspecification-regularized Gram matrix $M_{\mathrm{BA}} := \mathcal{O} P_0 \mathcal{O}^\top + (B_{\mathrm{mis}}^2 + \sigma^2) I_m \succ 0$ (assuming $B_{\mathrm{mis}}^2 + \sigma^2 > 0$) and covariance-weighted leverage vector $g := \mathcal{O} P_0 v \in \mathbb{R}^m$. Then:

1. **Exact Worst-Case Excess Risk Identity**:
   For every $w \in \mathbb{R}^m$, BOTH the uniform-dominance supremum $\sup_{\|\delta\|\le B_{\mathrm{mis}}, |b|\le L_{\mathrm{new}}\|\delta\|} \Delta R_{P_0}(w; \delta, b)$ and the absolute worst-case gap $\sup R_{P_0}(w; \delta, b) - \sup R_{P_0}(0; \delta, b)$ equal the **exact strictly convex functional**:
   $$\mathcal{E}_{P_0}(w) := w^\top M_{\mathrm{BA}} w - 2 w^\top g + 2 L_{\mathrm{new}} B_{\mathrm{mis}}^2 \|w\|_2.$$
2. **Exact Uniform-Dominance Safe Transfer Cone**:
   Strictly safe positive transfer ($\inf_{w \in \mathbb{R}^m} \mathcal{E}_{P_0}(w) < 0$) is achievable **if and only if**:
   $$v \in \mathcal{C}_{P_0}^{\mathrm{BA}}(\mathcal{O}; P_0, B_{\mathrm{mis}}, L_{\mathrm{new}}) \;:=\; \Big\{ v \in \mathbb{R}^d \;:\; \|\mathcal{O} P_0 v\|_2 > L_{\mathrm{new}} B_{\mathrm{mis}}^2 \Big\}.$$
   - **Outside the cone** ($\|\mathcal{O} P_0 v\|_2 \le L_{\mathrm{new}} B_{\mathrm{mis}}^2$): for every $w \in \mathbb{R}^m$, $\mathcal{E}_{P_0}(w) \ge w^\top M_{\mathrm{BA}} w \ge 0$, so $w_*^{\mathrm{BA}} = 0$ is uniquely optimal with zero negative transfer ($\mathcal{E}_{P_0}(0) = 0$).
3. **Closed-Form Minimax-Optimal Operator & Certified Excess Risk**:
   - **Pure Modeled Target ($L_{\mathrm{new}} = 0$)**: The cone is $\{v : \mathcal{O} P_0 v \neq 0\}$, and the unique closed-form optimizer is the **Misspecification-Aware Ridge Estimator**:
     $$w_*^{\mathrm{BA}} = M_{\mathrm{BA}}^{-1} g = \Big(\mathcal{O} P_0 \mathcal{O}^\top + (B_{\mathrm{mis}}^2 + \sigma^2) I_m\Big)^{-1} \mathcal{O} P_0 v,$$
     achieving exact certified excess risk $\mathcal{E}_{P_0}(w_*^{\mathrm{BA}}) = -g^\top M_{\mathrm{BA}}^{-1} g \le 0$ (strictly $< 0$ iff $\mathcal{O} P_0 v \neq 0$).
   - **Misspecified Target ($L_{\mathrm{new}} > 0$)**: For every $v \in \mathcal{C}_{P_0}^{\mathrm{BA}}$ ($\|g\|_2 > L_{\mathrm{new}} B_{\mathrm{mis}}^2$), the unique global minimizer is the **Shifted-Ridge / $\ell_2$-Shrinkage Estimator**:
     $$w_*^{\mathrm{BA}} = \big(M_{\mathrm{BA}} + \tau_* I_m\big)^{-1} g,$$
     where $\tau_* \in (0, \infty)$ is the **unique** root of the strictly increasing scalar function
     $$q(\tau) := \tau \big\|(M_{\mathrm{BA}} + \tau I_m)^{-1} g\big\|_2 = L_{\mathrm{new}} B_{\mathrm{mis}}^2, \qquad \big(q(0^+) = 0,\; \lim_{\tau\to\infty} q(\tau) = \|g\|_2\big),$$
     achieving the **exact certified worst-case excess risk** (with linear penalty terms cancelling identically!):
     $$\mathcal{E}_{P_0}(w_*^{\mathrm{BA}}) = -(w_*^{\mathrm{BA}})^\top M_{\mathrm{BA}} w_*^{\mathrm{BA}} \;<\; 0.$$

**Proof of Theorem 3b-II.**
1. Expanding expectations over $\theta_*$ and $\varepsilon$ gives
   $$\Delta R_{P_0}(w; \delta, b) = (\mathcal{O}^\top w - v)^\top P_0 (\mathcal{O}^\top w - v) - v^\top P_0 v + \sigma^2 \|w\|_2^2 + (w^\top \delta - b)^2 - b^2 = w^\top(\mathcal{O} P_0 \mathcal{O}^\top + \sigma^2 I)w - 2 w^\top g + (w^\top \delta)^2 - 2(w^\top \delta) b.$$
   For $\|\delta\|_2 \le B_{\mathrm{mis}}$ and $|b| \le L_{\mathrm{new}} \|\delta\|_2$, $(w^\top \delta)^2 - 2(w^\top \delta) b \le \|w\|_2^2 B_{\mathrm{mis}}^2 + 2 L_{\mathrm{new}} B_{\mathrm{mis}}^2 \|w\|_2$, attained simultaneously at $\delta = B_{\mathrm{mis}} w / \|w\|_2$ and $b = -L_{\mathrm{new}} B_{\mathrm{mis}}$ (yielding $\mathcal{E}_{P_0}(w)$).
2. Outside the cone ($\|g\|_2 \le L_{\mathrm{new}} B_{\mathrm{mis}}^2$), Cauchy–Schwarz gives $w^\top g \le \|g\|_2 \|w\|_2 \le L_{\mathrm{new}} B_{\mathrm{mis}}^2 \|w\|_2$, so $\mathcal{E}_{P_0}(w) \ge w^\top M_{\mathrm{BA}} w \ge 0$, with strict positivity for all $w \neq 0$. Inside the cone ($\|g\|_2 > L_{\mathrm{new}} B_{\mathrm{mis}}^2$), setting $w = t g$ ($t > 0$) gives $\mathcal{E}_{P_0}(t g) = t^2 g^\top M_{\mathrm{BA}} g - 2 t \|g\|_2(\|g\|_2 - L_{\mathrm{new}} B_{\mathrm{mis}}^2) < 0$ for $0 < t < \frac{2\|g\|_2(\|g\|_2 - L_{\mathrm{new}} B_{\mathrm{mis}}^2)}{g^\top M_{\mathrm{BA}} g}$.
3. For $L_{\mathrm{new}} > 0$ and $\|g\|_2 > L_{\mathrm{new}} B_{\mathrm{mis}}^2$, strict convexity guarantees a unique nonzero global minimizer $w_*$ satisfying $\nabla \mathcal{E}_{P_0}(w_*) = 0 \iff M_{\mathrm{BA}} w_* + \frac{L_{\mathrm{new}} B_{\mathrm{mis}}^2}{\|w_*\|_2} w_* = g$. Letting $\tau_* := \frac{L_{\mathrm{new}} B_{\mathrm{mis}}^2}{\|w_*\|_2} > 0$, we get $w_* = (M_{\mathrm{BA}} + \tau_* I_m)^{-1} g$ and $q(\tau_*) = \tau_* \|w_*\|_2 = L_{\mathrm{new}} B_{\mathrm{mis}}^2$. In the eigenbasis of $M_{\mathrm{BA}} \succ 0$ (eigenvalues $\lambda_j > 0$), $q(\tau)^2 = \sum_j \frac{g_j^2}{(1 + \lambda_j/\tau)^2}$ is strictly increasing from $0$ to $\|g\|_2^2$, guaranteeing uniqueness of $\tau_*$. Finally, multiplying the KKT identity by $w_*^\top$ yields $w_*^\top g = w_*^\top M_{\mathrm{BA}} w_* + L_{\mathrm{new}} B_{\mathrm{mis}}^2 \|w_*\|_2$, so $\mathcal{E}_{P_0}(w_*) = w_*^\top M_{\mathrm{BA}} w_* - 2(w_*^\top M_{\mathrm{BA}} w_* + L_{\mathrm{new}} B_{\mathrm{mis}}^2 \|w_*\|_2) + 2 L_{\mathrm{new}} B_{\mathrm{mis}}^2 \|w_*\|_2 = -w_*^\top M_{\mathrm{BA}} w_* < 0$. $\square$

---

### 3.5 Proposition 3c (Pointwise-Ball Impossibility) & Theorem 3d (Observable Residual Misspecification Gate)

**Proposition 3c (Impossibility of Pointwise-in-$\theta_*$ Dominance Over a Ball Containing $0$).**
Whenever $B_{\mathrm{mis}}^2 + \sigma^2 > 0$, **no** nonzero linear feedback estimator $w \neq 0$ satisfies $\sup_{\|\theta_*\|_2 \le R,\, \|\delta\|_2 \le B_{\mathrm{mis}}} [R(w; \theta_*, \delta, 0) - R(0; \theta_*, \delta, 0)] \le 0$: evaluating at $\theta_* = 0 \in \mathbb{B}_R$ and $\delta = B_{\mathrm{mis}} w / \|w\|_2$ yields $R(0; 0, \delta, 0) = 0$ whereas $R(w; 0, \delta, 0) = (B_{\mathrm{mis}}^2 + \sigma^2)\|w\|_2^2 > 0$. Thus Theorems 3b-I (minimax absolute risk) and 3b-II (prior-averaged adversarial dominance) are the exact non-vacuous minimax safety criteria. $\square$

**Theorem 3d (Observable Residual Misspecification Gate & Fundamental In-Span Blind-Spot).**
Suppose the calibration probes are overdetermined ($d_\perp := m - \operatorname{rank}(\mathcal{O}) \ge 1$) with orthogonal residual projector $P_\perp := I_m - \mathcal{O}\mathcal{O}^\dagger$ and Gaussian noise $\varepsilon \sim \mathcal{N}(0, \sigma^2 I_m)$ ($\sigma > 0$). Let $r_\perp := P_\perp y_{\mathrm{cal}} = P_\perp \delta + P_\perp \varepsilon$. Then:

1. **Exact Modeled-Parameter Cancellation & Noncentral $\chi^2$ Law**:
   $r_\perp$ is **identically independent of $\theta_*$** ($P_\perp \mathcal{O} = 0$), satisfies $\mathbb{E}[\|r_\perp\|_2^2] = \|P_\perp \delta\|_2^2 + d_\perp \sigma^2$, and $\|r_\perp\|_2^2 / \sigma^2 \sim \chi^2_{d_\perp}(\|P_\perp \delta\|_2^2 / \sigma^2)$.
2. **Laurent–Massart Certified Runtime Gate**:
   For any confidence level $\alpha \in (0, 1)$ and $t_\alpha := \ln(1/\alpha)$, define
   $$\tau_{\mathrm{gate}}(\alpha; B_{\mathrm{mis}}) := d_\perp \sigma^2 + B_{\mathrm{mis}}^2 + 2\sigma\sqrt{(d_\perp \sigma^2 + 2 B_{\mathrm{mis}}^2) t_\alpha} + 2\sigma^2 t_\alpha.$$
   Then under the nominal distortion envelope $\|\delta\|_2 \le B_{\mathrm{mis}}$:
   $$\mathbb{P}\Big(\|P_\perp y_{\mathrm{cal}}\|_2^2 > \tau_{\mathrm{gate}}(\alpha; B_{\mathrm{mis}})\Big) \;\le\; \alpha.$$
   Conversely, whenever $\|P_\perp \delta\|_2^2 > B_{\mathrm{mis}}^2 + 2\sigma\sqrt{(d_\perp \sigma^2 + 2 B_{\mathrm{mis}}^2) t_\alpha} + 2\sigma^2 t_\alpha + 2\sigma\sqrt{(d_\perp \sigma^2 + 2\|P_\perp \delta\|_2^2) t_\beta}$, the gate triggers with probability $\ge 1 - \beta$, enabling adaptive distortion-budget inflation $\widehat{B}_{\mathrm{mis}}(y_{\mathrm{cal}}) := \max\big(B_{\mathrm{mis}},\, \kappa_\perp^{-1}\sqrt{(\|r_\perp\|_2^2 - d_\perp \sigma^2)_+}\big)$ (under out-of-span alignment $\|P_\perp \delta\|_2 \ge \kappa_\perp \|\delta\|_2$) that shrinks $w_*$ or gates to safe `0-feedback`.
3. **Exact In-Span Blind-Spot Boundary**:
   If an adversarial distortion lies purely in $\operatorname{col}(\mathcal{O})$ ($\delta = \mathcal{O} \tilde{\theta}$, so $P_\perp \delta = 0$), then $y_{\mathrm{cal}} = \mathcal{O}(\theta_* + \tilde{\theta}) + \varepsilon$ is identically distributed to an unmisspecified model with shifted parameter $\theta_* + \tilde{\theta}$: no residual test on $y_{\mathrm{cal}}$ alone has power exceeding $\alpha$. Hence **both layers are indispensable**: the prior worst-case envelope $B_{\mathrm{mis}}$ in Theorems 3b-I/3b-II immunizes against in-span distortion $\delta_\parallel$, while the residual gate $\|P_\perp y_{\mathrm{cal}}\|_2^2$ certifies runtime excursions of out-of-span distortion $\delta_\perp$.

**Proof of Theorem 3d.**
Since $P_\perp \mathcal{O} = 0$ and $P_\perp$ is an orthogonal projector of rank $d_\perp$, rotating into an eigenbasis of $P_\perp$ expresses $\|r_\perp\|_2^2 / \sigma^2 = \sum_{i=1}^{d_\perp} (Z_i + \mu_i)^2$ with $Z_i \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$ and $\sum_{i=1}^{d_\perp} \mu_i^2 = \|P_\perp \delta\|_2^2 / \sigma^2 =: \lambda_{\mathrm{nc}}$. By Birgé's (2001) / Laurent–Massart's exact noncentral $\chi^2$ exponential upper tail bound, $\mathbb{P}(\chi^2_{d_\perp}(\lambda_{\mathrm{nc}}) \ge d_\perp + \lambda_{\mathrm{nc}} + 2\sqrt{(d_\perp + 2\lambda_{\mathrm{nc}}) t} + 2t) \le e^{-t}$, and since the threshold is strictly increasing in $\lambda_{\mathrm{nc}} \le B_{\mathrm{mis}}^2/\sigma^2$, multiplying by $\sigma^2$ yields the false-alarm bound $\le \alpha$. The lower tail bound $\mathbb{P}(\chi^2_{d_\perp}(\lambda_{\mathrm{nc}}) \le d_\perp + \lambda_{\mathrm{nc}} - 2\sqrt{(d_\perp + 2\lambda_{\mathrm{nc}}) t_\beta}) \le \beta$ gives the detection power threshold. Finally, $\delta = \mathcal{O}\tilde{\theta} \implies P_\perp \delta = 0$, proving exact observational indistinguishability in the calibration span. $\square$

---

## 4. Formal Verification & Numerical Verification Traceability

| Theorem / Result | Formalized in `DeconfoundedSafeTransfer.lean` | Numerically Verified in `verify.py` (`results.json`) |
|---|---|---|
| **Thm 1a**: Rank-1/Eckart–Young shortcut dominance ($\gamma_s > \gamma_p \implies$ strictly higher $r^2$, lower predictive MSE, higher Gaussian MI) & same-file swap zero-sensitivity | `shortcut_beats_phys_pred_loss`, `shortcut_beats_phys_gaussian_mi`, `shortcut_dominates_rank1_weighted_correlation`, `pure_shortcut_same_file_swap_zero_sensitivity` | Suite A1: Naive cross-window SSL collapses to AGC/frame-drift (`100%` cross-file accuracy, `~50.0%` within-file physical swap, shortcut $R^2 \approx 0.99$) |
| **Thm 1b**: Canonical gauge invariance, within-session permutation nuisance cancellation, strict noise-inflation penalty for $P_s \neq 0$, action-diversity annihilation ($G_s = 0$ even at $\sigma_\xi = 0$), conjugate operator recovery | `gauge_projection_strips_dc_and_scale`, `within_session_permutation_annihilates_nuisance_cov`, `within_session_nuisance_leakage_strictly_hurts_corr`, `action_diversity_annihilates_nuisance_leakage`, `action_operator_conjugacy_and_swap_gap` | Suite A2: Gauge-normalized + within-capture permuted + action-differential SSL achieves `>99%` same-file physical swap accuracy, `<1e-3` shortcut $R^2$, accurate unseen-action operator prediction |
| **Thm 2**: Exact $2\times 2$ risk-drop table, bijective contrast recovery, Walsh–Hadamard Parseval ANOVA, pure memorization / pure calibration / equivariant operator separation | `factorial_two_by_two_contrast_recovery`, `factorial_walsh_hadamard_parseval`, `pure_memorization_and_calibration_signatures`, `equivariant_operator_necessary_and_sufficient` | Suite B: Exact 4-regime + mixed-regime Monte Carlo recovery of $(\Delta_{\mathrm{int}}, \Delta_{\mathrm{pkt}}, \Delta_{\mathrm{dev}}, \Delta_{\mathrm{bias}}, g_{\mathrm{op}}^{\mathrm{eq},+})$ across $(X/X') \times (D/D') + (g \cdot X', D')$ |
| **Thm 3a**: Misspecified risk identity, exact worst-case attainment & ill-conditioned GLS blowup witness ($\sigma_{\min}^{-2} B_{\mathrm{mis}}^2$) | `misspecified_linear_risk_identity_and_wc_bound`, `naive_ls_ill_conditioned_blowup_witness` | Suite C1: Unregularized LS/GLS suffers severe negative transfer on weak modes & CTTC $\leftrightarrow$ Pluto distortion |
| **Thm 3b-I**: Exact absolute-risk cone equivalence ($\|\mathcal{O} v\|_2 > \frac{B_{\mathrm{mis}}}{R}\|v\|_2$), fallback safety $= 0$ outside cone, constructive witness inside cone | `minimax_abs_cone_fallback_outside`, `minimax_abs_cone_strict_gain_inside` | Suite C2: Exact 1D ridge-curve SOCP solver matches general `scipy.optimize` SOCP to `<1e-9` across all 3 regimes, zero negative transfer on `100%` of out-of-cone tasks |
| **Thm 3b-II & 3c–3d**: Prior-averaged adversarial excess risk, exact cone threshold $\|\mathcal{O} P_0 v\|_2 > L_{\mathrm{new}} B_{\mathrm{mis}}^2$, KKT certified excess risk $-w_*^\top M_{\mathrm{BA}} w_*$, pointwise-ball impossibility, residual gate $\theta_*$-invariance & in-span blind spot | `prior_adversarial_cone_kkt_and_residual_gate` | Suite C3–C4: Bidirectional `CTTC_X310` $\leftrightarrow$ `PLUTO_850` transfer under unmodeled IQ skew, PA AM-AM/AM-PM nonlinearity, and `f708_snr10` spur; Laurent–Massart residual gate false-alarm/detection audit |
