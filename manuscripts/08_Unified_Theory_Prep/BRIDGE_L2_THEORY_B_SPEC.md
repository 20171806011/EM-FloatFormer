# `R304-L2 ↔ Theory B` Duality Bridge Specification (`BRIDGE_L2_THEORY_B_SPEC.md`)

> **Deliverable Scope**: Milestone `P0-2` (`SPEC.md` §0, §1.2, §2.2, §3.2).
> **Grounded Sources (Read-Only)**:
> - `UNIFIED_MASTER_OBJECT_AND_GLOSSARY.md` (`P0-1`, Master Object $\mathcal{I} = (\mathcal{X}, G, \mathcal{W}, \mathcal{R}, \mathcal{C}, \mathcal{Q})$)
> - `THEORY_B_1780_DIGEST.md` (`P0-1`, Brief Blocks `A–BD`, Sections `§01–§1780`)
> - `R304_L2_Closure/closure_work/R304_L2_FINAL_CLOSURE.md` (`§0–§21`) and `ACCEPTANCE_MATRIX.md`
> **Canonical Notation Compliance**: Strictly adheres to the collision-resolved symbol inventory of `SPEC.md` §1.2 (all logarithms in `nat`).
> **Scope Guardrail**: Finite-state exact witnesses in `repro/verify_l2_b_duality_finite.py` certify finite-dimensional identities and inequalities only; they **do not** establish asymptotic or uncountable-alphabet generalizations (`"finite_exact_witness_only": true`, `"does_not_prove_asymptotics": true`).

---

## 1. Unified Change-of-Measure / Tilted KL Potential Formulation

Both **Pillar 2 (`R304-L2`: Binary Dual-Bank Archive Readability)** and **Pillar 3 (`Theory B-1780`: Sequential Adaptive vs. Greedy Information Querying)** instantiate the unified tuple $\mathcal{I} = (\mathcal{X}, G, \mathcal{W}, \mathcal{R}, \mathcal{C}, \mathcal{Q})$ under a common variational parent: **constrained optimization over an exponential-tilted Kullback–Leibler (KL) potential functional**.

### 1.1 The Parent Variational Functional

Let $(T, Z) \sim P_{T,Z}$ on a finite or measurable product space $\mathsf{T} \times \prod_{i=1}^N \mathsf{Z}_i$ (after conditioning on any frozen archive background $W_{\mathrm{bg}} = (R_{\mathrm{tape}}, M)$ in `R304-L2`, or root conditioning in `Theory B`). Let $Q_{\mathrm{ref}}$ denote the **factorized product reference law** matching single-coordinate/row structure:
$$Q_{\mathrm{ref}} = \begin{cases}
\mathrm{Ber}(a)^{\otimes n_{\mathrm{word}}} \text{ (marginal)} \;\big/\; \big\{Q_{b_{\mathrm{L2}}, I}(\cdot \mid W_{\mathrm{bg}}, V_{\mathrm{res}})\big\} \text{ (conditional)}, & \text{in `R304-L2`},\\[4pt]
p_{\mathrm{prior}} \otimes \prod_{i=1}^{n_{\mathrm{col}}} W_i^t, & \text{in `Theory B`}.
\end{cases}$$
For any adaptive query tree $\mathcal{T}_{\mathrm{adapt}} \in \mathcal{C}$ of worst-case depth $k_{\mathrm{read}}$ inducing transcript $Y_{\mathcal{T}}$ and measurable loss/gain observable $\mathcal{F}_{\mathcal{T}}$, the **Donsker–Varadhan / Gibbs Tilted KL Potential** at inverse-temperature tilt $\lambda > 0$ is:
$$\Psi_\lambda\big(P \,\|\, Q_{\mathrm{ref}};\, \mathcal{F}_{\mathcal{T}}\big) := D_{\mathrm{KL}}(P \,\|\, Q_{\mathrm{ref}}) + \ln \mathbb{E}_{Q_{\mathrm{ref}}}\!\big[e^{\lambda \mathcal{F}_{\mathcal{T}}}\big] - \lambda\,\mathbb{E}_P[\mathcal{F}_{\mathcal{T}}] \ge 0.$$
Rearranging yields the universal **change-of-measure variational envelope**:
$$\mathbb{E}_P[\mathcal{F}_{\mathcal{T}}] \le \frac{1}{\lambda}\, D_{\mathrm{KL}}(P \,\|\, Q_{\mathrm{ref}}) + \frac{1}{\lambda} \ln \mathbb{E}_{Q_{\mathrm{ref}}}\!\big[e^{\lambda \mathcal{F}_{\mathcal{T}}}\big]. \tag{DV}$$
Dual to exponential tilting, for binary/total-variation projection onto any measurable event $A$ or scalar Bernoulli marginals, Pinsker's inequality provides the quadratic control:
$$D_{\mathrm{KL}}(p \,\|\, q) \ge \frac{1}{2}\|p - q\|_1^2 = 2\,\mathrm{TV}(p,q)^2, \qquad D_{\mathrm{KL}}(\mathrm{Ber}(p) \,\|\, \mathrm{Ber}(q)) \ge 2(p - q)^2. \tag{PK}$$

---

### 1.2 Primal Projection: `R304-L2` (Minimum Read Budget Under Archive KL Slack)

In `R304-L2`, $\mathcal{X}$ consists of independent uniform banks $X^0, Y^0 \sim \mathrm{Unif}(\{0,1\}^{n_{\mathrm{word}}})^2$, encoder $M \in \mathcal{M}$ ($|\mathcal{M}| \le 2^{n_{\mathrm{word}}}$) with shared tape $R_{\mathrm{tape}}$ forming $W_{\mathrm{bg}} = (R_{\mathrm{tape}}, M)$, and zero-read XOR-centered residuals $(U_{\mathrm{res}}, V_{\mathrm{res}})$ having per-coordinate bias $\le 1/2$. Let:
- $h(x) := -x\ln x - (1-x)\ln(1-x)$ (`nat`);
- Unique crossover parameters $0 < b_{\mathrm{L2}} < d_{\mathrm{L2}} < a < 1/2$ solving $h(d_{\mathrm{L2}}) = \frac{1}{2}\ln 2$, $a = b_{\mathrm{L2}} + d_{\mathrm{L2}}$, $h(a) + h(b_{\mathrm{L2}}) = \ln 2$ ($a \simeq 0.17241$, $b_{\mathrm{L2}} \simeq 0.06238$);
- Entropy slopes $A := h'(a) = \ln\frac{1-a}{a}$, $B_{\mathrm{slope}} := h'(b_{\mathrm{L2}}) = \ln\frac{1-b_{\mathrm{L2}}}{b_{\mathrm{L2}}}$, $\Lambda_{\mathrm{L2}} := A + B_{\mathrm{slope}}$;
- Zero-read error $D_0$, full-read error $D_n$ (using full-side MAP centers $I = I(W_{\mathrm{bg}}, V_{\mathrm{res}})$ and $J = J(W_{\mathrm{bg}}, U_{\mathrm{res}})$), and $k_{\mathrm{read}}$-read error $D_k$;
- Archive slack $\varepsilon_{\mathrm{arch}} := \max(D_0 - a,\, D_n - b_{\mathrm{L2}})$, excess 1-read improvement gap $\eta_{\mathrm{L2}} := E_1^*(\varepsilon_{\mathrm{arch}}) - b_{\mathrm{L2}} - \tau_{\mathrm{L2}}$, and residual fiber entropy $\Delta H := H(U_{\mathrm{res}}, V_{\mathrm{res}} \mid W_{\mathrm{bg}}) - n_{\mathrm{word}}\ln 2 \ge 0$.

**Primal Optimization (`R304-L2`)**: Given $(\varepsilon_{\mathrm{arch}}, \tau_{\mathrm{L2}})$, minimize adaptive read depth $k_{\mathrm{read}} \in \mathbb{N}_{\ge 1}$ subject to post-read error $D_k - b_{\mathrm{L2}} \le \tau_{\mathrm{L2}}$ (asymptotic limit $L_k(\varepsilon_{\mathrm{arch}}) \le \tau_{\mathrm{L2}}$) and the **Exact 4-KL Archive Budget**:
$$\begin{aligned}
\Sigma_{\mathrm{KL}}^{(4)} &:= \mathbb{E}\Big[ D_{\mathrm{KL}}\big(P_{U_{\mathrm{res}}|W_{\mathrm{bg}}} \,\|\, \mathrm{Ber}(a)^{\otimes n_{\mathrm{word}}}\big) + D_{\mathrm{KL}}\big(P_{V_{\mathrm{res}}|W_{\mathrm{bg}}} \,\|\, \mathrm{Ber}(a)^{\otimes n_{\mathrm{word}}}\big) \\
&\qquad\quad + D_{\mathrm{KL}}\big(P_{U_{\mathrm{res}}|W_{\mathrm{bg}}, V_{\mathrm{res}}} \,\|\, Q_{b_{\mathrm{L2}}, I}\big) + D_{\mathrm{KL}}\big(P_{V_{\mathrm{res}}|W_{\mathrm{bg}}, U_{\mathrm{res}}} \,\|\, Q_{b_{\mathrm{L2}}, J}\big) \Big] \\
&= 2n_{\mathrm{word}}\big[ A(D_0 - a) + B_{\mathrm{slope}}(D_n - b_{\mathrm{L2}}) \big] - 2\Delta H \\
&\le 2n_{\mathrm{word}} \Lambda_{\mathrm{L2}} \varepsilon_{\mathrm{arch}} - 2\Delta H.
\end{aligned} \tag{4KL}$$
Note strictly the **inequality direction** $\le$ in the $\varepsilon_{\mathrm{arch}}$ bound (not $=$): equality holds if and only if both margins saturate ($D_0 - a = D_n - b_{\mathrm{L2}} = \varepsilon_{\mathrm{arch}}$).

---

### 1.3 Dual Projection: `Theory B-1780` (Maximizing Tree Discrepancy Under TC & Row-Ratio Caps)

In `Theory B-1780`, $\mathcal{X}$ has finite target $T \in [m]$ with strictly positive sorted prior $0 < q_{\min} = p_1 \le \dots \le p_m$, $n_{\mathrm{col}}$ discrete candidate columns $Z = (Z_1,\dots,Z_{n_{\mathrm{col}}})$, query depth budget $1 \le k_{\mathrm{read}} \le n_{\mathrm{col}}$ (each column read at most once per path), row-ratio cap $W_i^t(z_i) \le L_{\mathrm{rat}} W_i^u(z_i)$ with log-ratio $B_{\mathrm{log}} := \ln L_{\mathrm{rat}}$ (two-sided) or $W_i^t(z_i) \le e^{B_{\mathrm{log}}} \sum_u p_u W_i^u(z_i)$ (one-sided), and conditional total correlation slack:
$$\delta_0 := D_{\mathrm{KL}}(P_{T,Z} \,\|\, Q_{\mathrm{ref}}) \le \delta < \infty, \qquad Q_{\mathrm{ref}} = p_{\mathrm{prior}} \otimes \prod_{i=1}^{n_{\mathrm{col}}} W_i^t.$$

**Dual Optimization (`Theory B-1780`)**: Given $(p_{\mathrm{prior}}, n_{\mathrm{col}}, k_{\mathrm{read}}, B_{\mathrm{log}}, \alpha, \delta)$, evaluate the worst-case adaptive vs. adversarial-tie greedy mutual-information discrepancy:
$$E_\alpha(\delta) := \sup_{\delta_0 \le \delta} \big(\alpha O_{\mathrm{opt}} - G_{\mathrm{greedy}}\big)_+, \qquad b_{\mathrm{lin}}(\alpha) := \sup_{\delta_0 > 0} \frac{(\alpha O_{\mathrm{opt}} - G_{\mathrm{greedy}})_+}{\delta_0}, \qquad R_{\mathrm{greedy}} := \inf_{\delta_0 = 0,\, O_{\mathrm{opt}} > 0} \frac{G_{\mathrm{greedy}}}{O_{\mathrm{opt}}}.$$
At the dual level, an adversary allocates $\delta_0$ across coordinate-wise dependencies and tree-selection couplings to maximize $\alpha O_{\mathrm{opt}} - G_{\mathrm{greedy}}$, subject to row-ratio cap $B_{\mathrm{log}}$ and chain-rule decomposition of $\delta_0$ along the adaptive query path (`Theory B` §14, §45).

---

## 2. Exact Structural Correspondences (`SPEC.md` §1.2 Canonical Map)

The two pillars align along four structural axes under $\mathcal{I} = (\mathcal{X}, G, \mathcal{W}, \mathcal{R}, \mathcal{C}, \mathcal{Q})$:

| Structural Axis | `R304-L2` (Primal) | `Theory B-1780` (Dual) | Unified Tilted-KL Mechanism |
|---|---|---|---|
| **1. Dependence / Archive Slack** | Normalized archive KL slack $n_{\mathrm{word}}\Lambda_{\mathrm{L2}}\varepsilon_{\mathrm{arch}}$ (exact accounting $2n_{\mathrm{word}}[A(D_0-a)+B_{\mathrm{slope}}(D_n-b_{\mathrm{L2}})] - 2\Delta H$) | Post-target conditional total correlation $\delta_0 = D_{\mathrm{KL}}(P_{T,Z} \,\|\, Q_{\mathrm{ref}})$ (chain-rule residual $C(h), R(h)$ in §02, §14) | Total KL budget $D_{\mathrm{KL}}(P \,\|\, Q_{\mathrm{ref}})$ gating deviation from product reference laws; non-reusable across disjoint coordinate projections (`R304` §0.3 superadditivity $\leftrightarrow$ `Theory B` §02, §14 $C(h) = \mathbb{E}[C(h+i)\mid h] + \sum_{l\neq i}I(Z_i;Z_l|T,h)$) |
| **2. Log-Odds / Row-Ratio Cap** | Full-read crossover log-odds $B_{\mathrm{slope}} = h'(b_{\mathrm{L2}}) = \ln\frac{1-b_{\mathrm{L2}}}{b_{\mathrm{L2}}}$ (and $A = \ln\frac{1-a}{a}$, $\Delta_\ell = \ell_u - \ell_v$, exponential-moment parameter $\lambda$ in `E4`) | Channel log-ratio bound $B_{\mathrm{log}} = \ln L_{\mathrm{rat}}$ ($W_i^t \le e^{B_{\mathrm{log}}} W_i^u$), bounding Rényi tilt $d_{it} = D_{1+\eta}(W_i^t \,\|\, m_i) \le 3\min(B_{\mathrm{log}}^2, B_{\mathrm{log}})$ (§14) | Uniform log-likelihood ratio bound locking all conditional log-densities away from $\{0, \infty\}$, enabling Donsker–Varadhan exponential moment control (`DV`) and Rényi/$\chi^2$ comparison |
| **3. Local Calibration & Contraction** | Single-coordinate rigidity `(S1)–(S3)` (`R304` §2 S0–S8): $G_{\mathrm{rig}} = U_0 + H\langle f\rangle - \langle T f\rangle \ge -o(1)$ via hyperlimit projections $P_Z$, noisy channel contraction $R_{\mathrm{contr}} = 1 - b_{\mathrm{L2}}(1-b_{\mathrm{L2}})/(a(1-a))$, and Poisson coin score $\Gamma_{ij}$ | Small-information greedy contraction (`Theory B` §45–61, §165–179): selection-cost Lemma 17 ($\alpha O_{\mathrm{opt}} - b\delta_0 \le \sum_i(\alpha U_i^+ - b D_i)$), Lemma 18 ($G_{\mathrm{greedy}} \ge S - k_{\mathrm{read}}\Gamma(A, q_{\min})$), and array variation $b_2(\alpha)$ / $b_{\mathrm{small}}(\alpha)$ | Second-order / Pinsker variance contraction: when total divergence from product reference is $o(m)$ or $A \to 0$, greedy single-coordinate projections capture the linear variance fraction up to an $o(1)$ / $O(\Gamma)$ redundancy term |
| **4. Critical Regime Breakdown** | Critical read envelope $K^*(\varepsilon_{\mathrm{arch}}, \tau_{\mathrm{L2}}) \asymp \mathcal{U}_{\mathrm{L2}}$ (`T2.1a`, `T2.2b` under per-word per-column multiplicity $\le C_0 k_{\mathrm{read}}$): $\mathcal{U}_{\mathrm{L2}} = H_{\mathrm{crit}}\big(1 + \ln_+(H_{\mathrm{crit}}/L_{\mathrm{log,L2}})\big) + \frac{\eta_{\mathrm{L2}}}{\varepsilon_{\mathrm{arch}}}\ln(1/\varepsilon_{\mathrm{arch}})$, $H_{\mathrm{crit}} = \varepsilon_{\mathrm{arch}}^{-1/2}$ | Sharp critical multiplier $R_c$ breakdown (`Theory B` §36–44, §62–64, §152–157, Brief `C`): finite $b_{\mathrm{lin}}(\alpha)$ exists iff $0 \le \alpha < R_c$; at $\alpha = R_c$, $b_{\mathrm{lin}}(\alpha) \ge c'/(R_c - \alpha)$ and $E_{R_c}(\delta) \ge c\sqrt{\delta}$ | Phase transition from linear-slack dominance ($O(\varepsilon_{\mathrm{arch}}^{-1}\ln(1/\varepsilon_{\mathrm{arch}}))$ / $b_{\mathrm{lin}}(\alpha)\delta_0$) to $\sqrt{\text{slack}}$ singular scaling ($H_{\mathrm{crit}} = \varepsilon_{\mathrm{arch}}^{-1/2}$ / $E_{R_c}(\delta) \ge c\sqrt{\delta}$) where first-order adaptive-vs-greedy derivatives vanish (`§152–155`) |

---

## 3. Strictly Partitioned Bridge Status: `PROVED` vs. `OPEN_FRONTIER`

Following `SPEC.md` §0.1(4) and §3.2, every claim is explicitly partitioned into proved mathematical bridge lemmas versus unresolved duality conjectures.

### 3.1 `PROVED` Bridge Lemmas (`WRITTEN_PROOF_PLUS_CPU_CERT` / Finite Exact Verified)

1. **Bridge Lemma B1 (Exact 4-KL Accounting Identity & Max-Slack Inequality — `R304-L2` §0.1, `E3`)**:
   For every finite word length $n_{\mathrm{word}} \ge 1$, every archive encoder $M$ with $|\mathcal{M}| \le 2^{n_{\mathrm{word}}}$ and shared tape $R_{\mathrm{tape}}$, letting $(U_{\mathrm{res}}, V_{\mathrm{res}})$ be the zero-read-centered residuals:
   $$\Sigma_{\mathrm{KL}}^{(4)} = 2n_{\mathrm{word}}\big[A(D_0 - a) + B_{\mathrm{slope}}(D_n - b_{\mathrm{L2}})\big] - 2\Delta H \le 2n_{\mathrm{word}}\Lambda_{\mathrm{L2}}\varepsilon_{\mathrm{arch}} - 2\Delta H,$$
   with $\Delta H = H(U_{\mathrm{res}}, V_{\mathrm{res}} \mid W_{\mathrm{bg}}) - n_{\mathrm{word}}\ln 2 \ge 0$. Equality in the upper bound holds iff $D_0 - a = D_n - b_{\mathrm{L2}}$. *(Also Lean 4 target `l2_four_kl_slack_identity` / `l2_four_kl_slack_le_max` in `P1-3`.)*

2. **Bridge Lemma B2 (Donsker–Varadhan Tilted Potential & Pinsker Coordinate Drift)**:
   For any discrete or measurable joint law $P$ and product reference $Q_{\mathrm{ref}}$, and any bounded measurable observable $\mathcal{F}$ and tilt $\lambda > 0$:
   $$\mathbb{E}_P[\mathcal{F}] \le \frac{1}{\lambda}D_{\mathrm{KL}}(P \,\|\, Q_{\mathrm{ref}}) + \frac{1}{\lambda}\ln \mathbb{E}_{Q_{\mathrm{ref}}}\!\big[e^{\lambda \mathcal{F}}\big],$$
   with equality at the tilted Gibbs law $P^* \propto Q_{\mathrm{ref}} e^{\lambda \mathcal{F}}$. Combined with `PK` and KL chain-rule superadditivity over disjoint coordinates (`R304` §0.3; `Theory B` §02, §14), total coordinate-wise TV drift is bounded by:
   $$\sum_{i=1}^{N} 2\,\mathbb{E}\big[\mathrm{TV}(P_{Z_i | W_{\mathrm{bg}}}, Q_{\mathrm{ref}, i})^2\big] \le \sum_{i=1}^N \mathbb{E}\big[D_{\mathrm{KL}}(P_{Z_i | W_{\mathrm{bg}}} \,\|\, Q_{\mathrm{ref}, i})\big] \le D_{\mathrm{KL}}(P \,\|\, Q_{\mathrm{ref}}),$$
   which in `R304-L2` caps per-coordinate marginal/conditional KL drift by $\Sigma_{\mathrm{KL}}^{(4)} \le 2n_{\mathrm{word}}\Lambda_{\mathrm{L2}}\varepsilon_{\mathrm{arch}} - 2\Delta H$, and in `Theory B` caps conditional redundancy $\sum_i (D_i + C_i^+ + C_i^-) = \delta_0$.

3. **Bridge Lemma B3 (Universal Sequential Information Lower Bound & Tightness — `Theory B` Theorem 1, §02, §11)**:
   For all $1 \le k_{\mathrm{read}} \le n_{\mathrm{col}}$ and all discrete joint distributions $P_{T,Z}$ on $[m] \times \prod_i \mathsf{Z}_i$:
   $$G_{\mathrm{greedy}} \ge \frac{k_{\mathrm{read}}}{n_{\mathrm{col}}}\big(F_{\mathrm{full}} - \delta_0\big) \ge \frac{k_{\mathrm{read}}}{n_{\mathrm{col}}}\big(O_{\mathrm{opt}} - \delta_0\big), \qquad F_{\mathrm{full}} = I(T; Z_{[n_{\mathrm{col}}]}).$$
   Equality holds identically at the boundary degenerations $k_{\mathrm{read}} = 1$ and $k_{\mathrm{read}} = n_{\mathrm{col}}$ ($G_{\mathrm{greedy}} = O_{\mathrm{opt}}$), on the zero-gain XOR parity mask ($O_{\mathrm{opt}} = \delta_0 > 0, G_{\mathrm{greedy}} = 0$), and on the exact 128-atom $n_{\mathrm{col}}=3, k_{\mathrm{read}}=2$ table of `Theory B` §11 ($O_{\mathrm{opt}} = \frac{7}{2}\ln 2$, $\delta_0 = \frac{1}{2}\ln 2$, $G_{\mathrm{greedy}} = 2\ln 2 = \frac{2}{3}(O_{\mathrm{opt}} - \delta_0)$).

4. **Bridge Lemma B4 (Single-Coordinate Rigidity vs. Scoped Small-Information Contraction)**:
   - On the `R304-L2` side (`T1.1b`, `T1.1c`, `§2 S0–S8`): `(S1)–(S2)` implies $G_{\mathrm{rig}} \ge -o(1)$ and deterministic $10^{14} G_+$ recovery bounds.
   - On the `Theory B` side (`§45–61`, `§152–157`, `§471–487`, `§1296–1325`): under fixed positive $p_{\mathrm{prior}}$ and $1 < L_{\mathrm{rat}} < \infty$, finite $b_{\mathrm{lin}}(\alpha)$ exists **iff** $0 \le \alpha < R_c$, at $\alpha = R_c$ one has $E_{R_c}(\delta) \ge c\sqrt{\delta}$, and zero-dependence discretization $R_{\mathrm{greedy}} = R_c$ holds for $k_{\mathrm{read}} \le 3$, $m = 2$, and $(m = 3, k_{\mathrm{read}} = 4)$.
   - Under `R304-L2` per-word column multiplicity $\le C_0 k_{\mathrm{read}}$ (`T2.2b`, `§12–15`), $K^*_{\mathrm{col}}(\varepsilon_{\mathrm{arch}}, \tau_{\mathrm{L2}}) \asymp_{C_0} \mathcal{U}_{\mathrm{L2}}$ matches the general upper envelope across the full critical band.

---

### 3.2 `OPEN_FRONTIER` Duality Conjectures (Strictly Unproved Beyond Scoped Regimes)

| Open Conjecture ID | Cross-Pillar Statement | Exact Scoped Gap / Obstruction | Source Anchor |
|---|---|---|---|
| **`CONJ-DUAL-1`** | **Unrestricted Multi-Read Tree Matching (`R304` `T2.1b/T2.2c` ↔ `Theory B` `TB-OPEN-1`)**: Does removing the per-word multiplicity cap $\le C_0 k_{\mathrm{read}}$ in `R304-L2` preserve $K^* \asymp \mathcal{U}_{\mathrm{L2}}$ across the critical midband, and does $R_{\mathrm{greedy}} = R_c$ hold for discrete tables with $m \ge 4, k_{\mathrm{read}} \ge 4$ or $m = 3, k_{\mathrm{read}} \ge 5$? | `R304` `T2.1b/T2.2c` remains open in the intermediate critical band without pairing or column-use caps; `Theory B` `TB-OPEN-1` shows cyclic tie-breaking/sheet counterexamples (`§600–605`, `§1013–1021`, `§1098–1105`) rule out known proof strategies beyond $k_{\mathrm{read}} \le 3$, $m=2$, and $(m=3, k_{\mathrm{read}}=4)$. | `ACCEPTANCE_MATRIX.md` `T2.1b`, `T2.2c`; `THEORY_B_1780_DIGEST.md` `TB-OPEN-1` |
| **`CONJ-DUAL-2`** | **Sharp Leading-Term & Critical Exponent Transfer (`R304` `T1.2b` ↔ `Theory B` `TB-OPEN-5/6`)**: What is the exact unrestricted-tree leading constant in $\mathfrak{R}(K^*) \in [.00005784, 1]$ (`T1.2b`), and what is the tight power exponent of $E_{R_c}(\delta)$ for $k_{\mathrm{read}} \ge 3$ (`TB-OPEN-5`)? | For $k_{\mathrm{read}}=2$, $E_{R_c}(\delta) = \Theta(\sqrt{\delta})$ matches `R304` $H_{\mathrm{crit}} = \varepsilon_{\mathrm{arch}}^{-1/2}$; for $k_{\mathrm{read}}=3$, only $c\sqrt{\delta} \le E_{R_c}(\delta) \le C\delta^{1/4}$ (`§784–791`) is proved, while $k_{\mathrm{read}} \ge 4$ upper powers and unrestricted $D_4$ (`TB-OPEN-2`) remain open. | `ACCEPTANCE_MATRIX.md` `T1.2b`; `THEORY_B_1780_DIGEST.md` `TB-OPEN-2`, `TB-OPEN-5` |
| **`CONJ-DUAL-3`** | **Finite-Budget / Extra-Column Threshold Transfer (`Theory B` `TB-OPEN-3/4`)**: For $n_{\mathrm{col}} = k_{\mathrm{read}} + 1$, where does $b_2(\alpha; k+1, k) = b_0$ transition inside $5 \le k_{\mathrm{read}} \le 45$, and does $D_k = \Gamma_k$ hold identically for $k_{\mathrm{read}} \ge 4$? | Proved strictly $< b_0$ for $k_{\mathrm{read}} \in \{3, 4\}$ (`§361–371`), proved $= b_0$ for $k_{\mathrm{read}} \ge 46$ (`Thm 370`), and asymptotic $Z_k = 2k_{\mathrm{read}}^{-5/2} + \frac{12\sqrt{2}-1}{16}k_{\mathrm{read}}^{-3} + o(k_{\mathrm{read}}^{-3})$ proved (`Thm 201`), leaving $5 \le k_{\mathrm{read}} \le 45$ open. | `THEORY_B_1780_DIGEST.md` `TB-OPEN-3`, `TB-OPEN-4` |
| **`CONJ-DUAL-4`** | **Finite-Length Residual Convergence vs. Oscillation (`R304` `T3.2b`)**: Does $R_n := n_{\mathrm{word}}\Lambda_{\mathrm{L2}}\inf_M g_n - \ln n_{\mathrm{word}} \in [-2.156, -1.4963138306]$ converge as $n_{\mathrm{word}} \to \infty$ or oscillate asymptotically? | All-length bounds $-9 \le R_n \le 2.7$ (`T3.2a`) and asymptotic bounds `FK` are proved, but limit vs. oscillation (`T3.2b`) is explicitly open. | `ACCEPTANCE_MATRIX.md` `T3.2b`; `R304_L2_FINAL_CLOSURE.md` §16–18 |

---

## 4. Boundary Degenerations & Exact Finite Witness Scope

All five canonical boundary degenerations are explicitly checked by `repro/verify_l2_b_duality_finite.py` and recorded in `repro/l2_b_duality_cert.json`:
1. **$k_{\mathrm{read}} = 1$**: Adaptive and greedy trees collapse to a single maximizing column ($G_{\mathrm{greedy}} = O_{\mathrm{opt}}$, ratio $1$).
2. **$k_{\mathrm{read}} = n_{\mathrm{col}}$**: Every column is read along every path ($G_{\mathrm{greedy}} = O_{\mathrm{opt}} = F_{\mathrm{full}}$, zero adaptive gap).
3. **$\delta_0 = 0$**: Conditional independence given $T$ ($P_{T,Z} = Q_{\mathrm{ref}}$); $G_{\mathrm{greedy}} \ge \frac{k_{\mathrm{read}}}{n_{\mathrm{col}}} O_{\mathrm{opt}}$ strictly tightens under fixed finite $L_{\mathrm{rat}}$ (`Theorem 2`, §05).
4. **$\delta_0 \ge H(p_{\mathrm{prior}})$**: Full target entropy is saturable via multi-column XOR parity masks (`Theorem 3`, §06–07), saturating $E_\alpha(\delta) = \alpha \min(\delta, H(p_{\mathrm{prior}})) = \alpha H(p_{\mathrm{prior}})$.
5. **$\eta_{\mathrm{L2}} \le 0$**: In `R304-L2`, whenever $\tau_{\mathrm{L2}} \ge E_1^*(\varepsilon_{\mathrm{arch}}) - b_{\mathrm{L2}}$, one-read recovery suffices immediately ($K^*(\varepsilon_{\mathrm{arch}}, \tau_{\mathrm{L2}}) = 1$).
