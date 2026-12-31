# EM-FloatFormer Unified Master Object, Collision-Resolved Glossary & Cross-Pillar Theorem DAG (`UNIFIED_MASTER_OBJECT_AND_GLOSSARY.md`)

> **Deliverable Scope**: Milestone `P0-1` (`SPEC.md` §1, §2.2, §3.1).
> **Verified Ground-Truth Provenance**:
> - **Pillar 1**: `EM-FloatFormer` `origin/main` (`333b60a777cb24769235c75572b503e2bae8fa7c`: `papers/lv5-dec13/01..05.md`, `research/uncut_iq_discovery/THEORY.md`, `research/stage8_math_optimal/theory/{M1..M9}`), `origin/research/universal-math-toolkit` (`9e48fc2b7c95837bbd35fd7396503068f3213fe2`), `origin/research/u1-shared-evidence-routing` (`296a3a54b2e646453a1802708ed951feca926f75`) & local `research/u1_shared_evidence/`, `origin/research/agy1-uncut-iq-async-discovery` (`3b43e7d46a92cad49659cb1dd7f275ad02b5db10`), plus `gh api` `research/dec27-completed-math-results` (tree `6d16c16ed44dd0d370e15e6b01f50013b9d626d7`: `g01..g08`).
> - **Pillar 2**: `R304_L2_Closure/closure_work/` (`R304_L2_FINAL_CLOSURE.md`, `ACCEPTANCE_MATRIX.md`, `stages/{finite_audit_kernel,constant_audit_screened,constant_audit_list}.md`), plus `gh api` `research/theory-a-minimum-memory` (tree `55aa37bb23cc89b21564b813efc8e8e6d6e1a251`), `research/dec27-completed-math-results` (`theory-a/EMFA_{E,J,M,U}.typ`), and `research/dec26-finite-resource-results` (tree `98b0ef70d2dda70592dccd243d0cd8d4d02cda92`: `A72_D4`, `papers/finite_continuum_memory`). *(Note: `r304-l-review-84/README.md` returned HTTP 404 via `gh api` — `r304-l-review-84` lists `R304-L-84-audit.pdf`, `R304L-84.pdf`, `R304L_84_blind_review.md` directly without a subfolder `README.md`.)*
> - **Pillar 3**: `EMFF_Unified_Prep/theory_b_1780/EM-FloatFormer-B-Checkpoint-1780/` (`THEORY_B_1780_DIGEST.md`) + `gh api` `research/dec26-finite-resource-results` (`research/b73-finite-information-diagnostic/README-zh.md`).
> - **Pillar 4**: `<archive>/m01_audit\manuscript.md` (§1–§11, Theorems 1–12; `s17` commit `bbc76e3813a24840b9821c59cb8047cb85652575`) + `gh api` `research/dec27-emff-studies` (tree `e9feec40f77ec5b5e87649b667af95a0f80998fa`: `inverse/`).

---

## 1. Formal Master Object $\mathcal{I} = (\mathcal{X}, G, \mathcal{W}, \mathcal{R}, \mathcal{C}, \mathcal{Q})$

Every mathematical pillar and executable verification module in EM-FloatFormer specializes a single 6-tuple interaction system:
$$\mathcal{I} = (\mathcal{X},\; G,\; \mathcal{W},\; \mathcal{R},\; \mathcal{C},\; \mathcal{Q})$$

### 1.1 Component Definitions
1. **$\mathcal{X} = (\mathsf{X}, \mathcal{F}_{\mathsf{X}}, \mu_X, T_{\mathrm{lat}})$ — Latent Physical State & Source Space**:
   - Measurable state space $(\mathsf{X}, \mathcal{F}_{\mathsf{X}})$ equipped with source law $\mu_X \in \mathcal{P}(\mathsf{X})$ and latent target map $T_{\mathrm{lat}} : \mathsf{X} \to \mathsf{T}$ (discrete $[m]$ with strictly positive prior $p_{\mathrm{prior}} = (p_1,\dots,p_m)$ or continuous latent phase/symbol/channel configuration).
2. **$G = (G_{\mathrm{sym}}, \cdot, \rho, \mu_G)$ — Symmetry / Gauge Group & Equivariant Action**:
   - Compact/discrete group $G_{\mathrm{sym}}$ acting measurably on state and observation spaces via $(g, x) \mapsto g \cdot x$ and $(g, z) \mapsto g \cdot z$, inducing quotient orbits $\mathsf{X}/G_{\mathrm{sym}}$ and readout representation $\rho(g)$.
   - **Equivariance / Invariance Law**:
     - Covariant tasks: $\psi(g \cdot z) = \rho(g)\psi(z)$.
     - Nuisance-blind tasks (unknown global carrier phase $\Theta \in U(1)$ or unidentifiable drift $\omega$): $\psi(g \cdot z) = \psi(z)$ (factoring uniquely through the quotient $\mathsf{Z}/G_{\mathrm{sym}}$).
3. **$\mathcal{W} = (\{W_e\}_{e \in E}, Q_{\mathrm{ref}}, \delta_0, L_{\mathrm{rat}})$ — Observation Channels & Hardware Impairments**:
   - Family of Markov observation kernels $W_e : \mathsf{X} \to \mathcal{P}(\mathsf{Z}_e)$ indexed by channel/environment $e \in E$ (SNR, CFO $\omega$, phase diffusion $\sigma_\phi$, AGC gain, I/Q imbalance, binary flip rate $b_{\mathrm{flip}}$, or discrete column distributions $W_i^t$).
   - Product reference channel $Q_{\mathrm{ref}} = p_{\mathrm{prior}} \otimes \prod_{i=1}^{n_{\mathrm{col}}} W_i^t$ with conditional total-correlation slack $\delta_0 = D_{\mathrm{KL}}(P_{T,Z} \,\|\, Q_{\mathrm{ref}})$ and row-ratio cap $W_i^t \le L_{\mathrm{rat}} W_i^u$ ($B_{\mathrm{log}} = \ln L_{\mathrm{rat}}$).
4. **$\mathcal{R} = (\mathrm{Enc}, \mathrm{Dec}_0, \mathcal{M}, R_{\mathrm{tape}}, \mathsf{m}_{\mathrm{gate}})$ — Bounded Archive / Memory & Gating Operator**:
   - Capacity-bounded encoder $\mathrm{Enc} : \mathsf{X} \times \mathsf{R}_{\mathrm{tape}} \to \mathcal{M}$ ($|\mathcal{M}| \le 2^{n_{\mathrm{word}}}$ or $b_{\mathrm{bits}}$ bits, or Stiefel/LoRA subspace), shared public randomness $R_{\mathrm{tape}}$ forming background $W_{\mathrm{bg}} = (R_{\mathrm{tape}}, M)$, zero-read baseline error $D_0$, and finite-history archive slack $\varepsilon_{\mathrm{arch}}$.
   - For hybrid LLM hosts (`Qwen3.5-4B-EM` / `GatedDeltaNet`): prefix hard gate $\mathsf{m}_{\mathrm{gate}} \in \{0, 1\}$ enforcing exact pure-text bypass ($\mathrm{KL}_{\mathrm{NL}} = 0$, `byte_equal = true`) and transport-key dissipation $W_{a:b} = I - P_{a:b}P_{a:b}^\top$ (`QuadraticFlux`).
5. **$\mathcal{C} = (\mathcal{T}_{\mathrm{adapt}}, k_{\mathrm{read}}, c_{\mathrm{cost}}, \tau_{\mathrm{stop}})$ — Adaptive Query Tree, Cost & Stopping Rule**:
   - Adaptive causal query tree $\mathcal{T}_{\mathrm{adapt}}$ querying at most $k_{\mathrm{read}}$ coordinates/samples/experiments (without cross-target caching in `R304-L2`; column-multiplicity cap $C_0 k_{\mathrm{read}}$ in `W`-regime), or sequential stopping rule $\tau_{\mathrm{stop}}$ with experiment costs $c_e > 0$ up to confidence error $\delta_{\mathrm{err}}$.
   - Tracks $D_k$ (min $k$-read bit error), $D_n$ (full-bank error), $K^*(\varepsilon_{\mathrm{arch}}, \tau_{\mathrm{L2}})$, adaptive vs. greedy mutual information $(O_{\mathrm{opt}}, G_{\mathrm{greedy}})$, and sequential LLR cost $\mathbb{E}_i[K_{\mathrm{cost}}]$.
6. **$\mathcal{Q} = (\mathcal{Y}_{\mathrm{req}}, \ell_{\mathrm{loss}}, \mathcal{V}_{\mathrm{compat}}, \mathcal{K}_{\mathrm{safe}})$ — Post-Hoc Queries, Compatible Models & Safe Editing Cone**:
   - Post-hoc query space $\mathcal{Y}_{\mathrm{req}}$ evaluated under loss $\ell_{\mathrm{loss}}$ (log-loss, bit error, cosine/MSE, or normalized shortfall $\ell_F(u; y) = \sup_{e,j}|F_{ej}(u) - b_{\mathrm{tgt},ej}|/t_{ej}$).
   - Compatible model set $\mathcal{V}(D)$ given finite records $D$, minimax triad $(v_-, v_*, v_+)$, and one-sided non-regression cone $\mathcal{K}_{\mathrm{safe}} = \{\delta F : (\delta F)_{\mathrm{prot}} \ge -\tau_{\mathrm{reg}}\mathbf{1} \text{ or } (\delta F)_{\mathrm{NL}} = 0\}$.

### 1.2 Explicit Four-Pillar Specialization Matrix

| Tuple Slot | Pillar 1 (`U(1)` / Host / Uncut IQ) | Pillar 2 (`R304-L2` / `Theory A` / `A72`) | Pillar 3 (`Theory B-1780` / `B73`) | Pillar 4 (`M01` Safe Inverse Editing / `G01–G08`) |
|---|---|---|---|---|
| **$\mathcal{X}$** | Uncut complex baseband stream $Y \in \mathbb{C}^{T_{\mathrm{raw}}}$; pilot $p \in \mathbb{C}^{L_{\mathrm{pre}}}$ ($|p[\ell]|=1$); hidden phase $\Theta \in S^1$, payload $\Phi_j \in S^1$ (Model A) or $S_j \in \{\pm 1\}$ (Model B); LLM token/RF prompt state | Independent uniform dual banks $X^0, Y^0 \sim \mathrm{Unif}(\{0,1\}^{n_{\mathrm{word}}})^2$, residuals $(U_{\mathrm{res}}, V_{\mathrm{res}})$; `EMFA`: length-$n$ inputs $x^n \in \mathcal{X}^n$ & finite risk table $c(x,q,a)$ | Discrete target $T \in [m]$ with sorted prior $0 < p_1 \le \dots \le p_m$; `B73`: conditional prior $(15,2,3)/20$ across worlds $I, H, R$ | Multi-channel distribution family $e \in E$ (SNR $s_j$, drift $\omega_j$, phase diffusion $\sigma_j$); edit parameterization $\theta = \theta_0 + S u_{\mathrm{act}}$, $u_{\mathrm{act}} \in U_{\mathrm{act}} \subset \mathbb{R}^{p_{\mathrm{dim}}}$ |
| **$G$** | Continuous $U(1) \cong SO(2)$ global phase rotation, cyclic subgroups $C_M \le U(1)$, non-abelian reflection/sweep shifts (`ArchitectureGate`), coset harmonic shifts (`QuotientHarmonicSieve`) | Library symmetry ($U \leftrightarrow V$ dual directions), permutation/fiber equivalence under archive background $W_{\mathrm{bg}}$, `A72` 4-symbol discrete symmetries | Coordinate-wise measure/row-ratio symmetries, translation-orbit graph shifts (`§1001–1022`), $k_{\mathrm{read}}=4$ continuous rotation groups (`§1145–1155`, Thm 264) | Joint drift-symbol orbit action $(\omega, U_2) \mapsto (\omega + k_{\mathrm{orb}}\pi/4, U_2 - k_{\mathrm{orb}} \bmod 4)$ (Thm 7, §7.1); $G_{\mathrm{nuisance}}$-equivariant subspace $V = \mathrm{Im}(M)$ vs. invariant quartet obstruction $V^\perp$ (Thm 11, §9.9) |
| **$\mathcal{W}$** | Circular AWGN $\mathcal{CN}(0,1)$, unknown CFO $\omega \in [-\Omega_{\max}, \Omega_{\max}]$, timing $\tau_0$, AGC & I/Q imbalance $z \mapsto z + ig\bar{z}$ (`M9`); host key-transport dissipation $W_{a:b}$ | Symmetric crossover $b_{\mathrm{L2}} \simeq 0.06238$, marginal $a \simeq 0.17241$ ($h(a)+h(b_{\mathrm{L2}})=\ln 2$); `EMFA` metric/discrete observation channels $q_h(o)$ | Column kernels $W_i^t(z_i)$, product reference $Q_{\mathrm{ref}}$, total correlation $\delta_0 = D_{\mathrm{KL}}(P_{T,Z} \,\|\, Q_{\mathrm{ref}})$, two-sided/one-sided ratio cap $L_{\mathrm{rat}} = e^{B_{\mathrm{log}}}$ | Physical 8 dB QPSK generative channel (`s17`, $\sigma_\phi = 0.10$, 3 samples/window) + paired waveform correlation across 4 correction angles $\alpha = (-0.2, 0.4, 0.5, 1.0)$ (§9.10) |
| **$\mathcal{R}$** | $b_{\mathrm{bits}}$-bit cache $\mathrm{Enc}: Z \to [2^{b_{\mathrm{bits}}}]$ (`U1Routing`, `FiniteEnvelope`); LLM prefix hard-gate $\mathsf{m}_{\mathrm{gate}} \in \{0,1\}$ (`byte_equal=true` on pure text); two-stage coarse FFT + fine coherent buffer | Joint index $M \in \mathcal{M}$ ($|\mathcal{M}| \le 2^{n_{\mathrm{word}}}$), shared random tape $R_{\mathrm{tape}}$, background $W_{\mathrm{bg}}=(R_{\mathrm{tape}},M)$, archive slack $\varepsilon_{\mathrm{arch}} = \max(D_0-a, D_n-b_{\mathrm{L2}})$; `EMFA` label count $K$ & fractional cover $T$ | Conditioned root archive (`§01`: "原有资料...均视为给定"); `B73`: frozen label $w$ conditioning prior & histories | Frozen `s17` two 4-bit caches $c = 4j_1 + j_2$ (§8.1, §9.7), or raw first-two-window $(X,Y,r)$ sufficient statistics + 3-threshold $U \in [0,1)$ readout (§9.9–9.10) |
| **$\mathcal{C}$** | Two-stage async search (stage-1 segmented-coherent + stage-2 coherent CFO refinement); `lv5-02/03` destructive read & freshness calendar; sequential active probes (`M9` rank-1 $k$-probe) | Worst-case path depth $k_{\mathrm{read}}$ adaptive read tree (no cross-target cache), $K^*(\varepsilon_{\mathrm{arch}}, \tau_{\mathrm{L2}})$; `W`-regime per-word per-col multiplicity $\le C_0 k_{\mathrm{read}}$; `EMFA` delayed whole-string/causal query | Causal query tree $\mathcal{T}_{\mathrm{adapt}}$ up to $k_{\mathrm{read}}$ unique columns vs. greedy policy $G_{\mathrm{greedy}}$; costed Bellman stopping $v(h,r)$ (`§08`, `§97–104`) | Finite experimental budget: directional queries $p - s$ (Thm 4), scalar bisection $S \le (2^{n+2}-2)\tau$ (Thm 4A), noisy LLR stopping $(C_i+o(1))\log(1/\delta)$ (Thm 5), Gaussian slope test $n_{\min}$ (Thm 6), exact sample `121258` (Result 10) |
| **$\mathcal{Q}$** | Phase alignment $\mathbb{E}\cos(a-\Phi_J)$ (Model A), BER reduction (Model B), stream FA/MD ($\alpha_{\mathrm{FA}}, \beta_{\mathrm{MD}}$), host KL drift $\mathrm{KL}_{\mathrm{NL}} = 0$, safe revision (`lv5-05`) | Post-erasure single-bit recovery error $D_k \le b_{\mathrm{L2}} + \tau_{\mathrm{L2}}$; `EMFA` excess risk $\le D$; `A72` first/second/XOR bit queries with refusal penalty $7/16$ | Expected log-loss gain (`nat`) $O_{\mathrm{opt}}, G_{\mathrm{greedy}}$, worst ratio $R_{\mathrm{greedy}}, R_c$, linear slope $b_{\mathrm{lin}}(\alpha)$, absolute error $E_\alpha(\delta)$, net value $v(h,r)$ | Post-edit gain $b_{\mathrm{tgt}} = B_{\mathrm{req}} y_{\mathrm{req}}$ under $\ell_F(u;y) \le \tau_{\mathrm{M01}}$, minimax values $(v_-, v_*, v_+)$, and non-regression cone $\mathcal{K}_{\mathrm{safe}}$ protecting Q3 top-1 & held-out channel performance |

---

## 2. Mandatory Collision-Resolution Symbol Inventory (`SPEC.md` §1.2)

All 15 overloaded base letters across Pillars 1–4 are mapped below to unique canonical identifiers. Downstream documents and code (`P0-2`, `P1-3`, `P1-4`, `P2-5`, `P2-6`) **MUST** use the disambiguated canonical column whenever ambiguity could arise.

| Base Letter | Pillar 1 (`U(1)` / Host) | Pillar 2 (`R304-L2` / `EMFA`) | Pillar 3 (`Theory B-1780`) | Pillar 4 (`M01` Inverse) | Mandatory Unified Canonical Symbol(s) & Quantifier Guard |
|---|---|---|---|---|---|
| $b$ | Cache bit budget $b$ | Full-read crossover root $b \simeq 0.06238$ ($h(a)+h(b)=\ln 2$) | Linear TC error coeff $b(\alpha)$ | Target gain vector $b = B y$ | **$b_{\mathrm{bits}}$** (cache budget), **$b_{\mathrm{L2}}$** (`R304` crossover $\simeq 0.06238$), **$b_{\mathrm{lin}}(\alpha)$** / **$b_{\mathrm{small}}(\alpha)$** / **$b_2(\alpha)$** (`Theory B` slopes), **$b_{\mathrm{tgt}}$** (`M01` target vector) |
| $p$ | Phase/symbol index or probability | Zero-read bias $p_i = \mathbb{E}[X_i \mid W]$, or $P = a + \varepsilon$ | Target prior $p = (p_1,\dots,p_m)$ | Parameter dim $p$, or simplex $p \in \Delta_4$ | **$p_{\mathrm{prior}}$** (`Theory B` vector), **$p_{\mathrm{bias}}$** (`R304`), **$p_{\mathrm{dim}}$** (`M01` $\dim U_{\mathrm{act}}$), **$p_{\mathrm{mix}} \in \Delta_K$** (`M01` §9.10) |
| $q$ | Query index $q$ | Conditional bias $Q = b + \varepsilon$ | Min prior atom $q = p_1$, or product law $Q$ | Target rank $q = \mathrm{rank}(B)$ | **$q_{\min}$** (`Theory B` min atom $p_* = p_1$), **$Q_{\mathrm{L2}}$** (`R304` $b_{\mathrm{L2}}+\varepsilon_{\mathrm{arch}}$), **$Q_{\mathrm{ref}}$** (`Theory B` product dist), **$q_{\mathrm{rank}}$** (`M01` rank of $B_{\mathrm{req}}$) |
| $\varepsilon$ | Normalized error tolerance | Archive slack $\varepsilon = g_n = \max(D_0-a, D_n-b)$ | — *(uses $\delta_0$ for TC slack, $z$ for grid tol)* | Prediction / measurement error $\epsilon$ | **$\varepsilon_{\mathrm{arch}}$** (`R304` archive slack), **$\varepsilon_{\mathrm{pred}}$** (`M01` / general prediction or measurement noise bound) |
| $\tau$ | Delay / window lag $\tau_j$ | Readout tolerance $\tau \ge 0$ in $K^*(\varepsilon, \tau)$ | Threshold / row norm $\tau_i$ | Acceptability tolerance $\tau$ in $\ell_F \le \tau$ | **$\tau_{\mathrm{lag}}$** (RF window spacing), **$\tau_{\mathrm{L2}}$** (`R304` bit-error tol), **$\tau_{\mathrm{M01}}$** (`M01` edit tol), **$\tau_{\mathrm{reg}}$** (one-sided non-regression slack) |
| $\eta$ | Channel sign $\eta_j \in \{\pm 1\}$ | Excess error gap $\eta = E_1^*(\varepsilon) - b_{\mathrm{L2}} - \tau_{\mathrm{L2}}$ | Slow-vanishing scalar / tilt $\eta$ | Jacobian ball radius $\|DF(0)-J\| \le \eta$ | **$\eta_{\mathrm{sign}}$** (P1 convention), **$\eta_{\mathrm{L2}}$** (`R304` excess above $b_{\mathrm{L2}}+\tau_{\mathrm{L2}}$), **$\eta_{\mathrm{jac}}$** (`M01` Jacobian operator-norm ball) |
| $k$ | Wave / slot index | Adaptive read depth budget $k \in \mathbb{N}_{\ge 1}$ | Query budget $1 < k < n$ | Sparsity / active channels / Hermite order | **$k_{\mathrm{read}}$** (adaptive read budget), **$k_{\mathrm{idx}}$** (running index / Hermite degree / channel count) |
| $n$ | Sample / channel count | Word length $n$ of $X^0, Y^0 \in \{0,1\}^n$ | Candidate column count $n$ | Sample size $n_{\min}$ / interp degree | **$n_{\mathrm{word}}$** (`R304` bank length), **$n_{\mathrm{col}}$** (`Theory B` candidate columns), **$n_{\mathrm{samp}}$** (statistical sample count) |
| $\Lambda$ | LLR $\Lambda_{ij}$ / sync threshold | Entropy slope sum $\Lambda = A + B_{\mathrm{slope}} = h'(a)+h'(b_{\mathrm{L2}})$ | — *(uses $\Lambda(y) = (1+y)\ln(1+y)/y - 1$ locally)* | LLR $\Lambda_{ij}$ in Thm 5 | **$\Lambda_{\mathrm{L2}}$** (`R304` $h'(a)+h'(b_{\mathrm{L2}})$), **$\Lambda_{\mathrm{LLR}}$** (stopped log-likelihood ratio) |
| $\Delta$ | Phase / CFO step $\Delta\omega$ | $\Delta_\ell = \ell_u - \ell_v$ (`R304` E1) | Simplex $\Delta_4$, or MI step $\Delta_i(h)$ | Gap $\Delta > 2\delta$ (§5.3), $\Delta_{eck}$ (§9.7) | **$\Delta_\ell$** (`R304` log-odds gap), **$\Delta_{\mathrm{gap}}$** (`M01` separability gap), **$\Delta_m$** (simplex), **$\Delta_i(h)$** (`Theory B` single-step CMI), **$\Delta\omega$** (CFO shift) |
| $H_0$ | Null hypothesis | Critical scale $H_0 = \varepsilon_{\mathrm{arch}}^{-1/2}$ (`R304` §0.2) | — *(uses $H = H(p_{\mathrm{prior}})$ or $H_*$)* | Hermite polynomial $H_0(Z)=1$ | **$H_{\mathrm{crit}} := \varepsilon_{\mathrm{arch}}^{-1/2}$** (`R304`), **$\mathcal{H}_0$** (null hypothesis), **$\mathrm{He}_k$** (probabilist Hermite poly), **$H_*$** (`Theory B` $\min(B_{\mathrm{log}}, \ln(1/q_{\min}))$) |
| $\mathcal{U}$ | Query / hypothesis space | Upper read envelope $\mathcal{U} = H_{\mathrm{crit}}(1+\ln_+(H_{\mathrm{crit}}/L_{\mathrm{log,L2}})) + \frac{\eta_{\mathrm{L2}}}{\varepsilon_{\mathrm{arch}}}\ln(1/\varepsilon_{\mathrm{arch}})$ | Unread column set $U$ | Action domain $U \subset \mathbb{R}^{p_{\mathrm{dim}}}$ (or Unif) | **$\mathcal{U}_{\mathrm{L2}}$** (`R304` upper read envelope), **$U_{\mathrm{unread}}$** (`Theory B` unread cols), **$U_{\mathrm{act}}$** (`M01` admissible edit set), **$\mathrm{Unif}$** |
| $L$ | Preamble length $L$ (`uncut_iq`) | $L = \ln(e/\eta_{\mathrm{L2}})$ (`R304` §0.2) | Row-ratio cap $W_i^t \le L W_i^u$ | Derivative Lipschitz constant $\|DF(u)-DF(v)\| \le L\|u-v\|$ | **$L_{\mathrm{pre}}$** (preamble len), **$L_{\mathrm{log,L2}}$** (`R304` $\ln(e/\eta_{\mathrm{L2}})$), **$L_{\mathrm{rat}}$** (`Theory B` row ratio), **$L_{\mathrm{lip}}$** (`M01` Lipschitz constant) |
| $R$ | Shared random tape; $R = |1+W|$ | Ratio / tape $R$, or `R_n` finite-length residual | Worst ratio $R = \inf_{\delta_0=0} G/O$, or $R_c$ | Action ball radius $R$ | **$R_{\mathrm{tape}}$** (shared random tape), **$R_{\mathrm{greedy}}$ / $R_c$** (`Theory B` discrete/continuous min ratio), **$R_{\mathrm{ball}}$** (`M01` action radius), **$R_{\mathrm{hw}}$** (`M01` §9.10 half-width matrix) |
| $G$ | Symmetry group $G$; $G_b$ gain (`U1`) | Rigidity functional $G = U_0 + H\langle f\rangle - \langle Tf\rangle$ (`R304` §2 S0) | Greedy CMI total gain $G$ | Edit operator / Jacobian-cone matrix | **$G_{\mathrm{sym}}$** (symmetry group), **$G_{\mathrm{rig}}$** (`R304` S0), **$G_{\mathrm{greedy}}$** (`Theory B` greedy gain), **$G_b$** (`U1` $b$-bit gain) |

---

## 3. Cross-Pillar Theorem Dependency DAG

### 3.1 Verification Tiers (Strict Provenance Labels)
- **`LEAN4_VERIFIED`**: Machine-checked by Lean 4.36.0 + Mathlib `fc4f59e5` with zero `sorry` / `admit` / `native_decide` / custom axioms (`#print axioms` $\subseteq$ `{propext, Classical.choice, Quot.sound}`).
- **`WRITTEN_PROOF_PLUS_CPU_CERT`**: Full written mathematical proof backed by deterministic CPU exact rational / interval / finite-state verification scripts (`assert` active).
- **`NUMERICAL_ONLY`**: Empirical simulation / numerical evaluation or bounded finite-sample statistical band without an analytical proof of general asymptotic dominance.
- **`OPEN_FRONTIER`**: Explicitly unresolved open problem or scoped gap; never conflated with proved theorems.

### 3.2 Mermaid Dependency Graph

```mermaid
graph TD
    %% Foundation Layer (Lean 4 Verified Kernels)
    L_FE["P1-FE: FiniteEnvelope.lean<br/>(score_le_envelope, encode_attains)<br/>[LEAN4_VERIFIED]"]
    L_U1["P1-U1: U1Routing.lean<br/>(13 theorems: Bessel/shared power cov)<br/>[LEAN4_VERIFIED]"]
    L_UMT["P1-UMT: UniversalToolkit<br/>(24 root theorems across 4 Lean files)<br/>[LEAN4_VERIFIED]"]
    L_UNCUT["P1-IQ: UncutDiscovery.lean<br/>(Sync collapse & 2-stage search)<br/>[LEAN4_VERIFIED]"]

    %% Pillar 1 Layer
    P1_LV5["P1-LV5: lv5-dec13 (01..05)<br/>Online memory, active evidence, composition<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P1_M8M9["P1-M8M9: stage8_math_optimal M1..M9<br/>QPSK ambiguity, Huber-Chernoff, soft-thresh<br/>[LEAN4_VERIFIED + WRITTEN_PROOF_PLUS_CPU_CERT]"]

    %% Pillar 2 Layer
    P2_E1["P2-E1: R304-L2 §0-1 (E1-E4)<br/>4-KL identity & 1-read plateau<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P2_S0["P2-S0: R304-L2 §2 (S0-S8)<br/>Single-coord rigidity G_rig >= -o(1)<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P2_QW["P2-QW: R304-L2 §4-15 (N,Q,AF,C,W)<br/>Theta(eps^-1 ln 1/eps) & C_0 k match<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P2_FIN["P2-FIN: R304-L2 §16-18 (FP,FT,FW)<br/>-9 <= n*Lam*inf g_n - ln n <= 2.7<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P2_EMFA["P2-EMFA: Theory A & A72_D4<br/>EMFA_A,E,J,M,U min memory & undecidability<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P2_OPEN["P2-OPEN: T1.2b, T2.1b/2.2c, T3.2b<br/>Unrestricted tree midband & R_n limit<br/>[OPEN_FRONTIER]"]

    %% Pillar 3 Layer
    P3_T1["P3-T1: Theory B §01-11 (Thms 1-6)<br/>G >= (k/n)(O - delta_0) & fixed-entropy<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P3_D["P3-D: Theory B §12-89 (Thm 7)<br/>Non-uniform prior c/D <= R <= C/D<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P3_RC["P3-RC: Theory B §36-157, 471<br/>R_c linear threshold & m=3,k=4 R=R_c<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P3_2R["P3-2R: Theory B §325, 446-686 (Thms 90, 183)<br/>Global concavity & full 2-read solution<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P3_K1["P3-K1: Theory B §687-947, 1540-1780<br/>D_k=2k^-5/2+((12sqrt2-1)/16)k^-3; k>=46<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P3_RY["P3-RY: Theory B §948-1000 (Thms 221, 224)<br/>All-budget Pareto (R,Y) criterion<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P3_OPEN["P3-OPEN: TB-OPEN-1..7<br/>R=R_c (m>=4,k>=4), 5<=k<=45, D_4 exact<br/>[OPEN_FRONTIER]"]

    %% Pillar 4 Layer
    P4_T3["P4-T3: M01 §1-4 (Thms 2-3)<br/>Minimax (v_-, v_*, v_+) on C^{1,1} ball<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P4_T46["P4-T46: M01 §5-6 (Thms 4, 4A, 5, 6)<br/>McShane, scalar bisection, LLR, n_min=693<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]
    P4_G["P4-G: M01 §7-9 (Thms 7, 11, Results 8-12)<br/>4-orbit sum=1, ker M=V^perp, 3-thresh s17<br/>[WRITTEN_PROOF_PLUS_CPU_CERT]"]

    %% Unified Downstream Integration (P0-2, P1-3, P1-4, P2-5)
    U_BRIDGE["P0-2: BRIDGE_L2_THEORY_B_SPEC<br/>Tilted KL Duality & Finite Exact Cert<br/>[TARGET]"]
    U_LEAN["P1-3: UnifiedCore.lean<br/>0-sorry Master Kernel for Tuple I<br/>[TARGET]"]
    U_M01UP["P1-4: M01_UPGRADED_THEOREMS<br/>Cone K, PEP, Paired-SOCP, BnB, G-equiv<br/>[TARGET]"]
    U_EXP["P2-5: SDR_BRIDGE_EXPERIMENTS<br/>E1 Scaling, E2 U(1) Drift, E3 Cone Edit<br/>[TARGET]"]

    %% Cross-Pillar Edges
    L_FE --> L_U1
    L_U1 --> L_UMT
    L_UMT --> P1_M8M9
    L_UMT --> P1_LV5
    L_UNCUT --> P1_M8M9

    P1_LV5 --> P2_EMFA
    P1_LV5 --> P2_S0
    L_UMT --> P2_E1

    P2_E1 --> P2_S0
    P2_S0 --> P2_QW
    P2_E1 --> P2_FIN
    P2_QW -.-> P2_OPEN
    P2_FIN -.-> P2_OPEN

    P3_T1 --> P3_D
    P3_T1 --> P3_RC
    P3_RC --> P3_2R
    P3_2R --> P3_K1
    P3_D --> P3_RY
    P3_RC -.-> P3_OPEN
    P3_K1 -.-> P3_OPEN

    P1_M8M9 --> P4_G
    L_UMT --> P4_G
    P4_T3 --> P4_T46
    P4_T3 --> P4_G

    %% Bridge & Target Connections
    P2_E1 --> U_BRIDGE
    P2_S0 --> U_BRIDGE
    P2_QW --> U_BRIDGE
    P3_T1 --> U_BRIDGE
    P3_RC --> U_BRIDGE
    P3_K1 --> U_BRIDGE

    L_UMT --> U_LEAN
    P2_E1 --> U_LEAN
    P4_T3 --> U_LEAN
    P4_G --> U_LEAN

    P4_T3 --> U_M01UP
    P4_T46 --> U_M01UP
    P4_G --> U_M01UP

    P2_QW --> U_EXP
    P1_M8M9 --> U_EXP
    U_M01UP --> U_EXP
```

### 3.3 Explicit Node & Provenance Registry

| Node ID | Source Pillar | Exact Branch / File / Commit SHA | Core Theorems / Statements | Verification Tier | Direct Dependencies |
|---|---|---|---|---|---|
| `P1-FE` | Pillar 1 | `origin/research/u1-shared-evidence-routing` (`296a3a54b2e646453a1802708ed951feca926f75`): `research/u1_shared_evidence/FiniteEnvelope.lean` | `score_le_envelope`, `encode_attains` (pure Lean stdlib, empty axiom list) | `LEAN4_VERIFIED` | — |
| `P1-U1` | Pillar 1 | `origin/research/u1-shared-evidence-routing` (`296a3a54b2e646453a1802708ed951feca926f75`): `research/u1_shared_evidence/U1Routing.lean` | 13 theorems (`expected_book_optimal`, `unit_action_bound`, `gaussian_power_covariance_pos`, CFO `sinc` blindness) + `verify.py` (65-digit mpmath) | `LEAN4_VERIFIED` | `P1-FE` |
| `P1-UMT` | Pillar 1 | `origin/research/universal-math-toolkit` (`9e48fc2b7c95837bbd35fd7396503068f3213fe2`): `lean4/{ArchitectureGate,IncidenceCulling,QuadraticFlux,QuotientHarmonicSieve}.lean` | 24 Lean 4.36.0 root theorems: fiber replay/collision floor, noncommutative reflection, KST bipartite bound, trajectory flux telescoping, Fenchel-Young Gibbs converse | `LEAN4_VERIFIED` | `P1-U1` |
| `P1-IQ` | Pillar 1 | `origin/main` (`333b60a777cb24769235c75572b503e2bae8fa7c`) & `origin/research/agy1-uncut-iq-async-discovery` (`3b43e7d46a92cad49659cb1dd7f275ad02b5db10`): `research/uncut_iq_discovery/{THEORY.md,UncutDiscovery.lean}` | Theorem 1 (zero-CFO Dirichlet null collapse & segmented-coherent $L_{\mathrm{seg}} \approx \pi/(2\Omega_{\max})$), minimax energy floor, 2-stage search complexity | `LEAN4_VERIFIED` | — |
| `P1-LV5` | Pillar 1 | `origin/main` (`333b60a777cb24769235c75572b503e2bae8fa7c`): `papers/lv5-dec13/{01..05}.md` | 5 draft monographs: `01` predictive-rank vs online memory; `02` destructive-read receipts; `03` freshness budgets & 3-letter depth-4 obstruction; `04` composable causal interfaces; `05` safe revision (`1..9`) | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P1-UMT` |
| `P1-M8M9` | Pillar 1 | `origin/main` (`333b60a777cb24769235c75572b503e2bae8fa7c`) & `agy1`: `research/stage8_math_optimal/{theory/M*.md,lean4/Stage8Math/*.lean}` | `M1`–`M4` pure-math frontier (M4 $O(1)$ gap, M1 All-Scale Packing, M2 `[7/8, 1]` continuum slope, M3 universal `7/8`); `M5`–`M9` (`M9.1(5)` IQ curve, `M9.1(6)` rank-1 $k$-probe, `M9.2(1d)` soft-thresholding, `M9.3(2c)` Huber-Chernoff) | `LEAN4_VERIFIED` + `WRITTEN_PROOF_PLUS_CPU_CERT` | `P1-UMT`, `P1-IQ` |
| `P2-E1` | Pillar 2 | `R304_L2_Closure/closure_work/R304_L2_FINAL_CLOSURE.md` §0–1 (`E1–E4`) & `ACCEPTANCE_MATRIX.md` (`T1.1a`) | Exact 4-KL slack identity ($2n_{\mathrm{word}}[A(D_0-a)+B_{\mathrm{slope}}(D_n-b_{\mathrm{L2}})] - 2\Delta H$); 1-read plateau $E_1^*(\varepsilon_{\mathrm{arch}}) = 2(1-P)u$; finite-length converse `E4` | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P1-UMT` |
| `P2-S0` | Pillar 2 | `R304_L2_FINAL_CLOSURE.md` §2 (`S0–S8`), `ACCEPTANCE_MATRIX.md` (`T1.1b`, `T1.1c`) | Single-coordinate calibration rigidity `(S1)–(S2) => G_rig >= -o(1)` & `10^14` deterministic recovery bound `(S3)` via hyperlimit projection & Poisson coin slope | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P1-LV5`, `P2-E1` |
| `P2-QW` | Pillar 2 | `R304_L2_FINAL_CLOSURE.md` §4–15 (`N1–N5`, `Q1–Q5`, `AF1`, `R1–R5`, `C0–C16`, `W1–W9`), `stages/constant_audit_{screened,list}.md` | Unconditional non-critical $K^* = \Theta_\gamma(\varepsilon_{\mathrm{arch}}^{-1}\ln(1/\varepsilon_{\mathrm{arch}}))$ (`T1.1d`), block benchmark `T1.2a`, full-band `T2.1a` ($c\{H_{\mathrm{crit}} + \dots\} \le K^* \le C\mathcal{U}_{\mathrm{L2}}$), `T2.2b` per-word multiplicity $\le C_0 k_{\mathrm{read}}$ exact match | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P2-S0` |
| `P2-FIN` | Pillar 2 | `R304_L2_FINAL_CLOSURE.md` §16–18 (`FP`, `FT`, `FW`), `stages/finite_audit_kernel.md` (`FK`) | All-length `T3.1`/`T3.2a`: $-9 \le n_{\mathrm{word}}\Lambda_{\mathrm{L2}}\inf_M g_n - \ln n_{\mathrm{word}} \le 2.7$ ($\forall n_{\mathrm{word}} \ge 1$); asymptotic $-2.156 \le \liminf R_n \le \limsup R_n \le -1.4963138306$ (`FQ` $\ge -2.156$, `FK` $\le -1.4963138306$) | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P2-E1` |
| `P2-EMFA` | Pillar 2 | `gh api` `research/theory-a-minimum-memory` (`55aa37bb...`: `EMFA_A.typ`), `research/dec27-completed-math-results` (`6d16c16e...`: `theory-a/EMFA_{E,J,M,U}.typ`), `research/dec26-finite-resource-results` (`98b0ef70...`: `A72_D4`, `finite_continuum_memory`) | Whole-string delayed query min labels $K$, fractional cover $T$, `EMFA_E/M/U` candidate undecidability reduction (note: `dec27_completed_README.md` flags `EMFA_U/E/M` undecidability as candidate proof pending independent review), `A72_D4` 4-symbol separation (`1/4, 7/24`), continuum grid $\Theta_\kappa(\min\{P/r, r^{-2}\})$ | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P1-LV5` |
| `P2-OPEN` | Pillar 2 | `R304_L2_Closure/closure_work/ACCEPTANCE_MATRIX.md` (`T1.2b`, `T2.1b`, `T2.2c`, `T3.2b`) | `T1.2b` unrestricted tree leading coeff ($[.00005784, 1]$); `T2.1b/T2.2c` critical midband without pairing or column cap; `T3.2b` limit vs oscillation of $R_n$ | `OPEN_FRONTIER` | `P2-QW`, `P2-FIN` |
| `P3-T1` | Pillar 3 | `theory_b_1780/EM-FloatFormer-B-Checkpoint-1780/body.typ` §01–11 (`Thms 1–6`, `Prop 4`), `frontier-witnesses.json` (`sec08`, `sec11`) | Universal bound $G_{\mathrm{greedy}} \ge \frac{k_{\mathrm{read}}}{n_{\mathrm{col}}}(O_{\mathrm{opt}}-\delta_0)$, fixed-prior $E_\alpha(\delta) = \alpha\min(\delta,H)$, fixed-entropy curve, costed stopping (`Thm 5`) | `WRITTEN_PROOF_PLUS_CPU_CERT` | — |
| `P3-D` | Pillar 3 | `theory_b_1780/.../body.typ` §12–19, §72–89, §117–124 (`Thm 7`, `Lem 8`) | Fixed non-uniform prior order $c/D \le R_{\mathrm{greedy}} \le C/D$ and $G_{\mathrm{greedy}} \ge c O_{\mathrm{opt}}/D - C(1+B_{\mathrm{log}})\delta_0$ ($D_*$ / $D_1$) | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P3-T1` |
| `P3-RC` | Pillar 3 | `theory_b_1780/.../body.typ` §36–44, §62–64, §152–157, §471–487, §588–606, §1001–1202 (`Thms 230–272`) | Sharp threshold $0 \le \alpha < R_c$ for finite $b_{\mathrm{lin}}(\alpha)$, $E_{R_c}(\delta) \ge c\sqrt{\delta}$, $R_{\mathrm{greedy}} = R_c$ for $k_{\mathrm{read}}\le 3, m=2, (m=3, k_{\mathrm{read}}=4)$, $\le 1$-cycle graphs, $\le 6$ lines, $k_{\mathrm{read}}=4$ rotation groups | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P3-T1` |
| `P3-2R` | Pillar 3 | `theory_b_1780/.../body.typ` §301–330, §408–470, §535–568, §638–686 (`Thms 90, 183`) | Global strict concavity of ordinary column (`Thm 90`), complete 2-read fixed-prior solution via two subset odds (`Thm 183`), 3-candidate threshold $\alpha_c(3) \approx 0.7838402$ | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P3-RC` |
| `P3-K1` | Pillar 3 | `theory_b_1780/.../{body,supplement}.typ` §687–947, §1203–1780 (`Thms 193–220, 278–370`) | $Z_k = 2k_{\mathrm{read}}^{-5/2} + \frac{12\sqrt{2}-1}{16}k_{\mathrm{read}}^{-3} + o(k_{\mathrm{read}}^{-3})$; `order4` $(16P_*-3)/12$; 3-read 4-col computability (`Thms 288–289`); relative curve $Q_{p,L}$; `k_read >= 46` (`Thm 370`, `forty_check.py`) | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P3-2R` |
| `P3-RY` | Pillar 3 | `theory_b_1780/.../body.typ` §948–1000 (`Thms 221, 224, Cor 229`), `prior_pareto.py`, `prior_complete.py` | Complete fixed-prior all-budget $(R, Y)$ scaling test $O_{\mathrm{opt}} \le C(R G_{\mathrm{greedy}} + Y\delta_0)$ | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P3-D` |
| `P3-OPEN` | Pillar 3 | `theory_b_1780/.../EM-FloatFormer-B-Brief.typ` (`Brief H, AB, AQ, BD`) & `B73_README_zh.md` | `TB-OPEN-1..7`: $R_{\mathrm{greedy}}=R_c$ for $m\ge 4, k_{\mathrm{read}}\ge 4$ or $m=3, k_{\mathrm{read}}\ge 5$; $5 \le k_{\mathrm{read}} \le 45$ equality boundary; $D_k = \Gamma_k$ ($k\ge 4$); $E_{R_c}(\delta)$ power for $k \ge 3$ | `OPEN_FRONTIER` | `P3-RC`, `P3-K1` |
| `P4-T3` | Pillar 4 | `m01_audit/manuscript.md` §1–4 (`Prop 1`, `Thm 2`, `Thm 3`), `gh api` `dec27-emff-studies/inverse/` | Exact linear controllability $\gamma > 0$, sharp $C^{1,1}$ minimax triad $(v_-, v_*, v_+)$ via spherical least-squares & Brouwer fixed point, `Ex. 1–2` | `WRITTEN_PROOF_PLUS_CPU_CERT` | — |
| `P4-T46` | Pillar 4 | `m01_audit/manuscript.md` §5–6 (`Thms 4, 4A, 5, 6`, `sharp.py`, `exact_cost.py`) | $p-s$ directional complexity (`Thm 4`), McShane Lipschitz `(v_-, v_*, v_+)` (§5.2), scalar bisection $S \le (2^{n+2}-2)\tau$ (`Thm 4A`), multi-answer LLR `(C_i+o(1))\log(1/\delta)` (`Thm 5`), Gaussian slope `n_min=693` (`Thm 6`) | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P4-T3` |
| `P4-G` | Pillar 4 | `m01_audit/manuscript.md` §7–9 (`Thms 7, 11`, `Results 8–10, 12`, `swap.py`, `phase_certificate.py`) | 4-orbit sum rule $\sum_{k=0}^3 p(\omega+k\pi/4) = 1$ (`Thm 7`), $s=8$ dB `s17` box attainment & exclusion (`Results 8–9`), `121258` exact sample cost (`Result 10`), $\ker M = V^\perp$ (`Thm 11`), 3-threshold Q1 solution (`Result 12`, $97.70\%$ joint coverage) | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P4-T3`, `P1-M8M9`, `P1-UMT` |
| `P4-G0108` | Pillar 4 / 1–2 | `gh api` `research/dec27-completed-math-results` (`6d16c16e...`: `g01..g08`) | `G01` two-factor cover; `G02` 22-pt 17-edge directed curve; `G03` marginal bounds; `G04` SOCP fixed grid; `G05` ordered binary joint law; `G06` bivariate variational bounds; `G07` two-stage index identifiability; `G08` binary trajectory honest CIs (`8852` sample cert) | `WRITTEN_PROOF_PLUS_CPU_CERT` | `P1-LV5`, `P4-T3` |
| `U_BRIDGE` | P2 ↔ P3 (`P0-2`) | `EMFF_Unified_Prep/BRIDGE_L2_THEORY_B_SPEC.md` + `repro/verify_l2_b_duality_finite.py` | Tilted KL potential duality connecting $\varepsilon_{\mathrm{arch}}\Lambda_{\mathrm{L2}} n_{\mathrm{word}} \leftrightarrow \delta_0$ and $B_{\mathrm{slope}} \leftrightarrow B_{\mathrm{log}}$ | `TARGET` (`P0-2`) | `P2-E1`, `P2-S0`, `P2-QW`, `P3-T1`, `P3-RC`, `P3-K1` |
| `U_LEAN` | Unified Kernel (`P1-3`) | `EMFF_Unified_Prep/lean_unified_core/UnifiedCore.lean` | Single-file 0-sorry Lean 4 kernel for $\mathcal{I} = (\mathcal{X}, G, \mathcal{W}, \mathcal{R}, \mathcal{C}, \mathcal{Q})$ (7 required theorems) | `TARGET` (`P1-3`) | `P1-UMT`, `P2-E1`, `P4-T3`, `P4-G` |
| `U_M01UP` | Pillar 4 Upgrades (`P1-4`) | `EMFF_Unified_Prep/M01_UPGRADED_THEOREMS.md` + `repro/verify_m01_upgrades.py` | 6 formula-level upgrades: cone $\mathcal{K}_{\mathrm{safe}}$, multi-point $C^{1,1}$ PEP, paired-covariance SOCP on `s17` §9.10, adaptive BnB, active continuous design, $G$-equivariant quartet obstruction | `TARGET` (`P1-4`) | `P4-T3`, `P4-T46`, `P4-G` |
| `U_EXP` | CPU Bridge (`P2-5`) | `EMFF_Unified_Prep/experiments/{e1,e2,e3}_*.py` + `SDR_BRIDGE_EXPERIMENTS_REPORT.md` | Falsifiable CPU experiments on `rf_wild_cache`, `EMFF_DATA_CACHE`, `Qwen3.5-4B-EM` v4.0 artifacts (`HISTORICAL_OFFLINE_ARCHIVE`, `FRESH_SHIELDED_OTA_8_4_8_PENDING`) | `TARGET` (`P2-5`) | `P2-QW`, `P1-M8M9`, `U_M01UP` |
