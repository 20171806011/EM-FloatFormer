# Law I — Observable Quotient Law

> **Operational Question:** *Which states must be distinguished under nuisance symmetries, and what finite-discretization or quantization cost arises when approximating a continuous physical gauge?*
> **Primary Pillars:** [UMT-3 (Continuous Gauge Limits)](https://github.com/20171806011/EM-FloatFormer/tree/formalization/umt3-lean4-full) · [Capsule 2 (U(1) Discretization)](https://github.com/20171806011/EM-FloatFormer/tree/research/theory-manuscripts-and-negative-results-20261231/manuscripts/09_Astra63_Blitz_20261231/blitz_02_capsule2_u1_discretization_part2.md)
> **Primary Verification Tiers:** `KERNEL_VERIFIED_REDUCTION` (UMT-3 Green Run `52576948443`) · `MANUSCRIPT_PROOF` + `EXACT_CERTIFICATE_VERIFIED` (Capsule 2 sharp constants)

---

## 1. Precise Scope & Mandatory Distinctions

To avoid classic symmetry-overclaim pitfalls, Law I enforces **three strict mathematical separations**:

1. **Compact vs. Noncompact Gauges:**
   - **Compact groups** (finite $G$, $U(1)$, $SO(2)$): admit a unique normalized Haar probability measure $\mu_G$ and exact averaging projector $\Pi_G F(x) = \int_G F(g \cdot x)\, d\mu_G(g)$.
   - **Noncompact gauge families** (sampling-rate dilation $\mathbb{R}_+$ and time-frequency Heisenberg-Weyl shifts): admit **no** invariant probability measure. Invariance claims here apply strictly over **bounded measurement windows** or via **equivariant canonical quotient coordinates** (e.g., scale-normalized instantaneous phase/cumulant invariants).
2. **Carrier (Nuisance) Symmetry vs. Payload (Covariant) Symmetry:**
   - Group equivariance alone does **not** imply observational equivalence or target invariance ([Museum M-001](../../museum/INDEX.md#m-001), [M-002](../../museum/INDEX.md#m-002)). Quotients factor out only *nuisance* transformations leaving target decisions invariant.
3. **Device Fingerprints vs. Protocol Physics:**
   - Real SDR captures suffer first-order I/Q imbalance $x \mapsto \alpha x + \beta x^*$ (conjugate image leakage), unknown passband tilt $H(\omega)$, and colored AR(1) noise. Hardware deconfounding constructs quotient invariants whose rank-loss boundary is explicitly documented in UMT-3.

---

## 2. Core Quantitative Results

### Theorem I.1 — Sharp $U(1) \to C_M$ Haar Discretization Constant (`MANUSCRIPT_PROOF` + `EXACT_CERTIFICATE_VERIFIED`)
For every $2\pi$-periodic function $f \in C^{1,1}(\mathbb{T}; L_{\mathrm{lip}})$ and every cyclic subgroup $C_M = \{ e^{2\pi i k / M} : k = 0,\dots,M-1 \} \subset U(1)$, the uniform averaging discrepancy satisfies the **exact sharp bound**:

$$\sup_{\theta \in \mathbb{T}} \big|(\Pi_{C_M} - \Pi_{U(1)}) f(\theta)\big| \;\le\; \frac{\pi^2}{8 M^2}\, L_{\mathrm{lip}}.$$

- **Exact Sharpness:** Attained identically by the $2\pi/M$-periodic symmetric piecewise-parabolic Euler spline (independently verified to 12 significant digits across $M \in \{2,4,8,16,32\}$ in [`theorem_xt1_and_museum_cert.json`](../../certificates/exact/theorem_xt1_and_museum_cert.json)).
- **Obstruction Warning:** $L^\infty$ convergence $\Pi_{C_M} \to \Pi_{U(1)}$ does **not** automatically preserve adversarial greedy tie-breaking in Law IV ([Bridge B-08](../../bridges/bridge_status_matrix.md), [OC02](../../open_challenges/OC02/README.md)).

### Theorem I.2 — Sharp Circular Quantization Floor (`MANUSCRIPT_PROOF`)
Under uniform circular phase and $b$-bit finite-alphabet quantization of the $U(1)$ quotient, the Voronoi phase distortion floor satisfies

$$\varepsilon_{\mathrm{quant}}(b) \;\ge\; \rho_{\mathrm{AWGN}} \frac{\pi^2}{6} 2^{-2b}$$

under the explicit carrier-symmetry hypotheses of Capsule 2 §2.

### Theorem I.3 — Continuous-to-Streaming Equivariant GDN & Hardware Deconfounding (`KERNEL_VERIFIED_REDUCTION`, Run `52576948443`)
Formalizes exact group-quotient contraction, streaming $O(N)$ state-space stability under bounded time-frequency shifts, and algebraic invariance under complex phase/scale transformations (`UMT3` Lean 4.36.0, 0 `sorry`, 0 custom axioms).

---

## 3. Cross-Pillar Connections & Open Frontiers
- **Outgoing `QUANTITATIVELY_TRANSFERS`:** Supplies $\varepsilon_{\mathrm{Haar}}(M) = \frac{\pi^2}{8M^2} L_\theta$ directly into **[Theorem XT-1](../../bridges/theorem_xt1_four_pillar_transfer.md)** (coupling Law I into Law V's intervention cutoff).
- **Refutations & Counterexamples:** [M-001](../../museum/INDEX.md#m-001) (equivariance $\neq$ nuisance invariance), [M-002](../../museum/INDEX.md#m-002) (covariant payload counterexample).
- **Empirical Anchor:** `Qwen3.5-4B-EM v5.0` Gate B (cross-device hardware-deconfounding accuracy `98.75%` vs. raw FFT `25.0%`, `99.03%` drift reduction on real-impairment benchmarks).
