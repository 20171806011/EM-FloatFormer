# Foundations: Minimal Core Statistical Experiment & Typed Extensions

## 1. Design Principle: Minimal Core, Typed Extensions

A common failure mode of ambitious theoretical frameworks is cramming every feature (group symmetry, quantization, adaptive queries, greedy objectives, neural parameter perturbations, and conformal calibration) into a single overloaded tuple so that every theorem superficially "belongs" to the same object while no nontrivial theorem genuinely needs all slots (**the Removal Test**).

We explicitly reject that pattern. Instead, we define a **minimal core operational object** $\mathfrak{E}$ and attach **typed structure modules** only when a theorem explicitly uses them.

---

## 2. Minimal Core Statistical Experiment $\mathfrak{E}$

A core resource-constrained statistical experiment is a 6-tuple:

$$\mathfrak{E} = (\Theta,\; \mathcal{X},\; \{P_\theta\}_{\theta \in \Theta},\; \mathcal{Q},\; \mathcal{A},\; L)$$

where:
- $\Theta$ is the underlying state/world space (equipped with a measurable structure, finite in Theorem U);
- $\mathcal{X}$ is the full observation space with family of observation kernels $P_\theta \in \mathcal{P}(\mathcal{X})$;
- $\mathcal{Q}$ is the query / task index set;
- $\mathcal{A}$ is the admissible decision or intervention space;
- $L : \Theta \times \mathcal{Q} \times \mathcal{A} \to [0, \infty]$ is the operational loss function.

For any tolerance $D \ge 0$ and pair $(\theta, q) \in \Theta \times \mathcal{Q}$, the **feasible action set** is

$$A_{\theta,q}(D) := \{ a \in \mathcal{A} : L(\theta, q, a) \le D \}.$$

> **Safety-Region Correction (Museum Exhibit [M-008](../museum/INDEX.md#m-008) & [M-009](../museum/INDEX.md#m-009)):** In general, $A_{\theta,q}(D)$ is a **closed convex (or non-convex) feasible region**, **not** a cone whenever positive regression slack $\tau_{\mathrm{reg}} > 0$ breaks positive homogeneity, and a union of safe regions is not generally convex. We reserve the word "cone" strictly for translated polyhedral cones $T_{\mathcal{K}} = \{ y : y_{\mathrm{obj}} = b_{\mathrm{obj}},\; y_{\mathrm{prot}} \ge -\tau_{\mathrm{reg}} \}$ in whitened residual coordinates (Law V).

---

## 3. Typed Structure Extensions

Individual laws attach only the modules they actually require:

1. **Symmetry Module $\mathsf{Sym} = (G, \alpha_{\mathcal{X}}, \alpha_{\Theta}, \alpha_{\mathcal{A}})$** *(Law I)*:
   - Strictly separates **compact groups** (finite $G$, $U(1)$, $SO(2)$ where Haar probability averaging $\Pi_G$ exists) from **noncompact gauge families** ($\mathbb{R}_+$, Heisenberg-Weyl time-frequency shifts where invariant probability measures do *not* exist and bounded-window / equivariant quotient formulations are mandatory).
   - Strictly separates **carrier/nuisance symmetry** (target invariant under $G$) from **payload/covariant symmetry** (target transforms non-trivially under $G$; see [M-001](../museum/INDEX.md#m-001), [M-002](../museum/INDEX.md#m-002)).
2. **Archive Module $\mathsf{Arc}(b)$** *(Laws II & III)*:
   - An encoder $E : \mathcal{X} \to \mathcal{S}$ with bit capacity $\log_2 |\mathcal{S}| \le b$ (or finite-state alphabet $|\mathcal{S}| \le M$).
   - Explicitly forbids conflating Euclidean parameter dimension with bit capacity ([M-003](../museum/INDEX.md#m-003)).
3. **Adaptive Acquisition Module $\mathsf{Acq}(k, \mathcal{O})$** *(Laws III & IV)*:
   - A family of elementary observation channels $\mathcal{O}$ and an admissible adaptive policy $\pi$ generating transcript $H^\pi = (O_1, Y_1, \dots, O_L, Y_L)$ with stopping budget $\mathbb{E}[L] \le k$ (or worst-case depth $\le k$), obeying the conditional independence Markov condition $I(\Theta; H^\pi \mid X, S) = 0$.
4. **Intervention & Model-Class Module $\mathsf{Int}(\mathcal{H}, B_R, \mathcal{N}_{\mathrm{NL}})$** *(Law V)*:
   - A parameter edit ball $B_R = \{ u \in \mathbb{R}^p : \|u\|_2 \le R \}$, non-leakage kernel $\mathcal{N}_{\mathrm{NL}} = \ker C$, and an admissible continuous response-map class $\mathcal{H}_{W,\widehat{D}}$ obeying the Taylor remainder envelope $\|F(u) - F_0 - J u\|_2 \le \eta_{\mathrm{jac}}\|u\|_2 + \frac{L_{\mathrm{lip}}}{2}\|u\|_2^2$.
5. **Statistical Calibration Module $\mathsf{Cal}(\alpha, \mathcal{T}_{\mathrm{hier}})$** *(AGY-1 Validation Layer)*:
   - Hierarchical Mondrian conformal prediction over a taxonomy tree $\mathcal{T}_{\mathrm{hier}}$ — explicitly positioned as a **statistical validation & open-set discovery layer**, not a sixth fundamental physical law.

---

## 4. Foundational Master Equivalence: Theorem U

> **Status:** `MANUSCRIPT_PROOF` (elementary foundational organizer; originality resides in the sharp quantitative bounds of Laws I–V and Theorem XT-1, not in Theorem U alone).

**Theorem U (Finite Quotient–Archive–Acquisition–Decision Equivalence).**
Let $\mathsf{X}, \mathcal{Q}, \mathcal{A}$ be finite nonempty sets, $D \ge 0$, $E : \mathsf{X} \to [M]$ a deterministic archive, and $\pi$ a deterministic adaptive acquisition policy with terminal transcript $H^\pi(x,q)$. For every reachable terminal record $(m, h, q)$, define the compatible fiber

$$B_{m,h,q} := \{ x \in \mathsf{X} : E(x) = m,\; H^\pi(x,q) = h \}.$$

Then a decoder $d(m, h, q)$ achieving worst-case loss $\max_{x,q} L(x, q, d(E(x), H^\pi(x,q), q)) \le D$ exists **if and only if**

$$\forall (m, h, q)\text{ reachable}, \qquad \bigcap_{x \in B_{m,h,q}} A_{x,q}(D) \neq \varnothing.$$

Consequently, the minimum feasible archive cardinality under acquisition depth budget $k$ is

$$M^*(D, k) = \min_{\substack{E,\; \pi:\,\operatorname{depth}(\pi) \le k \\ \forall (m,h,q),\; \bigcap_{x \in B_{m,h,q}} A_{x,q}(D) \neq \varnothing}} |\operatorname{im}(E)|.$$

### Specializations
- **Law I (Quotient):** Observationally equivalent states lie in the same fiber and must share a valid action.
- **Law II (Minimum Representation):** At $k = 0$ with singleton feasible sets, $M^*(D,0)$ equals the exact minimum compatible cover (and exact response-profile cardinality when $D = 0$).
- **Law III (Adaptive Recovery):** Adaptive reads refine archive fibers $E^{-1}(m)$ into sub-fibers $B_{m,h,q}$ until compatibility holds.
- **Law V (Robust Intervention):** Every terminal intervention $a \in \bigcap_{x \in B_{m,h,q}} A_{x,q}(D)$ must remain simultaneously safe across all unresolved compatible worlds.
