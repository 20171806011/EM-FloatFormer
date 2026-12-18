# Stage 22B Mathematical & Cloud-CI Formalization Specification: CFO vs. Node-Gauge Identifiability

**Module Scope:** `research/stage22_phys_1b/cfo_identifiability_audit.py`  
**Target Formal Verification Environment:** Future Cloud-CI Lean 4.36.0 (`mathlib4`) — **specification only; zero local Lean execution.**

---

## 1. Mathematical Model & Edge-Only Gauge Non-Identifiability Theorem

Let $V = \mathrm{Fin}\,n$ ($n \ge 2$; $n = 4$ in Stage 20/22) be a finite set of burst slots equipped with:
- Real node phases $\phi : V \to \mathbb{R}$,
- Scalar frequency offset (common CFO) $g \in \mathbb{R}$,
- Real slot timestamps / centers $\tau : V \to \mathbb{R}$,
- Symmetric non-negative edge amplitudes $\rho : V \times V \to \mathbb{R}_{\ge 0}$ ($\rho_{ij} = \rho_{ji}$, $\rho_{ii} = 0$),
- Optional skew-symmetric edge-space defect phases $\alpha : V \times V \to \mathbb{R}$ ($\alpha_{ji} = -\alpha_{ij}$, $\alpha_{ii} = 0$; $\alpha \equiv 0$ in the flat/clean case).

### Definition 1.1 (Edge-Only Phase Observation Matrix)
The complex edge-only observation matrix $c(\phi, g) : V \times V \to \mathbb{C}$ is
$$c_{ij}(\phi, g) \;=\; \rho_{ij} \exp\!\Big(i\,\big[(\phi_j - \phi_i) + g(\tau_j - \tau_i) + \alpha_{ij}\big]\Big).$$

### Definition 1.2 (Continuous CFO–Node-Gauge Group Action)
For any $\delta \in \mathbb{R}$, define the gauge transformation $\mathcal{G}_\delta(\phi, g) = (\phi', g')$ by
$$\phi'_i \;=\; \phi_i - \delta \tau_i, \qquad g' \;=\; g + \delta.$$

### Definition 1.3 (Triangle Wilson Holonomy)
For any triple $(i, j, k) \in V^3$ with $\rho_{ij}, \rho_{jk}, \rho_{ki} > 0$, letting $U_{uv} = c_{uv} / |c_{uv}| = \exp(i[(\phi_v - \phi_u) + g(\tau_v - \tau_u) + \alpha_{uv}])$, the unit triangle holonomy is
$$W_{ijk}(\phi, g) \;=\; U_{ij}(\phi, g)\, U_{jk}(\phi, g)\, U_{ki}(\phi, g).$$

### Theorem 1.1 (`cfo_node_gauge_edge_invariance`)
For every $\phi, \tau : V \to \mathbb{R}$, $g, \delta \in \mathbb{R}$, and $(i, j) \in V \times V$:
$$(\phi'_j - \phi'_i) + g'(\tau_j - \tau_i) \;=\; (\phi_j - \phi_i) + g(\tau_j - \tau_i),$$
and therefore
$$c_{ij}(\mathcal{G}_\delta(\phi, g)) \;=\; c_{ij}(\phi, g) \qquad \text{identically.}$$

**Proof.** Direct real ring identity:
$$(\phi_j - \delta\tau_j - (\phi_i - \delta\tau_i)) + (g + \delta)(\tau_j - \tau_i) = (\phi_j - \phi_i) + g(\tau_j - \tau_i) - \delta(\tau_j - \tau_i) + \delta(\tau_j - \tau_i) = (\phi_j - \phi_i) + g(\tau_j - \tau_i). \qquad \square$$

### Theorem 1.2 (`cfo_node_gauge_holonomy_invariance`)
For every triple $(i, j, k) \in V^3$ with positive amplitudes $\rho_{ij}, \rho_{jk}, \rho_{ki} > 0$:
$$W_{ijk}(\mathcal{G}_\delta(\phi, g)) \;=\; W_{ijk}(\phi, g) \;=\; \exp\!\big(i(\alpha_{ij} + \alpha_{jk} + \alpha_{ki})\big).$$
In particular, when $\alpha \equiv 0$, $W_{ijk}(\phi, g) = 1$ identically for all $(\phi, g)$.

### Corollary 1.3 (`cfo_node_gauge_nonidentifiability_witness`)
If $\tau$ is non-constant ($\exists\, i, j,\, \tau_i \ne \tau_j$) and $\delta \ne 0$, then $(\phi, g) \ne (\phi - \delta\tau, g + \delta)$ while $c(\phi, g) = c(\phi - \delta\tau, g + \delta)$ and $W(\phi, g) = W(\phi - \delta\tau, g + \delta)$. Consequently, **every deterministic function $F(c)$ of edge-only phase observations** (including `EDGE`, `SINGER`, `LOOP_ONLY`, `EM2`, and all graph-closure operators acting solely on $\{c_{ij}\}$) maps both distinct physical parameter worlds to identical outputs.

### Corollary 1.4 (Per-Slot Single-Half Coboundary Non-Identifiability)
When each slot $m$ has its own CFO $\omega_m \in \mathbb{R}$ and observations are restricted to a single half-window centroid $\tau_0 \in \mathbb{R}$ (e.g., $\tau_0 = -W/4 = -128.0$ on `h0`), the per-slot transformation
$$\phi'_m = \phi_m - \delta_m \tau_0, \qquad \omega'_m = \omega_m + \delta_m$$
leaves every edge phase $(\phi_j - \phi_i) + (\omega_j - \omega_i)\tau_0$ and every triangle holonomy identically invariant. This explains why `B0_phys` at $g = 4.0\text{ rad}$ (`SNR = 5, 10, 20 dB`) preserves `100%` discrete triangle coboundary $k(u\to v)+k(v\to z) \equiv k(u\to z) \pmod 4$ while achieving `0%` ground-truth edge accuracy (`gauge_shifted_coboundary_rate = 1.0`).

---

## 2. Gauge-Breaking Physical Observable in Stage 20C (`operators_s20c.py`)

Stage 20C breaks the edge-only gauge degeneracy **not** inside the graph arm (`EM2`/`SINGER`/`EDGE`), but at the **intra-burst temporal matched-filter derotator `MF`** (`research/stage20_pairformer_cpu/operators_s20c.py`, `_compute_pair_cross_and_dens` + `run_derotator("MF", ...)` + `_fft_newton_peak_batch`):

1. **Extra physical observable:** Instead of observing only a single scalar edge inner product per pair, `MF` consumes the time-resolved intra-burst cross-correlation sequence over $W = 512$ samples on the centered time axis $\tau[t] = t - (W-1)/2 \in [-255.5, +255.5]$:
   $$c_{ij}[t] \;=\; \overline{F_i[t]}\,F_j[t], \qquad t \in \{0, \dots, W-1\}.$$
2. **Pointwise pilot cancellation & slope/intercept decoupling:** For shared unit-modulus pilot $p[t]$ ($|p[t]|^2 = 1$), noiseless bursts $F_m[t] = p[t] e^{i(\phi_m + \omega_m \tau[t])}$ yield
   $$c_{ij}[t] \;=\; \exp\!\Big(i\,\big[(\phi_j - \phi_i) + (\omega_j - \omega_i)\,\tau[t]\big]\Big) \cdot q_{ij}^{\mathbf{1}_{t \ge W/2}}, \qquad q_{ij} \in \{+1, -1\}.$$
   Here $\Delta\phi_{ij} = \phi_j - \phi_i$ is the **DC phase intercept at $\tau = 0$**, while $\nu_{ij} = \omega_j - \omega_i$ is the **linear phase slope across intra-burst time $\tau[t]$**.
3. **Theorem 2.1 (`intraburst_slope_breaks_gauge_degeneracy`):** For any $W \ge 2$ and $\nu_1, \nu_2 \in (-\pi, \pi)$ with $\nu_1 \ne \nu_2$ (and any $\theta_1, \theta_2 \in \mathbb{R}$), the intra-burst sequences $t \mapsto e^{i(\theta_1 + \nu_1 \tau[t])}$ and $t \mapsto e^{i(\theta_2 + \nu_2 \tau[t])}$ cannot agree at two consecutive samples $t, t+1$:
   $$\frac{c_{ij}[t+1]}{c_{ij}[t]} \;=\; e^{i \nu_{ij}},$$
   which uniquely identifies $\nu_{ij} \in (-\pi, \pi)$ independently of $\Delta\phi_{ij}$.

---

## 3. Exact Failure Modes: Stripping `MF` (`RAW`) & Beyond-Nyquist Aliasing

### Theorem 3.1 (`raw_critical_cfo_threshold_pi`)
When `MF` is stripped (`RAW`, $\hat\nu \equiv 0$) on a centered burst of even length $W = 2H$ ($H = 256$) with cross-CFO difference $\Delta\omega = \pm g / W$ ($g \in (0, 2\pi)$):
1. The noiseless half-window sums $g^{h0}_{\text{RAW}} = \frac{1}{H}\sum_{t=0}^{H-1} e^{i(\Delta\phi + \Delta\omega \tau[t])}$ and $g^{h1}_{\text{RAW}} = \frac{1}{H}\sum_{t=H}^{2H-1} e^{i(\Delta\phi + \Delta\omega \tau[t])}$ equal
   $$g^{h0}_{\text{RAW}} = e^{i(\Delta\phi \mp g/4)} D_H(\pm g/W), \qquad g^{h1}_{\text{RAW}} = e^{i(\Delta\phi \pm g/4)} D_H(\pm g/W),$$
   where $D_H(\omega) = \frac{\sin(H\omega/2)}{H\sin(\omega/2)} > 0$ for $|\omega| < 2\pi/H$.
2. The `h0` $\mathbb{Z}_4$ quadrant boundary is crossed at $|\Delta\theta_{h0}| = g/4 > \pi/4 \iff g > \pi$.
3. The inter-half inner product $\operatorname{Re}(\overline{g^{h0}_{\text{RAW}}}\, g^{h1}_{\text{RAW}}) = D_H(g/W)^2 \cos(g/2)$ turns strictly negative at $g/2 > \pi/2 \iff g > \pi$.
4. At $g = 4.0\text{ rad} > \pi$, $\cos(2.0) \approx -0.4161 < 0$ flips all 4 cross-CFO edges negative on a `CLEAN` 4-slot page, collapsing `RAW` to `0/N` on `B2-jump` and `B2-comp`.

### Theorem 3.2 (`half_integer_nyquist_pi_inversion`)
For even burst length $W = 2H$ and centered time grid $\tau[t] = t - (W-1)/2 = t - H + \frac{1}{2}$:
$$\forall\, t \in \mathbb{Z}, \qquad \exp\!\big(i \cdot (2\pi) \cdot \tau[t]\big) \;=\; \exp\!\big(i \pi (2t - 2H + 1)\big) \;=\; -1.$$
Therefore, whenever true differential CFO aliases past Nyquist ($\nu_{\text{wrap}} = \Delta\omega - 2\pi \in (-\pi, \pi)$ for $\Delta\omega \in (\pi, 2\pi)$, e.g. $\Delta\omega = 1.15\pi \mapsto -0.85\pi$), derotating by $e^{-i \nu_{\text{wrap}} \tau[t]}$ multiplies every sample by $e^{i(2\pi)\tau[t]} = -1$, inducing an **exact $\pi$ phase inversion** (`0%` naive un-gated accuracy, `100%` $\pi$-flipped). Enforcing the physical admission bound $|\hat\nu| \le \nu_{\text{admit}}$ (`0.05` rad/sample in Stage 20C Suite 4) is therefore mandatory to reject aliased regimes.

---

## 4. Target Lean 4.36.0 (`mathlib4`) Signature Blueprint (Future Cloud-CI)

```lean
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Stage22_CFO_Identifiability

/-- Edge-only phase observation `c_ij(phi, g) = rho_ij * exp(i * ((phi j - phi i) + g * (tau j - tau i) + alpha i j))`. -/
noncomputable def edgeObs {n : ℕ} (rho alpha : Fin n → Fin n → ℝ)
    (tau phi : Fin n → ℝ) (g : ℝ) (i j : Fin n) : ℂ :=
  (rho i j : ℂ) * Complex.exp (Complex.I * (((phi j - phi i) + g * (tau j - tau i) + alpha i j : ℝ) : ℂ))

/-- Unit phase factor `U_ij(phi, g)`. -/
noncomputable def unitEdge {n : ℕ} (alpha : Fin n → Fin n → ℝ)
    (tau phi : Fin n → ℝ) (g : ℝ) (i j : Fin n) : ℂ :=
  Complex.exp (Complex.I * (((phi j - phi i) + g * (tau j - tau i) + alpha i j : ℝ) : ℂ))

/-- Triangle Wilson holonomy `W_ijk = U_ij * U_jk * U_ki`. -/
noncomputable def triangleHolonomy {n : ℕ} (alpha : Fin n → Fin n → ℝ)
    (tau phi : Fin n → ℝ) (g : ℝ) (i j k : Fin n) : ℂ :=
  unitEdge alpha tau phi g i j * unitEdge alpha tau phi g j k * unitEdge alpha tau phi g k i

/-- Gauge shift `(phi', g') = (phi - delta * tau, g + delta)`. -/
def gaugePhi {n : ℕ} (tau phi : Fin n → ℝ) (δ : ℝ) : Fin n → ℝ :=
  fun i => phi i - δ * tau i

/-- Theorem 1.1: Exact edge invariance under continuous CFO-node gauge shift. -/
theorem cfo_node_gauge_edge_invariance {n : ℕ} (rho alpha : Fin n → Fin n → ℝ)
    (tau phi : Fin n → ℝ) (g δ : ℝ) (i j : Fin n) :
    edgeObs rho alpha tau (gaugePhi tau phi δ) (g + δ) i j =
      edgeObs rho alpha tau phi g i j := sorry -- Cloud-CI proof: ring on phase argument

/-- Theorem 1.2: Exact triangle Wilson holonomy invariance. -/
theorem cfo_node_gauge_holonomy_invariance {n : ℕ} (alpha : Fin n → Fin n → ℝ)
    (tau phi : Fin n → ℝ) (g δ : ℝ) (i j k : Fin n) :
    triangleHolonomy alpha tau (gaugePhi tau phi δ) (g + δ) i j k =
      triangleHolonomy alpha tau phi g i j k := sorry -- Cloud-CI proof: congr from Theorem 1.1

/-- Theorem 3.2: Half-integer centered time grid produces exact -1 sign under 2*pi Nyquist alias. -/
theorem half_integer_nyquist_pi_inversion (H : ℕ) (t : ℤ) :
    Complex.exp (Complex.I * ((2 * Real.pi * ((t : ℝ) - (H : ℝ) + (1 / 2 : ℝ)) : ℝ) : ℂ)) = -1 :=
  sorry -- Cloud-CI proof: exp(I * (2*pi*(t-H) + pi)) = exp(I*pi) = -1

end Stage22_CFO_Identifiability
```

*Note: All numerical counterparts (`max_abs_diff < 1e-14`, `RAW` critical transition at $g = \pi$, `1.15\pi` exact $\pi$-inversion, Q4 aliasing) are machine-verified on CPU by `cfo_identifiability_audit.py` and `tests/test_stage22_phys_1b.py`.*
