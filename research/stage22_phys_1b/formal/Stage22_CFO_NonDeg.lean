import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# EM-FloatFormer Stage 22B Cloud-CI Formal Theorems (`Stage22_CFO_NonDeg`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
formalization of Astra 6.3 §6.2 / §6.4 and `CFO_IDENTIFIABILITY_SPEC.md`, engineered
to compile cleanly under `-DwarningAsError=true` and pass strict 1:1 transitive kernel
audit against `{propext, Classical.choice, Quot.sound}`.

## Public Theorems

1. `edge_only_cfo_gauge_nonidentifiability`:
   Under edge-only phase observations `θ_{ij}(φ, g) = (φ j - φ i) + g * (τ j - τ i)`
   (clean and with optional defect `α_{ij}`), the continuous CFO–node-gauge shift
   `φ'_i = φ_i - δ * τ_i`, `g' = g + δ` leaves every directed edge phase, every
   triangle holonomy sum, every complex `edgeObs` / `unitEdge` / `triangleHolonomy`
   via `Complex.exp`, and every deterministic edge-only operator `F(edgeObs)`
   identically invariant for all `δ : ℝ` while producing distinct parameters whenever
   `δ ≠ 0` (and distinct node potentials whenever `τ` is non-constant). Also certifies
   per-slot single-half coboundary invariance.
2. `intraburst_two_half_breaks_gauge`:
   Under intra-burst two-half-window observations at centered offset `±Δτ ≠ 0`, the
   half-window phase difference `θ^{(+)} - θ^{(-)} = 2 * g * Δτ` (and its complex
   conjugate cross-product `conj(U^{(-)}) * U^{(+)} = exp(i * 2 * g * Δτ)`) cancels
   `φ j - φ i` and `g * (τ j - τ i)` identically, uniquely recovers `g` and
   `φ j - φ i` whenever `Δτ ≠ 0`, and strictly breaks the continuous node-gauge
   degeneracy for every `δ ≠ 0`. Also certifies the half-integer centered-grid
   Nyquist `π`-inversion identity `exp(i * 2π * (t - H + 1/2)) = -1`.
3. `b2_nondeg64_zero_single_edge_mi`:
   On the 4-node `ℤ₄⁴` potential space (`256` states) and canonical quotient
   `ℤ₄⁴ / ℤ₄ ≅ ℤ₄³` (`64` states), for ANY four-distinct-node directed edge pair
   `(u → v, w → z)` (`{u, v} ∩ {w, z} = ∅`, `u ≠ v`, `w ≠ z`) and ANY non-self-loop
   single edge `a → b` (`a ≠ b`), fixing `k(a → b) = c` leaves the target sum
   `r = k(u → v) + k(w → z) + d (mod 4)` strictly uniform over all 4 residues:
   exact edge marginal `64/256` (`16/64` on quotient), exact target marginal `64/256`
   (`16/64`), exact joint fiber `16/256` (`4/64`, i.e. `16/64 = 4/16 = 1/4` conditioned
   on `k(a → b) = c`), exact `0` single-edge mutual information, and exact `1/4` Bayes
   accuracy (`64/256`, `16/64`) for every deterministic single-edge predictor `f`.
4. `b2_collapsible_edge_pairs_exact_count`:
   On the 12-edge no-self-loop directed edge-pair space `E12 × E12` (`144` ordered
   pairs), exact partition counts: `72/144` (`50%`) collapsible (`12` reverse +
   `12` duplicate + `48` telescoping), `48/144` (`1/3`) shared-node non-telescoping,
   and `24/144` (`1/6`) four-distinct-node non-degenerate; plus exact equivalence
   between the `fourDistinctNodes` class and `FourDistinct`, and an explicit `≤ 1`-edge
   algebraic collapse witness for every collapsible pair.
5. `deterministic_frontend_host_bound`:
   Astra 6.3 §6.4 deterministic conditional accuracy bound on any finite sample
   `s : Finset Ω` and deterministic host `H`:
   `|Acc(H ∘ T_E) - Acc(H ∘ T_*)| ≤ Pr(T_E ≠ T_*)` in exact `ℕ`/`ℤ` counting form,
   uniform empirical `ℝ` form (`empAcc` / `empDisagree`), and general non-negative
   weighted paired-query form (`weightedAcc` / `weightedDisagree`), together with
   exact zero-disagreement equality and a universal sharpness witness attaining equality.
-/

namespace Stage22_CFO_NonDeg

open scoped BigOperators

/-! ## Section 1: Edge-Only CFO–Node-Gauge Non-Identifiability -/

/-- Directed edge phase observation `θ_{ij}(φ, g) = (φ j - φ i) + g * (τ j - τ i)`. -/
def edgePhase {n : ℕ} (tau phi : Fin n → ℝ) (g : ℝ) (i j : Fin n) : ℝ :=
  (phi j - phi i) + g * (tau j - tau i)

/-- Directed edge phase observation with optional edge-space defect `α_{ij}`. -/
def edgePhaseDefect {n : ℕ} (alpha : Fin n → Fin n → ℝ)
    (tau phi : Fin n → ℝ) (g : ℝ) (i j : Fin n) : ℝ :=
  edgePhase tau phi g i j + alpha i j

/-- Continuous CFO–node-gauge shift `φ'_i = φ_i - δ * τ_i`. -/
def cfoGaugePhi {n : ℕ} (tau phi : Fin n → ℝ) (δ : ℝ) : Fin n → ℝ :=
  fun i => phi i - δ * tau i

/-- Complex edge-only observation `c_{ij}(φ, g) = ρ_{ij} * exp(i * θ_{ij}(φ, g))`. -/
noncomputable def edgeObs {n : ℕ} (rho alpha : Fin n → Fin n → ℝ)
    (tau phi : Fin n → ℝ) (g : ℝ) (i j : Fin n) : ℂ :=
  (rho i j : ℂ) * Complex.exp (((edgePhaseDefect alpha tau phi g i j : ℝ) : ℂ) * Complex.I)

/-- Unit-modulus complex edge phase factor `U_{ij}(φ, g) = exp(i * θ_{ij}(φ, g))`. -/
noncomputable def unitEdge {n : ℕ} (alpha : Fin n → Fin n → ℝ)
    (tau phi : Fin n → ℝ) (g : ℝ) (i j : Fin n) : ℂ :=
  Complex.exp (((edgePhaseDefect alpha tau phi g i j : ℝ) : ℂ) * Complex.I)

/-- Complex 3-point triangle Wilson holonomy `W_{ijk} = U_{ij} * U_{jk} * U_{ki}`. -/
noncomputable def triangleHolonomy {n : ℕ} (alpha : Fin n → Fin n → ℝ)
    (tau phi : Fin n → ℝ) (g : ℝ) (i j k : Fin n) : ℂ :=
  unitEdge alpha tau phi g i j * unitEdge alpha tau phi g j k * unitEdge alpha tau phi g k i

/-- Per-slot single-half edge phase `(φ j - φ i) + (ω j - ω i) * τ₀` at centroid `τ₀`. -/
def singleHalfEdgePhase {n : ℕ} (τ₀ : ℝ) (phi omega : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (phi j - phi i) + (omega j - omega i) * τ₀

/-- **Theorem 1 (`edge_only_cfo_gauge_nonidentifiability`)**:
Under edge-only phase observations `θ_{ij}(φ, g) = (φ j - φ i) + g * (τ j - τ i)`,
shifting `φ'_i = φ_i - δ * τ_i` and `g' = g + δ`:
1. leaves every real directed edge phase `θ_{ij}` and every triangle holonomy sum
   `θ_{ij} + θ_{jk} + θ_{ki}` identically invariant (with the clean triangle sum `= 0`);
2. leaves every defective real edge phase, complex edge observation `edgeObs`, unit
   edge `unitEdge`, and complex triangle Wilson holonomy `triangleHolonomy` identically
   invariant via `Complex.exp`, with `W_{ijk} = exp(i * (α_{ij} + α_{jk} + α_{ki}))`
   (`= 1` when `α ≡ 0`);
3. maps both parameter worlds to identical outputs under every deterministic edge-only
   operator `F(edgeObs)`, while `δ ≠ 0` strictly separates `g + δ ≠ g` (and separates
   `φ' ≠ φ` whenever `τ` is non-constant);
4. leaves per-slot single-half coboundary phases invariant under `φ'_m = φ_m - δ_m * τ₀`,
   `ω'_m = ω_m + δ_m`. -/
theorem edge_only_cfo_gauge_nonidentifiability :
    (∀ {n : ℕ} (tau phi : Fin n → ℝ) (g δ : ℝ) (i j k : Fin n),
      edgePhase tau (cfoGaugePhi tau phi δ) (g + δ) i j = edgePhase tau phi g i j ∧
      edgePhase tau phi g i j + edgePhase tau phi g j k + edgePhase tau phi g k i = 0 ∧
      edgePhase tau (cfoGaugePhi tau phi δ) (g + δ) i j +
        edgePhase tau (cfoGaugePhi tau phi δ) (g + δ) j k +
        edgePhase tau (cfoGaugePhi tau phi δ) (g + δ) k i =
      edgePhase tau phi g i j + edgePhase tau phi g j k + edgePhase tau phi g k i) ∧
    (∀ {n : ℕ} (rho alpha : Fin n → Fin n → ℝ) (tau phi : Fin n → ℝ) (g δ : ℝ) (i j k : Fin n),
      edgePhaseDefect alpha tau (cfoGaugePhi tau phi δ) (g + δ) i j =
        edgePhaseDefect alpha tau phi g i j ∧
      edgePhaseDefect alpha tau phi g i j + edgePhaseDefect alpha tau phi g j k +
        edgePhaseDefect alpha tau phi g k i = alpha i j + alpha j k + alpha k i ∧
      edgeObs rho alpha tau (cfoGaugePhi tau phi δ) (g + δ) i j =
        edgeObs rho alpha tau phi g i j ∧
      unitEdge alpha tau (cfoGaugePhi tau phi δ) (g + δ) i j =
        unitEdge alpha tau phi g i j ∧
      triangleHolonomy alpha tau (cfoGaugePhi tau phi δ) (g + δ) i j k =
        triangleHolonomy alpha tau phi g i j k ∧
      triangleHolonomy alpha tau phi g i j k =
        Complex.exp (((alpha i j + alpha j k + alpha k i : ℝ) : ℂ) * Complex.I) ∧
      triangleHolonomy (fun _ _ => 0) tau phi g i j k = 1) ∧
    (∀ {n : ℕ} {β : Type*} (rho alpha : Fin n → Fin n → ℝ) (tau phi : Fin n → ℝ) (g δ : ℝ)
      (F : (Fin n → Fin n → ℂ) → β),
      F (edgeObs rho alpha tau (cfoGaugePhi tau phi δ) (g + δ)) =
        F (edgeObs rho alpha tau phi g) ∧
      (δ ≠ 0 → g + δ ≠ g ∧
        (∀ i j : Fin n, tau i ≠ tau j → cfoGaugePhi tau phi δ ≠ phi))) ∧
    (∀ {n : ℕ} (τ₀ : ℝ) (phi omega delta : Fin n → ℝ) (i j k : Fin n),
      singleHalfEdgePhase τ₀ (fun m => phi m - delta m * τ₀) (fun m => omega m + delta m) i j =
        singleHalfEdgePhase τ₀ phi omega i j ∧
      singleHalfEdgePhase τ₀ phi omega i j +
        singleHalfEdgePhase τ₀ phi omega j k +
        singleHalfEdgePhase τ₀ phi omega k i = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ tau phi g δ i j k
    refine ⟨?_, ?_, ?_⟩
    · unfold edgePhase cfoGaugePhi
      ring
    · unfold edgePhase
      ring
    · unfold edgePhase cfoGaugePhi
      ring
  · intro n rho alpha tau phi g δ i j k
    have hph : ∀ a b : Fin n,
        edgePhaseDefect alpha tau (cfoGaugePhi tau phi δ) (g + δ) a b =
          edgePhaseDefect alpha tau phi g a b := by
      intro a b
      unfold edgePhaseDefect edgePhase cfoGaugePhi
      ring
    have htri :
        edgePhaseDefect alpha tau phi g i j + edgePhaseDefect alpha tau phi g j k +
          edgePhaseDefect alpha tau phi g k i = alpha i j + alpha j k + alpha k i := by
      unfold edgePhaseDefect edgePhase
      ring
    have hobs :
        edgeObs rho alpha tau (cfoGaugePhi tau phi δ) (g + δ) i j =
          edgeObs rho alpha tau phi g i j := by
      unfold edgeObs
      rw [hph i j]
    have hunit : ∀ a b : Fin n,
        unitEdge alpha tau (cfoGaugePhi tau phi δ) (g + δ) a b =
          unitEdge alpha tau phi g a b := by
      intro a b
      unfold unitEdge
      rw [hph a b]
    have hhol_inv :
        triangleHolonomy alpha tau (cfoGaugePhi tau phi δ) (g + δ) i j k =
          triangleHolonomy alpha tau phi g i j k := by
      unfold triangleHolonomy
      rw [hunit i j, hunit j k, hunit k i]
    have hhol_val : ∀ α' : Fin n → Fin n → ℝ,
        triangleHolonomy α' tau phi g i j k =
          Complex.exp (((α' i j + α' j k + α' k i : ℝ) : ℂ) * Complex.I) := by
      intro α'
      unfold triangleHolonomy unitEdge
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have htri' :
          edgePhaseDefect α' tau phi g i j + edgePhaseDefect α' tau phi g j k +
            edgePhaseDefect α' tau phi g k i = α' i j + α' j k + α' k i := by
        unfold edgePhaseDefect edgePhase
        ring
      rw [← htri', Complex.ofReal_add, Complex.ofReal_add]
      ring
    have hhol_clean : triangleHolonomy (fun _ _ => 0) tau phi g i j k = 1 := by
      rw [hhol_val (fun _ _ => 0)]
      have h0 : ((0 : ℝ) + 0 + 0 : ℝ) = 0 := by norm_num
      rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    exact ⟨hph i j, htri, hobs, hunit i j, hhol_inv, hhol_val alpha, hhol_clean⟩
  · intro _ _ rho alpha tau phi g δ F
    have hmat :
        edgeObs rho alpha tau (cfoGaugePhi tau phi δ) (g + δ) = edgeObs rho alpha tau phi g := by
      funext i j
      unfold edgeObs
      have hph :
          edgePhaseDefect alpha tau (cfoGaugePhi tau phi δ) (g + δ) i j =
            edgePhaseDefect alpha tau phi g i j := by
        unfold edgePhaseDefect edgePhase cfoGaugePhi
        ring
      rw [hph]
    refine ⟨congrArg F hmat, ?_⟩
    intro hδ
    refine ⟨fun h => hδ (by linarith), ?_⟩
    intro i j htau hEq
    have hi : phi i - δ * tau i = phi i := congrArg (fun f => f i) hEq
    have hj : phi j - δ * tau j = phi j := congrArg (fun f => f j) hEq
    have hsub : tau i - tau j ≠ 0 := fun h0 => htau (by linarith)
    have hmul : δ * (tau i - tau j) = 0 := by
      have h1 : δ * tau i = 0 := by linarith
      have h2 : δ * tau j = 0 := by linarith
      calc δ * (tau i - tau j) = δ * tau i - δ * tau j := by ring
        _ = 0 - 0 := by rw [h1, h2]
        _ = 0 := by ring
    exact mul_ne_zero hδ hsub hmul
  · intro _ τ₀ phi omega delta i j k
    exact ⟨by unfold singleHalfEdgePhase; ring, by unfold singleHalfEdgePhase; ring⟩

/-! ## Section 2: Intra-Burst Two-Half-Window Gauge Breaking & Nyquist π-Inversion -/

/-- Intra-burst half-window directed edge phase at centered offset `Δτ`:
`θ_{ij}(φ, g; Δτ) = (φ j - φ i) + g * (τ j - τ i) + g * Δτ`.
Setting `τ = fun _ => 0` yields pure intra-burst `(φ j - φ i) + g * Δτ`; evaluating at
`±Δτ` gives the two half-window observations `θ^{(+)}` and `θ^{(-)}`. -/
def halfWindowPhase {n : ℕ} (tau phi : Fin n → ℝ) (g Δτ : ℝ) (i j : Fin n) : ℝ :=
  edgePhase tau phi g i j + g * Δτ

/-- Complex unit-modulus half-window observation `exp(i * θ_{ij}(φ, g; Δτ))`. -/
noncomputable def halfWindowUnit {n : ℕ} (tau phi : Fin n → ℝ) (g Δτ : ℝ) (i j : Fin n) : ℂ :=
  Complex.exp (((halfWindowPhase tau phi g Δτ i j : ℝ) : ℂ) * Complex.I)

private lemma conj_exp_mul_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [h1, h2]
  apply Complex.ext
  · simp only [Complex.conj_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.conj_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma exp_two_pi_mul_I :
    Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  have h2 : (2 * Real.pi : ℝ) = Real.pi + Real.pi := by ring
  rw [h2, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma exp_neg_two_pi_mul_I :
    Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
  have hprod :
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hz :
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I +
          ((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I = 0 := by
      rw [Complex.ofReal_neg]
      ring
    rw [hz, Complex.exp_zero]
  rw [exp_two_pi_mul_I, one_mul] at hprod
  exact hprod

private lemma exp_nat_two_pi_mul_I : ∀ n : ℕ,
    Complex.exp ((((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1
  | 0 => by
      have h0 : (((0 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) = 0 := by
        rw [Nat.cast_zero]
        ring
      rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  | n + 1 => by
      have hstep : ((((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) : ℝ) =
          (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hstep, Complex.ofReal_add, add_mul, Complex.exp_add,
        exp_nat_two_pi_mul_I n, exp_two_pi_mul_I, one_mul]

private lemma exp_neg_nat_two_pi_mul_I : ∀ n : ℕ,
    Complex.exp ((((-(n : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1
  | 0 => by
      have h0 : ((-((0 : ℕ) : ℝ)) * (2 * Real.pi) : ℝ) = 0 := by
        rw [Nat.cast_zero]
        ring
      rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  | n + 1 => by
      have hstep : ((-(((n + 1 : ℕ) : ℝ))) * (2 * Real.pi) : ℝ) =
          (-(n : ℝ)) * (2 * Real.pi) + (-(2 * Real.pi)) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hstep, Complex.ofReal_add, add_mul, Complex.exp_add,
        exp_neg_nat_two_pi_mul_I n, exp_neg_two_pi_mul_I, one_mul]

/-- **Theorem 2 (`intraburst_two_half_breaks_gauge`)**:
Under intra-burst two-half-window observations at centered offset `±Δτ`:
1. The half-window phase difference `θ^{(+)} - θ^{(-)} = 2 * g * Δτ` cancels `φ j - φ i`
   and `g * (τ j - τ i)` identically; the average `(θ^{(+)} + θ^{(-)}) / 2` equals the
   centered edge phase `edgePhase tau phi g i j`; and the complex conjugate cross-product
   satisfies `conj(U^{(-)}) * U^{(+)} = exp(i * 2 * g * Δτ)`;
2. Whenever `Δτ ≠ 0`, `g = (θ^{(+)} - θ^{(-)}) / (2 * Δτ)` and `φ j - φ i` are uniquely
   recovered from `(θ^{(+)}, θ^{(-)})`, any two parameter worlds with equal two-half
   observations satisfy `g' = g` and `φ' j - φ' i = φ j - φ i`, and every nontrivial
   CFO–node-gauge shift (`δ ≠ 0`) strictly changes both `θ^{(+)}` and `θ^{(+)} - θ^{(-)}`;
3. On any even centered burst grid `τ[t] = t - H + 1/2`, a `2π` Nyquist alias multiplies
   every complex sample by `exp(i * 2π * τ[t]) = -1` (exact `π`-inversion). -/
theorem intraburst_two_half_breaks_gauge :
    (∀ {n : ℕ} (tau phi : Fin n → ℝ) (g Δτ : ℝ) (i j : Fin n),
      halfWindowPhase tau phi g Δτ i j - halfWindowPhase tau phi g (-Δτ) i j = 2 * g * Δτ ∧
      (halfWindowPhase tau phi g Δτ i j + halfWindowPhase tau phi g (-Δτ) i j) / 2 =
        edgePhase tau phi g i j ∧
      starRingEnd ℂ (halfWindowUnit tau phi g (-Δτ) i j) * halfWindowUnit tau phi g Δτ i j =
        Complex.exp (((2 * g * Δτ : ℝ) : ℂ) * Complex.I)) ∧
    (∀ {n : ℕ} (tau phi : Fin n → ℝ) (g Δτ : ℝ) (i j : Fin n),
      Δτ ≠ 0 →
      (halfWindowPhase tau phi g Δτ i j - halfWindowPhase tau phi g (-Δτ) i j) / (2 * Δτ) = g ∧
      (halfWindowPhase tau phi g Δτ i j + halfWindowPhase tau phi g (-Δτ) i j) / 2 -
        ((halfWindowPhase tau phi g Δτ i j - halfWindowPhase tau phi g (-Δτ) i j) / (2 * Δτ)) *
          (tau j - tau i) = phi j - phi i ∧
      (∀ (phi' : Fin n → ℝ) (g' : ℝ),
        halfWindowPhase tau phi' g' Δτ i j = halfWindowPhase tau phi g Δτ i j →
        halfWindowPhase tau phi' g' (-Δτ) i j = halfWindowPhase tau phi g (-Δτ) i j →
        g' = g ∧ phi' j - phi' i = phi j - phi i) ∧
      (∀ δ : ℝ, δ ≠ 0 →
        halfWindowPhase tau (cfoGaugePhi tau phi δ) (g + δ) Δτ i j ≠
          halfWindowPhase tau phi g Δτ i j ∧
        (halfWindowPhase tau (cfoGaugePhi tau phi δ) (g + δ) Δτ i j -
          halfWindowPhase tau (cfoGaugePhi tau phi δ) (g + δ) (-Δτ) i j) ≠
        (halfWindowPhase tau phi g Δτ i j - halfWindowPhase tau phi g (-Δτ) i j))) ∧
    (∀ (H t : ℕ),
      Complex.exp (((2 * Real.pi * ((t : ℝ) - (H : ℝ) + (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) =
        -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ tau phi g Δτ i j
    refine ⟨by unfold halfWindowPhase edgePhase; ring,
      by unfold halfWindowPhase edgePhase; ring, ?_⟩
    unfold halfWindowUnit
    rw [conj_exp_mul_I, ← Complex.exp_add]
    congr 1
    have hsum :
        -halfWindowPhase tau phi g (-Δτ) i j + halfWindowPhase tau phi g Δτ i j = 2 * g * Δτ := by
      unfold halfWindowPhase edgePhase
      ring
    rw [← add_mul, ← Complex.ofReal_add, hsum]
  · intro n tau phi g Δτ i j hΔτ
    have h2d : (2 * Δτ : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hΔτ
    have hrec : ∀ (φ : Fin n → ℝ) (g₀ : ℝ),
        (halfWindowPhase tau φ g₀ Δτ i j - halfWindowPhase tau φ g₀ (-Δτ) i j) / (2 * Δτ) = g₀ := by
      intro φ g₀
      have hd :
          halfWindowPhase tau φ g₀ Δτ i j - halfWindowPhase tau φ g₀ (-Δτ) i j = 2 * g₀ * Δτ := by
        unfold halfWindowPhase edgePhase
        ring
      rw [hd, div_eq_iff h2d]
      ring
    refine ⟨hrec phi g, ?_, ?_, ?_⟩
    · rw [hrec phi g]
      unfold halfWindowPhase edgePhase
      ring
    · intro phi' g' hplus hminus
      have hg : g' = g := by
        have h1 := hrec phi' g'
        have h2 := hrec phi g
        rw [hplus, hminus] at h1
        exact h1.symm.trans h2
      have hphi : phi' j - phi' i = phi j - phi i := by
        rw [hg] at hplus
        unfold halfWindowPhase edgePhase at hplus
        linarith
      exact ⟨hg, hphi⟩
    · intro δ hδ
      refine ⟨?_, ?_⟩
      · intro hEq
        have hsub :
            halfWindowPhase tau (cfoGaugePhi tau phi δ) (g + δ) Δτ i j -
              halfWindowPhase tau phi g Δτ i j = δ * Δτ := by
          unfold halfWindowPhase edgePhase cfoGaugePhi
          ring
        have h0 :
            halfWindowPhase tau (cfoGaugePhi tau phi δ) (g + δ) Δτ i j -
              halfWindowPhase tau phi g Δτ i j = 0 := by
          rw [hEq, sub_self]
        exact mul_ne_zero hδ hΔτ (hsub.symm.trans h0)
      · intro hEq
        have h1 := hrec (cfoGaugePhi tau phi δ) (g + δ)
        have h2 := hrec phi g
        rw [hEq] at h1
        have hgd : g + δ = g := h1.symm.trans h2
        exact hδ (by linarith)
  · intro H t
    have harg : (2 * Real.pi * ((t : ℝ) - (H : ℝ) + (1 / 2 : ℝ)) : ℝ) =
        (t : ℝ) * (2 * Real.pi) + (-(H : ℝ)) * (2 * Real.pi) + Real.pi := by
      ring
    rw [harg, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul,
      Complex.exp_add, Complex.exp_add,
      exp_nat_two_pi_mul_I t, exp_neg_nat_two_pi_mul_I H, Complex.exp_pi_mul_I]
    ring

/-! ## Section 3: `B2_NONDEG64` Zero Single-Edge Mutual Information & `1/4` Bayes Ceiling -/

/-- Exact addition modulo 4 on `Fin 4`. -/
def z4Add (a b : Fin 4) : Fin 4 :=
  ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Exact negation modulo 4 on `Fin 4`. -/
def z4Neg (a : Fin 4) : Fin 4 :=
  ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Exact subtraction modulo 4 on `Fin 4`. -/
def z4Sub (a b : Fin 4) : Fin 4 :=
  z4Add a (z4Neg b)

/-- Canonical 4-node potential `Fin 4 → Fin 4` constructed from 4 coordinates. -/
def mkState4 (p0 p1 p2 p3 : Fin 4) : Fin 4 → Fin 4 :=
  fun i => match i.val with
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | _ => p3

/-- Exact count of states in `ℤ₄⁴` (`256` total) satisfying Boolean predicate `P`. -/
def countStates4 (P : (Fin 4 → Fin 4) → Bool) : ℕ :=
  ∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
    if P (mkState4 p0 p1 p2 p3) then 1 else 0

/-- Exact count of canonical quotient states in `ℤ₄⁴ / ℤ₄ ≅ ℤ₄³` (`p 0 = 0`, `64` total)
satisfying Boolean predicate `P`. -/
def countQuot4 (P : (Fin 4 → Fin 4) → Bool) : ℕ :=
  ∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
    if P (mkState4 0 q1 q2 q3) then 1 else 0

/-- Directed mod-4 potential edge `k(i → j) = (p j - p i) mod 4`. -/
def edgeZ4 (p : Fin 4 → Fin 4) (i j : Fin 4) : Fin 4 :=
  z4Sub (p j) (p i)

/-- Composite target sum `r = k(u → v) + k(w → z) + d (mod 4)`. -/
def targetSum (p : Fin 4 → Fin 4) (u v w z d : Fin 4) : Fin 4 :=
  z4Add (z4Add (edgeZ4 p u v) (edgeZ4 p w z)) d

/-- Pairwise distinctness of four nodes `{u, v, w, z}` in `Fin 4`
(equivalently `{u, v} ∩ {w, z} = ∅` with `u ≠ v` and `w ≠ z`). -/
def FourDistinct (u v w z : Fin 4) : Prop :=
  u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z

/-- Single-coordinate update of a 4-node potential `p : Fin 4 → Fin 4`. -/
def update4 (p : Fin 4 → Fin 4) (k val : Fin 4) : Fin 4 → Fin 4 :=
  fun i => if i = k then val else p i

/-- Exact single-edge mutual information `I(K_{a→b}; R)` (in nats) over uniform `ℤ₄⁴`. -/
noncomputable def singleEdgeMI (u v w z a b d : Fin 4) : ℝ :=
  ∑ c : Fin 4, ∑ t : Fin 4,
    let pJoint : ℝ :=
      (countStates4 (fun p => edgeZ4 p a b == c && targetSum p u v w z d == t) : ℝ) / 256
    let pEdge : ℝ := (countStates4 (fun p => edgeZ4 p a b == c) : ℝ) / 256
    let pTarg : ℝ := (countStates4 (fun p => targetSum p u v w z d == t) : ℝ) / 256
    pJoint * Real.log (pJoint / (pEdge * pTarg))

/-- Exact single-edge mutual information `I(K_{a→b}; R)` (in nats) over uniform quotient
`ℤ₄⁴ / ℤ₄ ≅ ℤ₄³`. -/
noncomputable def singleEdgeMIQuot (u v w z a b d : Fin 4) : ℝ :=
  ∑ c : Fin 4, ∑ t : Fin 4,
    let pJoint : ℝ :=
      (countQuot4 (fun p => edgeZ4 p a b == c && targetSum p u v w z d == t) : ℝ) / 64
    let pEdge : ℝ := (countQuot4 (fun p => edgeZ4 p a b == c) : ℝ) / 64
    let pTarg : ℝ := (countQuot4 (fun p => targetSum p u v w z d == t) : ℝ) / 64
    pJoint * Real.log (pJoint / (pEdge * pTarg))

private lemma z4Add_comm (a b : Fin 4) : z4Add a b = z4Add b a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Add_assoc (a b c : Fin 4) : z4Add (z4Add a b) c = z4Add a (z4Add b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma z4Add_zero (a : Fin 4) : z4Add a 0 = a := by
  fin_cases a <;> decide

private lemma z4Add_right_comm (a b c : Fin 4) :
    z4Add (z4Add a b) c = z4Add (z4Add a c) b := by
  rw [z4Add_assoc, z4Add_comm b c, ← z4Add_assoc]

private lemma z4Sub_add_cancel (a b : Fin 4) : z4Add (z4Sub a b) b = a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Add_sub_cancel (a b : Fin 4) : z4Sub (z4Add a b) b = a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Sub_shift (s a b : Fin 4) : z4Sub (z4Add s a) (z4Add s b) = z4Sub a b := by
  fin_cases s <;> fin_cases a <;> fin_cases b <;> decide

private lemma z4Sub_add_assoc (a b c : Fin 4) : z4Add (z4Sub a b) c = z4Sub (z4Add a c) b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma z4Sub_add_rev (a b : Fin 4) : z4Add (z4Sub b a) (z4Sub a b) = 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Sub_telescope (a b c : Fin 4) : z4Add (z4Sub b a) (z4Sub c b) = z4Sub c a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma sum_z4Add_right_one (a target : Fin 4) :
    (∑ x : Fin 4, if z4Add a x == target then (1 : ℕ) else 0) = 1 := by
  rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases target <;> decide

private lemma sum_z4Sub_right_one (a target : Fin 4) :
    (∑ x : Fin 4, if z4Sub a x == target then (1 : ℕ) else 0) = 1 := by
  rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases target <;> decide

private lemma sum_z4Sub_left_one (b target : Fin 4) :
    (∑ x : Fin 4, if z4Sub x b == target then (1 : ℕ) else 0) = 1 := by
  rw [Fin.sum_univ_four]
  fin_cases b <;> fin_cases target <;> decide

private lemma sum_fin4_const_nat (c : ℕ) : (∑ _ : Fin 4, c) = 4 * c := by
  rw [Fin.sum_univ_four]
  omega

private lemma sum_fin4_z4Add_shift (s : Fin 4) (f : Fin 4 → ℕ) :
    (∑ x : Fin 4, f (z4Add s x)) = ∑ x : Fin 4, f x := by
  refine Finset.sum_bij' (fun a _ => z4Add s a) (fun b _ => z4Sub b s)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun a _ => by rw [z4Add_comm s a, z4Add_sub_cancel])
    (fun b _ => by rw [z4Add_comm s (z4Sub b s), z4Sub_add_cancel])
    (fun _ _ => rfl)

private lemma countStates4_eq_four_mul_quot (P : (Fin 4 → Fin 4) → Bool)
    (hshift : ∀ (s q1 q2 q3 : Fin 4),
      P (mkState4 s (z4Add s q1) (z4Add s q2) (z4Add s q3)) = P (mkState4 0 q1 q2 q3)) :
    countStates4 P = 4 * countQuot4 P := by
  unfold countStates4 countQuot4
  have hinner : ∀ p0 : Fin 4,
      (∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
        if P (mkState4 p0 p1 p2 p3) then (1 : ℕ) else 0) =
      ∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if P (mkState4 0 q1 q2 q3) then 1 else 0 := by
    intro p0
    rw [← sum_fin4_z4Add_shift p0]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [← sum_fin4_z4Add_shift p0]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [← sum_fin4_z4Add_shift p0]
    refine Finset.sum_congr rfl fun q3 _ => ?_
    rw [hshift p0 q1 q2 q3]
  have hrew :
      (∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
        if P (mkState4 p0 p1 p2 p3) then (1 : ℕ) else 0) =
      ∑ _ : Fin 4, ∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if P (mkState4 0 q1 q2 q3) then 1 else 0 :=
    Finset.sum_congr rfl fun p0 _ => hinner p0
  rw [hrew, sum_fin4_const_nat]

private lemma fin4_elim {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (k : Fin 4) : P k := by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma edgeZ4_shift (s q1 q2 q3 u v : Fin 4) :
    edgeZ4 (mkState4 s (z4Add s q1) (z4Add s q2) (z4Add s q3)) u v =
      edgeZ4 (mkState4 0 q1 q2 q3) u v := by
  have hm : ∀ i : Fin 4,
      mkState4 s (z4Add s q1) (z4Add s q2) (z4Add s q3) i = z4Add s (mkState4 0 q1 q2 q3 i) := by
    intro i
    revert i
    refine fin4_elim ?_ ?_ ?_ ?_
    · exact (z4Add_zero s).symm
    · rfl
    · rfl
    · rfl
  unfold edgeZ4
  rw [hm v, hm u, z4Sub_shift]

private lemma targetSum_shift (s q1 q2 q3 u v w z d : Fin 4) :
    targetSum (mkState4 s (z4Add s q1) (z4Add s q2) (z4Add s q3)) u v w z d =
      targetSum (mkState4 0 q1 q2 q3) u v w z d := by
  unfold targetSum
  rw [edgeZ4_shift, edgeZ4_shift]

private lemma fin4_beq_self (a : Fin 4) : (a == a) = true := by
  fin_cases a <;> decide

private lemma fin4_beq_eq_true {a b : Fin 4} (h : a = b) : (a == b) = true := by
  subst h
  exact fin4_beq_self a

private lemma fin4_beq_eq_false {a b : Fin 4} (h : a ≠ b) : (a == b) = false := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

private lemma sum_if_const_nat {α : Type*} (s : Finset α) (b : Bool) (f : α → ℕ) :
    (∑ x ∈ s, if b then f x else 0) = if b then ∑ x ∈ s, f x else 0 := by
  cases b
  · simp
  · rfl

private lemma update4_self (p : Fin 4 → Fin 4) (k val : Fin 4) :
    update4 p k val k = val :=
  ite_eq_left rfl

private lemma update4_ne (p : Fin 4 → Fin 4) {k i : Fin 4} (h : i ≠ k) (val : Fin 4) :
    update4 p k val i = p i :=
  ite_eq_right h

private lemma update4_mkState4_0 (p0 p1 p2 p3 val : Fin 4) :
    update4 (mkState4 p0 p1 p2 p3) 0 val = mkState4 val p1 p2 p3 := by
  funext i
  revert i
  refine fin4_elim ?_ ?_ ?_ ?_
  · exact update4_self _ 0 val
  · exact update4_ne _ (by decide) val
  · exact update4_ne _ (by decide) val
  · exact update4_ne _ (by decide) val

private lemma update4_mkState4_1 (p0 p1 p2 p3 val : Fin 4) :
    update4 (mkState4 p0 p1 p2 p3) 1 val = mkState4 p0 val p2 p3 := by
  funext i
  revert i
  refine fin4_elim ?_ ?_ ?_ ?_
  · exact update4_ne _ (by decide) val
  · exact update4_self _ 1 val
  · exact update4_ne _ (by decide) val
  · exact update4_ne _ (by decide) val

private lemma update4_mkState4_2 (p0 p1 p2 p3 val : Fin 4) :
    update4 (mkState4 p0 p1 p2 p3) 2 val = mkState4 p0 p1 val p3 := by
  funext i
  revert i
  refine fin4_elim ?_ ?_ ?_ ?_
  · exact update4_ne _ (by decide) val
  · exact update4_ne _ (by decide) val
  · exact update4_self _ 2 val
  · exact update4_ne _ (by decide) val

private lemma update4_mkState4_3 (p0 p1 p2 p3 val : Fin 4) :
    update4 (mkState4 p0 p1 p2 p3) 3 val = mkState4 p0 p1 p2 val := by
  funext i
  revert i
  refine fin4_elim ?_ ?_ ?_ ?_
  · exact update4_ne _ (by decide) val
  · exact update4_ne _ (by decide) val
  · exact update4_ne _ (by decide) val
  · exact update4_self _ 3 val

private lemma sum_coord_countStates4 (k : Fin 4) (F : (Fin 4 → Fin 4) → ℕ) :
    (∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
      ∑ val : Fin 4, F (update4 (mkState4 p0 p1 p2 p3) k val)) =
    4 * (∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
      F (mkState4 p0 p1 p2 p3)) := by
  revert k
  refine fin4_elim ?_ ?_ ?_ ?_
  · simp_rw [update4_mkState4_0]
    rw [sum_fin4_const_nat]
    congr 1
    have h1 : ∀ p1 : Fin 4,
        (∑ p2 : Fin 4, ∑ p3 : Fin 4, ∑ val : Fin 4, F (mkState4 val p1 p2 p3)) =
        ∑ val : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4, F (mkState4 val p1 p2 p3) := by
      intro p1
      have h2 : ∀ p2 : Fin 4,
          (∑ p3 : Fin 4, ∑ val : Fin 4, F (mkState4 val p1 p2 p3)) =
          ∑ val : Fin 4, ∑ p3 : Fin 4, F (mkState4 val p1 p2 p3) := fun _ => Finset.sum_comm
      rw [Finset.sum_congr rfl (fun p2 _ => h2 p2), Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun p1 _ => h1 p1), Finset.sum_comm]
  · simp_rw [update4_mkState4_1]
    have h0 : ∀ p0 : Fin 4,
        (∑ _ : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4, ∑ val : Fin 4, F (mkState4 p0 val p2 p3)) =
        4 * ∑ val : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4, F (mkState4 p0 val p2 p3) := by
      intro p0
      rw [sum_fin4_const_nat]
      congr 1
      have h2 : ∀ p2 : Fin 4,
          (∑ p3 : Fin 4, ∑ val : Fin 4, F (mkState4 p0 val p2 p3)) =
          ∑ val : Fin 4, ∑ p3 : Fin 4, F (mkState4 p0 val p2 p3) := fun _ => Finset.sum_comm
      rw [Finset.sum_congr rfl (fun p2 _ => h2 p2), Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun p0 _ => h0 p0), ← Finset.mul_sum]
  · simp_rw [update4_mkState4_2]
    have h1 : ∀ p0 p1 : Fin 4,
        (∑ _ : Fin 4, ∑ p3 : Fin 4, ∑ val : Fin 4, F (mkState4 p0 p1 val p3)) =
        4 * ∑ val : Fin 4, ∑ p3 : Fin 4, F (mkState4 p0 p1 val p3) := by
      intro p0 p1
      rw [sum_fin4_const_nat]
      congr 1
      exact Finset.sum_comm
    have h0 : ∀ p0 : Fin 4,
        (∑ p1 : Fin 4, ∑ _ : Fin 4, ∑ p3 : Fin 4, ∑ val : Fin 4, F (mkState4 p0 p1 val p3)) =
        4 * ∑ p1 : Fin 4, ∑ val : Fin 4, ∑ p3 : Fin 4, F (mkState4 p0 p1 val p3) := by
      intro p0
      rw [Finset.sum_congr rfl (fun p1 _ => h1 p0 p1), ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun p0 _ => h0 p0), ← Finset.mul_sum]
  · simp_rw [update4_mkState4_3]
    have h2 : ∀ p0 p1 p2 : Fin 4,
        (∑ _ : Fin 4, ∑ val : Fin 4, F (mkState4 p0 p1 p2 val)) =
        4 * ∑ val : Fin 4, F (mkState4 p0 p1 p2 val) := fun _ _ _ => sum_fin4_const_nat _
    have h1 : ∀ p0 p1 : Fin 4,
        (∑ p2 : Fin 4, ∑ _ : Fin 4, ∑ val : Fin 4, F (mkState4 p0 p1 p2 val)) =
        4 * ∑ p2 : Fin 4, ∑ val : Fin 4, F (mkState4 p0 p1 p2 val) := by
      intro p0 p1
      rw [Finset.sum_congr rfl (fun p2 _ => h2 p0 p1 p2), ← Finset.mul_sum]
    have h0 : ∀ p0 : Fin 4,
        (∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ _ : Fin 4, ∑ val : Fin 4, F (mkState4 p0 p1 p2 val)) =
        4 * ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ val : Fin 4, F (mkState4 p0 p1 p2 val) := by
      intro p0
      rw [Finset.sum_congr rfl (fun p1 _ => h1 p0 p1), ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun p0 _ => h0 p0), ← Finset.mul_sum]

private lemma edgeZ4_update4_ne (p : Fin 4 → Fin 4) {k a b : Fin 4}
    (hka : a ≠ k) (hkb : b ≠ k) (val : Fin 4) :
    edgeZ4 (update4 p k val) a b = edgeZ4 p a b := by
  unfold edgeZ4
  rw [update4_ne p hkb val, update4_ne p hka val]

private lemma exists_outside_pair {α : Type*} (u v w a b : α)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (u ≠ a ∧ u ≠ b) ∨ (v ≠ a ∧ v ≠ b) ∨ (w ≠ a ∧ w ≠ b) := by
  by_cases hua : u = a
  · by_cases hvb : v = b
    · refine Or.inr (Or.inr ⟨fun hwa => huw (hua.trans hwa.symm),
        fun hwb => hvw (hvb.trans hwb.symm)⟩)
    · exact Or.inr (Or.inl ⟨fun hva => huv (hua.trans hva.symm), hvb⟩)
  · by_cases hub : u = b
    · by_cases hva : v = a
      · refine Or.inr (Or.inr ⟨fun hwa => hvw (hva.trans hwa.symm),
          fun hwb => huw (hub.trans hwb.symm)⟩)
      · exact Or.inr (Or.inl ⟨hva, fun hvb => huv (hub.trans hvb.symm)⟩)
    · exact Or.inl ⟨hua, hub⟩

private lemma countStates4_true_eq : countStates4 (fun _ => true) = 256 := by
  unfold countStates4
  simp_rw [sum_fin4_const_nat]
  rfl

private lemma countQuot4_true_eq : countQuot4 (fun _ => true) = 64 := by
  unfold countQuot4
  simp_rw [sum_fin4_const_nat]
  rfl

private lemma sum_fin4_four_ones :
    (∑ _ : Fin 4, ∑ _ : Fin 4, ∑ _ : Fin 4, ∑ _ : Fin 4, (1 : ℕ)) = 256 := by
  simp_rw [sum_fin4_const_nat]

private lemma countStates4_edge {a b : Fin 4} (hab : a ≠ b) (c : Fin 4) :
    countStates4 (fun p => edgeZ4 p a b == c) = 64 := by
  have h4 := sum_coord_countStates4 b (fun p => if edgeZ4 p a b == c then (1 : ℕ) else 0)
  have hinner : ∀ p : Fin 4 → Fin 4,
      (∑ val : Fin 4, if edgeZ4 (update4 p b val) a b == c then (1 : ℕ) else 0) = 1 := by
    intro p
    have hrw : ∀ val : Fin 4, edgeZ4 (update4 p b val) a b = z4Sub val (p a) := by
      intro val
      unfold edgeZ4
      rw [update4_self p b val, update4_ne p hab val]
    simp_rw [hrw]
    exact sum_z4Sub_left_one (p a) c
  simp_rw [hinner] at h4
  rw [sum_fin4_four_ones] at h4
  change 256 = 4 * countStates4 (fun p => edgeZ4 p a b == c) at h4
  omega

private lemma sum_val_targetSum_u (p : Fin 4 → Fin 4) {u v w z : Fin 4}
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (d t : Fin 4) :
    (∑ val : Fin 4, if targetSum (update4 p u val) u v w z d == t then (1 : ℕ) else 0) = 1 := by
  have h : ∀ val : Fin 4,
      targetSum (update4 p u val) u v w z d =
        z4Sub (z4Add (z4Add (p v) (edgeZ4 p w z)) d) val := by
    intro val
    unfold targetSum
    rw [edgeZ4_update4_ne p (Ne.symm huw) (Ne.symm huz) val]
    have huv_e : edgeZ4 (update4 p u val) u v = z4Sub (p v) val := by
      unfold edgeZ4
      rw [update4_ne p (Ne.symm huv) val, update4_self p u val]
    rw [huv_e, z4Sub_add_assoc, z4Sub_add_assoc]
  simp_rw [h]
  exact sum_z4Sub_right_one _ t

private lemma sum_val_targetSum_v (p : Fin 4 → Fin 4) {u v w z : Fin 4}
    (huv : u ≠ v) (hvw : v ≠ w) (hvz : v ≠ z) (d t : Fin 4) :
    (∑ val : Fin 4, if targetSum (update4 p v val) u v w z d == t then (1 : ℕ) else 0) = 1 := by
  have h : ∀ val : Fin 4,
      targetSum (update4 p v val) u v w z d =
        z4Add (z4Add (z4Add (z4Neg (p u)) (edgeZ4 p w z)) d) val := by
    intro val
    unfold targetSum
    rw [edgeZ4_update4_ne p (Ne.symm hvw) (Ne.symm hvz) val]
    have huv_e : edgeZ4 (update4 p v val) u v = z4Add (z4Neg (p u)) val := by
      unfold edgeZ4 z4Sub
      rw [update4_self p v val, update4_ne p huv val, z4Add_comm]
    rw [huv_e, z4Add_right_comm (z4Neg (p u)) val (edgeZ4 p w z),
      z4Add_right_comm (z4Add (z4Neg (p u)) (edgeZ4 p w z)) val d]
  simp_rw [h]
  exact sum_z4Add_right_one _ t

private lemma sum_val_targetSum_w (p : Fin 4 → Fin 4) {u v w z : Fin 4}
    (huw : u ≠ w) (hvw : v ≠ w) (hwz : w ≠ z) (d t : Fin 4) :
    (∑ val : Fin 4, if targetSum (update4 p w val) u v w z d == t then (1 : ℕ) else 0) = 1 := by
  have h : ∀ val : Fin 4,
      targetSum (update4 p w val) u v w z d =
        z4Sub (z4Add (z4Add (p z) (edgeZ4 p u v)) d) val := by
    intro val
    unfold targetSum
    rw [edgeZ4_update4_ne p huw hvw val]
    have hwz_e : edgeZ4 (update4 p w val) w z = z4Sub (p z) val := by
      unfold edgeZ4
      rw [update4_ne p (Ne.symm hwz) val, update4_self p w val]
    rw [hwz_e, z4Add_comm (edgeZ4 p u v) (z4Sub (p z) val), z4Sub_add_assoc, z4Sub_add_assoc]
  simp_rw [h]
  exact sum_z4Sub_right_one _ t

private lemma countStates4_target_nondeg {u v w z : Fin 4}
    (hfd : FourDistinct u v w z) (d t : Fin 4) :
    countStates4 (fun p => targetSum p u v w z d == t) = 64 := by
  rcases hfd with ⟨huv, huw, huz, _, _, _⟩
  have h4 := sum_coord_countStates4 u (fun p => if targetSum p u v w z d == t then (1 : ℕ) else 0)
  have hinner : ∀ p : Fin 4 → Fin 4,
      (∑ val : Fin 4, if targetSum (update4 p u val) u v w z d == t then (1 : ℕ) else 0) = 1 :=
    fun p => sum_val_targetSum_u p huv huw huz d t
  simp_rw [hinner] at h4
  rw [sum_fin4_four_ones] at h4
  change 256 = 4 * countStates4 (fun p => targetSum p u v w z d == t) at h4
  omega

private lemma countStates4_joint_nondeg {u v w z a b : Fin 4}
    (hfd : FourDistinct u v w z) (hab : a ≠ b) (c d t : Fin 4) :
    countStates4 (fun p => edgeZ4 p a b == c && targetSum p u v w z d == t) = 16 := by
  rcases hfd with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  have hstep_from : ∀ k : Fin 4, k ≠ a → k ≠ b →
      (∀ p : Fin 4 → Fin 4,
        (∑ val : Fin 4, if targetSum (update4 p k val) u v w z d == t then (1 : ℕ) else 0) = 1) →
      countStates4 (fun p => edgeZ4 p a b == c && targetSum p u v w z d == t) = 16 := by
    intro k hka hkb hsum_t
    have h4 := sum_coord_countStates4 k
      (fun p => if edgeZ4 p a b == c && targetSum p u v w z d == t then (1 : ℕ) else 0)
    have hinner : ∀ p : Fin 4 → Fin 4,
        (∑ val : Fin 4,
          if edgeZ4 (update4 p k val) a b == c && targetSum (update4 p k val) u v w z d == t
          then (1 : ℕ) else 0) =
        if edgeZ4 p a b == c then 1 else 0 := by
      intro p
      have hrw : ∀ val : Fin 4,
          (if edgeZ4 (update4 p k val) a b == c && targetSum (update4 p k val) u v w z d == t
           then (1 : ℕ) else 0) =
          if edgeZ4 p a b == c then
            (if targetSum (update4 p k val) u v w z d == t then 1 else 0)
          else 0 := by
        intro val
        rw [edgeZ4_update4_ne p (Ne.symm hka) (Ne.symm hkb) val]
        cases (edgeZ4 p a b == c) <;>
          cases (targetSum (update4 p k val) u v w z d == t) <;> rfl
      simp_rw [hrw]
      rw [sum_if_const_nat, hsum_t p]
    simp_rw [hinner] at h4
    change countStates4 (fun p => edgeZ4 p a b == c) =
      4 * countStates4 (fun p => edgeZ4 p a b == c && targetSum p u v w z d == t) at h4
    rw [countStates4_edge hab c] at h4
    omega
  rcases exists_outside_pair u v w a b huv huw hvw with ⟨hua, hub⟩ | ⟨hva, hvb⟩ | ⟨hwa, hwb⟩
  · exact hstep_from u hua hub (fun p => sum_val_targetSum_u p huv huw huz d t)
  · exact hstep_from v hva hvb (fun p => sum_val_targetSum_v p huv hvw hvz d t)
  · exact hstep_from w hwa hwb (fun p => sum_val_targetSum_w p huw hvw hwz d t)

private lemma countStates4_sum_fin4 (G : Fin 4 → (Fin 4 → Fin 4) → ℕ) :
    (∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
      ∑ c : Fin 4, G c (mkState4 p0 p1 p2 p3)) =
    ∑ c : Fin 4, ∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
      G c (mkState4 p0 p1 p2 p3) := by
  have h1 : ∀ p0 : Fin 4,
      (∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4, ∑ c : Fin 4, G c (mkState4 p0 p1 p2 p3)) =
      ∑ c : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4, G c (mkState4 p0 p1 p2 p3) := by
    intro p0
    have h2 : ∀ p1 : Fin 4,
        (∑ p2 : Fin 4, ∑ p3 : Fin 4, ∑ c : Fin 4, G c (mkState4 p0 p1 p2 p3)) =
        ∑ c : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4, G c (mkState4 p0 p1 p2 p3) := by
      intro p1
      have h3 : ∀ p2 : Fin 4,
          (∑ p3 : Fin 4, ∑ c : Fin 4, G c (mkState4 p0 p1 p2 p3)) =
          ∑ c : Fin 4, ∑ p3 : Fin 4, G c (mkState4 p0 p1 p2 p3) := fun _ => Finset.sum_comm
      rw [Finset.sum_congr rfl (fun p2 _ => h3 p2), Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun p1 _ => h2 p1), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun p0 _ => h1 p0), Finset.sum_comm]

private lemma countStates4_predictor_nondeg {u v w z a b : Fin 4}
    (hfd : FourDistinct u v w z) (hab : a ≠ b) (d : Fin 4) (f : Fin 4 → Fin 4) :
    countStates4 (fun p => targetSum p u v w z d == f (edgeZ4 p a b)) = 64 := by
  have hpt : ∀ p : Fin 4 → Fin 4,
      (if targetSum p u v w z d == f (edgeZ4 p a b) then (1 : ℕ) else 0) =
      ∑ c : Fin 4, if edgeZ4 p a b == c && targetSum p u v w z d == f c then 1 else 0 := by
    intro p
    rw [Finset.sum_eq_single (edgeZ4 p a b)]
    · rw [fin4_beq_self, Bool.true_and]
    · intro c _ hne
      rw [fin4_beq_eq_false (Ne.symm hne)]
      rfl
    · intro hm
      exact absurd (Finset.mem_univ (edgeZ4 p a b)) hm
  unfold countStates4
  simp_rw [hpt]
  rw [countStates4_sum_fin4 (fun c p =>
    if edgeZ4 p a b == c && targetSum p u v w z d == f c then (1 : ℕ) else 0)]
  have hterm : ∀ c : Fin 4,
      (∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
        if edgeZ4 (mkState4 p0 p1 p2 p3) a b == c &&
          targetSum (mkState4 p0 p1 p2 p3) u v w z d == f c
        then (1 : ℕ) else 0) = 16 :=
    fun c => countStates4_joint_nondeg hfd hab c d (f c)
  rw [Finset.sum_congr rfl (fun c _ => hterm c), sum_fin4_const_nat]

/-- **Theorem 3 (`b2_nondeg64_zero_single_edge_mi`)**:
On the 4-node potential space `ℤ₄⁴` (`256` states) and canonical quotient `ℤ₄⁴ / ℤ₄ ≅ ℤ₄³`
(`64` states), for EVERY four-distinct-node directed edge pair `(u → v, w → z)`
(`FourDistinct u v w z`), EVERY non-self-loop single directed edge `a → b` (`a ≠ b`),
and all `c, d, t : Fin 4`:
1. Total state cardinalities are `256` on `ℤ₄⁴` and `64` on `ℤ₄⁴ / ℤ₄`;
2. Edge and target marginals are strictly uniform: `64 / 256` on `ℤ₄⁴` and `16 / 64` on
   `ℤ₄⁴ / ℤ₄`;
3. Fixing `k(a → b) = c` leaves `r = k(u → v) + k(w → z) + d (mod 4)` strictly uniform
   across all 4 residues: exact fiber size `16` out of `64` edge-fixed states on `ℤ₄⁴`
   (`16 / 256 = (64 / 256) * (64 / 256)`) and exact fiber size `4` out of `16` edge-fixed
   states on `ℤ₄⁴ / ℤ₄` (`4 / 64 = (16 / 64) * (16 / 64)`);
4. Single-edge mutual information vanishes identically: `singleEdgeMI = 0` and
   `singleEdgeMIQuot = 0`;
5. Every deterministic single-edge predictor `f : Fin 4 → Fin 4` attains exact `1 / 4`
   Bayes ceiling (`64 / 256` on `ℤ₄⁴` and `16 / 64` on `ℤ₄⁴ / ℤ₄`). -/
theorem b2_nondeg64_zero_single_edge_mi :
    (countStates4 (fun _ => true) = 256 ∧ countQuot4 (fun _ => true) = 64) ∧
    (∀ (u v w z a b : Fin 4), FourDistinct u v w z → a ≠ b → ∀ (c d t : Fin 4),
      countStates4 (fun p => edgeZ4 p a b == c) = 64 ∧
      countQuot4 (fun p => edgeZ4 p a b == c) = 16 ∧
      countStates4 (fun p => targetSum p u v w z d == t) = 64 ∧
      countQuot4 (fun p => targetSum p u v w z d == t) = 16 ∧
      countStates4 (fun p => edgeZ4 p a b == c && targetSum p u v w z d == t) = 16 ∧
      countQuot4 (fun p => edgeZ4 p a b == c && targetSum p u v w z d == t) = 4 ∧
      singleEdgeMI u v w z a b d = 0 ∧
      singleEdgeMIQuot u v w z a b d = 0 ∧
      (∀ f : Fin 4 → Fin 4,
        countStates4 (fun p => targetSum p u v w z d == f (edgeZ4 p a b)) = 64 ∧
        countQuot4 (fun p => targetSum p u v w z d == f (edgeZ4 p a b)) = 16 ∧
        (countStates4 (fun p => targetSum p u v w z d == f (edgeZ4 p a b)) : ℝ) / 256 = 1 / 4 ∧
        (countQuot4 (fun p => targetSum p u v w z d == f (edgeZ4 p a b)) : ℝ) / 64 = 1 / 4)) := by
  refine ⟨⟨countStates4_true_eq, countQuot4_true_eq⟩, ?_⟩
  intro u v w z a b hfd hab c d t
  have hedge4 : countStates4 (fun p => edgeZ4 p a b == c) = 64 := countStates4_edge hab c
  have hedgeQ : ∀ c' : Fin 4, countQuot4 (fun p => edgeZ4 p a b == c') = 16 := by
    intro c'
    have hq := countStates4_eq_four_mul_quot (fun p => edgeZ4 p a b == c')
      (fun s q1 q2 q3 => by rw [edgeZ4_shift])
    have he := countStates4_edge hab c'
    omega
  have htarg4 : countStates4 (fun p => targetSum p u v w z d == t) = 64 :=
    countStates4_target_nondeg hfd d t
  have htargQ : ∀ t' : Fin 4, countQuot4 (fun p => targetSum p u v w z d == t') = 16 := by
    intro t'
    have hq := countStates4_eq_four_mul_quot (fun p => targetSum p u v w z d == t')
      (fun s q1 q2 q3 => by rw [targetSum_shift])
    have ht := countStates4_target_nondeg hfd d t'
    omega
  have hjoint4 :
      countStates4 (fun p => edgeZ4 p a b == c && targetSum p u v w z d == t) = 16 :=
    countStates4_joint_nondeg hfd hab c d t
  have hjointQ : ∀ c' t' : Fin 4,
      countQuot4 (fun p => edgeZ4 p a b == c' && targetSum p u v w z d == t') = 4 := by
    intro c' t'
    have hq := countStates4_eq_four_mul_quot
      (fun p => edgeZ4 p a b == c' && targetSum p u v w z d == t')
      (fun s q1 q2 q3 => by rw [edgeZ4_shift, targetSum_shift])
    have hj := countStates4_joint_nondeg hfd hab c' d t'
    omega
  have hmi4 : singleEdgeMI u v w z a b d = 0 := by
    unfold singleEdgeMI
    refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun t' _ => ?_
    dsimp only
    rw [countStates4_joint_nondeg hfd hab c' d t', countStates4_edge hab c',
      countStates4_target_nondeg hfd d t']
    have h1 :
        (((16 : ℕ) : ℝ) / 256) / ((((64 : ℕ) : ℝ) / 256) * (((64 : ℕ) : ℝ) / 256)) = 1 := by
      norm_num
    rw [h1, Real.log_one, mul_zero]
  have hmiQ : singleEdgeMIQuot u v w z a b d = 0 := by
    unfold singleEdgeMIQuot
    refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun t' _ => ?_
    dsimp only
    rw [hjointQ c' t', hedgeQ c', htargQ t']
    have h1 :
        (((4 : ℕ) : ℝ) / 64) / ((((16 : ℕ) : ℝ) / 64) * (((16 : ℕ) : ℝ) / 64)) = 1 := by
      norm_num
    rw [h1, Real.log_one, mul_zero]
  refine ⟨hedge4, hedgeQ c, htarg4, htargQ t, hjoint4, hjointQ c t, hmi4, hmiQ, ?_⟩
  intro f
  have hpred4 : countStates4 (fun p => targetSum p u v w z d == f (edgeZ4 p a b)) = 64 :=
    countStates4_predictor_nondeg hfd hab d f
  have hpredQ : countQuot4 (fun p => targetSum p u v w z d == f (edgeZ4 p a b)) = 16 := by
    have hq := countStates4_eq_four_mul_quot
      (fun p => targetSum p u v w z d == f (edgeZ4 p a b))
      (fun s q1 q2 q3 => by rw [targetSum_shift, edgeZ4_shift])
    omega
  refine ⟨hpred4, hpredQ, ?_, ?_⟩
  · rw [hpred4]
    norm_num
  · rw [hpredQ]
    norm_num

/-! ## Section 4: Exact Census of Collapsible vs. Non-Degenerate Edge Pairs (`E12 × E12`) -/

/-- Exact 5-way algebraic partition of ordered pairs of non-self-loop directed edges
`((u1, v1), (u2, v2))` on 4 nodes `Fin 4` (`u1 ≠ v1`, `u2 ≠ v2`). -/
inductive EdgePairClass where
  | reverse
  | duplicate
  | telescoping
  | sharedNodeNonTelescoping
  | fourDistinctNodes

/-- Boolean equality on `EdgePairClass`. -/
def edgePairClassEq : EdgePairClass → EdgePairClass → Bool
  | .reverse, .reverse => true
  | .duplicate, .duplicate => true
  | .telescoping, .telescoping => true
  | .sharedNodeNonTelescoping, .sharedNodeNonTelescoping => true
  | .fourDistinctNodes, .fourDistinctNodes => true
  | _, _ => false

/-- Exact algebraic classifier on 4-node directed edge pairs (`u1 ≠ v1`, `u2 ≠ v2`),
matching `b2_shortcut_census.py`. -/
def classifyEdgePair (u1 v1 u2 v2 : Fin 4) : EdgePairClass :=
  if u1 == u2 && v1 == v2 then .duplicate
  else if u1 == v2 && v1 == u2 then .reverse
  else if v1 == u2 || u1 == v2 then .telescoping
  else if u1 == u2 || v1 == v2 then .sharedNodeNonTelescoping
  else .fourDistinctNodes

/-- Collapsibility indicator: `true` iff the ordered pair collapses to `≤ 1` edge
(`reverse`, `duplicate`, or `telescoping`). -/
def isCollapsibleClass : EdgePairClass → Bool
  | .reverse => true
  | .duplicate => true
  | .telescoping => true
  | .sharedNodeNonTelescoping => false
  | .fourDistinctNodes => false

/-- Exact count of ordered pairs in `E12 × E12` (`u1 ≠ v1`, `u2 ≠ v2`, `144` total)
satisfying Boolean predicate `P`. -/
def countE12Pairs (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool) : ℕ :=
  ∑ u1 : Fin 4, ∑ v1 : Fin 4, ∑ u2 : Fin 4, ∑ v2 : Fin 4,
    if ((!(u1 == v1)) && (!(u2 == v2))) && P u1 v1 u2 v2 then 1 else 0

private def sumFin4 (f : Fin 4 → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3

private lemma sum_fin4_eq (f : Fin 4 → ℕ) : (∑ x : Fin 4, f x) = sumFin4 f := by
  rw [Fin.sum_univ_four]
  rfl

private def countE12Row (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool) (u1 : Fin 4) : ℕ :=
  sumFin4 fun v1 => sumFin4 fun u2 => sumFin4 fun v2 =>
    if ((!(u1 == v1)) && (!(u2 == v2))) && P u1 v1 u2 v2 then 1 else 0

private lemma countE12Pairs_eq_rows (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool) :
    countE12Pairs P =
      countE12Row P 0 + countE12Row P 1 + countE12Row P 2 + countE12Row P 3 := by
  unfold countE12Pairs
  simp_rw [sum_fin4_eq]
  rfl

private lemma countE12Pairs_eq_of_row (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool) (r tot : ℕ)
    (htot : 4 * r = tot)
    (h0 : countE12Row P 0 = r) (h1 : countE12Row P 1 = r)
    (h2 : countE12Row P 2 = r) (h3 : countE12Row P 3 = r) :
    countE12Pairs P = tot := by
  rw [countE12Pairs_eq_rows, h0, h1, h2, h3]
  omega

private lemma isCollapsible_if_shared_or_four (b : Bool) :
    isCollapsibleClass (if b then .sharedNodeNonTelescoping else .fourDistinctNodes) = false := by
  cases b <;> rfl

/-- **Theorem 4 (`b2_collapsible_edge_pairs_exact_count`)**:
On the 12-edge no-self-loop space `E12 × E12` (`144` ordered pairs):
1. Exact census counts: `144` total ordered pairs; `72 / 144` (`50%`) collapsible,
   decomposing as `12` reverse + `12` duplicate + `48` telescoping (`12 + 12 + 48 = 72`);
   `48 / 144` (`1/3`) shared-node non-telescoping; `24 / 144` (`1/6`) four-distinct-node
   non-degenerate (`72 + 48 + 24 = 144`);
2. On non-self-loop pairs (`u1 ≠ v1`, `u2 ≠ v2`), `classifyEdgePair u1 v1 u2 v2 = .fourDistinctNodes`
   holds iff `FourDistinct u1 v1 u2 v2`;
3. Every collapsible pair (`isCollapsibleClass = true`) collapses algebraically on all
   `ℤ₄⁴` potentials to a function of at most a single directed edge `a → b`. -/
theorem b2_collapsible_edge_pairs_exact_count :
    (countE12Pairs (fun _ _ _ _ => true) = 144 ∧
      countE12Pairs (fun u1 v1 u2 v2 => isCollapsibleClass (classifyEdgePair u1 v1 u2 v2)) = 72 ∧
      countE12Pairs (fun u1 v1 u2 v2 =>
        edgePairClassEq (classifyEdgePair u1 v1 u2 v2) .reverse) = 12 ∧
      countE12Pairs (fun u1 v1 u2 v2 =>
        edgePairClassEq (classifyEdgePair u1 v1 u2 v2) .duplicate) = 12 ∧
      countE12Pairs (fun u1 v1 u2 v2 =>
        edgePairClassEq (classifyEdgePair u1 v1 u2 v2) .telescoping) = 48 ∧
      countE12Pairs (fun u1 v1 u2 v2 =>
        edgePairClassEq (classifyEdgePair u1 v1 u2 v2) .sharedNodeNonTelescoping) = 48 ∧
      countE12Pairs (fun u1 v1 u2 v2 =>
        edgePairClassEq (classifyEdgePair u1 v1 u2 v2) .fourDistinctNodes) = 24 ∧
      (12 : ℕ) + 12 + 48 = 72 ∧ (72 : ℕ) + 48 + 24 = 144 ∧ (2 : ℕ) * 72 = 144) ∧
    (∀ u1 v1 u2 v2 : Fin 4, u1 ≠ v1 → u2 ≠ v2 →
      (classifyEdgePair u1 v1 u2 v2 = .fourDistinctNodes ↔ FourDistinct u1 v1 u2 v2)) ∧
    (∀ u1 v1 u2 v2 : Fin 4, u1 ≠ v1 → u2 ≠ v2 →
      isCollapsibleClass (classifyEdgePair u1 v1 u2 v2) = true →
      ∃ (a b : Fin 4), a ≠ b ∧ ∃ (g : Fin 4 → Fin 4),
        ∀ p : Fin 4 → Fin 4, z4Add (edgeZ4 p u1 v1) (edgeZ4 p u2 v2) = g (edgeZ4 p a b)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨
      by refine countE12Pairs_eq_of_row _ 36 144 rfl ?_ ?_ ?_ ?_ <;> decide,
      by refine countE12Pairs_eq_of_row _ 18 72 rfl ?_ ?_ ?_ ?_ <;> decide,
      by refine countE12Pairs_eq_of_row _ 3 12 rfl ?_ ?_ ?_ ?_ <;> decide,
      by refine countE12Pairs_eq_of_row _ 3 12 rfl ?_ ?_ ?_ ?_ <;> decide,
      by refine countE12Pairs_eq_of_row _ 12 48 rfl ?_ ?_ ?_ ?_ <;> decide,
      by refine countE12Pairs_eq_of_row _ 12 48 rfl ?_ ?_ ?_ ?_ <;> decide,
      by refine countE12Pairs_eq_of_row _ 6 24 rfl ?_ ?_ ?_ ?_ <;> decide,
      rfl, rfl, rfl⟩
  · intro u1 v1 u2 v2 h1 h2
    constructor
    · intro hc
      refine ⟨h1, ?_, ?_, ?_, ?_, h2⟩
      · intro heq
        by_cases hv : v1 = v2
        · unfold classifyEdgePair at hc
          rw [fin4_beq_eq_true heq, fin4_beq_eq_true hv] at hc
          exact EdgePairClass.noConfusion hc
        · have hu1v2 : u1 ≠ v2 := by rw [heq]; exact h2
          have hv1u2 : v1 ≠ u2 := by rw [← heq]; exact Ne.symm h1
          unfold classifyEdgePair at hc
          rw [fin4_beq_eq_true heq, fin4_beq_eq_false hv,
            fin4_beq_eq_false hu1v2, fin4_beq_eq_false hv1u2] at hc
          exact EdgePairClass.noConfusion hc
      · intro heq
        have hu1u2 : u1 ≠ u2 := by rw [heq]; exact Ne.symm h2
        by_cases hv : v1 = u2
        · unfold classifyEdgePair at hc
          rw [fin4_beq_eq_false hu1u2, fin4_beq_eq_true heq, fin4_beq_eq_true hv] at hc
          exact EdgePairClass.noConfusion hc
        · unfold classifyEdgePair at hc
          rw [fin4_beq_eq_false hu1u2, fin4_beq_eq_true heq, fin4_beq_eq_false hv] at hc
          exact EdgePairClass.noConfusion hc
      · intro heq
        have hu1u2 : u1 ≠ u2 := by rw [← heq]; exact h1
        by_cases hu : u1 = v2
        · unfold classifyEdgePair at hc
          rw [fin4_beq_eq_false hu1u2, fin4_beq_eq_true hu, fin4_beq_eq_true heq] at hc
          exact EdgePairClass.noConfusion hc
        · unfold classifyEdgePair at hc
          rw [fin4_beq_eq_false hu1u2, fin4_beq_eq_false hu, fin4_beq_eq_true heq] at hc
          exact EdgePairClass.noConfusion hc
      · intro heq
        by_cases hu : u1 = u2
        · unfold classifyEdgePair at hc
          rw [fin4_beq_eq_true hu, fin4_beq_eq_true heq] at hc
          exact EdgePairClass.noConfusion hc
        · have hu1v2 : u1 ≠ v2 := by rw [← heq]; exact h1
          have hv1u2 : v1 ≠ u2 := by rw [heq]; exact Ne.symm h2
          unfold classifyEdgePair at hc
          rw [fin4_beq_eq_false hu, fin4_beq_eq_true heq,
            fin4_beq_eq_false hu1v2, fin4_beq_eq_false hv1u2] at hc
          exact EdgePairClass.noConfusion hc
    · rintro ⟨_, hu1u2, hu1v2, hv1u2, hv1v2, _⟩
      unfold classifyEdgePair
      rw [fin4_beq_eq_false hu1u2, fin4_beq_eq_false hv1v2,
        fin4_beq_eq_false hu1v2, fin4_beq_eq_false hv1u2]
      rfl
  · intro u1 v1 u2 v2 h1 _ hcol
    by_cases hdup : u1 = u2 ∧ v1 = v2
    · rcases hdup with ⟨hdu, hdv⟩
      refine ⟨u1, v1, h1, fun x => z4Add x x, fun p => ?_⟩
      rw [← hdu, ← hdv]
    · by_cases ht1 : v1 = u2
      · by_cases hu : u1 = v2
        · refine ⟨u1, v1, h1, fun _ => 0, fun p => ?_⟩
          rw [← ht1, ← hu]
          exact z4Sub_add_rev (p u1) (p v1)
        · refine ⟨u1, v2, hu, fun x => x, fun p => ?_⟩
          rw [← ht1]
          exact z4Sub_telescope (p u1) (p v1) (p v2)
      · by_cases ht2 : u1 = v2
        · refine ⟨u2, v1, Ne.symm ht1, fun x => x, fun p => ?_⟩
          rw [← ht2, z4Add_comm]
          exact z4Sub_telescope (p u2) (p u1) (p v1)
        · have hf1 : (u1 == u2 && v1 == v2) = false := by
            by_cases hu : u1 = u2
            · have hv : v1 ≠ v2 := fun hv => hdup ⟨hu, hv⟩
              rw [fin4_beq_eq_true hu, fin4_beq_eq_false hv]
              rfl
            · rw [fin4_beq_eq_false hu]
              rfl
          have hf2 : (u1 == v2) = false := fin4_beq_eq_false ht2
          have hf3 : (v1 == u2) = false := fin4_beq_eq_false ht1
          unfold classifyEdgePair at hcol
          rw [hf1, hf2, hf3] at hcol
          change isCollapsibleClass
            (if (u1 == u2 || v1 == v2) then .sharedNodeNonTelescoping
              else .fourDistinctNodes) = true at hcol
          rw [isCollapsible_if_shared_or_four] at hcol
          exact Bool.noConfusion hcol

/-! ## Section 5: Deterministic Conditional Frontend–Host Accuracy Bound (Astra 6.3 §6.4) -/

/-- Exact count of samples in `s : Finset Ω` where prediction `pred` matches label `y`. -/
def correctCount {Ω Y : Type*} [DecidableEq Y] (s : Finset Ω) (pred y : Ω → Y) : ℕ :=
  ∑ ω ∈ s, if pred ω = y ω then 1 else 0

/-- Exact count of samples in `s : Finset Ω` where frontends `T1, T2` disagree. -/
def disagreeCount {Ω T : Type*} [DecidableEq T] (s : Finset Ω) (T1 T2 : Ω → T) : ℕ :=
  ∑ ω ∈ s, if T1 ω ≠ T2 ω then 1 else 0

/-- Weighted accuracy `∑_{ω ∈ s} w ω * 1[pred ω = y ω]` for any sample weights `w : Ω → ℝ`. -/
def weightedAcc {Ω Y : Type*} [DecidableEq Y] (s : Finset Ω) (w : Ω → ℝ)
    (pred y : Ω → Y) : ℝ :=
  ∑ ω ∈ s, if pred ω = y ω then w ω else 0

/-- Weighted frontend disagreement `∑_{ω ∈ s} w ω * 1[T1 ω ≠ T2 ω]`. -/
def weightedDisagree {Ω T : Type*} [DecidableEq T] (s : Finset Ω) (w : Ω → ℝ)
    (T1 T2 : Ω → T) : ℝ :=
  ∑ ω ∈ s, if T1 ω ≠ T2 ω then w ω else 0

/-- Empirical uniform accuracy `correctCount s pred y / s.card` on finite sample `s`. -/
noncomputable def empAcc {Ω Y : Type*} [DecidableEq Y] (s : Finset Ω) (pred y : Ω → Y) : ℝ :=
  (correctCount s pred y : ℝ) / (s.card : ℝ)

/-- Empirical uniform disagreement rate `disagreeCount s T1 T2 / s.card` on finite sample `s`. -/
noncomputable def empDisagree {Ω T : Type*} [DecidableEq T] (s : Finset Ω) (T1 T2 : Ω → T) : ℝ :=
  (disagreeCount s T1 T2 : ℝ) / (s.card : ℝ)

private lemma real_div_le_div_of_nonneg_right {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) :
    a / c ≤ b / c := by
  have hinv : 0 ≤ c⁻¹ := by
    have h1 : 0 ≤ (1 : ℝ) / c := div_nonneg (by norm_num) hc
    rw [one_div] at h1
    exact h1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hab hinv

private lemma disagreeCount_symm {Ω T : Type*} [DecidableEq T]
    (s : Finset Ω) (T1 T2 : Ω → T) :
    disagreeCount s T2 T1 = disagreeCount s T1 T2 := by
  unfold disagreeCount
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : T1 ω = T2 ω
  · rw [ite_eq_right (not_not_intro h.symm), ite_eq_right (not_not_intro h)]
  · rw [ite_eq_left (Ne.symm h), ite_eq_left h]

private lemma correctCount_le_add_disagree {Ω Q T Y : Type*} [DecidableEq T] [DecidableEq Y]
    (s : Finset Ω) (H : Q → T → Y) (q : Ω → Q) (T1 T2 : Ω → T) (y : Ω → Y) :
    correctCount s (fun ω => H (q ω) (T1 ω)) y ≤
      correctCount s (fun ω => H (q ω) (T2 ω)) y + disagreeCount s T1 T2 := by
  unfold correctCount disagreeCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  dsimp only
  by_cases hT : T1 ω = T2 ω
  · exact le_of_eq (by rw [hT, ite_eq_right (not_not_intro rfl), Nat.add_zero])
  · rw [ite_eq_left hT]
    by_cases h1 : H (q ω) (T1 ω) = y ω
    · rw [ite_eq_left h1]
      omega
    · rw [ite_eq_right h1]
      omega

private lemma empAcc_sub_abs_le_empDisagree {Ω Q T Y : Type*} [DecidableEq T] [DecidableEq Y]
    (s : Finset Ω) (H : Q → T → Y) (q : Ω → Q) (T_E T_star : Ω → T) (y : Ω → Y) :
    |empAcc s (fun ω => H (q ω) (T_E ω)) y - empAcc s (fun ω => H (q ω) (T_star ω)) y| ≤
      empDisagree s T_E T_star := by
  have h1 := correctCount_le_add_disagree s H q T_E T_star y
  have h2 := correctCount_le_add_disagree s H q T_star T_E y
  rw [disagreeCount_symm] at h2
  have h1r :
      (correctCount s (fun ω => H (q ω) (T_E ω)) y : ℝ) ≤
        (correctCount s (fun ω => H (q ω) (T_star ω)) y : ℝ) + (disagreeCount s T_E T_star : ℝ) := by
    have h : ((correctCount s (fun ω => H (q ω) (T_E ω)) y : ℕ) : ℝ) ≤
        ((correctCount s (fun ω => H (q ω) (T_star ω)) y + disagreeCount s T_E T_star : ℕ) : ℝ) :=
      Nat.cast_le.mpr h1
    rwa [Nat.cast_add] at h
  have h2r :
      (correctCount s (fun ω => H (q ω) (T_star ω)) y : ℝ) ≤
        (correctCount s (fun ω => H (q ω) (T_E ω)) y : ℝ) + (disagreeCount s T_E T_star : ℝ) := by
    have h : ((correctCount s (fun ω => H (q ω) (T_star ω)) y : ℕ) : ℝ) ≤
        ((correctCount s (fun ω => H (q ω) (T_E ω)) y + disagreeCount s T_E T_star : ℕ) : ℝ) :=
      Nat.cast_le.mpr h2
    rwa [Nat.cast_add] at h
  have habs :
      |(correctCount s (fun ω => H (q ω) (T_E ω)) y : ℝ) -
        (correctCount s (fun ω => H (q ω) (T_star ω)) y : ℝ)| ≤
      (disagreeCount s T_E T_star : ℝ) := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdiff :
      empAcc s (fun ω => H (q ω) (T_E ω)) y - empAcc s (fun ω => H (q ω) (T_star ω)) y =
        ((correctCount s (fun ω => H (q ω) (T_E ω)) y : ℝ) -
          (correctCount s (fun ω => H (q ω) (T_star ω)) y : ℝ)) / (s.card : ℝ) := by
    unfold empAcc
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hcard_abs : |(s.card : ℝ)| = (s.card : ℝ) := abs_of_nonneg (Nat.cast_nonneg s.card)
  rw [hdiff, abs_div, hcard_abs]
  unfold empDisagree
  exact real_div_le_div_of_nonneg_right habs (Nat.cast_nonneg s.card)

private lemma weightedAcc_sub_abs_le_weightedDisagree {Ω Q T Y : Type*}
    [DecidableEq T] [DecidableEq Y]
    (s : Finset Ω) (w : Ω → ℝ) (H : Q → T → Y) (q : Ω → Q) (T_E T_star : Ω → T) (y : Ω → Y)
    (hnn : ∀ ω ∈ s, 0 ≤ w ω) :
    |weightedAcc s w (fun ω => H (q ω) (T_E ω)) y -
      weightedAcc s w (fun ω => H (q ω) (T_star ω)) y| ≤
      weightedDisagree s w T_E T_star := by
  unfold weightedAcc weightedDisagree
  rw [← Finset.sum_sub_distrib]
  calc |∑ ω ∈ s, ((if H (q ω) (T_E ω) = y ω then w ω else 0) -
          (if H (q ω) (T_star ω) = y ω then w ω else 0))|
      ≤ ∑ ω ∈ s, |(if H (q ω) (T_E ω) = y ω then w ω else 0) -
          (if H (q ω) (T_star ω) = y ω then w ω else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω ∈ s, if T_E ω ≠ T_star ω then w ω else 0 := by
        refine Finset.sum_le_sum fun ω hω => ?_
        have hw : 0 ≤ w ω := hnn ω hω
        by_cases hT : T_E ω = T_star ω
        · exact le_of_eq (by rw [hT, sub_self, abs_zero, ite_eq_right (not_not_intro rfl)])
        · rw [ite_eq_left hT]
          by_cases h1 : H (q ω) (T_E ω) = y ω <;> by_cases h2 : H (q ω) (T_star ω) = y ω
          · rw [ite_eq_left h1, ite_eq_left h2, abs_le]; constructor <;> linarith
          · rw [ite_eq_left h1, ite_eq_right h2, abs_le]; constructor <;> linarith
          · rw [ite_eq_right h1, ite_eq_left h2, abs_le]; constructor <;> linarith
          · rw [ite_eq_right h1, ite_eq_right h2, abs_le]; constructor <;> linarith

/-- **Theorem 5 (`deterministic_frontend_host_bound`)**:
Astra 6.3 §6.4 deterministic conditional accuracy bound for any finite sample `s : Finset Ω`
and deterministic host `H`:
1. For pure composition `H ∘ T_E` vs `H ∘ T_*`: exact `ℕ` counting bounds
   `correctCount(H ∘ T_E) ≤ correctCount(H ∘ T_*) + disagreeCount(T_E, T_*)` (and symmetrically),
   exact `ℤ` bound `|correctCount(H ∘ T_E) - correctCount(H ∘ T_*)| ≤ disagreeCount(T_E, T_*)`,
   exact uniform empirical accuracy bound `|empAcc(H ∘ T_E) - empAcc(H ∘ T_*)| ≤ empDisagree(T_E, T_*)`,
   and exact equality whenever `T_E = T_*` on `s`;
2. Generalization to arbitrary non-negative probability weights `w : Ω → ℝ` and per-sample
   paired late queries `q : Ω → Q` (`H : Q → T → Y`);
3. Universal sharpness witness (`H = id`, `y = T_*` on `Bool`) attaining exact equality
   `|empAcc(id ∘ T_E) - empAcc(id ∘ T_*)| = empDisagree(T_E, T_*)`. -/
theorem deterministic_frontend_host_bound :
    (∀ {Ω T Y : Type*} [DecidableEq T] [DecidableEq Y]
      (s : Finset Ω) (H : T → Y) (T_E T_star : Ω → T) (y : Ω → Y),
      correctCount s (H ∘ T_E) y ≤ correctCount s (H ∘ T_star) y + disagreeCount s T_E T_star ∧
      correctCount s (H ∘ T_star) y ≤ correctCount s (H ∘ T_E) y + disagreeCount s T_E T_star ∧
      |(correctCount s (H ∘ T_E) y : ℤ) - (correctCount s (H ∘ T_star) y : ℤ)| ≤
        (disagreeCount s T_E T_star : ℤ) ∧
      |empAcc s (H ∘ T_E) y - empAcc s (H ∘ T_star) y| ≤ empDisagree s T_E T_star ∧
      ((∀ ω ∈ s, T_E ω = T_star ω) →
        disagreeCount s T_E T_star = 0 ∧
        correctCount s (H ∘ T_E) y = correctCount s (H ∘ T_star) y ∧
        empAcc s (H ∘ T_E) y = empAcc s (H ∘ T_star) y)) ∧
    (∀ {Ω Q T Y : Type*} [DecidableEq T] [DecidableEq Y]
      (s : Finset Ω) (w : Ω → ℝ) (H : Q → T → Y) (q : Ω → Q) (T_E T_star : Ω → T) (y : Ω → Y),
      (∀ ω ∈ s, 0 ≤ w ω) →
      |weightedAcc s w (fun ω => H (q ω) (T_E ω)) y -
        weightedAcc s w (fun ω => H (q ω) (T_star ω)) y| ≤
        weightedDisagree s w T_E T_star ∧
      |empAcc s (fun ω => H (q ω) (T_E ω)) y - empAcc s (fun ω => H (q ω) (T_star ω)) y| ≤
        empDisagree s T_E T_star) ∧
    (∀ {Ω : Type*} (s : Finset Ω) (T_E T_star : Ω → Bool),
      correctCount s (id ∘ T_E) T_star + disagreeCount s T_E T_star =
        correctCount s (id ∘ T_star) T_star ∧
      |empAcc s (id ∘ T_E) T_star - empAcc s (id ∘ T_star) T_star| =
        empDisagree s T_E T_star) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ s H T_E T_star y
    have h1 :
        correctCount s (H ∘ T_E) y ≤
          correctCount s (H ∘ T_star) y + disagreeCount s T_E T_star :=
      correctCount_le_add_disagree s (fun (_ : Unit) t => H t) (fun _ => ()) T_E T_star y
    have h2 :
        correctCount s (H ∘ T_star) y ≤
          correctCount s (H ∘ T_E) y + disagreeCount s T_E T_star := by
      have h :=
        correctCount_le_add_disagree s (fun (_ : Unit) t => H t) (fun _ => ()) T_star T_E y
      rwa [disagreeCount_symm] at h
    have hz :
        |(correctCount s (H ∘ T_E) y : ℤ) - (correctCount s (H ∘ T_star) y : ℤ)| ≤
          (disagreeCount s T_E T_star : ℤ) := by
      have h1z :
          (correctCount s (H ∘ T_E) y : ℤ) ≤
            (correctCount s (H ∘ T_star) y : ℤ) + (disagreeCount s T_E T_star : ℤ) := by
        have h : ((correctCount s (H ∘ T_E) y : ℕ) : ℤ) ≤
            ((correctCount s (H ∘ T_star) y + disagreeCount s T_E T_star : ℕ) : ℤ) :=
          Nat.cast_le.mpr h1
        rwa [Nat.cast_add] at h
      have h2z :
          (correctCount s (H ∘ T_star) y : ℤ) ≤
            (correctCount s (H ∘ T_E) y : ℤ) + (disagreeCount s T_E T_star : ℤ) := by
        have h : ((correctCount s (H ∘ T_star) y : ℕ) : ℤ) ≤
            ((correctCount s (H ∘ T_E) y + disagreeCount s T_E T_star : ℕ) : ℤ) :=
          Nat.cast_le.mpr h2
        rwa [Nat.cast_add] at h
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hemp :
        |empAcc s (H ∘ T_E) y - empAcc s (H ∘ T_star) y| ≤ empDisagree s T_E T_star :=
      empAcc_sub_abs_le_empDisagree s (fun (_ : Unit) t => H t) (fun _ => ()) T_E T_star y
    refine ⟨h1, h2, hz, hemp, ?_⟩
    intro hEq
    have hdis0 : disagreeCount s T_E T_star = 0 := by
      unfold disagreeCount
      refine Finset.sum_eq_zero fun ω hω => ?_
      exact ite_eq_right (not_not_intro (hEq ω hω))
    have hc_eq : correctCount s (H ∘ T_E) y = correctCount s (H ∘ T_star) y := by
      omega
    refine ⟨hdis0, hc_eq, ?_⟩
    unfold empAcc
    rw [hc_eq]
  · intro _ _ _ _ _ _ s w H q T_E T_star y hnn
    exact ⟨weightedAcc_sub_abs_le_weightedDisagree s w H q T_E T_star y hnn,
      empAcc_sub_abs_le_empDisagree s H q T_E T_star y⟩
  · intro _ s T_E T_star
    have hsum_nat :
        correctCount s (id ∘ T_E) T_star + disagreeCount s T_E T_star =
          correctCount s (id ∘ T_star) T_star := by
      unfold correctCount disagreeCount
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      change (if T_E ω = T_star ω then (1 : ℕ) else 0) +
          (if T_E ω ≠ T_star ω then 1 else 0) =
        if T_star ω = T_star ω then 1 else 0
      rw [ite_eq_left rfl]
      by_cases h : T_E ω = T_star ω
      · rw [ite_eq_left h, ite_eq_right (not_not_intro h)]
      · rw [ite_eq_right h, ite_eq_left h]
    refine ⟨hsum_nat, ?_⟩
    have hsum_real :
        (correctCount s (id ∘ T_E) T_star : ℝ) + (disagreeCount s T_E T_star : ℝ) =
          (correctCount s (id ∘ T_star) T_star : ℝ) := by
      have hcast :
          ((correctCount s (id ∘ T_E) T_star + disagreeCount s T_E T_star : ℕ) : ℝ) =
            (correctCount s (id ∘ T_star) T_star : ℝ) :=
        congrArg (fun k : ℕ => (k : ℝ)) hsum_nat
      rwa [Nat.cast_add] at hcast
    have hdiff :
        empAcc s (id ∘ T_E) T_star - empAcc s (id ∘ T_star) T_star =
          -empDisagree s T_E T_star := by
      unfold empAcc empDisagree
      have hnum :
          (correctCount s (id ∘ T_E) T_star : ℝ) - (correctCount s (id ∘ T_star) T_star : ℝ) =
            -(disagreeCount s T_E T_star : ℝ) := by
        linarith
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc (correctCount s (id ∘ T_E) T_star : ℝ) * (s.card : ℝ)⁻¹ -
              (correctCount s (id ∘ T_star) T_star : ℝ) * (s.card : ℝ)⁻¹
          = ((correctCount s (id ∘ T_E) T_star : ℝ) -
              (correctCount s (id ∘ T_star) T_star : ℝ)) * (s.card : ℝ)⁻¹ := by ring
        _ = (-(disagreeCount s T_E T_star : ℝ)) * (s.card : ℝ)⁻¹ := by rw [hnum]
        _ = -((disagreeCount s T_E T_star : ℝ) * (s.card : ℝ)⁻¹) := by ring
    have hnn : 0 ≤ empDisagree s T_E T_star := by
      unfold empDisagree
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [hdiff, abs_neg, abs_of_nonneg hnn]

/-! ## Strict 1:1 Transitive Kernel Axiom Audit -/

#print axioms edge_only_cfo_gauge_nonidentifiability
#print axioms intraburst_two_half_breaks_gauge
#print axioms b2_nondeg64_zero_single_edge_mi
#print axioms b2_collapsible_edge_pairs_exact_count
#print axioms deterministic_frontend_host_bound

end Stage22_CFO_NonDeg
