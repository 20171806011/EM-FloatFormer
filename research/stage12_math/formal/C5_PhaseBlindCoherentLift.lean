import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# EM-FloatFormer Stage 12 Math Track — Conjecture 5 (`Stage12Math.C5`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e5`) formalization of Conjecture 5:
**Diagonal Operator Full-Inner-Product Phase-Blindness, Exact `O(2)` vs. `U(1)` Coherent
Observable Quotients, Sharp `3d - 2` Chart Probe Minimality, Support-Graph Connectivity,
and Stage 13 Real-Simplex Dual-Head Characterization.**

All public theorems are audited strictly against `{propext, Classical.choice, Quot.sound}`
with `-DwarningAsError=true` and zero `sorry` / `admit` / `axiom` / `native_decide` / `unsafe`.

## Public Theorems

1. `diagGram_phaseRotate_invariant`:
   Per-mode `U(1)^d` phase-rotation invariance of the full Hermitian output Gram
   `⟨W_θ q₁, W_θ q₂⟩` and output energy `‖W_θ q‖₂²`.
2. `diagGram_eq_iff_coordU1Equiv`:
   Exact 4-way orbit equivalence: indexed Gram equality ↔ energy equality ↔
   per-mode power equality ↔ coordinatewise `U(1)^d` equivalence.
3. `gram_factoring_readout_phase_blind`:
   Deterministic impossibility corollary: any downstream readout factoring through
   `diagGram` is strictly constant on every coordinatewise phase orbit.
4. `crossWindowGram_eq_iff_mode_products`:
   Inter-window cross-Gram `⟨W_old q₁, W_safe q₂⟩` determines and is determined by
   `conj(w_old j) * w_safe j`, remaining invariant under common per-mode phase rotations.
5. `matrixGram_eq_iff_normal_matrix_eq`:
   General `m × d` matrix Gram equality ↔ normal matrix `A† A` equality.
6. `entrywise_phase_blind_iff_row_support_le_one`:
   Exact non-diagonal boundary: an `m × d` matrix is Gram-invariant under all independent
   entrywise phase rotations iff every row has at most one nonzero entry.
7. `coherent_scaling_and_u1_invariance`:
   Exact complex scaling of `B_w`, `I_w`, `J_w`, global `U(1)` invariance, and minimality
   of quadratic degree (every `U(1)`-invariant negation-preserving functional vanishes).
8. `self_and_real_probe_conjugation_blind`:
   Entrywise conjugation blindness of self-probes `I_w(u, u)` (`u ∈ ℂ^d`) and real probes
   `I_w(u, v)` (`u, v ∈ ℝ^d`), plus explicit chiral witness for `d ≥ 2`.
9. `self_and_real_probe_exact_o2_quotient`:
   Exact `O(2) = U(1) ⋊ ℤ₂` quotient classification for both full self-probe and full
   real-probe intensity families.
10. `symQuad_breaks_conjugation`:
    Contrast with non-Hermitian symmetric `Q_w(u) = ∑ j, w j * (u j)^2`: a single complex
    probe separates `(1, i)` from `(1, -i)` (`1 ≠ 9`).
11. `mixed_probe_polarization_recovery`:
    Exact four-probe complex polarization identities recovering `Re(conj(w_a) * w_b)` and
    `Im(conj(w_a) * w_b)` from `I_w` for any distinct `a ≠ b`.
12. `all_complex_intensity_eq_iff_globalU1Equiv`:
    Anchor-free exact `U(1)` quotient completeness of `{I_w(u, v) : u, v ∈ ℂ^d}` for all `d`.
13. `star_intensity_and_u3_quotient_recovery`:
    Recovery of `pairProd w a j`, `U3` quotient `w j / w a`, and `w mod U(1)` from the
    `3d - 2` anchor-`a` star intensity probes on `w a ≠ 0`, plus exact `ℂ×` vs. `U(1)` distinction.
14. `edge_graph_identifiability_and_zero_anchor_breakdown`:
    Support-graph pairwise reachability iff global `U(1)` identifiability, plus exact
    zero-anchor breakdown at `d ≥ 3` and vacuous sufficiency at `d ≤ 2`.
15. `fixed_intensity_chart_lower_bound`:
    Sharp lower bound `3 * d ≤ m + 2` for any `m` fixed complex linear forms whose squared
    moduli separate the nonzero-anchor chart `{w | w a ≠ 0} / U(1)`.
16. `crossCoherent_basis_and_simplex_complete`:
    Real-basis `2d - 1` scalar `J_w` recovery on `w a ≠ 0` and anchor-free `U(1)`-completeness
    of `simplexCross` across all real simplex head pairs.
17. `fixed_dual_simplex_heads_projected_fiber_and_collision`:
    Exact projected `U(1)` fiber, conjugation breaking iff `Im J ≠ 0`, universal nonzero
    kernel collision for any fixed dual real simplex heads in `d ≥ 3`, and concrete
    equal-mode-power counterexample `(1, 1, i)` vs. `(1, 1, -i)`.
-/

namespace Stage12Math.C5

open scoped BigOperators

/-! ## Core Definitions -/

/-- Complex `d`-dimensional vector space `ℂ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℂ

/-- Explicit finite Hermitian inner product `⟨x, y⟩ = ∑ j, conj(x j) * y j` on `ℂ^d`. -/
noncomputable def cInner {d : ℕ} (x y : Vec d) : ℂ :=
  ∑ j : Fin d, starRingEnd ℂ (x j) * y j

/-- Explicit squared Euclidean energy `‖x‖₂² = ∑ j, |x j|²` (distinct from sup norm on `Fin d → ℂ`). -/
noncomputable def cPower {d : ℕ} (x : Vec d) : ℝ :=
  ∑ j : Fin d, Complex.normSq (x j)

/-- Action of a diagonal complex operator `W = diag(w)` on `q ∈ ℂ^d`. -/
def diagApply {d : ℕ} (w q : Vec d) : Vec d :=
  fun j => w j * q j

/-- Per-mode phase rotation `(phaseRotate w θ) j = exp(i θ_j) * w j`. -/
noncomputable def phaseRotate {d : ℕ} (w : Vec d) (θ : Fin d → ℝ) : Vec d :=
  fun j => Complex.exp ((θ j : ℂ) * Complex.I) * w j

/-- Global phase rotation `(globalPhaseRotate w φ) j = exp(i φ) * w j`. -/
noncomputable def globalPhaseRotate {d : ℕ} (w : Vec d) (φ : ℝ) : Vec d :=
  fun j => Complex.exp ((φ : ℂ) * Complex.I) * w j

/-- Entrywise complex conjugate `conjVec w j = conj(w j)`. -/
def conjVec {d : ℕ} (w : Vec d) : Vec d :=
  fun j => starRingEnd ℂ (w j)

/-- Standard basis vector `e_a ∈ ℂ^d`. -/
def basisVec {d : ℕ} (a : Fin d) : Vec d :=
  fun j => if j = a then 1 else 0

/-- Standard real basis vector `e_a ∈ ℝ^d`. -/
def realBasis {d : ℕ} (a : Fin d) : Fin d → ℝ :=
  fun j => if j = a then 1 else 0

/-- Embedding of real vectors `ℝ^d` into `ℂ^d`. -/
def realEmbed {d : ℕ} (x : Fin d → ℝ) : Vec d :=
  fun j => (x j : ℂ)

/-- Diagonal operator Hermitian output Gram `⟨W q₁, W q₂⟩`. -/
noncomputable def diagGram {d : ℕ} (w q₁ q₂ : Vec d) : ℂ :=
  cInner (diagApply w q₁) (diagApply w q₂)

/-- Inter-window diagonal cross-Gram `⟨W_old q₁, W_safe q₂⟩`. -/
noncomputable def crossWindowGram {d : ℕ} (wOld wSafe q₁ q₂ : Vec d) : ℂ :=
  cInner (diagApply wOld q₁) (diagApply wSafe q₂)

/-- General `m × d` matrix application `(A q)_r = ∑ j, A r j * q j`. -/
noncomputable def matApply {m d : ℕ} (A : Fin m → Fin d → ℂ) (q : Vec d) : Vec m :=
  fun r => ∑ j : Fin d, A r j * q j

/-- General `m × d` matrix output Gram `⟨A q₁, A q₂⟩`. -/
noncomputable def matGram {m d : ℕ} (A : Fin m → Fin d → ℂ) (q₁ q₂ : Vec d) : ℂ :=
  cInner (matApply A q₁) (matApply A q₂)

/-- Entry `(A† A)_{j, k} = ∑ r, conj(A r j) * A r k` of the normal matrix. -/
noncomputable def matNormalEntry {m d : ℕ} (A : Fin m → Fin d → ℂ) (j k : Fin d) : ℂ :=
  ∑ r : Fin m, starRingEnd ℂ (A r j) * A r k

/-- Coherent sesquilinear form `B_w(u, v) = ⟨u, W v⟩ = ∑ j, conj(u j) * w j * v j`. -/
noncomputable def cohBilinear {d : ℕ} (w u v : Vec d) : ℂ :=
  ∑ j : Fin d, starRingEnd ℂ (u j) * w j * v j

/-- Coherent modulus-squared observable `I_w(u, v) = |B_w(u, v)|²`. -/
noncomputable def cohIntensity {d : ℕ} (w u v : Vec d) : ℝ :=
  Complex.normSq (cohBilinear w u v)

/-- Cross-coherent gauge-invariant product `J_w(u₁, v₁; u₂, v₂) = B_w(u₁, v₁) * conj(B_w(u₂, v₂))`. -/
noncomputable def crossCoherent {d : ℕ} (w u₁ v₁ u₂ v₂ : Vec d) : ℂ :=
  cohBilinear w u₁ v₁ * starRingEnd ℂ (cohBilinear w u₂ v₂)

/-- Non-Hermitian symmetric quadratic form `Q_w(u) = uᵀ W u = ∑ j, w j * (u j)²`. -/
noncomputable def symQuad {d : ℕ} (w u : Vec d) : ℂ :=
  ∑ j : Fin d, w j * (u j) ^ 2

/-- Pairwise Hermitian product `H_{a, b}(w) = conj(w a) * w b`. -/
noncomputable def pairProd {d : ℕ} (w : Vec d) (a b : Fin d) : ℂ :=
  starRingEnd ℂ (w a) * w b

/-- Coordinatewise `U(1)^d` equivalence. -/
def CoordU1Equiv {d : ℕ} (w w' : Vec d) : Prop :=
  ∃ u : Fin d → ℂ, (∀ j, Complex.normSq (u j) = 1) ∧ ∀ j, w' j = u j * w j

/-- Global `U(1)` equivalence `w' = c w` with `|c|² = 1`. -/
def GlobalU1Equiv {d : ℕ} (w w' : Vec d) : Prop :=
  ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ j, w' j = c * w j

/-- Global `O(2) = U(1) ⋊ ℤ₂` equivalence `w' = c w` or `w' = c conj(w)` with `|c|² = 1`. -/
def O2Equiv {d : ℕ} (w w' : Vec d) : Prop :=
  ∃ c : ℂ, Complex.normSq c = 1 ∧
    ((∀ j, w' j = c * w j) ∨ (∀ j, w' j = c * starRingEnd ℂ (w j)))

/-- Stage 10 `U3` relative complex quotient `q_j = w_j / w_a`. -/
noncomputable def u3Quotient {d : ℕ} (w : Vec d) (a : Fin d) : Vec d :=
  fun j => w j / w a

/-- Real probability simplex predicate `p ∈ Δ^{d-1}`. -/
def IsSimplex {d : ℕ} (p : Fin d → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∑ j : Fin d, p j) = 1

/-- Coherent real-simplex projection `z = ∑ j, p_j * w_j`. -/
noncomputable def simplexProj {d : ℕ} (w : Vec d) (p : Fin d → ℝ) : ℂ :=
  ∑ j : Fin d, (p j : ℂ) * w j

/-- Inter-head cross-coherent observable `J^{simp}_w(p₁, p₂) = (p₁ᵀ w) * conj(p₂ᵀ w)`. -/
noncomputable def simplexCross {d : ℕ} (w : Vec d) (p₁ p₂ : Fin d → ℝ) : ℂ :=
  simplexProj w p₁ * starRingEnd ℂ (simplexProj w p₂)

/-- Linear form evaluation `L(w) = ∑ j, ℓ_j * w_j`. -/
noncomputable def evalForm {d : ℕ} (ℓ w : Vec d) : ℂ :=
  ∑ j : Fin d, ℓ j * w j

/-- Reachability from `a` inside the nonzero support `{j | w j ≠ 0}` along edges `E`. -/
inductive SupportReach {d : ℕ} (E : Fin d → Fin d → Prop) (w : Vec d) (a : Fin d) : Fin d → Prop
  | refl : w a ≠ 0 → SupportReach E w a a
  | step {k l : Fin d} : SupportReach E w a k → E k l → w l ≠ 0 → SupportReach E w a l

/-! ## Private Complex & Finite-Sum Helpers -/

private lemma ofReal_inj {a b : ℝ} (h : (a : ℂ) = (b : ℂ)) : a = b := by
  have hre := congrArg Complex.re h
  rwa [Complex.ofReal_re, Complex.ofReal_re] at hre

private lemma conj_conj (z : ℂ) : starRingEnd ℂ (starRingEnd ℂ z) = z := by
  apply Complex.ext
  · rw [Complex.conj_re, Complex.conj_re]
  · rw [Complex.conj_im, Complex.conj_im, neg_neg]

private lemma conj_mul_self (z : ℂ) : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private lemma normSq_conj (z : ℂ) : Complex.normSq (starRingEnd ℂ z) = Complex.normSq z := by
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
  ring

private lemma normSq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < Complex.normSq z :=
  lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm (mt Complex.normSq_eq_zero.mp hz))

private lemma normSq_div_eq {a b : ℂ} (hb : b ≠ 0) :
    Complex.normSq (a / b) = Complex.normSq a / Complex.normSq b := by
  have hbpos : Complex.normSq b ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero hb)
  have hmul : Complex.normSq (a / b) * Complex.normSq b = Complex.normSq a := by
    rw [← map_mul, div_mul_cancel₀ a hb]
  exact (eq_div_iff hbpos).mpr hmul

private lemma conj_I : starRingEnd ℂ Complex.I = -Complex.I := by
  apply Complex.ext
  · rw [Complex.conj_re, Complex.neg_re, Complex.I_re, neg_zero]
  · rw [Complex.conj_im, Complex.neg_im]

private lemma complex_I_sq : Complex.I * Complex.I = -1 := by
  apply Complex.ext
  · rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.one_re]
    ring
  · rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_im, Complex.one_im]
    ring

private lemma complex_I_ne_zero : Complex.I ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  rw [Complex.I_im, Complex.zero_im] at him
  exact one_ne_zero him

private lemma conj_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) : starRingEnd ℂ z ≠ 0 := by
  intro h0
  apply hz
  have hns := normSq_conj z
  rw [h0, map_zero] at hns
  exact Complex.normSq_eq_zero.mp hns.symm

private lemma normSq_exp_mul_I (θ : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I).re = Real.cos θ := by
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I).im = Real.sin θ := by
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [Complex.normSq_apply, hre, him]
  simpa [sq] using Real.cos_sq_add_sin_sq θ

private lemma cInner_self_eq_cPower {d : ℕ} (x : Vec d) :
    cInner x x = (cPower x : ℂ) := by
  unfold cInner cPower
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  exact conj_mul_self (x j)

private lemma sum_ite_eq_single_complex {d : ℕ} (a : Fin d) (f : Fin d → ℂ) :
    (∑ j : Fin d, (if j = a then (1 : ℂ) else 0) * f j) = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hja
    simp [hja]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma conj_basisVec {d : ℕ} (a j : Fin d) :
    starRingEnd ℂ (basisVec a j) = basisVec a j := by
  unfold basisVec
  split_ifs
  · exact map_one (starRingEnd ℂ)
  · exact map_zero (starRingEnd ℂ)

private lemma normSq_add_re_expand (a b : ℂ) :
    Complex.normSq (a + b) =
      Complex.normSq a + Complex.normSq b + 2 * (starRingEnd ℂ a * b).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma normSq_sub_I_mul_expand (a b : ℂ) :
    Complex.normSq (a - Complex.I * b) =
      Complex.normSq a + Complex.normSq b + 2 * (starRingEnd ℂ a * b).im := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma cohBilinear_basis {d : ℕ} (w : Vec d) (a : Fin d) :
    cohBilinear w (basisVec a) (basisVec a) = w a := by
  unfold cohBilinear
  rw [Finset.sum_eq_single a]
  · unfold basisVec
    simp
  · intro j _ hja
    unfold basisVec
    simp [hja]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma cohBilinear_pair_add {d : ℕ} (w : Vec d) {a b : Fin d} (hab : a ≠ b) :
    cohBilinear w (fun j => basisVec a j + basisVec b j) (fun j => basisVec a j + basisVec b j) =
      w a + w b := by
  unfold cohBilinear
  have hterm : ∀ j : Fin d,
      starRingEnd ℂ (basisVec a j + basisVec b j) * w j * (basisVec a j + basisVec b j) =
        (if j = a then (1 : ℂ) else 0) * w j + (if j = b then (1 : ℂ) else 0) * w j := by
    intro j
    rw [map_add, conj_basisVec, conj_basisVec]
    unfold basisVec
    by_cases hja : j = a
    · subst hja
      simp [hab]
    · by_cases hjb : j = b
      · subst hjb
        simp [hja]
      · simp [hja, hjb]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, sum_ite_eq_single_complex, sum_ite_eq_single_complex]

private lemma cohBilinear_pair_quad {d : ℕ} (w : Vec d) {a b : Fin d} (hab : a ≠ b) :
    cohBilinear w (fun j => basisVec a j + Complex.I * basisVec b j)
      (fun j => basisVec a j + basisVec b j) = w a - Complex.I * w b := by
  unfold cohBilinear
  have hterm : ∀ j : Fin d,
      starRingEnd ℂ (basisVec a j + Complex.I * basisVec b j) * w j *
          (basisVec a j + basisVec b j) =
        (if j = a then (1 : ℂ) else 0) * w j +
          (if j = b then (1 : ℂ) else 0) * (-(Complex.I * w j)) := by
    intro j
    rw [map_add, map_mul, conj_basisVec, conj_basisVec, conj_I]
    unfold basisVec
    by_cases hja : j = a
    · subst hja
      simp [hab]
    · by_cases hjb : j = b
      · subst hjb
        simp [hja]
      · simp [hja, hjb]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, sum_ite_eq_single_complex, sum_ite_eq_single_complex]
  ring

private lemma cohIntensity_eq_double_sum {d : ℕ} (w u v : Vec d) :
    cohIntensity w u v =
      (∑ j : Fin d, ∑ k : Fin d,
        (u j * starRingEnd ℂ (v j)) * (starRingEnd ℂ (u k) * v k) * pairProd w j k).re := by
  have hcast : ((cohIntensity w u v : ℝ) : ℂ) =
      ∑ j : Fin d, ∑ k : Fin d,
        (u j * starRingEnd ℂ (v j)) * (starRingEnd ℂ (u k) * v k) * pairProd w j k := by
    unfold cohIntensity cohBilinear
    rw [← conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, conj_conj]
    unfold pairProd
    ring
  have hre := congrArg Complex.re hcast
  rw [Complex.ofReal_re] at hre
  exact hre

private lemma normSq_sum_ofReal_mul {d : ℕ} (s : Fin d → ℝ) (w : Vec d) :
    Complex.normSq (∑ j : Fin d, (s j : ℂ) * w j) =
      ∑ j : Fin d, ∑ k : Fin d, s j * s k * (pairProd w j k).re := by
  have hcast : ((Complex.normSq (∑ j : Fin d, (s j : ℂ) * w j) : ℝ) : ℂ) =
      ∑ j : Fin d, ∑ k : Fin d, ((s j * s k : ℝ) : ℂ) * pairProd w j k := by
    rw [← conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    unfold pairProd
    push_cast
    ring
  have hre := congrArg Complex.re hcast
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_ofReal_mul]

private lemma anchor_scale_of_pairProd_eq {a b a' b' : ℂ}
    (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hpow : Complex.normSq a = Complex.normSq a')
    (hpair : starRingEnd ℂ a * b = starRingEnd ℂ a' * b') :
    b' = (a' / a) * b := by
  have hconj_a' : starRingEnd ℂ a' ≠ 0 := conj_ne_zero_of_ne_zero ha'
  have h1 : a * (starRingEnd ℂ a' * b') = a * (starRingEnd ℂ a' * ((a' / a) * b)) := by
    calc a * (starRingEnd ℂ a' * b')
        = a * (starRingEnd ℂ a * b) := by rw [← hpair]
      _ = (a * starRingEnd ℂ a) * b := by ring
      _ = (Complex.normSq a : ℂ) * b := by rw [Complex.mul_conj]
      _ = (Complex.normSq a' : ℂ) * b := by rw [hpow]
      _ = (starRingEnd ℂ a' * a') * b := by rw [← conj_mul_self]
      _ = starRingEnd ℂ a' * ((a' / a) * a * b) := by rw [div_mul_cancel₀ a' ha]; ring
      _ = a * (starRingEnd ℂ a' * ((a' / a) * b)) := by ring
  exact mul_left_cancel₀ hconj_a' (mul_left_cancel₀ ha h1)

private lemma isSimplex_realBasis {d : ℕ} (a : Fin d) : IsSimplex (realBasis a) := by
  refine ⟨?_, ?_⟩
  · intro j
    unfold realBasis
    split_ifs <;> norm_num
  · unfold realBasis
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja
      simp [hja]
    · intro ha
      exact absurd (Finset.mem_univ a) ha

private lemma simplexProj_realBasis {d : ℕ} (w : Vec d) (a : Fin d) :
    simplexProj w (realBasis a) = w a := by
  unfold simplexProj realBasis
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hja
    simp [hja]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-! ## Section 1: Diagonal Operator Full-Inner-Product Phase-Blindness -/

/-- **Theorem 1 (`diagGram_phaseRotate_invariant`)**:
For every diagonal complex operator `W = diag(w)`, every per-mode phase vector `θ : Fin d → ℝ`,
and every pair of complex probes `(q₁, q₂) ∈ ℂ^d × ℂ^d`, the full Hermitian output Gram
`⟨W_θ q₁, W_θ q₂⟩` expands exclusively through mode powers `|w_j|²` and is strictly invariant
under arbitrary per-mode phase rotations `θ` (as is output energy `‖W_θ q₁‖₂²`). -/
theorem diagGram_phaseRotate_invariant {d : ℕ} (w q₁ q₂ : Vec d) (θ : Fin d → ℝ) :
    diagGram (phaseRotate w θ) q₁ q₂ =
      ∑ j : Fin d, (Complex.normSq (w j) : ℂ) * (starRingEnd ℂ (q₁ j) * q₂ j) ∧
    diagGram (phaseRotate w θ) q₁ q₂ = diagGram w q₁ q₂ ∧
    cPower (diagApply (phaseRotate w θ) q₁) = cPower (diagApply w q₁) := by
  have hexpand : ∀ v : Vec d,
      diagGram v q₁ q₂ =
        ∑ j : Fin d, (Complex.normSq (v j) : ℂ) * (starRingEnd ℂ (q₁ j) * q₂ j) := by
    intro v
    unfold diagGram cInner diagApply
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    calc starRingEnd ℂ (v j) * starRingEnd ℂ (q₁ j) * (v j * q₂ j)
        = (starRingEnd ℂ (v j) * v j) * (starRingEnd ℂ (q₁ j) * q₂ j) := by ring
      _ = (Complex.normSq (v j) : ℂ) * (starRingEnd ℂ (q₁ j) * q₂ j) := by
          rw [conj_mul_self]
  have hns : ∀ j : Fin d, Complex.normSq (phaseRotate w θ j) = Complex.normSq (w j) := by
    intro j
    unfold phaseRotate
    rw [map_mul, normSq_exp_mul_I, one_mul]
  have h1 : diagGram (phaseRotate w θ) q₁ q₂ =
      ∑ j : Fin d, (Complex.normSq (w j) : ℂ) * (starRingEnd ℂ (q₁ j) * q₂ j) := by
    rw [hexpand (phaseRotate w θ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hns j]
  have h2 : diagGram (phaseRotate w θ) q₁ q₂ = diagGram w q₁ q₂ := by
    rw [h1, hexpand w]
  have h3 : cPower (diagApply (phaseRotate w θ) q₁) = cPower (diagApply w q₁) := by
    unfold cPower diagApply
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, hns j]
  exact ⟨h1, h2, h3⟩

/-- **Theorem 2 (`diagGram_eq_iff_coordU1Equiv`)**:
Exact 4-way quotient characterization for all `d : ℕ` and `w, w' : Vec d`:
indexed diagonal Gram equality ↔ output energy equality ↔ per-mode power equality ↔
coordinatewise `U(1)^d` orbit equivalence. -/
theorem diagGram_eq_iff_coordU1Equiv {d : ℕ} (w w' : Vec d) :
    ((∀ q₁ q₂ : Vec d, diagGram w q₁ q₂ = diagGram w' q₁ q₂) ↔
      (∀ q : Vec d, cPower (diagApply w q) = cPower (diagApply w' q))) ∧
    ((∀ q : Vec d, cPower (diagApply w q) = cPower (diagApply w' q)) ↔
      (∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j))) ∧
    ((∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j)) ↔
      CoordU1Equiv w w') := by
  have hpow_basis : ∀ (v : Vec d) (j : Fin d),
      cPower (diagApply v (basisVec j)) = Complex.normSq (v j) := by
    intro v j
    unfold cPower diagApply
    rw [Finset.sum_eq_single j]
    · unfold basisVec
      simp
    · intro k _ hkj
      unfold basisVec
      simp [hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hgram_of_pow : (∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j)) →
      ∀ q₁ q₂ : Vec d, diagGram w q₁ q₂ = diagGram w' q₁ q₂ := by
    intro hmod q₁ q₂
    have hw := diagGram_phaseRotate_invariant w q₁ q₂ (fun _ => 0)
    have hw' := diagGram_phaseRotate_invariant w' q₁ q₂ (fun _ => 0)
    have heq1 : diagGram w q₁ q₂ =
        ∑ j : Fin d, (Complex.normSq (w j) : ℂ) * (starRingEnd ℂ (q₁ j) * q₂ j) :=
      hw.2.1.symm.trans hw.1
    have heq2 : diagGram w' q₁ q₂ =
        ∑ j : Fin d, (Complex.normSq (w' j) : ℂ) * (starRingEnd ℂ (q₁ j) * q₂ j) :=
      hw'.2.1.symm.trans hw'.1
    rw [heq1, heq2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmod j]
  have hgram_iff_energy :
      (∀ q₁ q₂ : Vec d, diagGram w q₁ q₂ = diagGram w' q₁ q₂) ↔
        (∀ q : Vec d, cPower (diagApply w q) = cPower (diagApply w' q)) := by
    constructor
    · intro hG q
      have hq := hG q q
      unfold diagGram at hq
      rw [cInner_self_eq_cPower, cInner_self_eq_cPower] at hq
      exact ofReal_inj hq
    · intro hE
      apply hgram_of_pow
      intro j
      have hj := hE (basisVec j)
      rwa [hpow_basis w j, hpow_basis w' j] at hj
  have henergy_iff_mod :
      (∀ q : Vec d, cPower (diagApply w q) = cPower (diagApply w' q)) ↔
        (∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j)) := by
    constructor
    · intro hE j
      have hj := hE (basisVec j)
      rwa [hpow_basis w j, hpow_basis w' j] at hj
    · intro hmod q
      unfold cPower diagApply
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, hmod j]
  have hmod_iff_u1 :
      (∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j)) ↔
        CoordU1Equiv w w' := by
    constructor
    · intro hmod
      refine ⟨fun j => if w j = 0 then 1 else w' j / w j, ?_, ?_⟩
      · intro j
        dsimp only
        by_cases h0 : w j = 0
        · rw [ite_eq_left h0]
          exact map_one Complex.normSq
        · rw [ite_eq_right h0, normSq_div_eq h0, ← hmod j,
            div_self (ne_of_gt (normSq_pos_of_ne_zero h0))]
      · intro j
        dsimp only
        by_cases h0 : w j = 0
        · rw [ite_eq_left h0]
          have h0' : w' j = 0 := by
            apply Complex.normSq_eq_zero.mp
            rw [← hmod j, h0, map_zero]
          rw [h0, h0', mul_zero]
        · rw [ite_eq_right h0, div_mul_cancel₀ (w' j) h0]
    · rintro ⟨u, hu, heq⟩ j
      rw [heq j, map_mul, hu j, one_mul]
  exact ⟨hgram_iff_energy, henergy_iff_mod, hmod_iff_u1⟩

/-- **Theorem 3 (`gram_factoring_readout_phase_blind`)**:
Deterministic impossibility corollary: any downstream readout `F : Vec d → α` that factors
through the indexed diagonal Gram family is strictly constant on every coordinatewise
`U(1)^d` phase orbit. -/
theorem gram_factoring_readout_phase_blind {d : ℕ} {α : Type*} (F : Vec d → α)
    (hFactor : ∀ w w' : Vec d, (∀ q₁ q₂ : Vec d, diagGram w q₁ q₂ = diagGram w' q₁ q₂) → F w = F w') :
    (∀ (w : Vec d) (θ : Fin d → ℝ), F (phaseRotate w θ) = F w) ∧
    (∀ w w' : Vec d, CoordU1Equiv w w' → F w = F w') := by
  refine ⟨?_, ?_⟩
  · intro w θ
    exact hFactor (phaseRotate w θ) w (fun q₁ q₂ => (diagGram_phaseRotate_invariant w q₁ q₂ θ).2.1)
  · intro w w' hU
    apply hFactor w w'
    have hEq := diagGram_eq_iff_coordU1Equiv w w'
    exact hEq.1.mpr (hEq.2.1.mpr (hEq.2.2.mpr hU))

/-! ## Section 2: Sharp Boundaries — Inter-Window Cross-Gram & Non-Diagonal Matrices -/

/-- **Theorem 4 (`crossWindowGram_eq_iff_mode_products`)**:
The inter-window cross-Gram `⟨W_old q₁, W_safe q₂⟩` determines and is determined by
`conj(w_old j) * w_safe j` at every mode `j`, and remains strictly invariant under any
common per-mode phase rotation `θ : Fin d → ℝ` applied simultaneously to both windows. -/
theorem crossWindowGram_eq_iff_mode_products {d : ℕ} (wOld wSafe wOld' wSafe' : Vec d) :
    ((∀ q₁ q₂ : Vec d,
        crossWindowGram wOld wSafe q₁ q₂ = crossWindowGram wOld' wSafe' q₁ q₂) ↔
      (∀ j : Fin d,
        starRingEnd ℂ (wOld j) * wSafe j = starRingEnd ℂ (wOld' j) * wSafe' j)) ∧
    (∀ (θ : Fin d → ℝ) (q₁ q₂ : Vec d),
      crossWindowGram (phaseRotate wOld θ) (phaseRotate wSafe θ) q₁ q₂ =
        crossWindowGram wOld wSafe q₁ q₂) := by
  have hexpand : ∀ (a b q₁ q₂ : Vec d),
      crossWindowGram a b q₁ q₂ =
        ∑ j : Fin d, (starRingEnd ℂ (a j) * b j) * (starRingEnd ℂ (q₁ j) * q₂ j) := by
    intro a b q₁ q₂
    unfold crossWindowGram cInner diagApply
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  have hbasis : ∀ (a b : Vec d) (j : Fin d),
      crossWindowGram a b (basisVec j) (basisVec j) = starRingEnd ℂ (a j) * b j := by
    intro a b j
    rw [hexpand]
    rw [Finset.sum_eq_single j]
    · unfold basisVec
      simp
    · intro k _ hkj
      unfold basisVec
      simp [hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  refine ⟨?_, ?_⟩
  · constructor
    · intro hG j
      have hj := hG (basisVec j) (basisVec j)
      rwa [hbasis wOld wSafe j, hbasis wOld' wSafe' j] at hj
    · intro hprod q₁ q₂
      rw [hexpand wOld wSafe q₁ q₂, hexpand wOld' wSafe' q₁ q₂]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hprod j]
  · intro θ q₁ q₂
    rw [hexpand, hexpand]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold phaseRotate
    rw [map_mul]
    have hunit :
        starRingEnd ℂ (Complex.exp ((θ j : ℂ) * Complex.I)) *
          Complex.exp ((θ j : ℂ) * Complex.I) = 1 := by
      rw [conj_mul_self, normSq_exp_mul_I]
      exact Complex.ofReal_one
    calc starRingEnd ℂ (Complex.exp ((θ j : ℂ) * Complex.I)) * starRingEnd ℂ (wOld j) *
            (Complex.exp ((θ j : ℂ) * Complex.I) * wSafe j) * (starRingEnd ℂ (q₁ j) * q₂ j)
        = (starRingEnd ℂ (Complex.exp ((θ j : ℂ) * Complex.I)) *
            Complex.exp ((θ j : ℂ) * Complex.I)) *
            (starRingEnd ℂ (wOld j) * wSafe j) * (starRingEnd ℂ (q₁ j) * q₂ j) := by ring
      _ = (starRingEnd ℂ (wOld j) * wSafe j) * (starRingEnd ℂ (q₁ j) * q₂ j) := by
          rw [hunit, one_mul]

/-- **Theorem 5 (`matrixGram_eq_iff_normal_matrix_eq`)**:
For general `m × d` complex matrices `A, A'`, the indexed output Gram family `⟨A q₁, A q₂⟩`
agrees everywhere iff the normal matrices `A† A` and `(A')† A'` agree entrywise. -/
theorem matrixGram_eq_iff_normal_matrix_eq {m d : ℕ} (A A' : Fin m → Fin d → ℂ) :
    (∀ q₁ q₂ : Vec d, matGram A q₁ q₂ = matGram A' q₁ q₂) ↔
      (∀ j k : Fin d, matNormalEntry A j k = matNormalEntry A' j k) := by
  have hexpand : ∀ (M : Fin m → Fin d → ℂ) (q₁ q₂ : Vec d),
      matGram M q₁ q₂ =
        ∑ j : Fin d, ∑ k : Fin d, matNormalEntry M j k * (starRingEnd ℂ (q₁ j) * q₂ k) := by
    intro M q₁ q₂
    unfold matGram cInner matApply matNormalEntry
    have hrow : ∀ r : Fin m,
        starRingEnd ℂ (∑ j : Fin d, M r j * q₁ j) * (∑ k : Fin d, M r k * q₂ k) =
          ∑ j : Fin d, ∑ k : Fin d,
            (starRingEnd ℂ (M r j) * M r k) * (starRingEnd ℂ (q₁ j) * q₂ k) := by
      intro r
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]
      ring
    simp_rw [hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  have hbasis : ∀ (M : Fin m → Fin d → ℂ) (j k : Fin d),
      matGram M (basisVec j) (basisVec k) = matNormalEntry M j k := by
    intro M j k
    rw [hexpand]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · unfold basisVec
        simp
      · intro k' _ hk'
        unfold basisVec
        simp [hk']
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun k' _ => ?_
      unfold basisVec
      simp [hj']
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  constructor
  · intro hG j k
    have hjk := hG (basisVec j) (basisVec k)
    rwa [hbasis A j k, hbasis A' j k] at hjk
  · intro hN q₁ q₂
    rw [hexpand A q₁ q₂, hexpand A' q₁ q₂]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hN j k]

/-- **Theorem 6 (`entrywise_phase_blind_iff_row_support_le_one`)**:
Exact non-diagonal boundary: a fixed `m × d` matrix `A` is Gram-invariant under **all**
independent entrywise phase rotations `A_{r,j} ↦ exp(i θ_{r,j}) A_{r,j}` if and only if
every row of `A` contains at most one nonzero entry. -/
theorem entrywise_phase_blind_iff_row_support_le_one {m d : ℕ} (A : Fin m → Fin d → ℂ) :
    (∀ (θ : Fin m → Fin d → ℝ) (q₁ q₂ : Vec d),
        matGram (fun r j => Complex.exp ((θ r j : ℂ) * Complex.I) * A r j) q₁ q₂ =
          matGram A q₁ q₂) ↔
      (∀ (r : Fin m) (j k : Fin d), A r j ≠ 0 → A r k ≠ 0 → j = k) := by
  constructor
  · intro hBlind r₀ j k hAj hAk
    by_contra hjk
    let θ : Fin m → Fin d → ℝ := fun r c => if r = r₀ ∧ c = j then Real.pi else 0
    have hN := (matrixGram_eq_iff_normal_matrix_eq
      (fun r c => Complex.exp ((θ r c : ℂ) * Complex.I) * A r c) A).mp (hBlind θ) j k
    have hdiff :
        matNormalEntry (fun r c => Complex.exp ((θ r c : ℂ) * Complex.I) * A r c) j k -
          matNormalEntry A j k = (-2 : ℂ) * (starRingEnd ℂ (A r₀ j) * A r₀ k) := by
      unfold matNormalEntry
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r₀]
      · have hθj : θ r₀ j = Real.pi := by simp [θ]
        have hθk : θ r₀ k = 0 := by simp [θ, Ne.symm hjk]
        dsimp only
        rw [hθj, hθk, Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        rw [map_mul, map_neg, map_one]
        ring
      · intro r _ hr
        have hθj : θ r j = 0 := by simp [θ, hr]
        have hθk : θ r k = 0 := by simp [θ, hr]
        dsimp only
        rw [hθj, hθk, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, one_mul, sub_self]
      · intro hr
        exact absurd (Finset.mem_univ r₀) hr
    rw [hN, sub_self] at hdiff
    have hprod_ne : (-2 : ℂ) * (starRingEnd ℂ (A r₀ j) * A r₀ k) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (conj_ne_zero_of_ne_zero hAj) hAk)
    exact hprod_ne hdiff.symm
  · intro hRow θ
    rw [matrixGram_eq_iff_normal_matrix_eq]
    intro j k
    unfold matNormalEntry
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hjk : j = k
    · subst hjk
      rw [map_mul]
      have hunit :
          starRingEnd ℂ (Complex.exp ((θ r j : ℂ) * Complex.I)) *
            Complex.exp ((θ r j : ℂ) * Complex.I) = 1 := by
        rw [conj_mul_self, normSq_exp_mul_I]
        exact Complex.ofReal_one
      calc starRingEnd ℂ (Complex.exp ((θ r j : ℂ) * Complex.I)) * starRingEnd ℂ (A r j) *
              (Complex.exp ((θ r j : ℂ) * Complex.I) * A r j)
          = (starRingEnd ℂ (Complex.exp ((θ r j : ℂ) * Complex.I)) *
              Complex.exp ((θ r j : ℂ) * Complex.I)) *
              (starRingEnd ℂ (A r j) * A r j) := by ring
        _ = starRingEnd ℂ (A r j) * A r j := by rw [hunit, one_mul]
    · by_cases hAj : A r j = 0
      · simp [hAj]
      · have hAk : A r k = 0 := by
          by_contra hne
          exact hjk (hRow r j k hAj hne)
        simp [hAk]

/-! ## Section 3: Coherent Bilinear Scaling, Global `U(1)` Invariance & Degree-2 Minimality -/

/-- **Theorem 7 (`coherent_scaling_and_u1_invariance`)**:
1. Under arbitrary complex scaling `w ↦ c w`: `B_{cw} = c B_w`, `I_{cw} = |c|² I_w`,
   and `J_{cw} = |c|² J_w`.
2. Both `I_w` and `J_w` are strictly invariant under global `U(1)` rotations `|c|² = 1`
   (in particular `globalPhaseRotate w φ`).
3. Degree-2 minimality: any real-valued observable `f : Vec d → ℝ` that is negation-preserving
   (`f (-w) = -f w`, e.g., any `ℝ`-linear functional) and global-`U(1)` invariant vanishes identically. -/
theorem coherent_scaling_and_u1_invariance {d : ℕ} :
    (∀ (c : ℂ) (w u v u₁ v₁ u₂ v₂ : Vec d),
      cohBilinear (fun j => c * w j) u v = c * cohBilinear w u v ∧
      cohIntensity (fun j => c * w j) u v = Complex.normSq c * cohIntensity w u v ∧
      crossCoherent (fun j => c * w j) u₁ v₁ u₂ v₂ =
        (Complex.normSq c : ℂ) * crossCoherent w u₁ v₁ u₂ v₂) ∧
    (∀ (φ : ℝ) (w u v u₁ v₁ u₂ v₂ : Vec d),
      cohIntensity (globalPhaseRotate w φ) u v = cohIntensity w u v ∧
      crossCoherent (globalPhaseRotate w φ) u₁ v₁ u₂ v₂ = crossCoherent w u₁ v₁ u₂ v₂) ∧
    (∀ (f : Vec d → ℝ),
      (∀ w, f (fun j => -w j) = -f w) →
      (∀ w w', GlobalU1Equiv w w' → f w' = f w) →
      ∀ w, f w = 0) := by
  have hscale : ∀ (c : ℂ) (w u v u₁ v₁ u₂ v₂ : Vec d),
      cohBilinear (fun j => c * w j) u v = c * cohBilinear w u v ∧
      cohIntensity (fun j => c * w j) u v = Complex.normSq c * cohIntensity w u v ∧
      crossCoherent (fun j => c * w j) u₁ v₁ u₂ v₂ =
        (Complex.normSq c : ℂ) * crossCoherent w u₁ v₁ u₂ v₂ := by
    intro c w u v u₁ v₁ u₂ v₂
    have hB : ∀ (a b : Vec d), cohBilinear (fun j => c * w j) a b = c * cohBilinear w a b := by
      intro a b
      unfold cohBilinear
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    refine ⟨hB u v, ?_, ?_⟩
    · unfold cohIntensity
      rw [hB u v, map_mul]
    · unfold crossCoherent
      rw [hB u₁ v₁, hB u₂ v₂, map_mul]
      calc c * cohBilinear w u₁ v₁ * (starRingEnd ℂ c * starRingEnd ℂ (cohBilinear w u₂ v₂))
          = (c * starRingEnd ℂ c) * (cohBilinear w u₁ v₁ * starRingEnd ℂ (cohBilinear w u₂ v₂)) :=
            by ring
        _ = (Complex.normSq c : ℂ) * (cohBilinear w u₁ v₁ * starRingEnd ℂ (cohBilinear w u₂ v₂)) :=
            by rw [Complex.mul_conj]
  refine ⟨hscale, ?_, ?_⟩
  · intro φ w u v u₁ v₁ u₂ v₂
    have hs := hscale (Complex.exp ((φ : ℂ) * Complex.I)) w u v u₁ v₁ u₂ v₂
    have hunit := normSq_exp_mul_I φ
    refine ⟨?_, ?_⟩
    · change cohIntensity (fun j => Complex.exp ((φ : ℂ) * Complex.I) * w j) u v = _
      rw [hs.2.1, hunit, one_mul]
    · change crossCoherent (fun j => Complex.exp ((φ : ℂ) * Complex.I) * w j) u₁ v₁ u₂ v₂ = _
      rw [hs.2.2, hunit, Complex.ofReal_one, one_mul]
  · intro f hneg hinv w
    have hU : GlobalU1Equiv w (fun j => -w j) := by
      refine ⟨-1, ?_, fun j => by ring⟩
      change Complex.normSq ((-1 : ℝ) : ℂ) = 1
      rw [Complex.normSq_ofReal]
      norm_num
    have h1 : f (fun j => -w j) = f w := hinv w (fun j => -w j) hU
    have h2 : f (fun j => -w j) = -f w := hneg w
    linarith

/-! ## Section 4: Conjugation Blindness (`O(2)` Residual Gauge) on Self-Probes & Real Probes -/

/-- **Theorem 8 (`self_and_real_probe_conjugation_blind`)**:
1. Self-probe intensities `I_w(u, u)` are strictly invariant under entrywise complex
   conjugation `w ↦ conj(w)` for ALL complex probes `u ∈ ℂ^d`.
2. Real-probe intensities `I_w(u, v)` are strictly invariant under `w ↦ conj(w)` for ALL
   real probes `u, v ∈ ℝ^d`.
3. For every `d ≥ 2`, the explicit chiral witness `w = e_0 + i e_1` and its conjugate
   `conj(w) = e_0 - i e_1` have identical self-probe and real-probe intensities, yet are
   not even `ℂ`-collinear (hence `¬ GlobalU1Equiv w (conjVec w)`), and carry opposite `U3`
   mode-1 coordinates (`+i` vs. `-i`). -/
theorem self_and_real_probe_conjugation_blind {d : ℕ} :
    (∀ (w u : Vec d), cohIntensity (conjVec w) u u = cohIntensity w u u) ∧
    (∀ (w : Vec d) (u v : Fin d → ℝ),
      cohIntensity (conjVec w) (realEmbed u) (realEmbed v) =
        cohIntensity w (realEmbed u) (realEmbed v)) ∧
    (∀ hd : 2 ≤ d,
      ∃ w : Vec d,
        (∀ u : Vec d, cohIntensity (conjVec w) u u = cohIntensity w u u) ∧
        (∀ u v : Fin d → ℝ,
          cohIntensity (conjVec w) (realEmbed u) (realEmbed v) =
            cohIntensity w (realEmbed u) (realEmbed v)) ∧
        ¬ GlobalU1Equiv w (conjVec w) ∧
        ¬ (∃ c : ℂ, ∀ j : Fin d, conjVec w j = c * w j) ∧
        u3Quotient w ⟨0, by omega⟩ ⟨1, by omega⟩ = Complex.I ∧
        u3Quotient (conjVec w) ⟨0, by omega⟩ ⟨1, by omega⟩ = -Complex.I) := by
  have hself : ∀ (w u : Vec d), cohIntensity (conjVec w) u u = cohIntensity w u u := by
    intro w u
    unfold cohIntensity
    have hconj : cohBilinear (conjVec w) u u = starRingEnd ℂ (cohBilinear w u u) := by
      unfold cohBilinear conjVec
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, conj_conj]
      ring
    rw [hconj, normSq_conj]
  have hreal : ∀ (w : Vec d) (u v : Fin d → ℝ),
      cohIntensity (conjVec w) (realEmbed u) (realEmbed v) =
        cohIntensity w (realEmbed u) (realEmbed v) := by
    intro w u v
    unfold cohIntensity
    have hconj :
        cohBilinear (conjVec w) (realEmbed u) (realEmbed v) =
          starRingEnd ℂ (cohBilinear w (realEmbed u) (realEmbed v)) := by
      unfold cohBilinear conjVec realEmbed
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [hconj, normSq_conj]
  refine ⟨hself, hreal, ?_⟩
  intro hd
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let w : Vec d := fun j => if j = i0 then 1 else if j = i1 then Complex.I else 0
  have hi01 : i1 ≠ i0 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [i0, i1] at hv
    omega
  have hw0 : w i0 = 1 := ite_eq_left rfl
  have hw1 : w i1 = Complex.I := by
    dsimp only [w]
    rw [ite_eq_right hi01, ite_eq_left rfl]
  have hcw0 : conjVec w i0 = 1 := by
    unfold conjVec
    rw [hw0, map_one]
  have hcw1 : conjVec w i1 = -Complex.I := by
    unfold conjVec
    rw [hw1, conj_I]
  have hnot_col : ¬ (∃ c : ℂ, ∀ j : Fin d, conjVec w j = c * w j) := by
    rintro ⟨c, hc⟩
    have hc0 := hc i0
    rw [hcw0, hw0, mul_one] at hc0
    have hc1 := hc i1
    rw [hcw1, hw1, ← hc0, one_mul] at hc1
    have him := congrArg Complex.im hc1
    rw [Complex.neg_im, Complex.I_im] at him
    linarith
  have hnot_u1 : ¬ GlobalU1Equiv w (conjVec w) := by
    rintro ⟨c, _, hc⟩
    exact hnot_col ⟨c, hc⟩
  refine ⟨w, hself w, hreal w, hnot_u1, hnot_col, ?_, ?_⟩
  · unfold u3Quotient
    change w i1 / w i0 = Complex.I
    rw [hw1, hw0, div_one]
  · unfold u3Quotient
    change conjVec w i1 / conjVec w i0 = -Complex.I
    rw [hcw1, hcw0, div_one]

/-- **Theorem 9 (`self_and_real_probe_exact_o2_quotient`)**:
Exact `O(2) = U(1) ⋊ ℤ₂` quotient classification for ALL `d : ℕ` and ALL `w, w' : Vec d`:
1. Full self-probe intensity equality ↔ real Gram equality `Re(conj(w_j) w_k) = Re(conj(w'_j) w'_k)`;
2. Full real-probe intensity equality ↔ real Gram equality;
3. Real Gram equality ↔ `O2Equiv w w'` (`∃ |c|² = 1, w' = c w ∨ w' = c conj(w)`). -/
theorem self_and_real_probe_exact_o2_quotient {d : ℕ} (w w' : Vec d) :
    ((∀ u : Vec d, cohIntensity w u u = cohIntensity w' u u) ↔
      (∀ j k : Fin d, (pairProd w j k).re = (pairProd w' j k).re)) ∧
    ((∀ u v : Fin d → ℝ,
        cohIntensity w (realEmbed u) (realEmbed v) =
          cohIntensity w' (realEmbed u) (realEmbed v)) ↔
      (∀ j k : Fin d, (pairProd w j k).re = (pairProd w' j k).re)) ∧
    ((∀ j k : Fin d, (pairProd w j k).re = (pairProd w' j k).re) ↔
      O2Equiv w w') := by
  have hself_expand : ∀ (v u : Vec d),
      cohIntensity v u u =
        ∑ j : Fin d, ∑ k : Fin d,
          Complex.normSq (u j) * Complex.normSq (u k) * (pairProd v j k).re := by
    intro v u
    have hB : cohBilinear v u u = ∑ j : Fin d, ((Complex.normSq (u j) : ℝ) : ℂ) * v j := by
      unfold cohBilinear
      refine Finset.sum_congr rfl fun j _ => ?_
      calc starRingEnd ℂ (u j) * v j * u j
          = (starRingEnd ℂ (u j) * u j) * v j := by ring
        _ = (Complex.normSq (u j) : ℂ) * v j := by rw [conj_mul_self]
    unfold cohIntensity
    rw [hB]
    exact normSq_sum_ofReal_mul (fun j => Complex.normSq (u j)) v
  have hreal_expand : ∀ (v : Vec d) (u₁ u₂ : Fin d → ℝ),
      cohIntensity v (realEmbed u₁) (realEmbed u₂) =
        ∑ j : Fin d, ∑ k : Fin d,
          (u₁ j * u₂ j) * (u₁ k * u₂ k) * (pairProd v j k).re := by
    intro v u₁ u₂
    have hB : cohBilinear v (realEmbed u₁) (realEmbed u₂) =
        ∑ j : Fin d, ((u₁ j * u₂ j : ℝ) : ℂ) * v j := by
      unfold cohBilinear realEmbed
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.conj_ofReal]
      push_cast
      ring
    unfold cohIntensity
    rw [hB]
    exact normSq_sum_ofReal_mul (fun j => u₁ j * u₂ j) v
  have hpair_diag : ∀ (v : Vec d) (j : Fin d),
      (pairProd v j j).re = Complex.normSq (v j) := by
    intro v j
    unfold pairProd
    rw [conj_mul_self, Complex.ofReal_re]
  have hself_iff_realGram :
      (∀ u : Vec d, cohIntensity w u u = cohIntensity w' u u) ↔
        (∀ j k : Fin d, (pairProd w j k).re = (pairProd w' j k).re) := by
    constructor
    · intro hI j k
      have hdiag : ∀ i : Fin d, Complex.normSq (w i) = Complex.normSq (w' i) := by
        intro i
        have hi := hI (basisVec i)
        unfold cohIntensity at hi
        rwa [cohBilinear_basis, cohBilinear_basis] at hi
      by_cases hjk : j = k
      · subst hjk
        rw [hpair_diag, hpair_diag, hdiag j]
      · have hadd := hI (fun i => basisVec j i + basisVec k i)
        unfold cohIntensity at hadd
        rw [cohBilinear_pair_add w hjk, cohBilinear_pair_add w' hjk] at hadd
        rw [normSq_add_re_expand, normSq_add_re_expand, hdiag j, hdiag k] at hadd
        unfold pairProd
        linarith
    · intro hR u
      rw [hself_expand w u, hself_expand w' u]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hR j k]
  have hreal_iff_realGram :
      (∀ u v : Fin d → ℝ,
          cohIntensity w (realEmbed u) (realEmbed v) =
            cohIntensity w' (realEmbed u) (realEmbed v)) ↔
        (∀ j k : Fin d, (pairProd w j k).re = (pairProd w' j k).re) := by
    constructor
    · intro hI j k
      have hbasis_eq : ∀ i : Fin d, realEmbed (realBasis i) = basisVec i := by
        intro i
        funext r
        unfold realEmbed realBasis basisVec
        by_cases hri : r = i
        · rw [ite_eq_left hri, ite_eq_left hri, Complex.ofReal_one]
        · rw [ite_eq_right hri, ite_eq_right hri, Complex.ofReal_zero]
      have hdiag : ∀ i : Fin d, Complex.normSq (w i) = Complex.normSq (w' i) := by
        intro i
        have hi := hI (realBasis i) (realBasis i)
        rw [hbasis_eq i] at hi
        unfold cohIntensity at hi
        rwa [cohBilinear_basis, cohBilinear_basis] at hi
      by_cases hjk : j = k
      · subst hjk
        rw [hpair_diag, hpair_diag, hdiag j]
      · have hsum_eq : realEmbed (fun i => realBasis j i + realBasis k i) =
            fun i => basisVec j i + basisVec k i := by
          funext i
          unfold realEmbed realBasis basisVec
          rw [Complex.ofReal_add]
          congr 1
          · by_cases hij : i = j
            · rw [ite_eq_left hij, ite_eq_left hij, Complex.ofReal_one]
            · rw [ite_eq_right hij, ite_eq_right hij, Complex.ofReal_zero]
          · by_cases hik : i = k
            · rw [ite_eq_left hik, ite_eq_left hik, Complex.ofReal_one]
            · rw [ite_eq_right hik, ite_eq_right hik, Complex.ofReal_zero]
        have hadd := hI (fun i => realBasis j i + realBasis k i)
          (fun i => realBasis j i + realBasis k i)
        rw [hsum_eq] at hadd
        unfold cohIntensity at hadd
        rw [cohBilinear_pair_add w hjk, cohBilinear_pair_add w' hjk] at hadd
        rw [normSq_add_re_expand, normSq_add_re_expand, hdiag j, hdiag k] at hadd
        unfold pairProd
        linarith
    · intro hR u v
      rw [hreal_expand w u v, hreal_expand w' u v]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hR j k]
  have hrealGram_iff_o2 :
      (∀ j k : Fin d, (pairProd w j k).re = (pairProd w' j k).re) ↔ O2Equiv w w' := by
    constructor
    · intro hR
      have hdiag : ∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j) := by
        intro j
        have hj := hR j j
        rwa [hpair_diag, hpair_diag] at hj
      by_cases hw0 : ∀ j : Fin d, w j = 0
      · refine ⟨1, map_one Complex.normSq, Or.inl fun j => ?_⟩
        have h0' : w' j = 0 := by
          apply Complex.normSq_eq_zero.mp
          rw [← hdiag j, hw0 j, map_zero]
        rw [h0', hw0 j, mul_zero]
      · push Not at hw0
        rcases hw0 with ⟨a, hwa⟩
        have hwa' : w' a ≠ 0 := by
          intro h0
          apply hwa
          apply Complex.normSq_eq_zero.mp
          rw [hdiag a, h0, map_zero]
        let z : Vec d := fun j => starRingEnd ℂ (w a) * w j
        let z' : Vec d := fun j => starRingEnd ℂ (w' a) * w' j
        have hz_re : ∀ j : Fin d, (z j).re = (z' j).re := fun j => hR a j
        have hz_pair_re : ∀ j k : Fin d,
            (starRingEnd ℂ (z j) * z k).re = (starRingEnd ℂ (z' j) * z' k).re := by
          intro j k
          have h1 : starRingEnd ℂ (z j) * z k =
              (Complex.normSq (w a) : ℂ) * pairProd w j k := by
            simp only [z, pairProd, map_mul, conj_conj]
            calc w a * starRingEnd ℂ (w j) * (starRingEnd ℂ (w a) * w k)
                = (w a * starRingEnd ℂ (w a)) * (starRingEnd ℂ (w j) * w k) := by ring
              _ = (Complex.normSq (w a) : ℂ) * (starRingEnd ℂ (w j) * w k) := by
                  rw [Complex.mul_conj]
          have h2 : starRingEnd ℂ (z' j) * z' k =
              (Complex.normSq (w' a) : ℂ) * pairProd w' j k := by
            simp only [z', pairProd, map_mul, conj_conj]
            calc w' a * starRingEnd ℂ (w' j) * (starRingEnd ℂ (w' a) * w' k)
                = (w' a * starRingEnd ℂ (w' a)) * (starRingEnd ℂ (w' j) * w' k) := by ring
              _ = (Complex.normSq (w' a) : ℂ) * (starRingEnd ℂ (w' j) * w' k) := by
                  rw [Complex.mul_conj]
          rw [h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hdiag a, hR j k]
        have hz_im_mul : ∀ j k : Fin d, (z j).im * (z k).im = (z' j).im * (z' k).im := by
          intro j k
          have hp := hz_pair_re j k
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hp
          rw [hz_re j, hz_re k] at hp
          linarith
        have hconj_a' : starRingEnd ℂ (w' a) ≠ 0 := conj_ne_zero_of_ne_zero hwa'
        by_cases him0 : ∀ j : Fin d, (z j).im = 0
        · have him0' : ∀ j : Fin d, (z' j).im = 0 := by
            intro j
            have hsq := hz_im_mul j j
            rw [him0 j, mul_zero] at hsq
            exact mul_self_eq_zero.mp hsq.symm
          refine ⟨w' a / w a, ?_, Or.inl fun j => ?_⟩
          · rw [normSq_div_eq hwa, ← hdiag a, div_self (ne_of_gt (normSq_pos_of_ne_zero hwa))]
          · have hz_eq : z j = z' j := Complex.ext (hz_re j) (by rw [him0 j, him0' j])
            exact anchor_scale_of_pairProd_eq hwa hwa' (hdiag a) hz_eq
        · push Not at him0
          rcases him0 with ⟨b, hzb⟩
          have hsqb : (z' b).im ^ 2 = (z b).im ^ 2 := by
            have h := hz_im_mul b b
            nlinarith
          have hcases : (z' b).im = (z b).im ∨ (z' b).im = -(z b).im := by
            have hfac : ((z' b).im - (z b).im) * ((z' b).im + (z b).im) = 0 := by linarith
            rcases mul_eq_zero.mp hfac with h1 | h2
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          rcases hcases with hpos_sign | hneg_sign
          · refine ⟨w' a / w a, ?_, Or.inl fun j => ?_⟩
            · rw [normSq_div_eq hwa, ← hdiag a, div_self (ne_of_gt (normSq_pos_of_ne_zero hwa))]
            · have hjim : (z j).im = (z' j).im := by
                have h := hz_im_mul b j
                rw [hpos_sign] at h
                exact mul_left_cancel₀ hzb h
              have hz_eq : z j = z' j := Complex.ext (hz_re j) hjim
              exact anchor_scale_of_pairProd_eq hwa hwa' (hdiag a) hz_eq
          · refine ⟨w a / starRingEnd ℂ (w' a), ?_, Or.inr fun j => ?_⟩
            · rw [normSq_div_eq hconj_a', normSq_conj, ← hdiag a,
                div_self (ne_of_gt (normSq_pos_of_ne_zero hwa))]
            · have hjim : (z' j).im = -(z j).im := by
                have h := hz_im_mul b j
                rw [hneg_sign] at h
                have hneg : (z b).im * (-(z' j).im) = (z b).im * (z j).im := by linarith
                have hcancel := mul_left_cancel₀ hzb hneg
                linarith
              have hz_eq : z' j = starRingEnd ℂ (z j) := by
                apply Complex.ext
                · rw [Complex.conj_re]
                  exact (hz_re j).symm
                · rw [Complex.conj_im]
                  exact hjim
              have hmul : starRingEnd ℂ (w' a) * w' j =
                  starRingEnd ℂ (w' a) * ((w a / starRingEnd ℂ (w' a)) * starRingEnd ℂ (w j)) := by
                calc starRingEnd ℂ (w' a) * w' j
                    = starRingEnd ℂ (starRingEnd ℂ (w a) * w j) := hz_eq
                  _ = w a * starRingEnd ℂ (w j) := by rw [map_mul, conj_conj]
                  _ = starRingEnd ℂ (w' a) *
                        ((w a / starRingEnd ℂ (w' a)) * starRingEnd ℂ (w j)) := by
                      rw [← mul_assoc, mul_div_cancel₀ (w a) hconj_a']
              exact mul_left_cancel₀ hconj_a' hmul
    · rintro ⟨c, hc, hrot | hconj⟩ j k
      · unfold pairProd
        rw [hrot j, hrot k, map_mul]
        have hmul : starRingEnd ℂ c * starRingEnd ℂ (w j) * (c * w k) =
            (Complex.normSq c : ℂ) * (starRingEnd ℂ (w j) * w k) := by
          calc starRingEnd ℂ c * starRingEnd ℂ (w j) * (c * w k)
              = (starRingEnd ℂ c * c) * (starRingEnd ℂ (w j) * w k) := by ring
            _ = (Complex.normSq c : ℂ) * (starRingEnd ℂ (w j) * w k) := by rw [conj_mul_self]
        rw [hmul, hc, Complex.ofReal_one, one_mul]
      · unfold pairProd
        rw [hconj j, hconj k, map_mul, conj_conj]
        have hmul : starRingEnd ℂ c * w j * (c * starRingEnd ℂ (w k)) =
            starRingEnd ℂ (starRingEnd ℂ (w j) * w k) := by
          calc starRingEnd ℂ c * w j * (c * starRingEnd ℂ (w k))
              = (starRingEnd ℂ c * c) * (w j * starRingEnd ℂ (w k)) := by ring
            _ = (Complex.normSq c : ℂ) * (w j * starRingEnd ℂ (w k)) := by rw [conj_mul_self]
            _ = w j * starRingEnd ℂ (w k) := by rw [hc, Complex.ofReal_one, one_mul]
            _ = starRingEnd ℂ (starRingEnd ℂ (w j) * w k) := by rw [map_mul, conj_conj]
        rw [hmul, Complex.conj_re]
  exact ⟨hself_iff_realGram, hreal_iff_realGram, hrealGram_iff_o2⟩

/-- **Theorem 10 (`symQuad_breaks_conjugation`)**:
Contrast with the non-Hermitian symmetric quadratic form `Q_w(u) = uᵀ W u = ∑ j, w_j u_j²`:
taking a single complex probe `u = (1, 1 + i)` separates `w = (1, i)` from `conj(w) = (1, -i)`
with `|Q_w(u)|² = 1 ≠ 9 = |Q_{conj(w)}(u)|²`. -/
theorem symQuad_breaks_conjugation :
    let w : Vec 2 := fun j => if j.1 = 0 then 1 else Complex.I
    let u : Vec 2 := fun j => if j.1 = 0 then 1 else 1 + Complex.I
    Complex.normSq (symQuad w u) = 1 ∧
    Complex.normSq (symQuad (conjVec w) u) = 9 ∧
    Complex.normSq (symQuad w u) ≠ Complex.normSq (symQuad (conjVec w) u) := by
  dsimp only
  let w : Vec 2 := fun j => if j.1 = 0 then 1 else Complex.I
  let u : Vec 2 := fun j => if j.1 = 0 then 1 else 1 + Complex.I
  have h1 : symQuad w u = ((-1 : ℝ) : ℂ) := by
    unfold symQuad
    rw [Fin.sum_univ_two]
    dsimp only [w, u]
    have h0 : (0 : Fin 2).1 = 0 := rfl
    have h1ne : (1 : Fin 2).1 ≠ 0 := by decide
    rw [ite_eq_left h0, ite_eq_right h1ne, Complex.ofReal_neg, Complex.ofReal_one]
    calc (1 : ℂ) * 1 ^ 2 + Complex.I * (1 + Complex.I) ^ 2
        = 1 + Complex.I * (1 + 2 * Complex.I + Complex.I * Complex.I) := by ring
      _ = 1 + Complex.I * (1 + 2 * Complex.I + (-1)) := by rw [complex_I_sq]
      _ = 1 + 2 * (Complex.I * Complex.I) := by ring
      _ = 1 + 2 * (-1) := by rw [complex_I_sq]
      _ = -1 := by ring
  have h2 : symQuad (conjVec w) u = ((3 : ℝ) : ℂ) := by
    unfold symQuad conjVec
    rw [Fin.sum_univ_two]
    dsimp only [w, u]
    have h0 : (0 : Fin 2).1 = 0 := rfl
    have h1ne : (1 : Fin 2).1 ≠ 0 := by decide
    rw [ite_eq_left h0, ite_eq_right h1ne, map_one, conj_I]
    have h3 : ((3 : ℝ) : ℂ) = 3 := by norm_num
    rw [h3]
    calc (1 : ℂ) * 1 ^ 2 + -Complex.I * (1 + Complex.I) ^ 2
        = 1 - Complex.I * (1 + 2 * Complex.I + Complex.I * Complex.I) := by ring
      _ = 1 - Complex.I * (1 + 2 * Complex.I + (-1)) := by rw [complex_I_sq]
      _ = 1 - 2 * (Complex.I * Complex.I) := by ring
      _ = 1 - 2 * (-1) := by rw [complex_I_sq]
      _ = 3 := by ring
  have hn1 : Complex.normSq (symQuad w u) = 1 := by
    rw [h1, Complex.normSq_ofReal]
    norm_num
  have hn2 : Complex.normSq (symQuad (conjVec w) u) = 9 := by
    rw [h2, Complex.normSq_ofReal]
    norm_num
  exact ⟨hn1, hn2, by linarith⟩

/-! ## Section 5: Complex-Probe Polarization, Anchor-Free `U(1)` Recovery, `U3` & Graph Sharpness -/

/-- **Theorem 11 (`mixed_probe_polarization_recovery`)**:
For any distinct `a ≠ b : Fin d`, four real `cohIntensity` observables — `I_w(e_a, e_a)`,
`I_w(e_b, e_b)`, `I_w(e_a + e_b, e_a + e_b)`, and `I_w(e_a + i e_b, e_a + e_b)` — exactly
recover both `Re(conj(w_a) * w_b)` and `Im(conj(w_a) * w_b)` (hence the full complex
pairwise invariant `pairProd w a b = conj(w_a) * w_b`). -/
theorem mixed_probe_polarization_recovery {d : ℕ} (w : Vec d) {a b : Fin d} (hab : a ≠ b) :
    cohIntensity w (basisVec a) (basisVec a) = Complex.normSq (w a) ∧
    cohIntensity w (basisVec b) (basisVec b) = Complex.normSq (w b) ∧
    cohIntensity w (fun j => basisVec a j + basisVec b j)
      (fun j => basisVec a j + basisVec b j) =
      Complex.normSq (w a) + Complex.normSq (w b) + 2 * (pairProd w a b).re ∧
    cohIntensity w (fun j => basisVec a j + Complex.I * basisVec b j)
      (fun j => basisVec a j + basisVec b j) =
      Complex.normSq (w a) + Complex.normSq (w b) + 2 * (pairProd w a b).im ∧
    (pairProd w a b).re =
      (cohIntensity w (fun j => basisVec a j + basisVec b j)
          (fun j => basisVec a j + basisVec b j) -
        cohIntensity w (basisVec a) (basisVec a) -
        cohIntensity w (basisVec b) (basisVec b)) / 2 ∧
    (pairProd w a b).im =
      (cohIntensity w (fun j => basisVec a j + Complex.I * basisVec b j)
          (fun j => basisVec a j + basisVec b j) -
        cohIntensity w (basisVec a) (basisVec a) -
        cohIntensity w (basisVec b) (basisVec b)) / 2 := by
  have ha : cohIntensity w (basisVec a) (basisVec a) = Complex.normSq (w a) := by
    unfold cohIntensity
    rw [cohBilinear_basis]
  have hb : cohIntensity w (basisVec b) (basisVec b) = Complex.normSq (w b) := by
    unfold cohIntensity
    rw [cohBilinear_basis]
  have hre : cohIntensity w (fun j => basisVec a j + basisVec b j)
      (fun j => basisVec a j + basisVec b j) =
      Complex.normSq (w a) + Complex.normSq (w b) + 2 * (pairProd w a b).re := by
    unfold cohIntensity pairProd
    rw [cohBilinear_pair_add w hab, normSq_add_re_expand]
  have him : cohIntensity w (fun j => basisVec a j + Complex.I * basisVec b j)
      (fun j => basisVec a j + basisVec b j) =
      Complex.normSq (w a) + Complex.normSq (w b) + 2 * (pairProd w a b).im := by
    unfold cohIntensity pairProd
    rw [cohBilinear_pair_quad w hab, normSq_sub_I_mul_expand]
  refine ⟨ha, hb, hre, him, ?_, ?_⟩
  · linarith
  · linarith

/-- **Theorem 12 (`all_complex_intensity_eq_iff_globalU1Equiv`)**:
Anchor-free exact `U(1)`-quotient completeness for ALL `d : ℕ` and ALL `w, w' : Vec d`:
equality of `I_w(u, v)` over all complex pairs `(u, v) ∈ ℂ^d × ℂ^d` ↔ equality of all
pairwise products `pairProd w a b` ↔ global `U(1)` equivalence `GlobalU1Equiv w w'`. -/
theorem all_complex_intensity_eq_iff_globalU1Equiv {d : ℕ} (w w' : Vec d) :
    ((∀ u v : Vec d, cohIntensity w u v = cohIntensity w' u v) ↔
      (∀ a b : Fin d, pairProd w a b = pairProd w' a b)) ∧
    ((∀ a b : Fin d, pairProd w a b = pairProd w' a b) ↔
      GlobalU1Equiv w w') := by
  have hI_iff_pair :
      (∀ u v : Vec d, cohIntensity w u v = cohIntensity w' u v) ↔
        (∀ a b : Fin d, pairProd w a b = pairProd w' a b) := by
    constructor
    · intro hI a b
      by_cases hab : a = b
      · subst hab
        have ha := hI (basisVec a) (basisVec a)
        unfold cohIntensity at ha
        rw [cohBilinear_basis, cohBilinear_basis] at ha
        unfold pairProd
        rw [conj_mul_self, conj_mul_self, ha]
      · have hp1 := mixed_probe_polarization_recovery w hab
        have hp2 := mixed_probe_polarization_recovery w' hab
        apply Complex.ext
        · rw [hp1.2.2.2.2.1, hp2.2.2.2.2.1,
            hI (fun j => basisVec a j + basisVec b j) (fun j => basisVec a j + basisVec b j),
            hI (basisVec a) (basisVec a), hI (basisVec b) (basisVec b)]
        · rw [hp1.2.2.2.2.2, hp2.2.2.2.2.2,
            hI (fun j => basisVec a j + Complex.I * basisVec b j)
              (fun j => basisVec a j + basisVec b j),
            hI (basisVec a) (basisVec a), hI (basisVec b) (basisVec b)]
    · intro hpair u v
      rw [cohIntensity_eq_double_sum w u v, cohIntensity_eq_double_sum w' u v]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hpair j k]
  have hpair_iff_u1 :
      (∀ a b : Fin d, pairProd w a b = pairProd w' a b) ↔ GlobalU1Equiv w w' := by
    constructor
    · intro hpair
      have hdiag : ∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j) := by
        intro j
        have hj := hpair j j
        unfold pairProd at hj
        rw [conj_mul_self, conj_mul_self] at hj
        exact ofReal_inj hj
      by_cases hw0 : ∀ j : Fin d, w j = 0
      · refine ⟨1, map_one Complex.normSq, fun j => ?_⟩
        have h0' : w' j = 0 := by
          apply Complex.normSq_eq_zero.mp
          rw [← hdiag j, hw0 j, map_zero]
        rw [h0', hw0 j, mul_zero]
      · push Not at hw0
        rcases hw0 with ⟨a, hwa⟩
        have hwa' : w' a ≠ 0 := by
          intro h0
          apply hwa
          apply Complex.normSq_eq_zero.mp
          rw [hdiag a, h0, map_zero]
        refine ⟨w' a / w a, ?_, fun j => ?_⟩
        · rw [normSq_div_eq hwa, ← hdiag a, div_self (ne_of_gt (normSq_pos_of_ne_zero hwa))]
        · exact anchor_scale_of_pairProd_eq hwa hwa' (hdiag a) (hpair a j)
    · rintro ⟨c, hc, heq⟩ a b
      unfold pairProd
      rw [heq a, heq b, map_mul]
      symm
      calc starRingEnd ℂ c * starRingEnd ℂ (w a) * (c * w b)
          = (starRingEnd ℂ c * c) * (starRingEnd ℂ (w a) * w b) := by ring
        _ = (Complex.normSq c : ℂ) * (starRingEnd ℂ (w a) * w b) := by rw [conj_mul_self]
        _ = starRingEnd ℂ (w a) * w b := by rw [hc, Complex.ofReal_one, one_mul]
  exact ⟨hI_iff_pair, hpair_iff_u1⟩

/-- **Theorem 13 (`star_intensity_and_u3_quotient_recovery`)**:
On the nonzero-anchor chart `w a ≠ 0`:
1. Exact `U3` quotient formula: `u3Quotient w a j = pairProd w a j / |w_a|²` for every `j`.
2. The `3d - 2` anchor-`a` star intensity observables (`{I(e_j, e_j)}`, `{I(e_a + e_j, e_a + e_j)}_{j ≠ a}`,
   `{I(e_a + i e_j, e_a + e_j)}_{j ≠ a}`) uniquely determine `pairProd w a j`, `u3Quotient w a`,
   and `w` up to `GlobalU1Equiv`.
3. Exact distinction between `U3` (`ℂ×` scale quotient) and `U(1)` phase quotient:
   `u3Quotient w a = u3Quotient w' a ↔ ∃ c ≠ 0, w' = c w`, whereas combining `u3Quotient`
   with anchor power `|w_a|² = |w'_a|²` is equivalent to `GlobalU1Equiv w w'`. -/
theorem star_intensity_and_u3_quotient_recovery {d : ℕ} (a : Fin d) (w w' : Vec d)
    (hwa : w a ≠ 0) :
    (∀ j : Fin d, u3Quotient w a j = pairProd w a j / (Complex.normSq (w a) : ℂ)) ∧
    ((∀ j : Fin d, cohIntensity w (basisVec j) (basisVec j) =
        cohIntensity w' (basisVec j) (basisVec j)) →
     (∀ j : Fin d, j ≠ a →
        cohIntensity w (fun r => basisVec a r + basisVec j r)
          (fun r => basisVec a r + basisVec j r) =
        cohIntensity w' (fun r => basisVec a r + basisVec j r)
          (fun r => basisVec a r + basisVec j r)) →
     (∀ j : Fin d, j ≠ a →
        cohIntensity w (fun r => basisVec a r + Complex.I * basisVec j r)
          (fun r => basisVec a r + basisVec j r) =
        cohIntensity w' (fun r => basisVec a r + Complex.I * basisVec j r)
          (fun r => basisVec a r + basisVec j r)) →
     (∀ j : Fin d, pairProd w a j = pairProd w' a j) ∧
     u3Quotient w a = u3Quotient w' a ∧
     GlobalU1Equiv w w') ∧
    (w' a ≠ 0 →
      (u3Quotient w a = u3Quotient w' a ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ j : Fin d, w' j = c * w j) ∧
      ((Complex.normSq (w a) = Complex.normSq (w' a) ∧ u3Quotient w a = u3Quotient w' a) ↔
        GlobalU1Equiv w w')) := by
  have hu3_form_any : ∀ (v : Vec d) (hva : v a ≠ 0) (j : Fin d),
      u3Quotient v a j = pairProd v a j / (Complex.normSq (v a) : ℂ) := by
    intro v hva j
    unfold u3Quotient pairProd
    have hns_ne : (Complex.normSq (v a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq_pos_of_ne_zero hva))
    refine (eq_div_iff hns_ne).mpr ?_
    rw [← conj_mul_self (v a)]
    calc (v j / v a) * (starRingEnd ℂ (v a) * v a)
        = starRingEnd ℂ (v a) * ((v j / v a) * v a) := by ring
      _ = starRingEnd ℂ (v a) * v j := by rw [div_mul_cancel₀ (v j) hva]
  have hstar :
      (∀ j : Fin d, cohIntensity w (basisVec j) (basisVec j) =
          cohIntensity w' (basisVec j) (basisVec j)) →
      (∀ j : Fin d, j ≠ a →
          cohIntensity w (fun r => basisVec a r + basisVec j r)
            (fun r => basisVec a r + basisVec j r) =
          cohIntensity w' (fun r => basisVec a r + basisVec j r)
            (fun r => basisVec a r + basisVec j r)) →
      (∀ j : Fin d, j ≠ a →
          cohIntensity w (fun r => basisVec a r + Complex.I * basisVec j r)
            (fun r => basisVec a r + basisVec j r) =
          cohIntensity w' (fun r => basisVec a r + Complex.I * basisVec j r)
            (fun r => basisVec a r + basisVec j r)) →
      (∀ j : Fin d, pairProd w a j = pairProd w' a j) ∧
      u3Quotient w a = u3Quotient w' a ∧
      GlobalU1Equiv w w' := by
    intro hdiag hadd hquad
    have hmod : ∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j) := by
      intro j
      have hj := hdiag j
      unfold cohIntensity at hj
      rwa [cohBilinear_basis, cohBilinear_basis] at hj
    have hpair_a : ∀ j : Fin d, pairProd w a j = pairProd w' a j := by
      intro j
      by_cases hja : a = j
      · subst hja
        unfold pairProd
        rw [conj_mul_self, conj_mul_self, hmod a]
      · have hp1 := mixed_probe_polarization_recovery w hja
        have hp2 := mixed_probe_polarization_recovery w' hja
        have hja' : j ≠ a := Ne.symm hja
        apply Complex.ext
        · rw [hp1.2.2.2.2.1, hp2.2.2.2.2.1, hadd j hja', hdiag a, hdiag j]
        · rw [hp1.2.2.2.2.2, hp2.2.2.2.2.2, hquad j hja', hdiag a, hdiag j]
    have hwa' : w' a ≠ 0 := by
      intro h0
      apply hwa
      apply Complex.normSq_eq_zero.mp
      rw [hmod a, h0, map_zero]
    have hu3_eq : u3Quotient w a = u3Quotient w' a := by
      funext j
      rw [hu3_form_any w hwa j, hu3_form_any w' hwa' j, hpair_a j, hmod a]
    have hglob : GlobalU1Equiv w w' := by
      refine ⟨w' a / w a, ?_, fun j => ?_⟩
      · rw [normSq_div_eq hwa, ← hmod a, div_self (ne_of_gt (normSq_pos_of_ne_zero hwa))]
      · exact anchor_scale_of_pairProd_eq hwa hwa' (hmod a) (hpair_a j)
    exact ⟨hpair_a, hu3_eq, hglob⟩
  refine ⟨hu3_form_any w hwa, hstar, ?_⟩
  intro hwa'
  have hu3_iff : u3Quotient w a = u3Quotient w' a ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ j : Fin d, w' j = c * w j := by
    constructor
    · intro hq
      refine ⟨w' a / w a, div_ne_zero hwa' hwa, fun j => ?_⟩
      have hj := congrFun hq j
      unfold u3Quotient at hj
      calc w' j = (w' j / w' a) * w' a := (div_mul_cancel₀ (w' j) hwa').symm
        _ = (w j / w a) * w' a := by rw [hj]
        _ = (w' a / w a) * w j := by ring
    · rintro ⟨c, hc, heq⟩
      funext j
      unfold u3Quotient
      rw [heq j, heq a]
      have hca : c * w a ≠ 0 := mul_ne_zero hc hwa
      refine (eq_div_iff hca).mpr ?_
      calc (w j / w a) * (c * w a) = c * ((w j / w a) * w a) := by ring
        _ = c * w j := by rw [div_mul_cancel₀ (w j) hwa]
  have hu1_iff :
      (Complex.normSq (w a) = Complex.normSq (w' a) ∧ u3Quotient w a = u3Quotient w' a) ↔
        GlobalU1Equiv w w' := by
    constructor
    · rintro ⟨hpow, hq⟩
      rcases hu3_iff.mp hq with ⟨c, _, heq⟩
      refine ⟨c, ?_, heq⟩
      have hna := congrArg Complex.normSq (heq a)
      rw [map_mul] at hna
      have hpos : Complex.normSq (w a) ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero hwa)
      have h1 : Complex.normSq c * Complex.normSq (w a) = 1 * Complex.normSq (w a) := by
        rw [one_mul, ← hna, hpow]
      exact mul_right_cancel₀ hpos h1
    · rintro ⟨c, hc, heq⟩
      have hc_ne : c ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hc
        exact zero_ne_one hc
      refine ⟨?_, hu3_iff.mpr ⟨c, hc_ne, heq⟩⟩
      rw [heq a, map_mul, hc, one_mul]
  exact ⟨hu3_iff, hu1_iff⟩

/-- **Theorem 14 (`edge_graph_identifiability_and_zero_anchor_breakdown`)**:
1. For any symmetric edge graph `E` on `Fin d` and any `w : Vec d`, knowing all vertex powers
   `|w_j|²` and edge products `pairProd w j k` (`E j k`) identifies `w` up to global `U(1)`
   **if and only if** every two nonzero modes in `S(w) = {j | w j ≠ 0}` are reachable in `E`
   within `S(w)`.
2. Exact zero-anchor dimension threshold:
   - For `d ≥ 3` and ANY anchor `a : Fin d`, there exist `w, w'` with `w a = 0`, `w' a = 0`,
     identical anchor-`a` star intensity measurements, and `¬ GlobalU1Equiv w w'`.
   - For `d ≤ 2` and ANY anchor `a : Fin d`, if `w a = 0` and all vertex powers agree, then
     `GlobalU1Equiv w w'` holds vacuously. -/
theorem edge_graph_identifiability_and_zero_anchor_breakdown {d : ℕ} :
    (∀ (E : Fin d → Fin d → Prop), (∀ x y, E x y → E y x) → ∀ (w : Vec d),
      ((∀ w' : Vec d,
          (∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j)) →
          (∀ j k : Fin d, E j k → pairProd w j k = pairProd w' j k) →
          GlobalU1Equiv w w') ↔
        (∀ j k : Fin d, w j ≠ 0 → w k ≠ 0 → SupportReach E w j k))) ∧
    (3 ≤ d → ∀ a : Fin d,
      ∃ w w' : Vec d,
        w a = 0 ∧ w' a = 0 ∧
        (∀ j : Fin d, cohIntensity w (basisVec j) (basisVec j) =
          cohIntensity w' (basisVec j) (basisVec j)) ∧
        (∀ j : Fin d, j ≠ a →
          cohIntensity w (fun r => basisVec a r + basisVec j r)
            (fun r => basisVec a r + basisVec j r) =
          cohIntensity w' (fun r => basisVec a r + basisVec j r)
            (fun r => basisVec a r + basisVec j r)) ∧
        (∀ j : Fin d, j ≠ a →
          cohIntensity w (fun r => basisVec a r + Complex.I * basisVec j r)
            (fun r => basisVec a r + basisVec j r) =
          cohIntensity w' (fun r => basisVec a r + Complex.I * basisVec j r)
            (fun r => basisVec a r + basisVec j r)) ∧
        ¬ GlobalU1Equiv w w') ∧
    (d ≤ 2 → ∀ (a : Fin d) (w w' : Vec d),
      w a = 0 →
      (∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j)) →
      GlobalU1Equiv w w') := by
  refine ⟨?_, ?_, ?_⟩
  · intro E hSym w
    constructor
    · intro hIdent j₀ k₀ hj₀ hk₀
      by_contra hnot
      classical
      let w' : Vec d := fun j => if SupportReach E w j₀ j then -w j else w j
      have hpow : ∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j) := by
        intro j
        dsimp only [w']
        split_ifs
        · rw [Complex.normSq_apply, Complex.normSq_apply, Complex.neg_re, Complex.neg_im]
          ring
        · rfl
      have hedge : ∀ j k : Fin d, E j k → pairProd w j k = pairProd w' j k := by
        intro j k hEjk
        by_cases hj : w j = 0
        · have hj' : w' j = 0 := by
            dsimp only [w']
            split_ifs
            · rw [hj, neg_zero]
            · exact hj
          unfold pairProd
          rw [hj, hj', map_zero, zero_mul, zero_mul]
        · by_cases hk : w k = 0
          · have hk' : w' k = 0 := by
              dsimp only [w']
              split_ifs
              · rw [hk, neg_zero]
              · exact hk
            unfold pairProd
            rw [hk, hk', mul_zero, mul_zero]
          · have hiff : SupportReach E w j₀ j ↔ SupportReach E w j₀ k :=
              ⟨fun hr => SupportReach.step hr hEjk hk,
               fun hr => SupportReach.step hr (hSym j k hEjk) hj⟩
            unfold pairProd
            dsimp only [w']
            by_cases hr : SupportReach E w j₀ j
            · have hrk : SupportReach E w j₀ k := hiff.mp hr
              rw [ite_eq_left hr, ite_eq_left hrk, map_neg]
              ring
            · have hrk : ¬ SupportReach E w j₀ k := mt hiff.mpr hr
              rw [ite_eq_right hr, ite_eq_right hrk]
      rcases hIdent w' hpow hedge with ⟨c, _, hc⟩
      have hj0_eq : w' j₀ = -w j₀ := by
        dsimp only [w']
        rw [ite_eq_left (SupportReach.refl hj₀)]
      have hk0_eq : w' k₀ = w k₀ := by
        dsimp only [w']
        rw [ite_eq_right hnot]
      have hc1 : c * w j₀ = (-1 : ℂ) * w j₀ := by
        rw [← hc j₀, hj0_eq]
        ring
      have hc2 : c * w k₀ = 1 * w k₀ := by
        rw [← hc k₀, hk0_eq, one_mul]
      have hce1 : c = -1 := mul_right_cancel₀ hj₀ hc1
      have hce2 : c = 1 := mul_right_cancel₀ hk₀ hc2
      rw [hce1] at hce2
      have hre := congrArg Complex.re hce2
      rw [Complex.neg_re, Complex.one_re] at hre
      linarith
    · intro hConn w' hpow hedge
      by_cases hw0 : ∀ j : Fin d, w j = 0
      · refine ⟨1, map_one Complex.normSq, fun j => ?_⟩
        have h0' : w' j = 0 := by
          apply Complex.normSq_eq_zero.mp
          rw [← hpow j, hw0 j, map_zero]
        rw [h0', hw0 j, mul_zero]
      · push Not at hw0
        rcases hw0 with ⟨a, hwa⟩
        let c : ℂ := w' a / w a
        have hc : Complex.normSq c = 1 := by
          dsimp only [c]
          rw [normSq_div_eq hwa, ← hpow a, div_self (ne_of_gt (normSq_pos_of_ne_zero hwa))]
        have hprop : ∀ j : Fin d, SupportReach E w a j → w' j = c * w j := by
          intro j hreach
          induction hreach with
          | refl _ =>
            dsimp only [c]
            rw [div_mul_cancel₀ (w' a) hwa]
          | @step x y hx hxy _ ih =>
            have hxne : w x ≠ 0 := by
              cases hx with
              | refl hne => exact hne
              | step _ _ hne => exact hne
            have hEeq := hedge x y hxy
            unfold pairProd at hEeq
            rw [ih, map_mul] at hEeq
            have hmul : starRingEnd ℂ (w x) * (starRingEnd ℂ c * w' y) =
                starRingEnd ℂ (w x) * w y := by
              calc starRingEnd ℂ (w x) * (starRingEnd ℂ c * w' y)
                  = starRingEnd ℂ c * starRingEnd ℂ (w x) * w' y := by ring
                _ = starRingEnd ℂ (w x) * w y := hEeq.symm
            have hcancel : starRingEnd ℂ c * w' y = w y :=
              mul_left_cancel₀ (conj_ne_zero_of_ne_zero hxne) hmul
            calc w' y = (Complex.normSq c : ℂ) * w' y := by rw [hc, Complex.ofReal_one, one_mul]
              _ = c * (starRingEnd ℂ c * w' y) := by rw [← Complex.mul_conj c]; ring
              _ = c * w y := by rw [hcancel]
        refine ⟨c, hc, fun j => ?_⟩
        by_cases hj : w j = 0
        · have hj' : w' j = 0 := by
            apply Complex.normSq_eq_zero.mp
            rw [← hpow j, hj, map_zero]
          rw [hj, hj', mul_zero]
        · exact hprop j (hConn a j hwa hj)
  · intro hd a
    let b : Fin d := if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let cIdx : Fin d :=
      if a.1 = 0 then ⟨2, by omega⟩ else if a.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hb_val : b.1 = if a.1 = 0 then 1 else 0 := by
      dsimp only [b]
      split_ifs <;> rfl
    have hc_val : cIdx.1 = if a.1 = 0 then 2 else if a.1 = 1 then 2 else 1 := by
      dsimp only [cIdx]
      split_ifs <;> rfl
    have hba : b ≠ a := by
      intro h
      have hv := congrArg Fin.val h
      rw [hb_val] at hv
      split_ifs at hv <;> omega
    have hca : cIdx ≠ a := by
      intro h
      have hv := congrArg Fin.val h
      rw [hc_val] at hv
      split_ifs at hv <;> omega
    have hcb : cIdx ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      rw [hc_val, hb_val] at hv
      split_ifs at hv; omega
    let w : Vec d := fun j => if j = b then 1 else if j = cIdx then 1 else 0
    let w' : Vec d := fun j => if j = b then 1 else if j = cIdx then Complex.I else 0
    have hwa0 : w a = 0 := by
      dsimp only [w]
      rw [ite_eq_right (Ne.symm hba), ite_eq_right (Ne.symm hca)]
    have hwa0' : w' a = 0 := by
      dsimp only [w']
      rw [ite_eq_right (Ne.symm hba), ite_eq_right (Ne.symm hca)]
    have hpow : ∀ j : Fin d, Complex.normSq (w j) = Complex.normSq (w' j) := by
      intro j
      dsimp only [w, w']
      by_cases hjb : j = b
      · rw [ite_eq_left hjb, ite_eq_left hjb]
      · rw [ite_eq_right hjb, ite_eq_right hjb]
        by_cases hjc : j = cIdx
        · rw [ite_eq_left hjc, ite_eq_left hjc, Complex.normSq_apply, Complex.normSq_apply,
            Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
          ring
        · rw [ite_eq_right hjc, ite_eq_right hjc]
    have hpair_zero : ∀ j : Fin d, pairProd w a j = 0 ∧ pairProd w' a j = 0 := by
      intro j
      unfold pairProd
      exact ⟨by rw [hwa0, map_zero, zero_mul], by rw [hwa0', map_zero, zero_mul]⟩
    refine ⟨w, w', hwa0, hwa0', ?_, ?_, ?_, ?_⟩
    · intro j
      unfold cohIntensity
      rw [cohBilinear_basis, cohBilinear_basis, hpow j]
    · intro j hja
      have hp1 := mixed_probe_polarization_recovery w (Ne.symm hja)
      have hp2 := mixed_probe_polarization_recovery w' (Ne.symm hja)
      rw [hp1.2.2.1, hp2.2.2.1, hpow a, hpow j, (hpair_zero j).1, (hpair_zero j).2]
    · intro j hja
      have hp1 := mixed_probe_polarization_recovery w (Ne.symm hja)
      have hp2 := mixed_probe_polarization_recovery w' (Ne.symm hja)
      rw [hp1.2.2.2.1, hp2.2.2.2.1, hpow a, hpow j, (hpair_zero j).1, (hpair_zero j).2]
    · rintro ⟨γ, _, hγ⟩
      have hwb : w b = 1 := ite_eq_left rfl
      have hwb' : w' b = 1 := ite_eq_left rfl
      have hwc : w cIdx = 1 := by
        dsimp only [w]
        rw [ite_eq_right hcb, ite_eq_left rfl]
      have hwc' : w' cIdx = Complex.I := by
        dsimp only [w']
        rw [ite_eq_right hcb, ite_eq_left rfl]
      have hb_eq := hγ b
      have hc_eq := hγ cIdx
      rw [hwb, hwb', mul_one] at hb_eq
      rw [hwc, hwc', mul_one, ← hb_eq] at hc_eq
      have him := congrArg Complex.im hc_eq
      rw [Complex.I_im, Complex.one_im] at him
      exact one_ne_zero him
  · intro hd a w w' hwa0 hpow
    have hwa0' : w' a = 0 := by
      apply Complex.normSq_eq_zero.mp
      rw [← hpow a, hwa0, map_zero]
    by_cases hw0 : ∀ j : Fin d, w j = 0
    · refine ⟨1, map_one Complex.normSq, fun j => ?_⟩
      have h0' : w' j = 0 := by
        apply Complex.normSq_eq_zero.mp
        rw [← hpow j, hw0 j, map_zero]
      rw [h0', hw0 j, mul_zero]
    · push Not at hw0
      rcases hw0 with ⟨b, hwb⟩
      have hba : b ≠ a := by
        intro h
        subst h
        exact hwb hwa0
      refine ⟨w' b / w b, ?_, fun j => ?_⟩
      · rw [normSq_div_eq hwb, ← hpow b, div_self (ne_of_gt (normSq_pos_of_ne_zero hwb))]
      · by_cases hja : j = a
        · subst hja
          rw [hwa0, hwa0', mul_zero]
        · have hjb : j = b := by
            apply Fin.ext
            have h1 : a.1 < d := a.2
            have h2 : b.1 < d := b.2
            have h3 : j.1 < d := j.2
            have hne1 : b.1 ≠ a.1 := fun heq => hba (Fin.ext heq)
            have hne2 : j.1 ≠ a.1 := fun heq => hja (Fin.ext heq)
            omega
          subst hjb
          rw [div_mul_cancel₀ (w' j) hwb]

/-! ## Section 6: Sharp `3d - 2` Chart Probe Lower Bound -/

private def supportSub (K : Type*) [Field K] {m : ℕ} (T : Finset (Fin m)) :
    Submodule K (Fin m → K) where
  carrier := {y | ∀ k : Fin m, k ∉ T → y k = 0}
  add_mem' := by
    intro a b ha hb k hk
    change a k + b k = 0
    rw [ha k hk, hb k hk, add_zero]
  zero_mem' := by
    intro k _
    rfl
  smul_mem' := by
    intro c a ha k hk
    change c * a k = 0
    rw [ha k hk, mul_zero]

private lemma finrank_supportSub_le (K : Type*) [Field K] {m : ℕ} (T : Finset (Fin m)) :
    Module.finrank K (supportSub K T) ≤ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    have hbot : supportSub K (∅ : Finset (Fin m)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      funext k
      exact hy k (by simp)
    rw [hbot, finrank_bot]
    exact Nat.zero_le _
  | @insert k₀ T' hk₀ ih =>
    let ev : supportSub K (insert k₀ T') →ₗ[K] K :=
      { toFun := fun y => y.1 k₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange : Module.finrank K (LinearMap.range ev) ≤ 1 := by
      calc Module.finrank K (LinearMap.range ev)
          ≤ Module.finrank K (⊤ : Submodule K K) := Submodule.finrank_mono le_top
        _ = Module.finrank K K := by rw [finrank_top]
        _ = 1 := by simp
    let incl : LinearMap.ker ev →ₗ[K] supportSub K T' :=
      { toFun := fun y => ⟨y.1.1, by
          intro k hk
          by_cases hkeq : k = k₀
          · subst hkeq
            exact y.2
          · exact y.1.2 k (by
              intro hmem
              rcases Finset.mem_insert.mp hmem with rfl | hT
              · exact hkeq rfl
              · exact hk hT)⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    have hinj : Function.Injective incl := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : supportSub K T' => z.1) hxy
    have hker : Module.finrank K (LinearMap.ker ev) ≤ Module.finrank K (supportSub K T') := by
      calc Module.finrank K (LinearMap.ker ev)
          = Module.finrank K (LinearMap.range incl) := (LinearMap.finrank_range_of_inj hinj).symm
        _ ≤ Module.finrank K (⊤ : Submodule K (supportSub K T')) := Submodule.finrank_mono le_top
        _ = Module.finrank K (supportSub K T') := by rw [finrank_top]
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    have hcard : (insert k₀ T').card = T'.card + 1 := by simp [hk₀]
    omega

private lemma submodule_eq_bot_of_finrank_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (M : Submodule K V)
    (h0 : Module.finrank K M = 0) : M = ⊥ := by
  by_contra hne
  obtain ⟨x, hxM, hxNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let f : K →ₗ[K] M :=
    { toFun := fun c => c • (⟨x, hxM⟩ : M)
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => by
        change (a * b) • (⟨x, hxM⟩ : M) = a • (b • (⟨x, hxM⟩ : M))
        exact mul_smul a b _ }
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : a • x = b • x := congrArg Subtype.val hab
    have hsub : (a - b) • x = 0 := by rw [sub_smul, hval, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hxNe)
  have hr := LinearMap.finrank_range_of_inj hinj
  have hle : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (⊤ : Submodule K M) :=
    Submodule.finrank_mono le_top
  have hK : Module.finrank K K = 1 := by simp
  rw [finrank_top, hr, hK] at hle
  omega

private noncomputable def ofReal2d {d : ℕ} (v : Fin (2 * d) → ℝ) : Vec d :=
  fun j => (v ⟨j.1, by omega⟩ : ℂ) + (v ⟨d + j.1, by omega⟩ : ℂ) * Complex.I

private noncomputable def toReal2d {d : ℕ} (x : Vec d) : Fin (2 * d) → ℝ :=
  fun idx => if h : idx.1 < d then (x ⟨idx.1, h⟩).re else (x ⟨idx.1 - d, by omega⟩).im

private lemma ofReal2d_add {d : ℕ} (v₁ v₂ : Fin (2 * d) → ℝ) :
    ofReal2d (v₁ + v₂) = fun j => ofReal2d v₁ j + ofReal2d v₂ j := by
  funext j
  unfold ofReal2d
  change ((v₁ ⟨j.1, by omega⟩ + v₂ ⟨j.1, by omega⟩ : ℝ) : ℂ) +
      ((v₁ ⟨d + j.1, by omega⟩ + v₂ ⟨d + j.1, by omega⟩ : ℝ) : ℂ) * Complex.I = _
  push_cast
  ring

private lemma ofReal2d_smul {d : ℕ} (t : ℝ) (v : Fin (2 * d) → ℝ) :
    ofReal2d (t • v) = fun j => (t : ℂ) * ofReal2d v j := by
  funext j
  unfold ofReal2d
  change ((t * v ⟨j.1, by omega⟩ : ℝ) : ℂ) +
      ((t * v ⟨d + j.1, by omega⟩ : ℝ) : ℂ) * Complex.I = _
  push_cast
  ring

private lemma ofReal2d_toReal2d {d : ℕ} (x : Vec d) : ofReal2d (toReal2d x) = x := by
  funext j
  apply Complex.ext
  · unfold ofReal2d toReal2d
    rw [dite_eq_left j.2, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · unfold ofReal2d toReal2d
    have hnot : ¬ (d + j.1 < d) := by omega
    rw [dite_eq_right hnot, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    have hidx : (⟨d + j.1 - d, by omega⟩ : Fin d) = j := by
      apply Fin.ext
      dsimp
      omega
    rw [hidx]
    ring

private lemma toReal2d_ofReal2d {d : ℕ} (v : Fin (2 * d) → ℝ) : toReal2d (ofReal2d v) = v := by
  funext idx
  unfold toReal2d ofReal2d
  split_ifs
  · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    have hidx : (⟨idx.1, by omega⟩ : Fin (2 * d)) = idx := Fin.ext rfl
    rw [hidx]
    ring
  · rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    have hidx : (⟨d + (idx.1 - d), by omega⟩ : Fin (2 * d)) = idx := by
      apply Fin.ext
      dsimp
      omega
    rw [hidx]
    ring

private lemma toReal2d_smul_real {d : ℕ} (t : ℝ) (x : Vec d) :
    toReal2d (fun j => (t : ℂ) * x j) = t • toReal2d x := by
  funext idx
  unfold toReal2d
  change (if h : idx.1 < d then ((t : ℂ) * x ⟨idx.1, h⟩).re
      else ((t : ℂ) * x ⟨idx.1 - d, by omega⟩).im) =
    t * (if h : idx.1 < d then (x ⟨idx.1, h⟩).re else (x ⟨idx.1 - d, by omega⟩).im)
  split_ifs
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

private lemma exists_pos_perturbation_ne_zero (z w : ℂ) (hz : z ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ z + (s : ℂ) * w ≠ 0 ∧ z - (s : ℂ) * w ≠ 0 := by
  by_cases hw : w = 0
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · rw [hw, mul_zero, add_zero]
      exact hz
    · rw [hw, mul_zero, sub_zero]
      exact hz
  · refine ⟨|(z / w).re| + 1, by linarith [abs_nonneg (z / w).re], ?_, ?_⟩
    · intro h0
      have hmul : (z / w + ((|(z / w).re| + 1 : ℝ) : ℂ)) * w = 0 := by
        rw [add_mul, div_mul_cancel₀ z hw]
        exact h0
      have hsum := (mul_eq_zero.mp hmul).resolve_right hw
      have hre := congrArg Complex.re hsum
      rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      have hneg := neg_le_abs (z / w).re
      linarith
    · intro h0
      have hmul : (z / w - ((|(z / w).re| + 1 : ℝ) : ℂ)) * w = 0 := by
        rw [sub_mul, div_mul_cancel₀ z hw]
        exact h0
      have hsub := (mul_eq_zero.mp hmul).resolve_right hw
      have hre := congrArg Complex.re hsub
      rw [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      have hle := le_abs_self (z / w).re
      linarith

private lemma evalForm_add {d : ℕ} (ℓ x y : Vec d) :
    evalForm ℓ (fun j => x j + y j) = evalForm ℓ x + evalForm ℓ y := by
  unfold evalForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma evalForm_sub {d : ℕ} (ℓ x y : Vec d) :
    evalForm ℓ (fun j => x j - y j) = evalForm ℓ x - evalForm ℓ y := by
  unfold evalForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma evalForm_smul {d : ℕ} (ℓ : Vec d) (c : ℂ) (x : Vec d) :
    evalForm ℓ (fun j => c * x j) = c * evalForm ℓ x := by
  unfold evalForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem 15 (`fixed_intensity_chart_lower_bound`)**:
Sharp lower bound matching the `3d - 2` anchor star (Gao–Sun–Wang–Xu chart bound):
for any `d m : ℕ`, anchor `a : Fin d`, and ANY `m` fixed complex linear forms
`L : Fin m → Vec d` (covering arbitrary dense complex probes, not just sparse pairs),
if equality of squared moduli `|L_k(w)|² = |L_k(w')|²` (`∀ k`) on the nonzero-anchor chart
`{w | w a ≠ 0}` implies `GlobalU1Equiv w w'`, then `3 * d ≤ m + 2`. -/
theorem fixed_intensity_chart_lower_bound {d m : ℕ} (a : Fin d) (L : Fin m → Vec d)
    (hSep : ∀ w w' : Vec d, w a ≠ 0 → w' a ≠ 0 →
      (∀ k : Fin m, Complex.normSq (evalForm (L k) w) = Complex.normSq (evalForm (L k) w')) →
      GlobalU1Equiv w w') :
    3 * d ≤ m + 2 := by
  by_cases hd1 : d = 1
  · by_cases hm0 : m = 0
    · exfalso
      have hglob := hSep (basisVec a) (fun j => ((2 : ℝ) : ℂ) * basisVec a j)
        (by simp [basisVec])
        (by
          change ((2 : ℝ) : ℂ) * basisVec a a ≠ 0
          unfold basisVec
          rw [ite_eq_left rfl, mul_one]
          exact Complex.ofReal_ne_zero.mpr (by norm_num))
        (fun k => absurd k.2 (by omega))
      rcases hglob with ⟨c, hc, hce⟩
      have ha := hce a
      change ((2 : ℝ) : ℂ) * basisVec a a = c * basisVec a a at ha
      unfold basisVec at ha
      rw [ite_eq_left rfl, mul_one, mul_one] at ha
      have h2 : Complex.normSq ((2 : ℝ) : ℂ) = 1 := by
        rw [ha, hc]
      rw [Complex.normSq_ofReal] at h2
      norm_num at h2
    · omega
  · have hd2 : 2 ≤ d := by
      have ha_lt : a.1 < d := a.2
      omega
    by_contra hlt
    have hm_le : m + 2 < 3 * d := Nat.lt_of_not_ge hlt
    -- Step 1: Restrictions of L_k to V = {h | h a = 0} have trivial common kernel.
    have hV_inj : ∀ h : Vec d, h a = 0 → (∀ k : Fin m, evalForm (L k) h = 0) → h = 0 := by
      intro h ha0 hLk
      have hw1 : basisVec a a ≠ 0 := by simp [basisVec]
      have hw2 : (fun j => basisVec a j + h j) a ≠ 0 := by
        simp [basisVec, ha0]
      have hmod : ∀ k : Fin m,
          Complex.normSq (evalForm (L k) (basisVec a)) =
            Complex.normSq (evalForm (L k) (fun j => basisVec a j + h j)) := by
        intro k
        rw [evalForm_add, hLk k, add_zero]
      rcases hSep (basisVec a) (fun j => basisVec a j + h j) hw1 hw2 hmod with ⟨c, _, hc⟩
      have hca : (1 : ℂ) = c := by
        have h1 := hc a
        dsimp only at h1
        unfold basisVec at h1
        rw [ite_eq_left rfl, ha0, add_zero, mul_one] at h1
        exact h1
      funext j
      have hcj := hc j
      dsimp only at hcj
      rw [← hca, one_mul] at hcj
      have hsum : basisVec a j + h j = basisVec a j + 0 := by rw [hcj, add_zero]
      exact add_left_cancel hsum
    -- Step 2: Construct S ⊆ Fin m with S.card = d - 1 and KS S = ⊥.
    let KS : Finset (Fin m) → Submodule ℂ (Vec d) := fun S =>
      { carrier := {h | h a = 0 ∧ ∀ k ∈ S, evalForm (L k) h = 0}
        add_mem' := by
          intro x y hx hy
          refine ⟨?_, ?_⟩
          · change x a + y a = 0
            rw [hx.1, hy.1, add_zero]
          · intro k hk
            change evalForm (L k) (fun j => x j + y j) = 0
            rw [evalForm_add, hx.2 k hk, hy.2 k hk, add_zero]
        zero_mem' := by
          refine ⟨rfl, fun k _ => ?_⟩
          unfold evalForm
          simp
        smul_mem' := by
          intro c x hx
          refine ⟨?_, ?_⟩
          · change c * x a = 0
            rw [hx.1, mul_zero]
          · intro k hk
            change evalForm (L k) (fun j => c * x j) = 0
            rw [evalForm_smul, hx.2 k hk, mul_zero] }
    have hV_finrank : Module.finrank ℂ (KS ∅) = d - 1 := by
      let evA : Vec d →ₗ[ℂ] ℂ :=
        { toFun := fun w => w a
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hker_eq : LinearMap.ker evA = KS ∅ := by
        ext h
        change h a = 0 ↔ h a = 0 ∧ ∀ k ∈ (∅ : Finset (Fin m)), evalForm (L k) h = 0
        simp
      have hrange_top : LinearMap.range evA = ⊤ := by
        rw [eq_top_iff]
        intro c _
        refine ⟨fun j => c * basisVec a j, ?_⟩
        change c * basisVec a a = c
        simp [basisVec]
      have hrn := LinearMap.finrank_range_add_finrank_ker evA
      have hC : Module.finrank ℂ ℂ = 1 := by simp
      have hCd : Module.finrank ℂ (Vec d) = d := by simp
      rw [hrange_top, hker_eq, finrank_top, hC, hCd] at hrn
      omega
    have hbuild : ∀ (n : ℕ) (S : Finset (Fin m)),
        Module.finrank ℂ (KS S) = n →
        ∃ S' : Finset (Fin m), S'.card = S.card + n ∧ KS S' = ⊥ := by
      intro n
      induction n with
      | zero =>
        intro S h0
        exact ⟨S, by omega, submodule_eq_bot_of_finrank_zero (KS S) h0⟩
      | succ n ih =>
        intro S hSn
        have hne_bot : KS S ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hSn
          omega
        obtain ⟨h, hhS, hhNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        have hexk : ∃ k : Fin m, evalForm (L k) h ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hhNe (hV_inj h hhS.1 hall)
        rcases hexk with ⟨k, hkNe⟩
        have hkNot : k ∉ S := fun hmem => hkNe (hhS.2 k hmem)
        let evK : KS S →ₗ[ℂ] ℂ :=
          { toFun := fun x => evalForm (L k) x.1
            map_add' := fun x y => evalForm_add (L k) x.1 y.1
            map_smul' := fun c x => evalForm_smul (L k) c x.1 }
        have hrange_top : LinearMap.range evK = ⊤ := by
          rw [eq_top_iff]
          intro c _
          refine ⟨(c / evalForm (L k) h) • (⟨h, hhS⟩ : KS S), ?_⟩
          change evalForm (L k) (fun j => (c / evalForm (L k) h) * h j) = c
          rw [evalForm_smul, div_mul_cancel₀ c hkNe]
        let toIns : LinearMap.ker evK →ₗ[ℂ] KS (insert k S) :=
          { toFun := fun x => ⟨x.1.1, ⟨x.1.2.1, fun r hr => by
              rcases Finset.mem_insert.mp hr with rfl | hrS
              · exact x.2
              · exact x.1.2.2 r hrS⟩⟩
            map_add' := fun _ _ => Subtype.ext rfl
            map_smul' := fun _ _ => Subtype.ext rfl }
        let fromIns : KS (insert k S) →ₗ[ℂ] LinearMap.ker evK :=
          { toFun := fun x =>
              ⟨⟨x.1, ⟨x.2.1, fun r hr => x.2.2 r (Finset.mem_insert_of_mem hr)⟩⟩,
               x.2.2 k (Finset.mem_insert_self k S)⟩
            map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl)
            map_smul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
        have hinj1 : Function.Injective toIns := by
          intro x y hxy
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : KS (insert k S) => z.1) hxy
        have hinj2 : Function.Injective fromIns := by
          intro x y hxy
          apply Subtype.ext
          exact congrArg (fun z => z.1.1) hxy
        have hle1 : Module.finrank ℂ (LinearMap.ker evK) ≤ Module.finrank ℂ (KS (insert k S)) := by
          calc Module.finrank ℂ (LinearMap.ker evK)
              = Module.finrank ℂ (LinearMap.range toIns) :=
                (LinearMap.finrank_range_of_inj hinj1).symm
            _ ≤ Module.finrank ℂ (⊤ : Submodule ℂ (KS (insert k S))) :=
                Submodule.finrank_mono le_top
            _ = Module.finrank ℂ (KS (insert k S)) := by rw [finrank_top]
        have hle2 : Module.finrank ℂ (KS (insert k S)) ≤ Module.finrank ℂ (LinearMap.ker evK) := by
          calc Module.finrank ℂ (KS (insert k S))
              = Module.finrank ℂ (LinearMap.range fromIns) :=
                (LinearMap.finrank_range_of_inj hinj2).symm
            _ ≤ Module.finrank ℂ (⊤ : Submodule ℂ (LinearMap.ker evK)) :=
                Submodule.finrank_mono le_top
            _ = Module.finrank ℂ (LinearMap.ker evK) := by rw [finrank_top]
        have hrn := LinearMap.finrank_range_add_finrank_ker evK
        have hC : Module.finrank ℂ ℂ = 1 := by simp
        rw [hrange_top, finrank_top, hC] at hrn
        have hnext : Module.finrank ℂ (KS (insert k S)) = n := by omega
        rcases ih (insert k S) hnext with ⟨S', hcard', hbot'⟩
        have hins_card : (insert k S).card = S.card + 1 := by simp [hkNot]
        exact ⟨S', by omega, hbot'⟩
    rcases hbuild (d - 1) ∅ hV_finrank with ⟨S, hScard, hSbot⟩
    simp only [Finset.card_empty, zero_add] at hScard
    -- Step 3: Find nonzero x₀ ∈ ℂ^d annihilating L_k for all k ∈ S; automatically x₀ a ≠ 0.
    let Ψ : Vec d →ₗ[ℂ] (Fin m → ℂ) :=
      { toFun := fun w k => if k ∈ S then evalForm (L k) w else 0
        map_add' := fun x y => by
          funext k
          change (if k ∈ S then evalForm (L k) (fun j => x j + y j) else 0) =
            (if k ∈ S then evalForm (L k) x else 0) + (if k ∈ S then evalForm (L k) y else 0)
          split_ifs
          · exact evalForm_add (L k) x y
          · exact (add_zero 0).symm
        map_smul' := fun c x => by
          funext k
          change (if k ∈ S then evalForm (L k) (fun j => c * x j) else 0) =
            c * (if k ∈ S then evalForm (L k) x else 0)
          split_ifs
          · exact evalForm_smul (L k) c x
          · exact (mul_zero c).symm }
    have hΨ_sub : LinearMap.range Ψ ≤ supportSub ℂ S := by
      rintro y ⟨w, rfl⟩ k hk
      change (if k ∈ S then evalForm (L k) w else 0) = 0
      rw [ite_eq_right hk]
    have hΨ_rank : Module.finrank ℂ (LinearMap.range Ψ) ≤ d - 1 := by
      calc Module.finrank ℂ (LinearMap.range Ψ)
          ≤ Module.finrank ℂ (supportSub ℂ S) := Submodule.finrank_mono hΨ_sub
        _ ≤ S.card := finrank_supportSub_le ℂ S
        _ = d - 1 := hScard
    have hΨ_rn := LinearMap.finrank_range_add_finrank_ker Ψ
    have hCd : Module.finrank ℂ (Vec d) = d := by simp
    rw [hCd] at hΨ_rn
    have hΨ_ker_ne : LinearMap.ker Ψ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hΨ_rn
      omega
    obtain ⟨x₀, hx₀Ker, hx₀Ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hΨ_ker_ne
    have hΨx : Ψ x₀ = 0 := hx₀Ker
    have hx₀S : ∀ k ∈ S, evalForm (L k) x₀ = 0 := by
      intro k hk
      have hfk := congrFun hΨx k
      change (if k ∈ S then evalForm (L k) x₀ else 0) = 0 at hfk
      rwa [ite_eq_left hk] at hfk
    have hx₀a : x₀ a ≠ 0 := by
      intro ha0
      have hmem : x₀ ∈ (⊥ : Submodule ℂ (Vec d)) := by
        have h1 : x₀ ∈ KS S := ⟨ha0, hx₀S⟩
        rwa [hSbot] at h1
      have hx₀0 : x₀ = 0 := by simpa using hmem
      exact hx₀Ne hx₀0
    -- Step 4: Real-linear orthogonality system on Fin (2 * d) → ℝ of rank ≤ 2d - 1 < 2d.
    have hSpos : 0 < S.card := by omega
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hSpos
    let T : Finset (Fin m) := insert k₀ (Finset.univ \ S)
    have hk₀_not : k₀ ∉ Finset.univ \ S := by
      intro hmem
      exact (Finset.mem_sdiff.mp hmem).2 hk₀
    have hpart : (Finset.univ \ S).card + S.card = m := by
      have hunion : (Finset.univ \ S) ∪ S = Finset.univ := by
        ext x
        simp
      have hdisj : Disjoint (Finset.univ \ S) S :=
        Finset.disjoint_left.mpr (fun x hx => (Finset.mem_sdiff.mp hx).2)
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard.symm
    have hTcard : T.card < 2 * d := by
      have h1 : T.card = (Finset.univ \ S).card + 1 := by simp [T, hk₀_not]
      omega
    let vIx : Fin (2 * d) → ℝ := toReal2d (fun j => Complex.I * x₀ j)
    let Φ : (Fin (2 * d) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun v k =>
          if k = k₀ then ∑ idx : Fin (2 * d), vIx idx * v idx
          else if k ∈ S then 0
          else (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) (ofReal2d v)).re
        map_add' := fun v₁ v₂ => by
          funext k
          change (if k = k₀ then ∑ idx : Fin (2 * d), vIx idx * (v₁ idx + v₂ idx)
              else if k ∈ S then 0
              else (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) (ofReal2d (v₁ + v₂))).re) =
            (if k = k₀ then ∑ idx : Fin (2 * d), vIx idx * v₁ idx
              else if k ∈ S then 0
              else (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) (ofReal2d v₁)).re) +
            (if k = k₀ then ∑ idx : Fin (2 * d), vIx idx * v₂ idx
              else if k ∈ S then 0
              else (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) (ofReal2d v₂)).re)
          split_ifs
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun idx _ => by ring
          · exact (add_zero 0).symm
          · rw [ofReal2d_add, evalForm_add, mul_add, Complex.add_re]
        map_smul' := fun t v => by
          funext k
          change (if k = k₀ then ∑ idx : Fin (2 * d), vIx idx * (t * v idx)
              else if k ∈ S then 0
              else (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) (ofReal2d (t • v))).re) =
            t * (if k = k₀ then ∑ idx : Fin (2 * d), vIx idx * v idx
              else if k ∈ S then 0
              else (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) (ofReal2d v)).re)
          split_ifs
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ => by ring
          · exact (mul_zero t).symm
          · rw [ofReal2d_smul, evalForm_smul]
            have hmul : starRingEnd ℂ (evalForm (L k) x₀) * ((t : ℂ) * evalForm (L k) (ofReal2d v)) =
                (t : ℂ) * (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) (ofReal2d v)) := by
              ring
            rw [hmul, Complex.re_ofReal_mul] }
    have hΦ_sub : LinearMap.range Φ ≤ supportSub ℝ T := by
      rintro y ⟨v, rfl⟩ k hk
      have hne_k0 : k ≠ k₀ := fun heq => hk (by rw [heq]; exact Finset.mem_insert_self k₀ _)
      have hmemS : k ∈ S := by
        by_contra hnotS
        apply hk
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnotS⟩)
      change (if k = k₀ then ∑ idx : Fin (2 * d), vIx idx * v idx
        else if k ∈ S then 0
        else (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) (ofReal2d v)).re) = 0
      rw [ite_eq_right hne_k0, ite_eq_left hmemS]
    have hΦ_rank : Module.finrank ℝ (LinearMap.range Φ) ≤ T.card := by
      calc Module.finrank ℝ (LinearMap.range Φ)
          ≤ Module.finrank ℝ (supportSub ℝ T) := Submodule.finrank_mono hΦ_sub
        _ ≤ T.card := finrank_supportSub_le ℝ T
    have hΦ_rn := LinearMap.finrank_range_add_finrank_ker Φ
    have hR2d : Module.finrank ℝ (Fin (2 * d) → ℝ) = 2 * d := by simp
    rw [hR2d] at hΦ_rn
    have hΦ_ker_ne : LinearMap.ker Φ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hΦ_rn
      omega
    obtain ⟨v, hvKer, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hΦ_ker_ne
    have hΦv : Φ v = 0 := hvKer
    let h : Vec d := ofReal2d v
    have hdot0 : (∑ idx : Fin (2 * d), vIx idx * v idx) = 0 := by
      have hk := congrFun hΦv k₀
      change (if k₀ = k₀ then ∑ idx : Fin (2 * d), vIx idx * v idx
        else if k₀ ∈ S then 0
        else (starRingEnd ℂ (evalForm (L k₀) x₀) * evalForm (L k₀) (ofReal2d v)).re) = 0 at hk
      rwa [ite_eq_left rfl] at hk
    have horth : ∀ k : Fin m, (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) h).re = 0 := by
      intro k
      by_cases hkS : k ∈ S
      · rw [hx₀S k hkS, map_zero, zero_mul, Complex.zero_re]
      · have hne_k0 : k ≠ k₀ := fun heq => hkS (by rw [heq]; exact hk₀)
        have hk := congrFun hΦv k
        change (if k = k₀ then ∑ idx : Fin (2 * d), vIx idx * v idx
          else if k ∈ S then 0
          else (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) h).re) = 0 at hk
        rwa [ite_eq_right hne_k0, ite_eq_right hkS] at hk
    -- Step 5: Perturb x₀ ± s h inside the nonzero-anchor chart and contradict U(1) separation.
    rcases exists_pos_perturbation_ne_zero (x₀ a) (h a) hx₀a with ⟨s, hs_pos, hpa, hma⟩
    let wPlus : Vec d := fun j => x₀ j + (s : ℂ) * h j
    let wMinus : Vec d := fun j => x₀ j - (s : ℂ) * h j
    have hmod_eq : ∀ k : Fin m,
        Complex.normSq (evalForm (L k) wPlus) = Complex.normSq (evalForm (L k) wMinus) := by
      intro k
      have hP : evalForm (L k) wPlus = evalForm (L k) x₀ + (s : ℂ) * evalForm (L k) h := by
        dsimp only [wPlus]
        rw [evalForm_add, evalForm_smul]
      have hM : evalForm (L k) wMinus = evalForm (L k) x₀ + ((-s : ℝ) : ℂ) * evalForm (L k) h := by
        dsimp only [wMinus]
        rw [evalForm_sub, evalForm_smul, Complex.ofReal_neg]
        ring
      rw [hP, hM, normSq_add_re_expand, normSq_add_re_expand]
      have hre1 : (starRingEnd ℂ (evalForm (L k) x₀) * ((s : ℂ) * evalForm (L k) h)).re = 0 := by
        have h1 : starRingEnd ℂ (evalForm (L k) x₀) * ((s : ℂ) * evalForm (L k) h) =
            (s : ℂ) * (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) h) := by ring
        rw [h1, Complex.re_ofReal_mul, horth k, mul_zero]
      have hre2 :
          (starRingEnd ℂ (evalForm (L k) x₀) * (((-s : ℝ) : ℂ) * evalForm (L k) h)).re = 0 := by
        have h2 : starRingEnd ℂ (evalForm (L k) x₀) * (((-s : ℝ) : ℂ) * evalForm (L k) h) =
            ((-s : ℝ) : ℂ) * (starRingEnd ℂ (evalForm (L k) x₀) * evalForm (L k) h) := by ring
        rw [h2, Complex.re_ofReal_mul, horth k, mul_zero]
      have hns_neg :
          Complex.normSq (((-s : ℝ) : ℂ) * evalForm (L k) h) =
            Complex.normSq ((s : ℂ) * evalForm (L k) h) := by
        rw [map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
        ring
      rw [hre1, hre2, hns_neg]
    rcases hSep wPlus wMinus hpa hma hmod_eq with ⟨c, hc, hce⟩
    by_cases hcneg : c = -1
    · have ha_eq := hce a
      dsimp only [wPlus, wMinus] at ha_eq
      rw [hcneg] at ha_eq
      have h2x0 : (2 : ℂ) * x₀ a = 0 := by
        calc (2 : ℂ) * x₀ a
            = (x₀ a + (s : ℂ) * h a) + (x₀ a - (s : ℂ) * h a) := by ring
          _ = (x₀ a + (s : ℂ) * h a) + -1 * (x₀ a + (s : ℂ) * h a) := by rw [ha_eq]
          _ = 0 := by ring
      exact (mul_ne_zero (by norm_num) hx₀a) h2x0
    · have h1c_ne : (1 : ℂ) + c ≠ 0 := by
        intro h0
        apply hcneg
        calc c = (1 + c) - 1 := by ring
          _ = 0 - 1 := by rw [h0]
          _ = -1 := by ring
      have hconj_1c_ne : starRingEnd ℂ (1 + c) ≠ 0 := conj_ne_zero_of_ne_zero h1c_ne
      let u : ℂ := (1 - c) * starRingEnd ℂ (1 + c)
      have hu_re : u.re = 0 := by
        dsimp only [u]
        have hcalc : ((1 - c) * starRingEnd ℂ (1 + c)).re = 1 - Complex.normSq c := by
          simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
            Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
            Complex.normSq_apply]
          ring
        rw [hcalc, hc, sub_self]
      have hpure_im : ∀ z : ℂ, z.re = 0 → z = (z.im : ℂ) * Complex.I := by
        intro z hz
        apply Complex.ext
        · rw [hz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
      have hu_eq : u = (u.im : ℂ) * Complex.I := hpure_im u hu_re
      let den : ℝ := Complex.normSq (1 + c)
      have hden_pos : 0 < den := normSq_pos_of_ne_zero h1c_ne
      let t : ℝ := u.im / (s * den)
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      have hratio : (1 - c) = (t : ℂ) * Complex.I * ((s : ℂ) * (1 + c)) := by
        have hmul : (1 - c) * starRingEnd ℂ (1 + c) =
            ((t : ℂ) * Complex.I * ((s : ℂ) * (1 + c))) * starRingEnd ℂ (1 + c) := by
          have hts : t * (s * den) = u.im := by
            dsimp only [t]
            exact div_mul_cancel₀ u.im (mul_ne_zero (ne_of_gt hs_pos) (ne_of_gt hden_pos))
          calc (1 - c) * starRingEnd ℂ (1 + c)
              = u := rfl
            _ = (u.im : ℂ) * Complex.I := hu_eq
            _ = ((t * (s * den) : ℝ) : ℂ) * Complex.I := by rw [hts]
            _ = (t : ℂ) * Complex.I * ((s : ℂ) * (den : ℂ)) := by push_cast; ring
            _ = (t : ℂ) * Complex.I * ((s : ℂ) * ((1 + c) * starRingEnd ℂ (1 + c))) := by
                dsimp only [den]
                rw [Complex.mul_conj]
            _ = ((t : ℂ) * Complex.I * ((s : ℂ) * (1 + c))) * starRingEnd ℂ (1 + c) := by ring
        exact mul_right_cancel₀ hconj_1c_ne hmul
      have hh_eq : h = fun j => (t : ℂ) * (Complex.I * x₀ j) := by
        funext j
        have hj := hce j
        dsimp only [wPlus, wMinus] at hj
        have hs1c_ne : (s : ℂ) * (1 + c) ≠ 0 := mul_ne_zero hs_ne h1c_ne
        have hmul : ((s : ℂ) * (1 + c)) * h j =
            ((s : ℂ) * (1 + c)) * ((t : ℂ) * (Complex.I * x₀ j)) := by
          calc ((s : ℂ) * (1 + c)) * h j
              = (c * (x₀ j + (s : ℂ) * h j) - (x₀ j - (s : ℂ) * h j)) + (1 - c) * x₀ j := by ring
            _ = (1 - c) * x₀ j := by rw [← hj, sub_self, zero_add]
            _ = ((t : ℂ) * Complex.I * ((s : ℂ) * (1 + c))) * x₀ j := by rw [hratio]
            _ = ((s : ℂ) * (1 + c)) * ((t : ℂ) * (Complex.I * x₀ j)) := by ring
        exact mul_left_cancel₀ hs1c_ne hmul
      have hv_eq : v = t • vIx := by
        have h1 : v = toReal2d h := (toReal2d_ofReal2d v).symm
        rw [h1, hh_eq, toReal2d_smul_real]
      have hvIx_ne : vIx ≠ 0 := by
        intro h0
        apply hx₀Ne
        have hIx0 : (fun j => Complex.I * x₀ j) = 0 := by
          have h1 := ofReal2d_toReal2d (fun j => Complex.I * x₀ j)
          change ofReal2d vIx = fun j => Complex.I * x₀ j at h1
          rw [h0] at h1
          rw [← h1]
          funext j
          unfold ofReal2d
          simp
        funext j
        have hj := congrFun hIx0 j
        change Complex.I * x₀ j = 0 at hj
        exact (mul_eq_zero.mp hj).resolve_left complex_I_ne_zero
      have hvIx_pos : 0 < ∑ idx : Fin (2 * d), vIx idx * vIx idx := by
        have hnn : 0 ≤ ∑ idx : Fin (2 * d), vIx idx * vIx idx :=
          Finset.sum_nonneg fun idx _ => mul_self_nonneg (vIx idx)
        refine lt_of_le_of_ne hnn (Ne.symm ?_)
        intro hzero
        apply hvIx_ne
        funext idx
        have hi : vIx idx * vIx idx = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (vIx i)).mp hzero idx
            (Finset.mem_univ idx)
        exact mul_self_eq_zero.mp hi
      rw [hv_eq] at hdot0
      have hfactor : t * (∑ idx : Fin (2 * d), vIx idx * vIx idx) = 0 := by
        rw [Finset.mul_sum]
        calc ∑ idx : Fin (2 * d), t * (vIx idx * vIx idx)
            = ∑ idx : Fin (2 * d), vIx idx * (t * vIx idx) :=
              Finset.sum_congr rfl fun idx _ => by ring
          _ = 0 := hdot0
      have ht0 : t = 0 := (mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hvIx_pos)
      rw [ht0, zero_smul] at hv_eq
      exact hvNe hv_eq

/-! ## Section 7: Cross-Coherent `J_w` & Stage 13 Real-Simplex Dual-Head Characterization -/

/-- **Theorem 16 (`crossCoherent_basis_and_simplex_complete`)**:
1. Using real basis probes `e_j`, `crossCoherent w e_j e_j e_a e_a = w_j * conj(w_a)` and
   `crossCoherent w e_a e_a e_a e_a = |w_a|²` (`2d - 1` real scalars on `w a ≠ 0`), uniquely
   recovering `w` up to `GlobalU1Equiv` and the exact `U3` quotient `u3Quotient w a`.
2. Anchor-free real-query completeness: across ALL ordered real simplex pairs `(p₁, p₂)`,
   `simplexCross w p₁ p₂ = simplexCross w' p₁ p₂` ↔ `GlobalU1Equiv w w'`. -/
theorem crossCoherent_basis_and_simplex_complete {d : ℕ} (w w' : Vec d) :
    (∀ j a : Fin d,
      crossCoherent w (basisVec j) (basisVec j) (basisVec a) (basisVec a) =
        w j * starRingEnd ℂ (w a) ∧
      crossCoherent w (basisVec a) (basisVec a) (basisVec a) (basisVec a) =
        (Complex.normSq (w a) : ℂ)) ∧
    (∀ a : Fin d, w a ≠ 0 →
      (∀ j : Fin d,
        crossCoherent w (basisVec j) (basisVec j) (basisVec a) (basisVec a) =
          crossCoherent w' (basisVec j) (basisVec j) (basisVec a) (basisVec a)) →
      GlobalU1Equiv w w' ∧ u3Quotient w a = u3Quotient w' a) ∧
    ((∀ p₁ p₂ : Fin d → ℝ, IsSimplex p₁ → IsSimplex p₂ →
        simplexCross w p₁ p₂ = simplexCross w' p₁ p₂) ↔
      GlobalU1Equiv w w') := by
  have hbasis : ∀ (v : Vec d) (j a : Fin d),
      crossCoherent v (basisVec j) (basisVec j) (basisVec a) (basisVec a) =
        v j * starRingEnd ℂ (v a) := by
    intro v j a
    unfold crossCoherent
    rw [cohBilinear_basis, cohBilinear_basis]
  refine ⟨?_, ?_, ?_⟩
  · intro j a
    refine ⟨hbasis w j a, ?_⟩
    rw [hbasis w a a, Complex.mul_conj]
  · intro a hwa hJ
    have hdiag_a : Complex.normSq (w a) = Complex.normSq (w' a) := by
      have ha := hJ a
      rw [hbasis w a a, hbasis w' a a, Complex.mul_conj, Complex.mul_conj] at ha
      exact ofReal_inj ha
    have hwa' : w' a ≠ 0 := by
      intro h0
      apply hwa
      apply Complex.normSq_eq_zero.mp
      rw [hdiag_a, h0, map_zero]
    have hglob : GlobalU1Equiv w w' := by
      refine ⟨w' a / w a, ?_, fun j => ?_⟩
      · rw [normSq_div_eq hwa, ← hdiag_a, div_self (ne_of_gt (normSq_pos_of_ne_zero hwa))]
      · have hj := hJ j
        rw [hbasis w j a, hbasis w' j a, mul_comm (w j), mul_comm (w' j)] at hj
        exact anchor_scale_of_pairProd_eq hwa hwa' hdiag_a hj
    have hu3 : u3Quotient w a = u3Quotient w' a :=
      (((star_intensity_and_u3_quotient_recovery a w w' hwa).2.2 hwa').2.mpr hglob).2
    exact ⟨hglob, hu3⟩
  · constructor
    · intro hSimp
      rw [← (all_complex_intensity_eq_iff_globalU1Equiv w w').2]
      intro a b
      have hba := hSimp (realBasis b) (realBasis a) (isSimplex_realBasis b) (isSimplex_realBasis a)
      unfold simplexCross at hba
      rw [simplexProj_realBasis, simplexProj_realBasis,
        simplexProj_realBasis, simplexProj_realBasis] at hba
      unfold pairProd
      rw [mul_comm (starRingEnd ℂ (w a)), mul_comm (starRingEnd ℂ (w' a))]
      exact hba
    · rintro ⟨c, hc, heq⟩ p₁ p₂ _ _
      have hproj : ∀ p : Fin d → ℝ, simplexProj w' p = c * simplexProj w p := by
        intro p
        unfold simplexProj
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [heq j]
        ring
      unfold simplexCross
      rw [hproj p₁, hproj p₂, map_mul]
      symm
      calc c * simplexProj w p₁ * (starRingEnd ℂ c * starRingEnd ℂ (simplexProj w p₂))
          = (c * starRingEnd ℂ c) * (simplexProj w p₁ * starRingEnd ℂ (simplexProj w p₂)) := by ring
        _ = (Complex.normSq c : ℂ) * (simplexProj w p₁ * starRingEnd ℂ (simplexProj w p₂)) := by
            rw [Complex.mul_conj]
        _ = simplexProj w p₁ * starRingEnd ℂ (simplexProj w p₂) := by
            rw [hc, Complex.ofReal_one, one_mul]

/-- **Theorem 17 (`fixed_dual_simplex_heads_projected_fiber_and_collision`)**:
Exact characterization (and falsification of global completeness for `d ≥ 3`) of a single
fixed pair of ordered real simplex heads `(p₁, p₂)`:
1. **Projected `U(1)` fiber**: retaining `(|z₁|², |z₂|², J = z₁ conj(z₂))` identifies the
   projected pair `(z₁, z₂) = (p₁ᵀ w, p₂ᵀ w)` up to a single global `U(1)` phase.
2. **Conjugation-breaking iff `Im J ≠ 0`**: conjugating `w` conjugates `J`, so `(p₁, p₂)`
   separates `w` from `conj(w)` iff `(simplexCross w p₁ p₂).im ≠ 0`.
3. **Universal kernel collision for `d ≥ 3`**: for EVERY `d ≥ 3` and EVERY fixed pair of
   real simplex heads `(p₁, p₂)`, there exist nonzero `w, w'` with identical projections
   `z₁, z₂` (hence identical `|z₁|², |z₂|², J`) yet `¬ GlobalU1Equiv w w'`.
4. **Equal-mode-power collision (`d = 3`)**: with `p₁ = e₀, p₂ = e₁`, `w = (1, 1, i)` and
   `w' = (1, 1, -i)` agree on ALL mode powers `|w_j|²` and on `(z₁, z₂, J)`, yet `¬ GlobalU1Equiv w w'`. -/
theorem fixed_dual_simplex_heads_projected_fiber_and_collision :
    (∀ {d : ℕ} (p₁ p₂ : Fin d → ℝ) (w w' : Vec d),
      (Complex.normSq (simplexProj w p₁) = Complex.normSq (simplexProj w' p₁) ∧
       Complex.normSq (simplexProj w p₂) = Complex.normSq (simplexProj w' p₂) ∧
       simplexCross w p₁ p₂ = simplexCross w' p₁ p₂) ↔
      (∃ c : ℂ, Complex.normSq c = 1 ∧
        simplexProj w' p₁ = c * simplexProj w p₁ ∧
        simplexProj w' p₂ = c * simplexProj w p₂)) ∧
    (∀ {d : ℕ} (p₁ p₂ : Fin d → ℝ) (w : Vec d),
      simplexCross (conjVec w) p₁ p₂ = starRingEnd ℂ (simplexCross w p₁ p₂) ∧
      (simplexCross (conjVec w) p₁ p₂ ≠ simplexCross w p₁ p₂ ↔
        (simplexCross w p₁ p₂).im ≠ 0)) ∧
    (∀ {d : ℕ}, 3 ≤ d → ∀ (p₁ p₂ : Fin d → ℝ), IsSimplex p₁ → IsSimplex p₂ →
      ∃ w w' : Vec d,
        w ≠ 0 ∧ w' ≠ 0 ∧
        simplexProj w p₁ = simplexProj w' p₁ ∧
        simplexProj w p₂ = simplexProj w' p₂ ∧
        simplexCross w p₁ p₂ = simplexCross w' p₁ p₂ ∧
        ¬ GlobalU1Equiv w w') ∧
    (let w3 : Vec 3 := fun j => if j.1 = 2 then Complex.I else 1
     let w3' : Vec 3 := fun j => if j.1 = 2 then -Complex.I else 1
     (∀ j : Fin 3, Complex.normSq (w3 j) = Complex.normSq (w3' j)) ∧
     simplexProj w3 (realBasis 0) = simplexProj w3' (realBasis 0) ∧
     simplexProj w3 (realBasis 1) = simplexProj w3' (realBasis 1) ∧
     simplexCross w3 (realBasis 0) (realBasis 1) = simplexCross w3' (realBasis 0) (realBasis 1) ∧
     ¬ GlobalU1Equiv w3 w3') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d p₁ p₂ w w'
    let z : Vec 2 := fun i => if i.1 = 0 then simplexProj w p₁ else simplexProj w p₂
    let z' : Vec 2 := fun i => if i.1 = 0 then simplexProj w' p₁ else simplexProj w' p₂
    have hz0 : z 0 = simplexProj w p₁ := rfl
    have hz1 : z 1 = simplexProj w p₂ := rfl
    have hz'0 : z' 0 = simplexProj w' p₁ := rfl
    have hz'1 : z' 1 = simplexProj w' p₂ := rfl
    have hiff := (all_complex_intensity_eq_iff_globalU1Equiv z z').2
    constructor
    · rintro ⟨h1, h2, hJ⟩
      have hpair : ∀ a b : Fin 2, pairProd z a b = pairProd z' a b := by
        intro a b
        fin_cases a <;> fin_cases b
        · change starRingEnd ℂ (simplexProj w p₁) * simplexProj w p₁ =
            starRingEnd ℂ (simplexProj w' p₁) * simplexProj w' p₁
          rw [conj_mul_self, conj_mul_self, h1]
        · change starRingEnd ℂ (simplexProj w p₁) * simplexProj w p₂ =
            starRingEnd ℂ (simplexProj w' p₁) * simplexProj w' p₂
          have hconj := congrArg (starRingEnd ℂ) hJ
          unfold simplexCross at hconj
          rw [map_mul, map_mul, conj_conj, conj_conj] at hconj
          exact hconj
        · change starRingEnd ℂ (simplexProj w p₂) * simplexProj w p₁ =
            starRingEnd ℂ (simplexProj w' p₂) * simplexProj w' p₁
          rw [mul_comm (starRingEnd ℂ (simplexProj w p₂)),
            mul_comm (starRingEnd ℂ (simplexProj w' p₂))]
          exact hJ
        · change starRingEnd ℂ (simplexProj w p₂) * simplexProj w p₂ =
            starRingEnd ℂ (simplexProj w' p₂) * simplexProj w' p₂
          rw [conj_mul_self, conj_mul_self, h2]
      rcases hiff.mp hpair with ⟨c, hc, hce⟩
      have h0 := hce 0
      rw [hz0, hz'0] at h0
      have h1 := hce 1
      rw [hz1, hz'1] at h1
      exact ⟨c, hc, h0, h1⟩
    · rintro ⟨c, hc, heq1, heq2⟩
      have hglob : GlobalU1Equiv z z' := by
        refine ⟨c, hc, fun i => ?_⟩
        fin_cases i
        · exact heq1
        · exact heq2
      have hpair := hiff.mpr hglob
      refine ⟨?_, ?_, ?_⟩
      · have h00 := hpair 0 0
        unfold pairProd at h00
        rw [hz0, hz'0, conj_mul_self, conj_mul_self] at h00
        exact ofReal_inj h00
      · have h11 := hpair 1 1
        unfold pairProd at h11
        rw [hz1, hz'1, conj_mul_self, conj_mul_self] at h11
        exact ofReal_inj h11
      · have h10 := hpair 1 0
        unfold pairProd at h10
        rw [hz0, hz1, hz'0, hz'1, mul_comm (starRingEnd ℂ (simplexProj w p₂)),
          mul_comm (starRingEnd ℂ (simplexProj w' p₂))] at h10
        exact h10
  · intro d p₁ p₂ w
    have hproj_conj : ∀ p : Fin d → ℝ,
        simplexProj (conjVec w) p = starRingEnd ℂ (simplexProj w p) := by
      intro p
      unfold simplexProj conjVec
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal]
    have hJconj : simplexCross (conjVec w) p₁ p₂ = starRingEnd ℂ (simplexCross w p₁ p₂) := by
      unfold simplexCross
      rw [hproj_conj p₁, hproj_conj p₂, map_mul, conj_conj]
    refine ⟨hJconj, ?_⟩
    rw [hJconj]
    constructor
    · intro hne him0
      apply hne
      apply Complex.ext
      · rw [Complex.conj_re]
      · rw [Complex.conj_im, him0, neg_zero]
    · intro himNe heq
      apply himNe
      have him := congrArg Complex.im heq
      rw [Complex.conj_im] at him
      linarith
  · intro d hd p₁ p₂ hp₁ hp₂
    let P : (Fin d → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x i =>
          if i.1 = 0 then ∑ j : Fin d, p₁ j * x j else ∑ j : Fin d, p₂ j * x j
        map_add' := fun x y => by
          funext i
          change (if i.1 = 0 then ∑ j : Fin d, p₁ j * (x j + y j)
              else ∑ j : Fin d, p₂ j * (x j + y j)) =
            (if i.1 = 0 then ∑ j : Fin d, p₁ j * x j else ∑ j : Fin d, p₂ j * x j) +
            (if i.1 = 0 then ∑ j : Fin d, p₁ j * y j else ∑ j : Fin d, p₂ j * y j)
          split_ifs
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
        map_smul' := fun t x => by
          funext i
          change (if i.1 = 0 then ∑ j : Fin d, p₁ j * (t * x j)
              else ∑ j : Fin d, p₂ j * (t * x j)) =
            t * (if i.1 = 0 then ∑ j : Fin d, p₁ j * x j else ∑ j : Fin d, p₂ j * x j)
          split_ifs
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring }
    have hrank : Module.finrank ℝ (LinearMap.range P) ≤ 2 := by
      calc Module.finrank ℝ (LinearMap.range P)
          ≤ Module.finrank ℝ (⊤ : Submodule ℝ (Fin 2 → ℝ)) := Submodule.finrank_mono le_top
        _ = Module.finrank ℝ (Fin 2 → ℝ) := by rw [finrank_top]
        _ = 2 := by simp
    have hrn := LinearMap.finrank_range_add_finrank_ker P
    have hRd : Module.finrank ℝ (Fin d → ℝ) = d := by simp
    rw [hRd] at hrn
    have hker_ne : LinearMap.ker P ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hrn
      omega
    obtain ⟨k, hkKer, hkNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hPk : P k = 0 := hkKer
    have hk1 : (∑ j : Fin d, p₁ j * k j) = 0 := by
      have h0 := congrFun hPk ⟨0, by omega⟩
      change (if (0 : ℕ) = 0 then ∑ j : Fin d, p₁ j * k j else ∑ j : Fin d, p₂ j * k j) = 0 at h0
      rwa [ite_eq_left rfl] at h0
    have hk2 : (∑ j : Fin d, p₂ j * k j) = 0 := by
      have h1 := congrFun hPk ⟨1, by omega⟩
      change (if (1 : ℕ) = 0 then ∑ j : Fin d, p₁ j * k j else ∑ j : Fin d, p₂ j * k j) = 0 at h1
      rwa [ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at h1
    let w : Vec d := fun _ => 1
    let w' : Vec d := fun j => 1 + (k j : ℂ)
    have hcast_sum : ∀ f : Fin d → ℝ, (∑ j : Fin d, (f j : ℂ)) = ((∑ j : Fin d, f j : ℝ) : ℂ) := by
      intro f
      push_cast
      rfl
    have hsum1 : simplexProj w p₁ = 1 := by
      unfold simplexProj
      dsimp only [w]
      simp_rw [mul_one]
      rw [hcast_sum, hp₁.2, Complex.ofReal_one]
    have hsum2 : simplexProj w p₂ = 1 := by
      unfold simplexProj
      dsimp only [w]
      simp_rw [mul_one]
      rw [hcast_sum, hp₂.2, Complex.ofReal_one]
    have hproj1 : simplexProj w' p₁ = 1 := by
      unfold simplexProj
      dsimp only [w']
      have hsplit : (∑ j : Fin d, (p₁ j : ℂ) * (1 + (k j : ℂ))) =
          (∑ j : Fin d, (p₁ j : ℂ)) + (∑ j : Fin d, ((p₁ j * k j : ℝ) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hsplit, hcast_sum, hcast_sum, hp₁.2, hk1,
        Complex.ofReal_one, Complex.ofReal_zero, add_zero]
    have hproj2 : simplexProj w' p₂ = 1 := by
      unfold simplexProj
      dsimp only [w']
      have hsplit : (∑ j : Fin d, (p₂ j : ℂ) * (1 + (k j : ℂ))) =
          (∑ j : Fin d, (p₂ j : ℂ)) + (∑ j : Fin d, ((p₂ j * k j : ℝ) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hsplit, hcast_sum, hcast_sum, hp₂.2, hk2,
        Complex.ofReal_one, Complex.ofReal_zero, add_zero]
    have hw_ne : w ≠ 0 := by
      intro h0
      have h := congrFun h0 ⟨0, by omega⟩
      exact one_ne_zero h
    have hw'_ne : w' ≠ 0 := by
      intro h0
      have h0p : simplexProj w' p₁ = 0 := by
        unfold simplexProj
        rw [h0]
        simp
      rw [hproj1] at h0p
      exact one_ne_zero h0p
    have hnot : ¬ GlobalU1Equiv w w' := by
      rintro ⟨c, _, hc⟩
      have hmul_proj : simplexProj w' p₁ = c * simplexProj w p₁ := by
        unfold simplexProj
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc j]
        ring
      rw [hproj1, hsum1, mul_one] at hmul_proj
      apply hkNe
      funext j
      have hcj := hc j
      dsimp only [w, w'] at hcj
      rw [← hmul_proj, mul_one] at hcj
      have hsum : (1 : ℂ) + (k j : ℂ) = (1 : ℂ) + 0 := by rw [hcj, add_zero]
      have hk0 : (k j : ℂ) = 0 := add_left_cancel hsum
      have hre := congrArg Complex.re hk0
      rwa [Complex.ofReal_re, Complex.zero_re] at hre
    refine ⟨w, w', hw_ne, hw'_ne, by rw [hsum1, hproj1], by rw [hsum2, hproj2], ?_, hnot⟩
    unfold simplexCross
    rw [hsum1, hsum2, hproj1, hproj2]
  · dsimp only
    let w3 : Vec 3 := fun j => if j.1 = 2 then Complex.I else 1
    let w3' : Vec 3 := fun j => if j.1 = 2 then -Complex.I else 1
    have hpow : ∀ j : Fin 3, Complex.normSq (w3 j) = Complex.normSq (w3' j) := by
      intro j
      fin_cases j
      · rfl
      · rfl
      · change Complex.normSq Complex.I = Complex.normSq (-Complex.I)
        rw [Complex.normSq_apply, Complex.normSq_apply, Complex.neg_re, Complex.neg_im]
        ring
    have hp0 : simplexProj w3 (realBasis 0) = simplexProj w3' (realBasis 0) := by
      rw [simplexProj_realBasis, simplexProj_realBasis]
      rfl
    have hp1 : simplexProj w3 (realBasis 1) = simplexProj w3' (realBasis 1) := by
      rw [simplexProj_realBasis, simplexProj_realBasis]
      rfl
    have hJ : simplexCross w3 (realBasis 0) (realBasis 1) =
        simplexCross w3' (realBasis 0) (realBasis 1) := by
      unfold simplexCross
      rw [hp0, hp1]
    have hnot : ¬ GlobalU1Equiv w3 w3' := by
      rintro ⟨c, _, hc⟩
      have h0 := hc 0
      change (1 : ℂ) = c * 1 at h0
      rw [mul_one] at h0
      have h2 := hc 2
      change -Complex.I = c * Complex.I at h2
      rw [← h0, one_mul] at h2
      have him := congrArg Complex.im h2
      rw [Complex.neg_im, Complex.I_im] at him
      linarith
    exact ⟨hpow, hp0, hp1, hJ, hnot⟩

/-! ## Transitive Kernel Axiom Audit -/

#print axioms diagGram_phaseRotate_invariant
#print axioms diagGram_eq_iff_coordU1Equiv
#print axioms gram_factoring_readout_phase_blind
#print axioms crossWindowGram_eq_iff_mode_products
#print axioms matrixGram_eq_iff_normal_matrix_eq
#print axioms entrywise_phase_blind_iff_row_support_le_one
#print axioms coherent_scaling_and_u1_invariance
#print axioms self_and_real_probe_conjugation_blind
#print axioms self_and_real_probe_exact_o2_quotient
#print axioms symQuad_breaks_conjugation
#print axioms mixed_probe_polarization_recovery
#print axioms all_complex_intensity_eq_iff_globalU1Equiv
#print axioms star_intensity_and_u3_quotient_recovery
#print axioms edge_graph_identifiability_and_zero_anchor_breakdown
#print axioms fixed_intensity_chart_lower_bound
#print axioms crossCoherent_basis_and_simplex_complete
#print axioms fixed_dual_simplex_heads_projected_fiber_and_collision

end Stage12Math.C5
