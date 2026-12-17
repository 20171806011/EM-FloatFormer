import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Stage 12 Mathematical Conjecture 3: Spherical-Square Simplex Saddle & Vertex Gradient Death vs. Softmax Convexity & `S_d` Equivariance (`Stage12Math.C3`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e5`) formalization of the audited and
sharpened Conjecture 3 theorem suite (jointly audited with GPT-6.2-Astra):

1. **Spherical-Square Simplex Fibers, KKT Smoothed Optimum, & Midpoint Non-Convexity**:
   - `sqSimplex_mem_simplex`, `sqSimplex_sign_scale_invariant`,
     `sqSimplex_fiber_equiv_signs`, `sqSimplex_fiber_card`
   - `smoothCE_min_iff_threshold`, `smoothCE_self_min_iff`
   - `sqCE_midpoint_gap`, `sqCE_flip_argmax_strict`, `sqCE_nonmax_flip_counterexample`,
     `linearHead_midpoint_witness`
2. **Spherical-Square Jacobian, `ε > 0` Zero-Coordinate Wall, Spike Scale, & Stationary Set**:
   - `sqSimplex_partial`, `sqSimplex_radial_null`
   - `sqCE_partial`, `sqCE_spike_eval`, `sqCE_wall_second_deriv`,
     `sqCE_wall_positive_curv_counterexample`, `sqCE_stationary_iff`, `sqLoss_grad_bound`
3. **Affine-Energy Vertices, Exact Frobenius Jacobians (Spherical vs. Softmax), & Reverse-KL Floor**:
   - `affine_energy_bounds`, `sqJac_frob_sq`, `sqJac_vertex_bound`
   - `softmaxJac_frob_sq`, `softmaxJac_vertex_bound`, `softmaxJac_binary_counterexample_sqrt2`
   - `uniformKL_logit_grad`, `uniformKL_stationary_floor`
4. **Softmax Convexity, Exact KL First-Order Gap, & Sparse-Target Boundary Behavior**:
   - `lse_convex`, `lse_strict_convex_mod_const`, `softmaxCE_convex`,
     `softmaxCE_linear_empirical_convex`
   - `softmaxCE_partial`, `softmaxCE_firstOrderGap`, `softmaxCE_critical_iff`,
     `softmaxCE_sparse_no_finite_stationary`
5. **`S_d`-Permutation Equivariance Obstruction & Shared-Scorer Covariance**:
   - `intertwiner_iff_rows`, `invariant_input_constant`,
     `sharedScorer_reindex`, `sharedScorer_rename`
-/

namespace Stage12Math.C3

open scoped BigOperators Matrix

/-! ## Section 0: Core Definitions & Elementary Helpers -/

/-- Euclidean inner product on `Fin d → ℝ`. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- Squared Euclidean norm `‖u‖₂² = ∑ i, (u i)^2` on `Fin d → ℝ`. -/
def normSq {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (u i) ^ 2

/-- Euclidean norm `‖u‖₂ = √(‖u‖₂²)` on `Fin d → ℝ`. -/
noncomputable def euclidNorm {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  Real.sqrt (normSq u)

/-- Membership in the probability simplex `Δ^{d-1}`. -/
def IsSimplex {d : ℕ} (p : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, 0 ≤ p i) ∧ (∑ i : Fin d, p i) = 1

/-- Standard basis vertex `e_k ∈ ℝ^d`. -/
def basisVec {d : ℕ} (k : Fin d) : Fin d → ℝ :=
  fun i => if i = k then 1 else 0

/-- Coordinate perturbation `coordLine u k s` replacing coordinate `k` of `u` by `s`. -/
def coordLine {d : ℕ} (u : Fin d → ℝ) (k : Fin d) (s : ℝ) : Fin d → ℝ :=
  fun i => if i = k then s else u i

/-- Spherical-square simplex map `p_hat_j(u) = u_j^2 / ‖u‖₂²`. -/
noncomputable def sqSimplex {d : ℕ} (u : Fin d → ℝ) : Fin d → ℝ :=
  fun j => (u j) ^ 2 / normSq u

/-- Prediction-smoothed probability `(1 - ε) * q + (ε / d) * 1`. -/
noncomputable def smoothProb {d : ℕ} (ε : ℝ) (q : Fin d → ℝ) : Fin d → ℝ :=
  fun j => (1 - ε) * q j + ε / (d : ℝ)

/-- Prediction-smoothed cross-entropy `H(t, (1 - ε) q + (ε / d) 1)`. -/
noncomputable def smoothCE {d : ℕ} (ε : ℝ) (t q : Fin d → ℝ) : ℝ :=
  -∑ i : Fin d, t i * Real.log (smoothProb ε q i)

/-- Shifted negative log-likelihood `F_α(q) = -∑ i, t_i * log(q_i + α)`. -/
noncomputable def shiftedNLL {d : ℕ} (α : ℝ) (t q : Fin d → ℝ) : ℝ :=
  -∑ i : Fin d, t i * Real.log (q i + α)

/-- Spherical-square prediction-smoothed cross-entropy `L_ε(u) = smoothCE ε t (sqSimplex u)`. -/
noncomputable def sqCE {d : ℕ} (ε : ℝ) (t u : Fin d → ℝ) : ℝ :=
  smoothCE ε t (sqSimplex u)

/-- Squared Euclidean error `‖q - t‖₂²`. -/
def sqErr {d : ℕ} (t q : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (q i - t i) ^ 2

/-- Analytic Jacobian entry `∂(sqSimplex u j) / ∂(u k)`. -/
noncomputable def sqJac {d : ℕ} (u : Fin d → ℝ) (j k : Fin d) : ℝ :=
  (2 * u k / normSq u) * ((if j = k then (1 : ℝ) else 0) - sqSimplex u j)

/-- Auxiliary scalar `T(q) = ∑ i, t_i * q_i / (q_i + α)` in the smoothed CE gradient. -/
noncomputable def sqCEGradT {d : ℕ} (α : ℝ) (t q : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, t i * q i / (q i + α)

/-- Log-sum-exp `LSE(u) = log(∑ i, exp(u_i))`. -/
noncomputable def lse {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  Real.log (∑ i : Fin d, Real.exp (u i))

/-- Softmax map `σ_j(u) = exp(u_j) / ∑ i, exp(u_i)`. -/
noncomputable def softmax {d : ℕ} (u : Fin d → ℝ) : Fin d → ℝ :=
  fun j => Real.exp (u j) / ∑ i : Fin d, Real.exp (u i)

/-- Softmax cross-entropy `C_t(u) = LSE(u) - ⟨t, u⟩`. -/
noncomputable def softmaxCE {d : ℕ} (t u : Fin d → ℝ) : ℝ :=
  lse u - dot t u

/-- Softmax Jacobian entry `∂(softmax u j) / ∂(u k) = σ_k (δ_{jk} - σ_j)`. -/
noncomputable def softmaxJac {d : ℕ} (u : Fin d → ℝ) (j k : Fin d) : ℝ :=
  softmax u k * ((if j = k then (1 : ℝ) else 0) - softmax u j)

/-- Finite-alphabet KL divergence `D_KL(p ‖ q) = ∑ i, p_i * log(p_i / q_i)`. -/
noncomputable def klDiv {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, p i * Real.log (p i / q i)

/-- Uniform Reverse-KL barrier `D_KL(Unif ‖ σ(u)) = LSE(u) - (1/d) ∑ u_i - log d`. -/
noncomputable def uniformKL {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  lse u - (1 / (d : ℝ)) * (∑ i : Fin d, u i) - Real.log (d : ℝ)

/-- Left permutation action `(Π_π z)_i = z_{π⁻¹(i)}` on `Fin d → ℝ`. -/
def permAction {d : ℕ} (π : Fin d ≃ Fin d) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i => z (π.symm i)

private lemma coordLine_self {d : ℕ} (u : Fin d → ℝ) (k : Fin d) :
    coordLine u k (u k) = u := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [coordLine]
  · simp [coordLine, hi]

private lemma coordLine_coordLine {d : ℕ} (u : Fin d → ℝ) (k : Fin d) (s r : ℝ) :
    coordLine (coordLine u k s) k r = coordLine u k r := by
  funext i
  by_cases hi : i = k <;> simp [coordLine, hi]

private lemma sum_fin_two (f : Fin 2 → ℝ) : (∑ i : Fin 2, f i) = f 0 + f 1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin 2))]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by
    ext x
    fin_cases x <;> simp
  rw [herase, Finset.sum_singleton]

private lemma sum_lt_sum_of_le_of_lt {d : ℕ} {f g : Fin d → ℝ}
    (hle : ∀ i, f i ≤ g i) (k : Fin d) (hlt : f k < g k) :
    (∑ i : Fin d, f i) < ∑ i : Fin d, g i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ k)]
  have hrest : ∑ i ∈ Finset.univ.erase k, f i ≤ ∑ i ∈ Finset.univ.erase k, g i :=
    Finset.sum_le_sum fun i _ => hle i
  linarith [hlt, hrest]

private lemma add_one_lt_exp_of_ne_zero {x : ℝ} (hx : x ≠ 0) : x + 1 < Real.exp x := by
  have hne1 : Real.exp x ≠ 1 := by
    intro h
    have hlog := congrArg Real.log h
    rw [Real.log_exp, Real.log_one] at hlog
    exact hx hlog
  have hlt := Real.log_lt_sub_one_of_pos (Real.exp_pos x) hne1
  rw [Real.log_exp] at hlt
  linarith

private lemma exp_sub_eq (a b : ℝ) : Real.exp (a - b) = Real.exp a / Real.exp b := by
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]

private lemma sum_exp_pos {d : ℕ} (hd : 0 < d) (u : Fin d → ℝ) :
    0 < ∑ i : Fin d, Real.exp (u i) := by
  let i0 : Fin d := ⟨0, hd⟩
  have h0 : 0 < Real.exp (u i0) := Real.exp_pos (u i0)
  have hle : Real.exp (u i0) ≤ ∑ i : Fin d, Real.exp (u i) :=
    Finset.single_le_sum (fun i _ => (Real.exp_pos (u i)).le) (Finset.mem_univ i0)
  linarith [h0, hle]

private lemma softmax_pos {d : ℕ} (hd : 0 < d) (u : Fin d → ℝ) (i : Fin d) :
    0 < softmax u i :=
  div_pos (Real.exp_pos (u i)) (sum_exp_pos hd u)

private lemma softmax_sum_one {d : ℕ} (hd : 0 < d) (u : Fin d → ℝ) :
    (∑ i : Fin d, softmax u i) = 1 := by
  unfold softmax
  have hZ : (∑ i : Fin d, Real.exp (u i)) ≠ 0 := (sum_exp_pos hd u).ne'
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hZ

private lemma log_softmax {d : ℕ} (hd : 0 < d) (u : Fin d → ℝ) (i : Fin d) :
    Real.log (softmax u i) = u i - lse u := by
  unfold softmax lse
  rw [Real.log_div (Real.exp_pos (u i)).ne' (sum_exp_pos hd u).ne', Real.log_exp]

private lemma normSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ normSq u :=
  Finset.sum_nonneg fun i _ => sq_nonneg (u i)

private lemma sq_eq_zero_real {x : ℝ} (hx : x ^ 2 = 0) : x = 0 := by
  have hx' : x * x = 0 := by rwa [sq] at hx
  exact mul_self_eq_zero.mp hx'

private lemma sum_sq_le_sq_sum {α : Type*} (F : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ F, 0 ≤ f i) :
    (∑ i ∈ F, (f i) ^ 2) ≤ (∑ i ∈ F, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (F : Finset α) (f : α → ℝ) :
    (∑ i ∈ F, f i) ^ 2 ≤ (F.card : ℝ) * ∑ i ∈ F, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ F, ∑ j ∈ F, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp :
      (∑ i ∈ F, ∑ j ∈ F, (f i - f j) ^ 2) =
        2 * (F.card : ℝ) * (∑ i ∈ F, (f i) ^ 2) - 2 * (∑ i ∈ F, f i) ^ 2 := by
    have hinner : ∀ i ∈ F,
        (∑ j ∈ F, (f i - f j) ^ 2) =
          (F.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ F, f j) + ∑ j ∈ F, (f j) ^ 2 := by
      intro i _
      have hterm : ∀ j ∈ F, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
      have hmid : (∑ j ∈ F, 2 * f i * f j) = 2 * f i * ∑ j ∈ F, f j := by
        rw [← Finset.mul_sum]
      rw [hmid]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid2 : (∑ i ∈ F, 2 * f i * ∑ j ∈ F, f j) = 2 * (∑ i ∈ F, f i) ^ 2 := by
      have h1 : (∑ i ∈ F, 2 * f i * ∑ j ∈ F, f j) =
          (∑ i ∈ F, 2 * f i) * ∑ j ∈ F, f j := by
        rw [← Finset.sum_mul]
      rw [h1, ← Finset.mul_sum]
      ring
    rw [hmid2]
    ring
  linarith [hnn, hexp]

private lemma smoothCE_eq_shiftedNLL {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 < ε) (hε1 : ε < 1)
    {t q : Fin d → ℝ} (ht : IsSimplex t) (hq : ∀ i, 0 ≤ q i) :
    smoothCE ε t q = -Real.log (1 - ε) + shiftedNLL (ε / ((d : ℝ) * (1 - ε))) t q := by
  set α : ℝ := ε / ((d : ℝ) * (1 - ε))
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1ε : 0 < 1 - ε := by linarith [hε1]
  have hα : 0 < α := div_pos hε0 (mul_pos hdR h1ε)
  have hlog_eq : ∀ i : Fin d,
      Real.log (smoothProb ε q i) = Real.log (1 - ε) + Real.log (q i + α) := by
    intro i
    have hqi : 0 < q i + α := by linarith [hq i, hα]
    have hprob : smoothProb ε q i = (1 - ε) * (q i + α) := by
      unfold smoothProb
      dsimp [α]
      field_simp [h1ε.ne', hdR.ne']
    rw [hprob, Real.log_mul h1ε.ne' hqi.ne']
  unfold smoothCE shiftedNLL
  have hsum : (∑ i : Fin d, t i * Real.log (smoothProb ε q i)) =
      Real.log (1 - ε) + ∑ i : Fin d, t i * Real.log (q i + α) := by
    have hterm : ∀ i : Fin d,
        t i * Real.log (smoothProb ε q i) =
          t i * Real.log (1 - ε) + t i * Real.log (q i + α) := by
      intro i
      rw [hlog_eq i, mul_add]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul, ht.2,
        one_mul]
  rw [hsum]
  ring

private lemma exists_pos_of_isSimplex {d : ℕ} {p : Fin d → ℝ} (hp : IsSimplex p) :
    ∃ i : Fin d, 0 < p i := by
  by_contra hnone
  have hall0 : ∀ i : Fin d, p i = 0 := by
    intro i
    have hle : p i ≤ 0 := by
      by_contra hgt
      exact hnone ⟨i, lt_of_not_ge hgt⟩
    linarith [hp.1 i, hle]
  have hsum0 : (∑ i : Fin d, p i) = 0 := by
    simp [hall0]
  linarith [hp.2, hsum0]

private lemma exists_sign_finset {d : ℕ} (t : Fin d → ℝ) (S : Finset (Fin d))
    (hS_pos : ∀ i ∈ S, 0 < t i) :
    ∃ F : Finset (Fin d → ℝ),
      (∀ u, u ∈ F ↔ (∀ i ∈ S, (u i) ^ 2 = t i) ∧ (∀ i, i ∉ S → u i = 0)) ∧
      F.card = 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{0}, ?_, ?_⟩
    · intro u
      constructor
      · intro hu
        have hu0 : u = 0 := Finset.mem_singleton.mp hu
        subst hu0
        exact ⟨fun _ hi => by simp at hi, fun _ _ => rfl⟩
      · rintro ⟨_, hzero⟩
        rw [Finset.mem_singleton]
        funext i
        exact hzero i (by simp)
    · simp
  | insert a s ha ih =>
    have hs_pos : ∀ i ∈ s, 0 < t i := fun i hi => hS_pos i (Finset.mem_insert_of_mem hi)
    have ha_pos : 0 < t a := hS_pos a (Finset.mem_insert_self a s)
    obtain ⟨F, hF_mem, hF_card⟩ := ih hs_pos
    let r : ℝ := Real.sqrt (t a)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ha_pos
    have hr_sq : r ^ 2 = t a := Real.sq_sqrt ha_pos.le
    let fPos : (Fin d → ℝ) → (Fin d → ℝ) := fun u => coordLine u a r
    let fNeg : (Fin d → ℝ) → (Fin d → ℝ) := fun u => coordLine u a (-r)
    have hInjPos : Set.InjOn fPos (F : Set (Fin d → ℝ)) := by
      intro u hu v hv heq
      have hua : u a = 0 := (hF_mem u).mp hu |>.2 a ha
      have hva : v a = 0 := (hF_mem v).mp hv |>.2 a ha
      funext i
      by_cases hi : i = a
      · subst hi; rw [hua, hva]
      · have hci := congrFun heq i
        simpa [fPos, coordLine, hi] using hci
    have hInjNeg : Set.InjOn fNeg (F : Set (Fin d → ℝ)) := by
      intro u hu v hv heq
      have hua : u a = 0 := (hF_mem u).mp hu |>.2 a ha
      have hva : v a = 0 := (hF_mem v).mp hv |>.2 a ha
      funext i
      by_cases hi : i = a
      · subst hi; rw [hua, hva]
      · have hci := congrFun heq i
        simpa [fNeg, coordLine, hi] using hci
    have hDisj : Disjoint (F.image fPos) (F.image fNeg) := by
      rw [Finset.disjoint_left]
      intro w hwPos hwNeg
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hwPos
      obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp hwNeg
      have hca := congrFun hEq a
      simp [fPos, fNeg, coordLine] at hca
      linarith [hr_pos, hca]
    refine ⟨F.image fPos ∪ F.image fNeg, ?_, ?_⟩
    · intro w
      constructor
      · intro hw
        rcases Finset.mem_union.mp hw with hwP | hwN
        · obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hwP
          obtain ⟨huS, huZ⟩ := (hF_mem u).mp huF
          refine ⟨?_, ?_⟩
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | his
            · simp [fPos, coordLine, hr_sq]
            · have hia : i ≠ a := fun h => ha (h ▸ his)
              simp [fPos, coordLine, hia, huS i his]
          · intro i hi
            have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
            have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
            simp [fPos, coordLine, hia, huZ i his]
        · obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hwN
          obtain ⟨huS, huZ⟩ := (hF_mem u).mp huF
          refine ⟨?_, ?_⟩
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | his
            · simp [fNeg, coordLine, hr_sq]
            · have hia : i ≠ a := fun h => ha (h ▸ his)
              simp [fNeg, coordLine, hia, huS i his]
          · intro i hi
            have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
            have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
            simp [fNeg, coordLine, hia, huZ i his]
      · rintro ⟨hwS, hwZ⟩
        let u : Fin d → ℝ := coordLine w a 0
        have huF : u ∈ F := by
          rw [hF_mem]
          refine ⟨?_, ?_⟩
          · intro i his
            have hia : i ≠ a := fun h => ha (h ▸ his)
            simp [u, coordLine, hia, hwS i (Finset.mem_insert_of_mem his)]
          · intro i his
            by_cases hia : i = a
            · subst hia; simp [u, coordLine]
            · have hins : i ∉ insert a s := by
                intro h
                rcases Finset.mem_insert.mp h with rfl | hs'
                · exact hia rfl
                · exact his hs'
              simp [u, coordLine, hia, hwZ i hins]
        have hwa_sq : (w a) ^ 2 = r ^ 2 := by
          rw [hr_sq]
          exact hwS a (Finset.mem_insert_self a s)
        have hwa_cases : w a = r ∨ w a = -r := by
          have hfac : (w a - r) * (w a + r) = 0 := by
            have : (w a - r) * (w a + r) = (w a) ^ 2 - r ^ 2 := by ring
            linarith [this, hwa_sq]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rcases hwa_cases with hpos | hneg
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, huF, ?_⟩)
          funext i
          by_cases hia : i = a
          · subst hia; simp [fPos, coordLine, hpos]
          · simp [fPos, u, coordLine, hia]
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, huF, ?_⟩)
          funext i
          by_cases hia : i = a
          · subst hia; simp [fNeg, coordLine, hneg]
          · simp [fNeg, u, coordLine, hia]
    · have hcard : (insert a s).card = s.card + 1 := by simp [ha]
      rw [Finset.card_union_of_disjoint hDisj,
          Finset.card_image_of_injOn hInjPos,
          Finset.card_image_of_injOn hInjNeg,
          hF_card, hcard, pow_succ]
      ring

/-! ## Section 1: Spherical-Square Fibers, KKT Smoothed Optimum, & Midpoint Non-Convexity -/

/-- **Theorem 1 (`sqSimplex_mem_simplex`)**:
For every nonzero `u : Fin d → ℝ`, `sqSimplex u` lies in the probability simplex `Δ^{d-1}`
and satisfies `sqSimplex u j ≤ 1` for every coordinate `j`. -/
theorem sqSimplex_mem_simplex {d : ℕ} (u : Fin d → ℝ) (hu : 0 < normSq u) :
    IsSimplex (sqSimplex u) ∧ ∀ j : Fin d, sqSimplex u j ≤ 1 := by
  have hnn : ∀ j : Fin d, 0 ≤ sqSimplex u j :=
    fun j => div_nonneg (sq_nonneg (u j)) hu.le
  have hsum : (∑ j : Fin d, sqSimplex u j) = 1 := by
    unfold sqSimplex
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hu.ne'
  refine ⟨⟨hnn, hsum⟩, fun j => ?_⟩
  have hle : sqSimplex u j ≤ ∑ i : Fin d, sqSimplex u i :=
    Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)
  linarith [hle, hsum]

/-- **Theorem 2 (`sqSimplex_sign_scale_invariant`)**:
`sqSimplex` is invariant under arbitrary nonzero radial rescaling `c ≠ 0` and
arbitrary coordinatewise sign flips `s_i ∈ {-1, +1}`. -/
theorem sqSimplex_sign_scale_invariant {d : ℕ} (u s : Fin d → ℝ) (c : ℝ)
    (hc : c ≠ 0) (hs : ∀ i : Fin d, (s i) ^ 2 = 1) :
    sqSimplex (fun i => c * s i * u i) = sqSimplex u := by
  funext j
  unfold sqSimplex normSq
  have hnum : (c * s j * u j) ^ 2 = c ^ 2 * (u j) ^ 2 := by
    calc (c * s j * u j) ^ 2 = c ^ 2 * (s j) ^ 2 * (u j) ^ 2 := by ring
      _ = c ^ 2 * 1 * (u j) ^ 2 := by rw [hs j]
      _ = c ^ 2 * (u j) ^ 2 := by ring
  have hden : (∑ i : Fin d, (c * s i * u i) ^ 2) = c ^ 2 * ∑ i : Fin d, (u i) ^ 2 := by
    have hterm : ∀ i : Fin d, (c * s i * u i) ^ 2 = c ^ 2 * (u i) ^ 2 := by
      intro i
      calc (c * s i * u i) ^ 2 = c ^ 2 * (s i) ^ 2 * (u i) ^ 2 := by ring
        _ = c ^ 2 * 1 * (u i) ^ 2 := by rw [hs i]
        _ = c ^ 2 * (u i) ^ 2 := by ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
  rw [hnum, hden]
  by_cases hsum : (∑ i : Fin d, (u i) ^ 2) = 0
  · simp [hsum]
  · field_simp [hc, hsum]

/-- **Theorem 3 (`sqSimplex_fiber_equiv_signs`)**:
For any target `t ∈ Δ^{d-1}`, the unit-sphere fiber `{u : ‖u‖₂² = 1 ∧ sqSimplex u = t}`
is in exact bijection with sign assignments `{i : Fin d // 0 < t i} → Bool`. -/
theorem sqSimplex_fiber_equiv_signs {d : ℕ} (t : Fin d → ℝ) (ht : IsSimplex t) :
    Nonempty
      ({u : Fin d → ℝ // normSq u = 1 ∧ sqSimplex u = t} ≃
        ({i : Fin d // 0 < t i} → Bool)) := by
  classical
  refine ⟨{
    toFun := fun u ⟨i, _⟩ => decide (u.1 i < 0)
    invFun := fun σ =>
      ⟨fun i => if h : 0 < t i then (if σ ⟨i, h⟩ then -Real.sqrt (t i) else Real.sqrt (t i)) else 0,
       by
         have hsq : ∀ i : Fin d,
             (if h : 0 < t i then (if σ ⟨i, h⟩ then -Real.sqrt (t i) else Real.sqrt (t i)) else 0) ^ 2 = t i := by
           intro i
           by_cases hi : 0 < t i
           · rw [dite_eq_left hi]
             cases σ ⟨i, hi⟩
             · rw [ite_eq_right (fun h => Bool.noConfusion h)]
               exact Real.sq_sqrt hi.le
             · rw [ite_eq_left rfl, neg_sq]
               exact Real.sq_sqrt hi.le
           · have ht0 : t i = 0 := by linarith [ht.1 i]
             rw [dite_eq_right hi, ht0]
             norm_num
         have hnorm :
             normSq (fun i => if h : 0 < t i then (if σ ⟨i, h⟩ then -Real.sqrt (t i) else Real.sqrt (t i)) else 0) = 1 := by
           unfold normSq
           rw [Finset.sum_congr rfl fun i _ => hsq i, ht.2]
         refine ⟨hnorm, ?_⟩
         funext j
         unfold sqSimplex
         rw [hnorm, div_one, hsq j]⟩
    left_inv := by
      rintro ⟨u, hu1, hut⟩
      apply Subtype.ext
      funext i
      have husq : (u i) ^ 2 = t i := by
        have hi := congrFun hut i
        unfold sqSimplex at hi
        rw [hu1, div_one] at hi
        exact hi
      dsimp
      by_cases hi : 0 < t i
      · rw [dite_eq_left hi]
        have hr_pos : 0 < Real.sqrt (t i) := Real.sqrt_pos.mpr hi
        have hr_sq : (Real.sqrt (t i)) ^ 2 = t i := Real.sq_sqrt hi.le
        have hfac : (u i + Real.sqrt (t i)) * (u i - Real.sqrt (t i)) = 0 := by
          have : (u i + Real.sqrt (t i)) * (u i - Real.sqrt (t i)) =
              (u i) ^ 2 - (Real.sqrt (t i)) ^ 2 := by ring
          linarith [this, husq, hr_sq]
        by_cases hneg : u i < 0
        · rw [ite_eq_left (decide_eq_true hneg)]
          rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith [hr_pos, hneg]
        · rw [ite_eq_right (by rw [decide_eq_false hneg]; exact fun h => Bool.noConfusion h)]
          rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith [hr_pos, hneg]
      · rw [dite_eq_right hi]
        have ht0 : t i = 0 := by linarith [ht.1 i]
        have h0 : (u i) ^ 2 = 0 := by linarith [husq, ht0]
        exact (sq_eq_zero_real h0).symm
    right_inv := by
      intro σ
      funext ⟨i, hi⟩
      have hr_pos : 0 < Real.sqrt (t i) := Real.sqrt_pos.mpr hi
      cases hσ : σ ⟨i, hi⟩
      · refine decide_eq_false ?_
        have hval :
            (if h : 0 < t i then (if σ ⟨i, h⟩ then -Real.sqrt (t i) else Real.sqrt (t i)) else 0) =
              Real.sqrt (t i) := by
          rw [dite_eq_left hi, hσ, ite_eq_right (fun h => Bool.noConfusion h)]
        change ¬ ((if h : 0 < t i then (if σ ⟨i, h⟩ then -Real.sqrt (t i) else Real.sqrt (t i)) else 0) < 0)
        rw [hval]
        exact not_lt.mpr hr_pos.le
      · refine decide_eq_true ?_
        have hval :
            (if h : 0 < t i then (if σ ⟨i, h⟩ then -Real.sqrt (t i) else Real.sqrt (t i)) else 0) =
              -Real.sqrt (t i) := by
          rw [dite_eq_left hi, hσ, ite_eq_left rfl]
        change (if h : 0 < t i then (if σ ⟨i, h⟩ then -Real.sqrt (t i) else Real.sqrt (t i)) else 0) < 0
        rw [hval]
        linarith [hr_pos]
  }⟩

/-- **Theorem 4 (`sqSimplex_fiber_card`)**:
For any target `t ∈ Δ^{d-1}` with positive support `S`, the unit-sphere fiber of `t`
under `sqSimplex` is a finite set of exact cardinality `2 ^ S.card`. -/
theorem sqSimplex_fiber_card {d : ℕ} (t : Fin d → ℝ) (ht : IsSimplex t)
    (S : Finset (Fin d)) (hS : ∀ i : Fin d, i ∈ S ↔ 0 < t i) :
    ∃ fiber : Finset (Fin d → ℝ),
      (∀ u : Fin d → ℝ, u ∈ fiber ↔ normSq u = 1 ∧ sqSimplex u = t) ∧
      fiber.card = 2 ^ S.card := by
  obtain ⟨F, hF_mem, hF_card⟩ := exists_sign_finset t S (fun i hi => (hS i).mp hi)
  refine ⟨F, fun u => ?_, hF_card⟩
  rw [hF_mem]
  constructor
  · rintro ⟨hSq, hZero⟩
    have hsq_all : ∀ i : Fin d, (u i) ^ 2 = t i := by
      intro i
      by_cases hi : i ∈ S
      · exact hSq i hi
      · have ht0 : t i = 0 := by
          have hnot : ¬ 0 < t i := mt (hS i).mpr hi
          linarith [ht.1 i, hnot]
        rw [hZero i hi, ht0]
        norm_num
    have hnorm : normSq u = 1 := by
      unfold normSq
      rw [Finset.sum_congr rfl fun i _ => hsq_all i, ht.2]
    refine ⟨hnorm, ?_⟩
    funext j
    unfold sqSimplex
    rw [hnorm, div_one, hsq_all j]
  · rintro ⟨hu1, hut⟩
    have hsq_all : ∀ i : Fin d, (u i) ^ 2 = t i := by
      intro i
      have hi := congrFun hut i
      unfold sqSimplex at hi
      rw [hu1, div_one] at hi
      exact hi
    refine ⟨fun i _ => hsq_all i, fun i hi => ?_⟩
    have ht0 : t i = 0 := by
      have hnot : ¬ 0 < t i := mt (hS i).mpr hi
      linarith [ht.1 i, hnot]
    have h0 : (u i) ^ 2 = 0 := by rw [hsq_all i, ht0]
    exact sq_eq_zero_real h0

/-- **Theorem 5 (`smoothCE_min_iff_threshold`)**:
For `α > 0` and target `t ∈ Δ^{d-1}`, a simplex point `q ∈ Δ^{d-1}` globally minimizes
the prediction-smoothed negative log-likelihood `F_α(q) = -∑ t_i log(q_i + α)` over `Δ^{d-1}`
if and only if `q` satisfies the exact KKT water-filling threshold rule
`∃ c > 0, ∀ i, q_i = max (t_i / c - α) 0`. -/
theorem smoothCE_min_iff_threshold {d : ℕ} {α : ℝ} (hα : 0 < α)
    (t q : Fin d → ℝ) (ht : IsSimplex t) (hq : IsSimplex q) :
    (∀ r : Fin d → ℝ, IsSimplex r → shiftedNLL α t q ≤ shiftedNLL α t r) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i : Fin d, q i = max (t i / c - α) 0 := by
  constructor
  · intro hmin
    have hpair : ∀ a b : Fin d, 0 < q b → t a / (q a + α) ≤ t b / (q b + α) := by
      intro a b hqb
      by_cases hab : a = b
      · subst hab; exact le_rfl
      · by_contra hlt
        have hgt : t b / (q b + α) < t a / (q a + α) := lt_of_not_ge hlt
        have hqa_pos : 0 < q a + α := by linarith [hq.1 a, hα]
        have hqb_pos : 0 < q b + α := by linarith [hq.1 b, hα]
        have hcross : t b * (q a + α) < t a * (q b + α) :=
          (div_lt_div_iff₀ hqb_pos hqa_pos).mp hgt
        set δ : ℝ := t a * (q b + α) - t b * (q a + α)
        have hδ : 0 < δ := by linarith [hcross]
        have hden_pos : 0 < 2 * (t a + t b + 1) := by linarith [ht.1 a, ht.1 b]
        set θ : ℝ := min (q b) (δ / (2 * (t a + t b + 1)))
        have hθ_pos : 0 < θ := lt_min hqb (div_pos hδ hden_pos)
        have hθ_le_qb : θ ≤ q b := min_le_left _ _
        have hθ_le_δ : θ ≤ δ / (2 * (t a + t b + 1)) := min_le_right _ _
        let r : Fin d → ℝ :=
          fun i => q i + (if i = a then θ else 0) - (if i = b then θ else 0)
        have hr_simp : IsSimplex r := by
          refine ⟨fun i => ?_, ?_⟩
          · dsimp [r]
            by_cases hia : i = a
            · subst hia
              rw [ite_eq_left rfl, ite_eq_right hab, sub_zero]
              linarith [hq.1 i, hθ_pos]
            · by_cases hib : i = b
              · subst hib
                rw [ite_eq_right hia, ite_eq_left rfl, add_zero]
                linarith [hθ_le_qb]
              · rw [ite_eq_right hia, ite_eq_right hib, add_zero, sub_zero]
                exact hq.1 i
          · simp only [r, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have h1 : (∑ i : Fin d, if i = a then θ else 0) = θ := by
              rw [Finset.sum_eq_single a (fun i _ hia => by simp [hia]) (fun h => absurd (Finset.mem_univ a) h)]
              simp
            have h2 : (∑ i : Fin d, if i = b then θ else 0) = θ := by
              rw [Finset.sum_eq_single b (fun i _ hib => by simp [hib]) (fun h => absurd (Finset.mem_univ b) h)]
              simp
            rw [hq.2, h1, h2]
            ring
        have hrb_pos : 0 < q b - θ + α := by linarith [hθ_le_qb, hα]
        have hra_pos : 0 < q a + θ + α := by linarith [hq.1 a, hθ_pos, hα]
        have hlog_a : θ / (q a + θ + α) ≤ Real.log (q a + θ + α) - Real.log (q a + α) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hqa_pos hra_pos)
          rw [Real.log_div hqa_pos.ne' hra_pos.ne'] at h1
          have hrew : (q a + α) / (q a + θ + α) - 1 = -(θ / (q a + θ + α)) := by
            field_simp [hra_pos.ne']; ring
          linarith
        have hlog_b : -(θ / (q b - θ + α)) ≤ Real.log (q b - θ + α) - Real.log (q b + α) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hqb_pos hrb_pos)
          rw [Real.log_div hqb_pos.ne' hrb_pos.ne'] at h1
          have hrew : (q b + α) / (q b - θ + α) - 1 = θ / (q b - θ + α) := by
            field_simp [hrb_pos.ne']; ring
          linarith
        have hdiff_eq :
            shiftedNLL α t q - shiftedNLL α t r =
              t a * (Real.log (q a + θ + α) - Real.log (q a + α)) +
              t b * (Real.log (q b - θ + α) - Real.log (q b + α)) := by
          unfold shiftedNLL
          have hsub :
              (∑ i : Fin d, t i * Real.log (r i + α)) -
                (∑ i : Fin d, t i * Real.log (q i + α)) =
                ∑ i : Fin d, t i * (Real.log (r i + α) - Real.log (q i + α)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hsplit :
              (∑ i : Fin d, t i * (Real.log (r i + α) - Real.log (q i + α))) =
                t a * (Real.log (q a + θ + α) - Real.log (q a + α)) +
                t b * (Real.log (q b - θ + α) - Real.log (q b + α)) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
            have hb_mem : b ∈ Finset.univ.erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
            rw [← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem]
            have hrest0 :
                (∑ i ∈ (Finset.univ.erase a).erase b,
                  t i * (Real.log (r i + α) - Real.log (q i + α))) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hib : i ≠ b := (Finset.mem_erase.mp hi).1
              have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp [r, hia, hib]
            have hra : r a + α = q a + θ + α := by simp [r, hab]
            have hrb : r b + α = q b - θ + α := by simp [r, Ne.symm hab]
            rw [hrest0, add_zero, hra, hrb]
          linarith [hsub, hsplit]
        have hstep_pos : 0 < t a / (q a + θ + α) - t b / (q b - θ + α) := by
          have hnum : 0 < t a * (q b - θ + α) - t b * (q a + θ + α) := by
            have hθmul : θ * (2 * (t a + t b + 1)) ≤ δ :=
              (le_div_iff₀ hden_pos).mp hθ_le_δ
            have hθextra : 0 < θ * (t a + t b + 2) :=
              mul_pos hθ_pos (by linarith [ht.1 a, ht.1 b])
            have hrew_num : t a * (q b - θ + α) - t b * (q a + θ + α) = δ - θ * (t a + t b) := by
              dsimp [δ]; ring
            linarith [hθmul, hθextra, hrew_num]
          have hrew :
              t a / (q a + θ + α) - t b / (q b - θ + α) =
                (t a * (q b - θ + α) - t b * (q a + θ + α)) /
                  ((q a + θ + α) * (q b - θ + α)) := by
            field_simp [hra_pos.ne', hrb_pos.ne']
          rw [hrew]
          exact div_pos hnum (mul_pos hra_pos hrb_pos)
        have hcomb :
            θ * (t a / (q a + θ + α) - t b / (q b - θ + α)) ≤
              shiftedNLL α t q - shiftedNLL α t r := by
          rw [hdiff_eq]
          have h1 := mul_le_mul_of_nonneg_left hlog_a (ht.1 a)
          have h2 := mul_le_mul_of_nonneg_left hlog_b (ht.1 b)
          have hrew :
              θ * (t a / (q a + θ + α) - t b / (q b - θ + α)) =
                t a * (θ / (q a + θ + α)) + t b * (-(θ / (q b - θ + α))) := by
            ring
          linarith [h1, h2, hrew]
        have hstrict : shiftedNLL α t r < shiftedNLL α t q := by
          have hprod := mul_pos hθ_pos hstep_pos
          linarith [hprod, hcomb]
        linarith [hmin r hr_simp, hstrict]
    obtain ⟨b0, hb0⟩ := exists_pos_of_isSimplex hq
    set c : ℝ := t b0 / (q b0 + α)
    obtain ⟨a0, ha0⟩ := exists_pos_of_isSimplex ht
    have hc_pos : 0 < c := by
      have hle := hpair a0 b0 hb0
      have hpos0 : 0 < t a0 / (q a0 + α) := div_pos ha0 (by linarith [hq.1 a0, hα])
      linarith [hle, hpos0]
    refine ⟨c, hc_pos, fun i => ?_⟩
    by_cases hqi : 0 < q i
    · have h1 := hpair i b0 hb0
      have h2 := hpair b0 i hqi
      have heq : t i / (q i + α) = c := le_antisymm h1 h2
      have hqi_pos : 0 < q i + α := by linarith [hqi, hα]
      have hsolve : t i / c - α = q i := by
        have hmul : t i = c * (q i + α) := (div_eq_iff hqi_pos.ne').mp heq
        rw [hmul]
        field_simp [hc_pos.ne']
        ring
      rw [hsolve, max_eq_left hqi.le]
    · have hqi0 : q i = 0 := by linarith [hq.1 i]
      have hle : t i / α ≤ c := by
        have h1 := hpair i b0 hb0
        simpa [hqi0] using h1
      have hnonpos : t i / c - α ≤ 0 := by
        have hmul : t i ≤ c * α := (div_le_iff₀ hα).mp hle
        have hdiv : t i / c ≤ α := (div_le_iff₀ hc_pos).mpr (by linarith [hmul])
        linarith [hdiv]
      rw [hqi0, max_eq_right hnonpos]
  · rintro ⟨c, hc_pos, hq_eq⟩ r hr
    have hterm : ∀ i : Fin d,
        t i * (Real.log (r i + α) - Real.log (q i + α)) ≤ c * (r i - q i) := by
      intro i
      have hqi_pos : 0 < q i + α := by linarith [hq.1 i, hα]
      have hri_pos : 0 < r i + α := by linarith [hr.1 i, hα]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hri_pos hqi_pos)
      rw [Real.log_div hri_pos.ne' hqi_pos.ne'] at hlog
      have hrew : (r i + α) / (q i + α) - 1 = (r i - q i) / (q i + α) := by
        field_simp [hqi_pos.ne']; ring
      rw [hrew] at hlog
      have hmul : t i * (Real.log (r i + α) - Real.log (q i + α)) ≤
          (t i / (q i + α)) * (r i - q i) := by
        have h1 := mul_le_mul_of_nonneg_left hlog (ht.1 i)
        have h2 : t i * ((r i - q i) / (q i + α)) = (t i / (q i + α)) * (r i - q i) := by ring
        linarith [h1, h2]
      have hbound : (t i / (q i + α)) * (r i - q i) ≤ c * (r i - q i) := by
        by_cases hpos : 0 < t i / c - α
        · have hqi_val : q i = t i / c - α := by
            rw [hq_eq i, max_eq_left hpos.le]
          have hratio : t i / (q i + α) = c := by
            rw [hqi_val]
            have hadd : t i / c - α + α = t i / c := by ring
            rw [hadd]
            have hti_pos : 0 < t i := by
              have hlt1 : α < t i / c := by linarith
              have hlt2 : α * c < t i := (lt_div_iff₀ hc_pos).mp hlt1
              have hαc : 0 < α * c := mul_pos hα hc_pos
              linarith [hlt2, hαc]
            field_simp [hc_pos.ne', hti_pos.ne']
          rw [hratio]
        · have hqi0 : q i = 0 := by
            rw [hq_eq i, max_eq_right (le_of_not_gt hpos)]
          have hratio_le : t i / (q i + α) ≤ c := by
            rw [hqi0, zero_add, div_le_iff₀ hα]
            have h1 : t i / c ≤ α := by linarith
            have h2 : t i ≤ α * c := (div_le_iff₀ hc_pos).mp h1
            linarith [h2]
          have hri_nn : 0 ≤ r i - q i := by rw [hqi0, sub_zero]; exact hr.1 i
          exact mul_le_mul_of_nonneg_right hratio_le hri_nn
      linarith [hmul, hbound]
    have hsum : (∑ i : Fin d, t i * (Real.log (r i + α) - Real.log (q i + α))) ≤
        ∑ i : Fin d, c * (r i - q i) :=
      Finset.sum_le_sum fun i _ => hterm i
    have hlhs :
        (∑ i : Fin d, t i * (Real.log (r i + α) - Real.log (q i + α))) =
          shiftedNLL α t q - shiftedNLL α t r := by
      unfold shiftedNLL
      have hsub : (∑ i : Fin d, t i * (Real.log (r i + α) - Real.log (q i + α))) =
          (∑ i : Fin d, t i * Real.log (r i + α)) - ∑ i : Fin d, t i * Real.log (q i + α) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith [hsub]
    have hrhs : (∑ i : Fin d, c * (r i - q i)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hr.2, hq.2, sub_self, mul_zero]
    linarith [hsum, hlhs, hrhs]

/-- **Theorem 6 (`smoothCE_self_min_iff`)**:
`q = t` globally minimizes prediction-smoothed cross-entropy `F_α` over `Δ^{d-1}` if and only
if `t` is uniform on its positive support (`∀ i j, 0 < t i → 0 < t j → t i = t j`). -/
theorem smoothCE_self_min_iff {d : ℕ} {α : ℝ} (hα : 0 < α)
    (t : Fin d → ℝ) (ht : IsSimplex t) :
    (∀ r : Fin d → ℝ, IsSimplex r → shiftedNLL α t t ≤ shiftedNLL α t r) ↔
      (∀ i j : Fin d, 0 < t i → 0 < t j → t i = t j) := by
  rw [smoothCE_min_iff_threshold hα t t ht ht]
  constructor
  · rintro ⟨c, hc_pos, hq⟩ i j hti htj
    have hi : t i = t i / c - α := by
      have h1 := hq i
      by_cases hpos : 0 ≤ t i / c - α
      · rwa [max_eq_left hpos] at h1
      · rw [max_eq_right (le_of_not_ge hpos)] at h1
        linarith
    have hj : t j = t j / c - α := by
      have h1 := hq j
      by_cases hpos : 0 ≤ t j / c - α
      · rwa [max_eq_left hpos] at h1
      · rw [max_eq_right (le_of_not_ge hpos)] at h1
        linarith
    have hci : c * (t i + α) = t i := by
      have h1 : t i + α = t i / c := by linarith [hi]
      have hmul := congrArg (fun x => c * x) h1
      rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
      exact hmul
    have hcj : c * (t j + α) = t j := by
      have h1 : t j + α = t j / c := by linarith [hj]
      have hmul := congrArg (fun x => c * x) h1
      rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
      exact hmul
    have hprod : t i * (t j + α) = t j * (t i + α) := by
      calc t i * (t j + α) = (c * (t i + α)) * (t j + α) := by rw [hci]
        _ = (c * (t j + α)) * (t i + α) := by ring
        _ = t j * (t i + α) := by rw [hcj]
    have hα_eq : α * (t i - t j) = 0 := by linarith [hprod]
    have hsub0 : t i - t j = 0 := (mul_eq_zero.mp hα_eq).resolve_left hα.ne'
    linarith [hsub0]
  · intro hunif
    obtain ⟨i0, hi0⟩ := exists_pos_of_isSimplex ht
    set c : ℝ := t i0 / (t i0 + α)
    have hc_pos : 0 < c := div_pos hi0 (by linarith [hi0, hα])
    refine ⟨c, hc_pos, fun i => ?_⟩
    by_cases hti : 0 < t i
    · have heq : t i = t i0 := hunif i i0 hti hi0
      have hval : t i / c - α = t i := by
        rw [heq]
        dsimp [c]
        have hden : t i0 + α ≠ 0 := by linarith [hi0, hα]
        field_simp [hi0.ne', hden]
        ring
      rw [hval, max_eq_left hti.le]
    · have ht0 : t i = 0 := by linarith [ht.1 i]
      rw [ht0, zero_div, zero_sub, max_eq_right (by linarith [hα])]

/-- **Theorem 7 (`sqCE_midpoint_gap`)**:
For any `d ≥ 2` (`a ≠ b`), `0 < ε < 1`, two-mode uniform target `t = ½(e_a + e_b)`, and
opposite-sign global minimizers `u₁ = e_a + e_b`, `u₂ = e_a - e_b` with midpoint `u_mid = e_a`:
1. `u₁, u₂` incur `0` squared error while `u_mid` incurs squared error `1 / 2`;
2. `sqCE ε t u_mid` strictly exceeds `(sqCE ε t u₁ + sqCE ε t u₂) / 2` by the exact AM–GM gap
   `(1/2) * log (((A + B)/2)^2 / (A * B)) > 0`, where `A = 1 - ε + ε/d` and `B = ε/d`. -/
theorem sqCE_midpoint_gap {d : ℕ} (a b : Fin d) (hab : a ≠ b) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let t : Fin d → ℝ := fun i => if i = a ∨ i = b then (1 / 2 : ℝ) else 0
    let u₁ : Fin d → ℝ := fun i => (if i = a then (1 : ℝ) else 0) + (if i = b then 1 else 0)
    let u₂ : Fin d → ℝ := fun i => (if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)
    let u_mid : Fin d → ℝ := fun i => (u₁ i + u₂ i) / 2
    let A : ℝ := 1 - ε + ε / (d : ℝ)
    let B : ℝ := ε / (d : ℝ)
    IsSimplex t ∧
    normSq u_mid = 1 ∧
    sqErr t (sqSimplex u₁) = 0 ∧
    sqErr t (sqSimplex u₂) = 0 ∧
    sqErr t (sqSimplex u_mid) = 1 / 2 ∧
    sqCE ε t u_mid - (sqCE ε t u₁ + sqCE ε t u₂) / 2 =
      (1 / 2 : ℝ) * Real.log (((A + B) / 2) ^ 2 / (A * B)) ∧
    (sqCE ε t u₁ + sqCE ε t u₂) / 2 < sqCE ε t u_mid := by
  intro t u₁ u₂ u_mid A B
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
  have hsum_pair : ∀ f : Fin d → ℝ, (∀ i, i ≠ a → i ≠ b → f i = 0) →
      (∑ i : Fin d, f i) = f a + f b := by
    intro f hzero
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
    rw [← Finset.add_sum_erase (Finset.univ.erase a) f hb_mem]
    have hrest : (∑ i ∈ (Finset.univ.erase a).erase b, f i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      exact hzero i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
    rw [hrest, add_zero]
  have hta : t a = 1 / 2 := by simp [t]
  have htb : t b = 1 / 2 := by simp [t]
  have ht_simp : IsSimplex t := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = a ∨ i = b
      · dsimp [t]; rw [ite_eq_left hi]; norm_num
      · dsimp [t]; rw [ite_eq_right hi]
    · rw [hsum_pair t (fun i hia hib => by simp [t, hia, hib]), hta, htb]
      norm_num
  have hu1_norm : normSq u₁ = 2 := by
    unfold normSq
    rw [hsum_pair _ (fun i hia hib => by simp [u₁, hia, hib])]
    simp [u₁, hab, Ne.symm hab]
    norm_num
  have hu2_norm : normSq u₂ = 2 := by
    unfold normSq
    rw [hsum_pair _ (fun i hia hib => by simp [u₂, hia, hib])]
    simp [u₂, hab, Ne.symm hab]
    norm_num
  have humid_eq : ∀ i : Fin d, u_mid i = if i = a then 1 else 0 := by
    intro i
    by_cases hia : i = a
    · subst hia; simp [u_mid, u₁, u₂]
    · simp [u_mid, u₁, u₂, hia]
  have humid_norm : normSq u_mid = 1 := by
    unfold normSq
    rw [hsum_pair _ (fun i hia _ => by simp [humid_eq i, hia])]
    simp [humid_eq a, humid_eq b, Ne.symm hab]
  have hp1 : sqSimplex u₁ = t := by
    funext i
    unfold sqSimplex
    rw [hu1_norm]
    by_cases hia : i = a
    · subst hia; simp [u₁, t, hab]
    · by_cases hib : i = b
      · subst hib; simp [u₁, t, hia]
      · simp [u₁, t, hia, hib]
  have hp2 : sqSimplex u₂ = t := by
    funext i
    unfold sqSimplex
    rw [hu2_norm]
    by_cases hia : i = a
    · subst hia; simp [u₂, t, hab]
    · by_cases hib : i = b
      · subst hib; simp [u₂, t, hia]
      · simp [u₂, t, hia, hib]
  have hpmid : ∀ i : Fin d, sqSimplex u_mid i = if i = a then 1 else 0 := by
    intro i
    unfold sqSimplex
    rw [humid_norm, div_one, humid_eq i]
    by_cases hia : i = a <;> simp [hia]
  have herr1 : sqErr t (sqSimplex u₁) = 0 := by
    rw [hp1]; unfold sqErr; simp
  have herr2 : sqErr t (sqSimplex u₂) = 0 := by
    rw [hp2]; unfold sqErr; simp
  have herrm : sqErr t (sqSimplex u_mid) = 1 / 2 := by
    unfold sqErr
    rw [hsum_pair _ (fun i hia hib => by simp [hpmid i, t, hia, hib])]
    simp [hpmid a, hpmid b, hta, htb, Ne.symm hab]
    norm_num
  have hB_pos : 0 < B := div_pos hε0 hdR
  have hA_pos : 0 < A := by dsimp [A]; linarith [hε1, hB_pos]
  have hAB_pos : 0 < (A + B) / 2 := by linarith [hA_pos, hB_pos]
  have hce1 : sqCE ε t u₁ = -Real.log ((A + B) / 2) := by
    unfold sqCE smoothCE
    rw [hp1]
    rw [hsum_pair _ (fun i hia hib => by simp [t, hia, hib])]
    have ha_prob : smoothProb ε t a = (A + B) / 2 := by
      unfold smoothProb; rw [hta]; dsimp [A, B]; ring
    have hb_prob : smoothProb ε t b = (A + B) / 2 := by
      unfold smoothProb; rw [htb]; dsimp [A, B]; ring
    rw [ha_prob, hb_prob, hta, htb]
    ring
  have hce2 : sqCE ε t u₂ = sqCE ε t u₁ := by
    unfold sqCE; rw [hp1, hp2]
  have hcem : sqCE ε t u_mid = -((1 / 2 : ℝ) * Real.log A + (1 / 2 : ℝ) * Real.log B) := by
    unfold sqCE smoothCE
    rw [hsum_pair _ (fun i hia hib => by simp [t, hia, hib])]
    have ha_prob : smoothProb ε (sqSimplex u_mid) a = A := by
      unfold smoothProb; rw [hpmid a]; simp [A]
    have hb_prob : smoothProb ε (sqSimplex u_mid) b = B := by
      unfold smoothProb; rw [hpmid b]; simp [Ne.symm hab, B]
    rw [ha_prob, hb_prob, hta, htb]
  have hgap :
      sqCE ε t u_mid - (sqCE ε t u₁ + sqCE ε t u₂) / 2 =
        (1 / 2 : ℝ) * Real.log (((A + B) / 2) ^ 2 / (A * B)) := by
    rw [hce2, hce1, hcem, Real.log_div (pow_ne_zero 2 hAB_pos.ne') (mul_pos hA_pos hB_pos).ne',
        Real.log_pow, Real.log_mul hA_pos.ne' hB_pos.ne', Nat.cast_ofNat]
    ring
  have hratio_gt : 1 < ((A + B) / 2) ^ 2 / (A * B) := by
    rw [one_lt_div (mul_pos hA_pos hB_pos)]
    have hAB_diff : A - B = 1 - ε := by dsimp [A, B]; ring
    have hsq_pos : 0 < ((A - B) / 2) ^ 2 := by
      rw [hAB_diff]; exact sq_pos_of_pos (by linarith [hε1])
    have hident : ((A + B) / 2) ^ 2 - A * B = ((A - B) / 2) ^ 2 := by ring
    linarith [hsq_pos, hident]
  have hgap_pos : 0 < sqCE ε t u_mid - (sqCE ε t u₁ + sqCE ε t u₂) / 2 := by
    rw [hgap]
    exact mul_pos (by norm_num) (Real.log_pos hratio_gt)
  exact ⟨ht_simp, humid_norm, herr1, herr2, herrm, hgap, by linarith [hgap_pos]⟩

/-- **Theorem 8 (`sqCE_flip_argmax_strict`)**:
For any target `t ∈ Δ^{d-1}` with support size `≥ 2`, any maximal-mass coordinate
`b ∈ argmax t`, and any smoothing `0 < ε < 1`, negating coordinate `b` between the two
signed unit lifts `u₁, u₂` produces a nonzero midpoint `u_mid` with strictly higher
smoothed cross-entropy `sqCE ε t u_mid > (sqCE ε t u₁ + sqCE ε t u₂) / 2`. -/
theorem sqCE_flip_argmax_strict {d : ℕ} (t : Fin d → ℝ) (ht : IsSimplex t)
    (a b : Fin d) (hab : a ≠ b) (hta : 0 < t a) (htb : 0 < t b)
    (hb_max : ∀ i : Fin d, t i ≤ t b) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let u₁ : Fin d → ℝ := fun i => Real.sqrt (t i)
    let u₂ : Fin d → ℝ := fun i => if i = b then -Real.sqrt (t i) else Real.sqrt (t i)
    let u_mid : Fin d → ℝ := fun i => (u₁ i + u₂ i) / 2
    0 < normSq u_mid ∧
    (sqCE ε t u₁ + sqCE ε t u₂) / 2 < sqCE ε t u_mid := by
  intro u₁ u₂ u_mid
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1ε : 0 < 1 - ε := by linarith [hε1]
  set α : ℝ := ε / ((d : ℝ) * (1 - ε))
  have hα : 0 < α := div_pos hε0 (mul_pos hdR h1ε)
  have hu1_norm : normSq u₁ = 1 := by
    unfold normSq
    have hsq : ∀ i : Fin d, (u₁ i) ^ 2 = t i := fun i => Real.sq_sqrt (ht.1 i)
    rw [Finset.sum_congr rfl fun i _ => hsq i, ht.2]
  have hu2_norm : normSq u₂ = 1 := by
    unfold normSq
    have hsq : ∀ i : Fin d, (u₂ i) ^ 2 = t i := by
      intro i
      by_cases hib : i = b
      · simp [u₂, hib, Real.sq_sqrt (ht.1 b)]
      · simp [u₂, hib, Real.sq_sqrt (ht.1 i)]
    rw [Finset.sum_congr rfl fun i _ => hsq i, ht.2]
  have hp1 : sqSimplex u₁ = t := by
    funext i; unfold sqSimplex; rw [hu1_norm, div_one]; exact Real.sq_sqrt (ht.1 i)
  have hp2 : sqSimplex u₂ = t := by
    funext i; unfold sqSimplex; rw [hu2_norm, div_one]
    by_cases hib : i = b
    · simp [u₂, hib, Real.sq_sqrt (ht.1 b)]
    · simp [u₂, hib, Real.sq_sqrt (ht.1 i)]
  have humid_eq : ∀ i : Fin d, u_mid i = if i = b then 0 else Real.sqrt (t i) := by
    intro i
    by_cases hib : i = b <;> simp [u_mid, u₁, u₂, hib]
  have humid_norm : normSq u_mid = 1 - t b := by
    unfold normSq
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
    have htb_term : (u_mid b) ^ 2 = 0 := by simp [humid_eq b]
    have hrest : (∑ i ∈ Finset.univ.erase b, (u_mid i) ^ 2) = ∑ i ∈ Finset.univ.erase b, t i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      rw [humid_eq i, ite_eq_right hib, Real.sq_sqrt (ht.1 i)]
    have hsum_er : (∑ i ∈ Finset.univ.erase b, t i) = 1 - t b := by
      have hsplit := Finset.add_sum_erase Finset.univ t (Finset.mem_univ b)
      linarith [ht.2, hsplit]
    rw [htb_term, zero_add, hrest, hsum_er]
  have h1tb_pos : 0 < 1 - t b := by
    have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
    have hle : t a ≤ ∑ i ∈ Finset.univ.erase b, t i :=
      Finset.single_le_sum (fun i _ => ht.1 i) ha_mem
    have hsum_er := Finset.add_sum_erase Finset.univ t (Finset.mem_univ b)
    linarith [ht.2, hta, hle, hsum_er]
  have humid_pos : 0 < normSq u_mid := by rw [humid_norm]; exact h1tb_pos
  set q' : Fin d → ℝ := sqSimplex u_mid
  have hq'_simp : IsSimplex q' := (sqSimplex_mem_simplex u_mid humid_pos).1
  have hq'_b : q' b = 0 := by
    dsimp [q']; unfold sqSimplex; simp [humid_eq b]
  have hq'_other : ∀ i : Fin d, i ≠ b → q' i = t i / (1 - t b) := by
    intro i hib
    dsimp [q']; unfold sqSimplex
    rw [humid_norm, humid_eq i, ite_eq_right hib, Real.sq_sqrt (ht.1 i)]
  have hce1_eq : sqCE ε t u₁ = -Real.log (1 - ε) + shiftedNLL α t t := by
    unfold sqCE; rw [hp1]; exact smoothCE_eq_shiftedNLL hd hε0 hε1 ht ht.1
  have hce2_eq : sqCE ε t u₂ = sqCE ε t u₁ := by
    unfold sqCE; rw [hp1, hp2]
  have hcem_eq : sqCE ε t u_mid = -Real.log (1 - ε) + shiftedNLL α t q' := by
    unfold sqCE; exact smoothCE_eq_shiftedNLL hd hε0 hε1 ht hq'_simp.1
  have hlog_le : ∀ i : Fin d,
      t i * (Real.log (q' i + α) - Real.log (t i + α)) ≤
        (t i / (t i + α)) * (q' i - t i) := by
    intro i
    have hti_pos : 0 < t i + α := by linarith [ht.1 i, hα]
    have hqi_pos : 0 < q' i + α := by linarith [hq'_simp.1 i, hα]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hqi_pos hti_pos)
    rw [Real.log_div hqi_pos.ne' hti_pos.ne'] at h1
    have hrew : (q' i + α) / (t i + α) - 1 = (q' i - t i) / (t i + α) := by
      field_simp [hti_pos.ne']; ring
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (ht.1 i)
    have h3 : t i * ((q' i - t i) / (t i + α)) = (t i / (t i + α)) * (q' i - t i) := by ring
    linarith [h2, h3]
  have hlog_lt_b :
      t b * (Real.log (q' b + α) - Real.log (t b + α)) <
        (t b / (t b + α)) * (q' b - t b) := by
    have htb_pos : 0 < t b + α := by linarith [htb, hα]
    have hqb_pos : 0 < q' b + α := by rw [hq'_b]; linarith [hα]
    have hne1 : (q' b + α) / (t b + α) ≠ 1 := by
      intro h
      have hmul := congrArg (fun x => x * (t b + α)) h
      rw [div_mul_cancel₀ _ htb_pos.ne', one_mul, hq'_b] at hmul
      linarith [htb, hmul]
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hqb_pos htb_pos) hne1
    rw [Real.log_div hqb_pos.ne' htb_pos.ne'] at h1
    have hrew : (q' b + α) / (t b + α) - 1 = (q' b - t b) / (t b + α) := by
      field_simp [htb_pos.ne']; ring
    rw [hrew] at h1
    have h2 := mul_lt_mul_of_pos_left h1 htb
    have h3 : t b * ((q' b - t b) / (t b + α)) = (t b / (t b + α)) * (q' b - t b) := by ring
    linarith [h2, h3]
  have hsum_lt := sum_lt_sum_of_le_of_lt hlog_le b hlog_lt_b
  have hgrad_le0 : (∑ i : Fin d, (t i / (t i + α)) * (q' i - t i)) ≤ 0 := by
    have hterm_le : ∀ i : Fin d,
        (t i / (t i + α)) * (q' i - t i) ≤ (t b / (t b + α)) * (q' i - t i) := by
      intro i
      by_cases hib : i = b
      · subst hib; exact le_rfl
      · have hdiff_nn : 0 ≤ q' i - t i := by
          rw [hq'_other i hib]
          have hrew : t i / (1 - t b) - t i = t i * t b / (1 - t b) := by
            field_simp [h1tb_pos.ne']; ring
          rw [hrew]
          exact div_nonneg (mul_nonneg (ht.1 i) htb.le) h1tb_pos.le
        have hratio_le : t i / (t i + α) ≤ t b / (t b + α) := by
          rw [div_le_div_iff₀ (by linarith [ht.1 i, hα]) (by linarith [htb, hα])]
          have hmul := mul_le_mul_of_nonneg_left (hb_max i) hα.le
          linarith [hmul]
        exact mul_le_mul_of_nonneg_right hratio_le hdiff_nn
    calc (∑ i : Fin d, (t i / (t i + α)) * (q' i - t i))
        ≤ ∑ i : Fin d, (t b / (t b + α)) * (q' i - t i) :=
          Finset.sum_le_sum fun i _ => hterm_le i
      _ = (t b / (t b + α)) * (∑ i : Fin d, (q' i - t i)) := by rw [← Finset.mul_sum]
      _ = (t b / (t b + α)) * ((∑ i : Fin d, q' i) - ∑ i : Fin d, t i) := by
          rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hq'_simp.2, ht.2, sub_self, mul_zero]
  have hsum_diff :
      (∑ i : Fin d, t i * (Real.log (q' i + α) - Real.log (t i + α))) =
        shiftedNLL α t t - shiftedNLL α t q' := by
    unfold shiftedNLL
    have hsub : (∑ i : Fin d, t i * (Real.log (q' i + α) - Real.log (t i + α))) =
        (∑ i : Fin d, t i * Real.log (q' i + α)) - ∑ i : Fin d, t i * Real.log (t i + α) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith [hsub]
  refine ⟨humid_pos, ?_⟩
  rw [hce2_eq, hce1_eq, hcem_eq]
  linarith [hsum_lt, hgrad_le0, hsum_diff]

/-- **Theorem 9 (`sqCE_nonmax_flip_counterexample`)**:
Falsification witness showing that flipping a non-maximal active coordinate at large
smoothing need NOT increase `sqCE`: for `d = 2`, `ε = 1/2`, `t = (1/4, 3/4)`, flipping
coordinate `0` strictly *reduces* smoothed CE at the midpoint. -/
theorem sqCE_nonmax_flip_counterexample :
    let t : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let u₁ : Fin 2 → ℝ := ![1 / 2, Real.sqrt 3 / 2]
    let u₂ : Fin 2 → ℝ := ![-(1 / 2), Real.sqrt 3 / 2]
    let u_mid : Fin 2 → ℝ := fun i => (u₁ i + u₂ i) / 2
    sqSimplex u₁ = t ∧
    sqSimplex u₂ = t ∧
    sqCE (1 / 2) t u_mid < (sqCE (1 / 2) t u₁ + sqCE (1 / 2) t u₂) / 2 := by
  intro t u₁ u₂ u_mid
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, hsq3]; norm_num
  have hu1_norm : normSq u₁ = 1 := by
    unfold normSq
    rw [sum_fin_two]
    simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h34]
    norm_num
  have hu2_norm : normSq u₂ = 1 := by
    unfold normSq
    rw [sum_fin_two]
    simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h34]
    norm_num
  have humid_norm : normSq u_mid = 3 / 4 := by
    unfold normSq
    rw [sum_fin_two]
    simp only [u_mid, u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hmid1 : ((Real.sqrt 3 / 2 + Real.sqrt 3 / 2) / 2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by ring
    rw [hmid1, h34]
    norm_num
  have hp1_0 : sqSimplex u₁ 0 = t 0 := by
    unfold sqSimplex; rw [hu1_norm, div_one]
    simp only [u₁, t, Matrix.cons_val_zero]; norm_num
  have hp1_1 : sqSimplex u₁ 1 = t 1 := by
    unfold sqSimplex; rw [hu1_norm, div_one]
    simp only [u₁, t, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact h34
  have hp1 : sqSimplex u₁ = t := by
    funext i; fin_cases i
    · exact hp1_0
    · exact hp1_1
  have hp2_0 : sqSimplex u₂ 0 = t 0 := by
    unfold sqSimplex; rw [hu2_norm, div_one]
    simp only [u₂, t, Matrix.cons_val_zero]; norm_num
  have hp2_1 : sqSimplex u₂ 1 = t 1 := by
    unfold sqSimplex; rw [hu2_norm, div_one]
    simp only [u₂, t, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact h34
  have hp2 : sqSimplex u₂ = t := by
    funext i; fin_cases i
    · exact hp2_0
    · exact hp2_1
  have hpm0 : sqSimplex u_mid 0 = 0 := by
    unfold sqSimplex
    rw [humid_norm]
    simp only [u_mid, u₁, u₂, Matrix.cons_val_zero]
    norm_num
  have hpm1 : sqSimplex u_mid 1 = 1 := by
    unfold sqSimplex
    rw [humid_norm]
    simp only [u_mid, u₁, u₂, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hmid1 : ((Real.sqrt 3 / 2 + Real.sqrt 3 / 2) / 2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by ring
    rw [hmid1, h34]
    norm_num
  have hce1 : sqCE (1 / 2) t u₁ = -((1 / 4 : ℝ) * Real.log (3 / 8) + (3 / 4 : ℝ) * Real.log (5 / 8)) := by
    unfold sqCE smoothCE smoothProb
    rw [hp1, sum_fin_two]
    simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hce2 : sqCE (1 / 2) t u₂ = sqCE (1 / 2) t u₁ := by
    unfold sqCE; rw [hp1, hp2]
  have hcem : sqCE (1 / 2) t u_mid = -((1 / 4 : ℝ) * Real.log (1 / 4) + (3 / 4 : ℝ) * Real.log (3 / 4)) := by
    unfold sqCE smoothCE smoothProb
    rw [sum_fin_two, hpm0, hpm1]
    simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hlog_neg :
      (1 / 4 : ℝ) * Real.log (3 / 8) + (3 / 4 : ℝ) * Real.log (5 / 8) <
        (1 / 4 : ℝ) * Real.log (1 / 4) + (3 / 4 : ℝ) * Real.log (3 / 4) := by
    have hdiff :
        4 * (((1 / 4 : ℝ) * Real.log (3 / 8) + (3 / 4 : ℝ) * Real.log (5 / 8)) -
             ((1 / 4 : ℝ) * Real.log (1 / 4) + (3 / 4 : ℝ) * Real.log (3 / 4))) =
          Real.log ((3 / 2 : ℝ) * (5 / 6 : ℝ) ^ 3) := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
      have h1 : Real.log (3 / 2 : ℝ) = Real.log (3 / 8 : ℝ) - Real.log (1 / 4 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      have h2 : Real.log (5 / 6 : ℝ) = Real.log (5 / 8 : ℝ) - Real.log (3 / 4 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      rw [h1, h2]
      ring
    have hval : (3 / 2 : ℝ) * (5 / 6 : ℝ) ^ 3 = 125 / 144 := by norm_num
    have hlt := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 144)
    rw [hval] at hdiff
    linarith [hdiff, hlt]
  refine ⟨hp1, hp2, ?_⟩
  rw [hce2, hce1, hcem]
  linarith [hlog_neg]

/-- **Theorem 10 (`linearHead_midpoint_witness`)**:
Lifting the binary midpoint witness through any nonzero feature `h ∈ ℝ^D` proves strict
non-convexity of BOTH squared error and prediction-smoothed CE in the linear head matrix `P`. -/
theorem linearHead_midpoint_witness {d D : ℕ} (a b : Fin d) (hab : a ≠ b)
    (h : Fin D → ℝ) (hh : 0 < normSq h) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let t : Fin d → ℝ := fun i => if i = a ∨ i = b then (1 / 2 : ℝ) else 0
    let u₁ : Fin d → ℝ := fun i => (if i = a then (1 : ℝ) else 0) + (if i = b then 1 else 0)
    let u₂ : Fin d → ℝ := fun i => (if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)
    let P₁ : Matrix (Fin d) (Fin D) ℝ := fun i j => u₁ i * h j / normSq h
    let P₂ : Matrix (Fin d) (Fin D) ℝ := fun i j => u₂ i * h j / normSq h
    let P_mid : Matrix (Fin d) (Fin D) ℝ := fun i j => (P₁ i j + P₂ i j) / 2
    P₁.mulVec h = u₁ ∧
    P₂.mulVec h = u₂ ∧
    (sqErr t (sqSimplex (P₁.mulVec h)) + sqErr t (sqSimplex (P₂.mulVec h))) / 2 <
      sqErr t (sqSimplex (P_mid.mulVec h)) ∧
    (sqCE ε t (P₁.mulVec h) + sqCE ε t (P₂.mulVec h)) / 2 <
      sqCE ε t (P_mid.mulVec h) := by
  intro t u₁ u₂ P₁ P₂ P_mid
  have hmul : ∀ u : Fin d → ℝ,
      Matrix.mulVec (fun i j => u i * h j / normSq h) h = u := by
    intro u
    funext i
    simp only [Matrix.mulVec, dotProduct]
    have hterm : ∀ j : Fin D, u i * h j / normSq h * h j = (u i / normSq h) * (h j) ^ 2 := by
      intro j; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
    change (u i / normSq h) * normSq h = u i
    exact div_mul_cancel₀ (u i) hh.ne'
  have hP1 : P₁.mulVec h = u₁ := hmul u₁
  have hP2 : P₂.mulVec h = u₂ := hmul u₂
  have hPmid : P_mid.mulVec h = fun i => (u₁ i + u₂ i) / 2 := by
    funext i
    have h1 := congrFun hP1 i
    have h2 := congrFun hP2 i
    simp only [Matrix.mulVec, dotProduct] at h1 h2 ⊢
    have hterm : ∀ j : Fin D, P_mid i j * h j = (P₁ i j * h j + P₂ i j * h j) / 2 := by
      intro j; dsimp [P_mid]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    rw [h1, h2]
  obtain ⟨_, _, herr1, herr2, herrm, _, hce_lt⟩ := sqCE_midpoint_gap a b hab hε0 hε1
  refine ⟨hP1, hP2, ?_, ?_⟩
  · rw [hP1, hP2, hPmid, herr1, herr2, herrm]
    norm_num
  · rw [hP1, hP2, hPmid]
    exact hce_lt

/-! ## Section 2: Exact Spherical-Square Jacobian, `ε > 0` Zero Wall, Spike Scale, & Stationary Set -/

private lemma normSq_coordLine {d : ℕ} (u : Fin d → ℝ) (k : Fin d) (s : ℝ) :
    normSq (coordLine u k s) = s ^ 2 + ∑ i ∈ Finset.univ.erase k, (u i) ^ 2 := by
  unfold normSq
  rw [← Finset.add_sum_erase Finset.univ (fun i => (coordLine u k s i) ^ 2) (Finset.mem_univ k)]
  congr 1
  · simp [coordLine]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    simp [coordLine, hik]

/-- **Theorem 11 (`sqSimplex_partial`)**:
For `0 < normSq u`, the exact coordinate derivative of `sqSimplex u j` with respect to `u k`
is `sqJac u j k = (2 u_k / ‖u‖₂²) (δ_{jk} - p_hat_j)`, which vanishes identically on `u_k = 0`. -/
theorem sqSimplex_partial {d : ℕ} (u : Fin d → ℝ) (hu : 0 < normSq u) (j k : Fin d) :
    HasDerivAt (fun s : ℝ => sqSimplex (coordLine u k s) j) (sqJac u j k) (u k) ∧
    (u k = 0 → sqJac u j k = 0) := by
  set C : ℝ := ∑ i ∈ Finset.univ.erase k, (u i) ^ 2
  have hnorm_at : (u k) ^ 2 + C = normSq u := by
    have h := normSq_coordLine u k (u k)
    rw [coordLine_self] at h
    exact h.symm
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u k) (u k) := by
    simpa using hasDerivAt_pow 2 (u k)
  have hden : HasDerivAt (fun s : ℝ => s ^ 2 + C) (2 * u k) (u k) := by
    simpa using hsq
  have hden_ne : (u k) ^ 2 + C ≠ 0 := by rw [hnorm_at]; exact hu.ne'
  refine ⟨?_, fun huk => by unfold sqJac; simp [huk]⟩
  by_cases hjk : j = k
  · subst hjk
    have hfun : (fun s : ℝ => sqSimplex (coordLine u j s) j) = fun s => s ^ 2 / (s ^ 2 + C) := by
      funext s
      unfold sqSimplex
      rw [normSq_coordLine]
      unfold coordLine
      rw [ite_eq_left rfl]
    rw [hfun]
    have hdiv := hsq.div hden hden_ne
    convert hdiv using 1
    unfold sqJac sqSimplex
    rw [hnorm_at, ite_eq_left rfl]
    field_simp [hu.ne']
  · have hfun : (fun s : ℝ => sqSimplex (coordLine u k s) j) = fun s => (u j) ^ 2 / (s ^ 2 + C) := by
      funext s
      unfold sqSimplex
      rw [normSq_coordLine]
      unfold coordLine
      rw [ite_eq_right hjk]
    rw [hfun]
    have hdiv := (hasDerivAt_const (u k) ((u j) ^ 2)).div hden hden_ne
    convert hdiv using 1
    unfold sqJac sqSimplex
    rw [hnorm_at, ite_eq_right hjk]
    field_simp [hu.ne']
    ring

/-- **Theorem 12 (`sqSimplex_radial_null`)**:
Euler radial nullity: for `0 < normSq u`, `∑ k, sqJac u j k * u k = 0`. -/
theorem sqSimplex_radial_null {d : ℕ} (u : Fin d → ℝ) (hu : 0 < normSq u) (j : Fin d) :
    (∑ k : Fin d, sqJac u j k * u k) = 0 := by
  have hterm : ∀ k : Fin d,
      sqJac u j k * u k =
        2 * (if j = k then sqSimplex u k else 0) - 2 * sqSimplex u j * sqSimplex u k := by
    intro k
    unfold sqJac sqSimplex
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
    · rw [ite_eq_right hjk, ite_eq_right hjk]; ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, (sqSimplex_mem_simplex u hu).1.2, mul_one]
  have hsingle : (∑ k : Fin d, if j = k then sqSimplex u k else 0) = sqSimplex u j := by
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [Ne.symm hkj]) (fun h => absurd (Finset.mem_univ j) h)]
    simp
  rw [hsingle]
  ring

/-- **Theorem 13 (`sqCE_partial`)**:
For `0 < ε < 1`, `t ∈ Δ^{d-1}`, `0 < normSq u`, and `α = ε / (d (1 - ε))`, the exact coordinate
derivative of `sqCE ε t` at `u` is `(2 u_k / ‖u‖₂²) (T(q) - t_k / (q_k + α))`, which vanishes
identically whenever `u_k = 0`. -/
theorem sqCE_partial {d : ℕ} (t u : Fin d → ℝ) (ht : IsSimplex t) (hu : 0 < normSq u)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : Fin d) :
    let α : ℝ := ε / ((d : ℝ) * (1 - ε))
    HasDerivAt (fun s : ℝ => sqCE ε t (coordLine u k s))
      ((2 * u k / normSq u) * (sqCEGradT α t (sqSimplex u) - t k / (sqSimplex u k + α)))
      (u k) ∧
    (u k = 0 →
      (2 * u k / normSq u) * (sqCEGradT α t (sqSimplex u) - t k / (sqSimplex u k + α)) = 0) := by
  intro α
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1ε : 0 < 1 - ε := by linarith [hε1]
  have hα : 0 < α := div_pos hε0 (mul_pos hdR h1ε)
  refine ⟨?_, fun huk => by simp [huk]⟩
  have hfun : (fun s : ℝ => sqCE ε t (coordLine u k s)) =
      fun s => -Real.log (1 - ε) + shiftedNLL α t (sqSimplex (coordLine u k s)) :=
    funext fun s =>
      smoothCE_eq_shiftedNLL hd hε0 hε1 ht
        (fun i => div_nonneg (sq_nonneg _) (normSq_nonneg _))
  rw [hfun]
  have hsq_at : ∀ i : Fin d,
      HasDerivAt (fun s : ℝ => t i * Real.log (sqSimplex (coordLine u k s) i + α))
        (t i * (sqJac u i k / (sqSimplex u i + α))) (u k) := by
    intro i
    have hqi := (sqSimplex_partial u hu i k).1
    have hadd : HasDerivAt (fun s : ℝ => sqSimplex (coordLine u k s) i + α)
        (sqJac u i k) (u k) := by
      simpa using hqi
    have hpos : 0 < sqSimplex (coordLine u k (u k)) i + α := by
      rw [coordLine_self]
      linarith [(sqSimplex_mem_simplex u hu).1.1 i, hα]
    have hlog := hadd.log hpos.ne'
    rw [coordLine_self] at hlog
    exact hlog.const_mul (t i)
  have hsum_deriv :
      HasDerivAt (fun s : ℝ => -Real.log (1 - ε) + shiftedNLL α t (sqSimplex (coordLine u k s)))
        (-(∑ i : Fin d, t i * (sqJac u i k / (sqSimplex u i + α)))) (u k) := by
    unfold shiftedNLL
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hsq_at i
    exact (hs.neg).const_add (-Real.log (1 - ε))
  convert hsum_deriv using 1
  have hexp : ∀ i : Fin d,
      t i * (sqJac u i k / (sqSimplex u i + α)) =
        (2 * u k / normSq u) *
          ((if i = k then t i / (sqSimplex u i + α) else 0) -
            t i * sqSimplex u i / (sqSimplex u i + α)) := by
    intro i
    unfold sqJac
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
    · rw [ite_eq_right hik, ite_eq_right hik]; ring
  rw [Finset.sum_congr rfl fun i _ => hexp i, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsingle :
      (∑ i : Fin d, if i = k then t i / (sqSimplex u i + α) else 0) =
        t k / (sqSimplex u k + α) := by
    rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik]) (fun h => absurd (Finset.mem_univ k) h)]
    simp
  rw [hsingle]
  unfold sqCEGradT
  ring

/-- **Theorem 14 (`sqCE_spike_eval`)**:
At the peak scale `sqSimplex u k = α` (`|x_k| = √α`), the scaled smoothed-CE partial derivative
has exact magnitude `|t_k / √α - 2 √α · T(q)|` (leading coefficient `α⁻¹/² = 894.42` in Stage 12). -/
theorem sqCE_spike_eval {d : ℕ} {α : ℝ} (hα : 0 < α) (t u : Fin d → ℝ) (hu : 0 < normSq u)
    (k : Fin d) (hpeak : sqSimplex u k = α) :
    euclidNorm u *
        |(2 * u k / normSq u) * (sqCEGradT α t (sqSimplex u) - t k / (sqSimplex u k + α))| =
      |t k / Real.sqrt α - 2 * Real.sqrt α * sqCEGradT α t (sqSimplex u)| := by
  have hr_pos : 0 < euclidNorm u := Real.sqrt_pos.mpr hu
  have hr_sq : (euclidNorm u) ^ 2 = normSq u := Real.sq_sqrt hu.le
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsα_sq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα.le
  have habs_uk : |u k| = euclidNorm u * Real.sqrt α := by
    have hsq1 : |u k| ^ 2 = (euclidNorm u * Real.sqrt α) ^ 2 := by
      rw [sq_abs, mul_pow, hr_sq, hsα_sq]
      unfold sqSimplex at hpeak
      exact ((div_eq_iff hu.ne').mp hpeak).trans (mul_comm α (normSq u))
    have hfac : (|u k| - euclidNorm u * Real.sqrt α) * (|u k| + euclidNorm u * Real.sqrt α) = 0 := by
      have : (|u k| - euclidNorm u * Real.sqrt α) * (|u k| + euclidNorm u * Real.sqrt α) =
          |u k| ^ 2 - (euclidNorm u * Real.sqrt α) ^ 2 := by ring
      linarith [this, hsq1]
    rcases mul_eq_zero.mp hfac with h1 | h2 <;>
      linarith [abs_nonneg (u k), mul_pos hr_pos hsα_pos]
  rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu,
      habs_uk, hpeak]
  have hcoef : euclidNorm u * (2 * (euclidNorm u * Real.sqrt α) / normSq u) = 2 * Real.sqrt α := by
    rw [← hr_sq]
    field_simp [hr_pos.ne']
  rw [← mul_assoc, hcoef, ← abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hsα_pos), ← abs_mul,
      abs_sub_comm]
  congr 1
  have hterm : 2 * Real.sqrt α * (t k / (α + α)) = t k / Real.sqrt α := by
    have h2α : α + α = 2 * (Real.sqrt α) ^ 2 := by linarith [hsα_sq]
    rw [h2α, ← mul_div_assoc]
    have hden : 2 * (Real.sqrt α) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hsα_pos.ne')
    rw [div_eq_div_iff hden hsα_pos.ne']
    ring
  have hdist : 2 * Real.sqrt α * (sqCEGradT α t (sqSimplex u) - t k / (α + α)) =
      2 * Real.sqrt α * sqCEGradT α t (sqSimplex u) - 2 * Real.sqrt α * (t k / (α + α)) := by
    ring
  rw [hdist, hterm, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hsα_pos)]

/-- **Theorem 15 (`sqCE_wall_second_deriv`)**:
At any nonzero point `u` on the coordinate wall `u_k = 0`, `sqCE ε t` is differentiable along
the entire normal line `s ↦ coordLine u k s`, and the exact second normal derivative at `s = 0`
is `λ_k^⊥ = (2 / ‖u‖₂²) (T(q) - t_k / α)`. -/
theorem sqCE_wall_second_deriv {d : ℕ} (t u : Fin d → ℝ) (ht : IsSimplex t)
    (hu : 0 < normSq u) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : Fin d) (huk : u k = 0) :
    let α : ℝ := ε / ((d : ℝ) * (1 - ε))
    let g : ℝ → ℝ := fun s =>
      (2 * s / normSq (coordLine u k s)) *
        (sqCEGradT α t (sqSimplex (coordLine u k s)) -
          t k / (sqSimplex (coordLine u k s) k + α))
    (∀ s : ℝ, HasDerivAt (fun r : ℝ => sqCE ε t (coordLine u k r)) (g s) s) ∧
    HasDerivAt g ((2 / normSq u) * (sqCEGradT α t (sqSimplex u) - t k / α)) 0 := by
  intro α g
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1ε : 0 < 1 - ε := by linarith [hε1]
  have hα : 0 < α := div_pos hε0 (mul_pos hdR h1ε)
  have hnorm_line : ∀ s : ℝ, normSq (coordLine u k s) = s ^ 2 + normSq u := by
    intro s
    rw [normSq_coordLine]
    have hC : (∑ i ∈ Finset.univ.erase k, (u i) ^ 2) = normSq u := by
      have h0 := normSq_coordLine u k 0
      have hu0 : coordLine u k 0 = u := by rw [← huk, coordLine_self]
      rw [hu0] at h0
      linarith [h0]
    rw [hC]
  have hnorm_pos : ∀ s : ℝ, 0 < normSq (coordLine u k s) := by
    intro s; rw [hnorm_line s]; linarith [sq_nonneg s, hu]
  refine ⟨fun s => ?_, ?_⟩
  · have hpart := (sqCE_partial t (coordLine u k s) ht (hnorm_pos s) hε0 hε1 k).1
    have hfun : (fun r : ℝ => sqCE ε t (coordLine (coordLine u k s) k r)) =
        fun r => sqCE ε t (coordLine u k r) := funext fun r => by rw [coordLine_coordLine]
    rw [hfun] at hpart
    have hck : coordLine u k s k = s := by simp [coordLine]
    simpa [g, hck] using hpart
  · have hu0 : coordLine u k 0 = u := by rw [← huk, coordLine_self]
    have hq_zero : ∀ i : Fin d,
        HasDerivAt (fun s : ℝ => sqSimplex (coordLine u k s) i) 0 0 := by
      intro i
      have hp := (sqSimplex_partial u hu i k).1
      have h0 := (sqSimplex_partial u hu i k).2 huk
      rw [huk, h0] at hp
      exact hp
    have hden_deriv : HasDerivAt (fun s : ℝ => normSq (coordLine u k s)) 0 0 := by
      have hfun : (fun s : ℝ => normSq (coordLine u k s)) = fun s => s ^ 2 + normSq u :=
        funext hnorm_line
      rw [hfun]
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using hsq
    have hpref : HasDerivAt (fun s : ℝ => 2 * s / normSq (coordLine u k s)) (2 / normSq u) 0 := by
      have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      have hdiv := hnum.div hden_deriv (by rw [hu0]; exact hu.ne')
      convert hdiv using 1
      rw [hu0]
      field_simp [hu.ne']
      ring
    have hT_deriv : HasDerivAt (fun s : ℝ => sqCEGradT α t (sqSimplex (coordLine u k s))) 0 0 := by
      unfold sqCEGradT
      have hitem : ∀ i : Fin d,
          HasDerivAt
            (fun s : ℝ => t i * sqSimplex (coordLine u k s) i / (sqSimplex (coordLine u k s) i + α))
            0 0 := by
        intro i
        have hnum : HasDerivAt (fun s : ℝ => t i * sqSimplex (coordLine u k s) i) 0 0 := by
          simpa using (hq_zero i).const_mul (t i)
        have hd_i : HasDerivAt (fun s : ℝ => sqSimplex (coordLine u k s) i + α) 0 0 := by
          simpa using hq_zero i
        have hpos_i : 0 < sqSimplex (coordLine u k 0) i + α := by
          rw [hu0]; linarith [(sqSimplex_mem_simplex u hu).1.1 i, hα]
        convert hnum.div hd_i hpos_i.ne' using 1
        simp
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hitem i
    have hsec_deriv :
        HasDerivAt (fun s : ℝ => t k / (sqSimplex (coordLine u k s) k + α)) 0 0 := by
      have hd_k : HasDerivAt (fun s : ℝ => sqSimplex (coordLine u k s) k + α) 0 0 := by
        simpa using hq_zero k
      have hpos_k : 0 < sqSimplex (coordLine u k 0) k + α := by
        rw [hu0]; linarith [(sqSimplex_mem_simplex u hu).1.1 k, hα]
      convert (hasDerivAt_const (0 : ℝ) (t k)).div hd_k hpos_k.ne' using 1
      simp
    have hbr_deriv :
        HasDerivAt
          (fun s : ℝ => sqCEGradT α t (sqSimplex (coordLine u k s)) -
            t k / (sqSimplex (coordLine u k s) k + α))
          0 0 := by
      convert hT_deriv.sub hsec_deriv using 1
      ring
    have hmul := hpref.mul hbr_deriv
    have hqk0 : sqSimplex u k = 0 := by unfold sqSimplex; simp [huk]
    convert hmul using 1
    rw [hu0, hqk0, zero_add]
    ring

/-- **Theorem 16 (`sqCE_wall_positive_curv_counterexample`)**:
Counterexample proving that normal curvature `λ_k^⊥` on the wall `u_k = 0` can be strictly
*positive* even when `t_k > 0`: for `d = 2`, `u = (1, 0)`, `t = (1 - s, s)` with
`0 < s < α / (1 + 2α)`, we have `t_1 > 0` yet `λ_1^⊥ > 0`. -/
theorem sqCE_wall_positive_curv_counterexample {α s : ℝ} (hα : 0 < α)
    (hs0 : 0 < s) (hs : s < α / (1 + 2 * α)) :
    let t : Fin 2 → ℝ := ![1 - s, s]
    let u : Fin 2 → ℝ := ![1, 0]
    0 < t 1 ∧
    0 < (2 / normSq u) * (sqCEGradT α t (sqSimplex u) - t 1 / α) := by
  intro t u
  have hu_norm : normSq u = 1 := by
    unfold normSq; rw [sum_fin_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hp0 : sqSimplex u 0 = 1 := by
    unfold sqSimplex; rw [hu_norm]; simp [u]
  have hp1 : sqSimplex u 1 = 0 := by
    unfold sqSimplex; rw [hu_norm]; simp [u]
  have hT : sqCEGradT α t (sqSimplex u) = (1 - s) / (1 + α) := by
    unfold sqCEGradT; rw [sum_fin_two, hp0, hp1]
    simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨by simp only [t, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact hs0, ?_⟩
  rw [hu_norm, hT]
  simp only [t, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1α : 0 < 1 + α := by linarith [hα]
  have h12α : 0 < 1 + 2 * α := by linarith [hα]
  have hmul : s * (1 + 2 * α) < α := (lt_div_iff₀ h12α).mp hs
  have hdiff : (1 - s) / (1 + α) - s / α = (α - s * (1 + 2 * α)) / (α * (1 + α)) := by
    field_simp [hα.ne', h1α.ne']; ring
  rw [hdiff]
  have hpos : 0 < (α - s * (1 + 2 * α)) / (α * (1 + α)) :=
    div_pos (by linarith [hmul]) (mul_pos hα h1α)
  linarith [hpos]

/-- **Theorem 17 (`sqCE_stationary_iff`)**:
Complete classification of stationary points of `L_ε(u)` on active support face `A = {i : q_i > 0}`:
stationarity holds iff either `t(A) = 0` (target-zero face, global maximum) or
`t(A) > 0` with `T = t(A) / (1 + |A| α)` and `q_i = t_i / T - α` for all `i ∈ A`. -/
theorem sqCE_stationary_iff {d : ℕ} {α : ℝ} (hα : 0 < α) (t u : Fin d → ℝ)
    (ht : IsSimplex t) (hu : 0 < normSq u)
    (A : Finset (Fin d)) (hA : ∀ i : Fin d, i ∈ A ↔ 0 < sqSimplex u i) :
    let q := sqSimplex u
    let T := sqCEGradT α t q
    (∀ k : Fin d, (2 * u k / normSq u) * (T - t k / (q k + α)) = 0) ↔
      ((∑ i ∈ A, t i) = 0 ∨
        (0 < (∑ i ∈ A, t i) ∧
          T = (∑ i ∈ A, t i) / (1 + (A.card : ℝ) * α) ∧
          ∀ i ∈ A, q i = t i / T - α)) := by
  intro q T
  have hq_simp := (sqSimplex_mem_simplex u hu).1
  have hq_zero_out : ∀ i : Fin d, i ∉ A → q i = 0 := by
    intro i hi
    have hnot : ¬ 0 < q i := mt (hA i).mpr hi
    linarith [hq_simp.1 i, hnot]
  have hsum_qA : (∑ i ∈ A, q i) = 1 := by
    have hfull : (∑ i : Fin d, q i) = ∑ i ∈ A, q i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ A) fun i _ hi => hq_zero_out i hi
    linarith [hq_simp.2, hfull]
  have hden_pos : 0 < 1 + (A.card : ℝ) * α := by positivity
  constructor
  · intro hstat
    have heq_A : ∀ i ∈ A, T * (q i + α) = t i := by
      intro i hi
      have hqi_pos : 0 < q i := (hA i).mp hi
      have hui_ne : u i ≠ 0 := by
        intro h0
        have : q i = 0 := by dsimp [q]; unfold sqSimplex; simp [h0]
        linarith [hqi_pos, this]
      have hfactor_ne : 2 * u i / normSq u ≠ 0 :=
        div_ne_zero (mul_ne_zero (by norm_num) hui_ne) hu.ne'
      have hzero : T - t i / (q i + α) = 0 := (mul_eq_zero.mp (hstat i)).resolve_left hfactor_ne
      have hqα : 0 < q i + α := by linarith [hqi_pos, hα]
      have hdiv : t i / (q i + α) = T := by linarith [hzero]
      exact ((div_eq_iff hqα.ne').mp hdiv).symm
    have hsum_rel : T * (1 + (A.card : ℝ) * α) = ∑ i ∈ A, t i := by
      calc T * (1 + (A.card : ℝ) * α)
          = T * ((∑ i ∈ A, q i) + ∑ _i ∈ A, α) := by
              rw [hsum_qA, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ A, T * (q i + α) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ i ∈ A, t i := Finset.sum_congr rfl heq_A
    have htA_nn : 0 ≤ ∑ i ∈ A, t i := Finset.sum_nonneg fun i _ => ht.1 i
    rcases eq_or_lt_of_le htA_nn with htA0 | htA_pos
    · exact Or.inl htA0.symm
    · refine Or.inr ⟨htA_pos, ?_, ?_⟩
      · exact (eq_div_iff hden_pos.ne').mpr hsum_rel
      · intro i hi
        have hT_pos : 0 < T := by
          have hT_eq : T = (∑ i ∈ A, t i) / (1 + (A.card : ℝ) * α) :=
            (eq_div_iff hden_pos.ne').mpr hsum_rel
          rw [hT_eq]
          exact div_pos htA_pos hden_pos
        have h1 := heq_A i hi
        have hdiv : q i + α = t i / T := (eq_div_iff hT_pos.ne').mpr (by linarith [h1])
        linarith [hdiv]
  · intro hcase k
    by_cases hk : k ∈ A
    · rcases hcase with htA0 | ⟨htA_pos, hT_eq, hq_eq⟩
      · have hti0 : ∀ i ∈ A, t i = 0 := by
          intro i hi
          exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ht.1 j).mp htA0 i hi
        have hT0 : T = 0 := by
          dsimp [T]; unfold sqCEGradT
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i ∈ A
          · rw [hti0 i hi]; simp
          · rw [hq_zero_out i hi]; simp
        rw [hT0, hti0 k hk]
        simp
      · have hT_pos : 0 < T := by rw [hT_eq]; exact div_pos htA_pos hden_pos
        have hqk := hq_eq k hk
        have hqα : q k + α = t k / T := by linarith [hqk]
        have htk_pos : 0 < t k := by
          have h1 : 0 < q k + α := by linarith [(hA k).mp hk, hα]
          rw [hqα] at h1
          have h2 := (lt_div_iff₀ hT_pos).mp h1
          linarith [h2]
        have hratio : t k / (q k + α) = T := by
          rw [hqα]
          field_simp [hT_pos.ne', htk_pos.ne']
        rw [hratio, sub_self, mul_zero]
    · have hqk0 : q k = 0 := hq_zero_out k hk
      have huk0 : u k = 0 := by
        dsimp [q] at hqk0; unfold sqSimplex at hqk0
        have h0 : (u k) ^ 2 = 0 := by
          rcases div_eq_zero_iff.mp hqk0 with h1 | h2
          · exact h1
          · exact absurd h2 hu.ne'
        exact sq_eq_zero_real h0
      simp [huk0]

/-- **Theorem 18 (`sqLoss_grad_bound`)**:
For any smooth downstream loss with upstream gradient `g` bounded in `[gmin, gmax]`, the
spherical-square chain-rule gradient satisfies the `O(√q_k)` attenuation bound
`‖u‖₂ |∂_k (Φ ∘ sqSimplex)| ≤ 2 √(q_k) (1 - q_k) (gmax - gmin)`. -/
theorem sqLoss_grad_bound {d : ℕ} (u g : Fin d → ℝ) (hu : 0 < normSq u)
    (gmin gmax : ℝ) (hg : ∀ i : Fin d, gmin ≤ g i ∧ g i ≤ gmax) (k : Fin d) :
    euclidNorm u * |∑ j : Fin d, g j * sqJac u j k| ≤
      2 * Real.sqrt (sqSimplex u k) * (1 - sqSimplex u k) * (gmax - gmin) := by
  have hq := (sqSimplex_mem_simplex u hu).1
  have hr_pos : 0 < euclidNorm u := Real.sqrt_pos.mpr hu
  have hr_sq : (euclidNorm u) ^ 2 = normSq u := Real.sq_sqrt hu.le
  have hchain :
      (∑ j : Fin d, g j * sqJac u j k) =
        (2 * u k / normSq u) *
          (∑ j ∈ Finset.univ.erase k, sqSimplex u j * (g k - g j)) := by
    have hterm : ∀ j : Fin d,
        g j * sqJac u j k =
          (2 * u k / normSq u) * ((if j = k then g j else 0) - sqSimplex u j * g j) := by
      intro j; unfold sqJac
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right hjk, ite_eq_right hjk]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hsingle : (∑ j : Fin d, if j = k then g j else 0) = g k := by
      rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hjk]) (fun h => absurd (Finset.mem_univ k) h)]
      simp
    rw [hsingle]
    congr 1
    calc g k - ∑ j : Fin d, sqSimplex u j * g j
        = (∑ j : Fin d, sqSimplex u j * g k) - ∑ j : Fin d, sqSimplex u j * g j := by
            rw [← Finset.sum_mul, hq.2, one_mul]
      _ = ∑ j : Fin d, (sqSimplex u j * g k - sqSimplex u j * g j) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ j : Fin d, sqSimplex u j * (g k - g j) :=
            Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ Finset.univ.erase k, sqSimplex u j * (g k - g j) := by
            rw [← Finset.add_sum_erase Finset.univ (fun j => sqSimplex u j * (g k - g j)) (Finset.mem_univ k)]
            simp
  have hosc_bound :
      |∑ j ∈ Finset.univ.erase k, sqSimplex u j * (g k - g j)| ≤
        (1 - sqSimplex u k) * (gmax - gmin) := by
    calc |∑ j ∈ Finset.univ.erase k, sqSimplex u j * (g k - g j)|
        ≤ ∑ j ∈ Finset.univ.erase k, |sqSimplex u j * (g k - g j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, sqSimplex u j * (gmax - gmin) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hq.1 j)]
          have habs : |g k - g j| ≤ gmax - gmin := by
            rw [abs_le]
            constructor <;> linarith [(hg k).1, (hg k).2, (hg j).1, (hg j).2]
          exact mul_le_mul_of_nonneg_left habs (hq.1 j)
      _ = (∑ j ∈ Finset.univ.erase k, sqSimplex u j) * (gmax - gmin) := by rw [← Finset.sum_mul]
      _ = (1 - sqSimplex u k) * (gmax - gmin) := by
          have hsplit := Finset.add_sum_erase Finset.univ (sqSimplex u) (Finset.mem_univ k)
          have hsub : (∑ j ∈ Finset.univ.erase k, sqSimplex u j) = 1 - sqSimplex u k := by
            linarith [hq.2, hsplit]
          rw [hsub]
  have hpref : euclidNorm u * |2 * u k / normSq u| = 2 * Real.sqrt (sqSimplex u k) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu]
    unfold sqSimplex
    rw [Real.sqrt_div (sq_nonneg (u k)), Real.sqrt_sq_eq_abs]
    change euclidNorm u * (2 * |u k| / normSq u) = 2 * (|u k| / euclidNorm u)
    rw [← hr_sq]
    field_simp [hr_pos.ne']
  rw [hchain, abs_mul, ← mul_assoc, hpref]
  have h2sq : 0 ≤ 2 * Real.sqrt (sqSimplex u k) := by positivity
  calc 2 * Real.sqrt (sqSimplex u k) *
          |∑ j ∈ Finset.univ.erase k, sqSimplex u j * (g k - g j)|
      ≤ 2 * Real.sqrt (sqSimplex u k) * ((1 - sqSimplex u k) * (gmax - gmin)) :=
        mul_le_mul_of_nonneg_left hosc_bound h2sq
    _ = 2 * Real.sqrt (sqSimplex u k) * (1 - sqSimplex u k) * (gmax - gmin) := by ring

/-! ## Section 3: Affine-Energy Vertices, Exact Frobenius Jacobians, & Reverse-KL Floor -/

/-- **Theorem 19 (`affine_energy_bounds`)**:
Every affine energy `mᵀ q` on `Δ^{d-1}` lies between `min_j m_j` and `max_j m_j`,
attained at simplex vertices `e_{jmin}` and `e_{jmax}`. -/
theorem affine_energy_bounds {d : ℕ} (m q : Fin d → ℝ) (hq : IsSimplex q)
    (jmin jmax : Fin d) (hmin : ∀ j : Fin d, m jmin ≤ m j) (hmax : ∀ j : Fin d, m j ≤ m jmax) :
    m jmin ≤ dot m q ∧ dot m q ≤ m jmax ∧
    IsSimplex (basisVec jmin) ∧ dot m (basisVec jmin) = m jmin ∧
    IsSimplex (basisVec jmax) ∧ dot m (basisVec jmax) = m jmax := by
  have hlo : m jmin ≤ dot m q := by
    unfold dot
    calc m jmin = ∑ j : Fin d, m jmin * q j := by rw [← Finset.mul_sum, hq.2, mul_one]
      _ ≤ ∑ j : Fin d, m j * q j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hmin j) (hq.1 j)
  have hhi : dot m q ≤ m jmax := by
    unfold dot
    calc ∑ j : Fin d, m j * q j
        ≤ ∑ j : Fin d, m jmax * q j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hmax j) (hq.1 j)
      _ = m jmax := by rw [← Finset.mul_sum, hq.2, mul_one]
  have hbasis : ∀ k : Fin d, IsSimplex (basisVec k) ∧ dot m (basisVec k) = m k := by
    intro k
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · by_cases hik : i = k
      · unfold basisVec; rw [ite_eq_left hik]; norm_num
      · unfold basisVec; rw [ite_eq_right hik]
    · unfold basisVec
      rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik]) (fun h => absurd (Finset.mem_univ k) h)]
      simp
    · unfold dot basisVec
      rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik]) (fun h => absurd (Finset.mem_univ k) h)]
      simp
  exact ⟨hlo, hhi, (hbasis jmin).1, (hbasis jmin).2, (hbasis jmax).1, (hbasis jmax).2⟩

/-- **Theorem 20 (`sqJac_frob_sq`)**:
Exact Frobenius-norm identity for the spherical-square Jacobian:
`‖J_{sqSimplex}(u)‖_F² = (4 / ‖u‖₂²) (1 - ‖sqSimplex u‖₂²)`. -/
theorem sqJac_frob_sq {d : ℕ} (u : Fin d → ℝ) (hu : 0 < normSq u) :
    (∑ j : Fin d, ∑ k : Fin d, (sqJac u j k) ^ 2) =
      (4 / normSq u) * (1 - ∑ k : Fin d, (sqSimplex u k) ^ 2) := by
  have hq := (sqSimplex_mem_simplex u hu).1
  rw [Finset.sum_comm]
  set S2 : ℝ := ∑ j : Fin d, (sqSimplex u j) ^ 2
  have hcol : ∀ k : Fin d,
      (∑ j : Fin d, (sqJac u j k) ^ 2) =
        (4 / normSq u) * sqSimplex u k * (1 - 2 * sqSimplex u k + S2) := by
    intro k
    have hterm : ∀ j : Fin d,
        (sqJac u j k) ^ 2 =
          ((4 / normSq u) * sqSimplex u k) *
            ((if j = k then (1 : ℝ) else 0) - 2 * (if j = k then sqSimplex u j else 0) +
              (sqSimplex u j) ^ 2) := by
      intro j
      unfold sqJac sqSimplex
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right hjk, ite_eq_right hjk]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin d, if j = k then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hjk]) (fun h => absurd (Finset.mem_univ k) h)]
      simp
    have h2 : (∑ j : Fin d, 2 * (if j = k then sqSimplex u j else 0)) = 2 * sqSimplex u k := by
      rw [← Finset.mul_sum,
          Finset.sum_eq_single k (fun j _ hjk => by simp [hjk]) (fun h => absurd (Finset.mem_univ k) h)]
      simp
    rw [h1, h2]
  rw [Finset.sum_congr rfl fun k _ => hcol k]
  have hexp : ∀ k : Fin d,
      (4 / normSq u) * sqSimplex u k * (1 - 2 * sqSimplex u k + S2) =
        (4 / normSq u) * (sqSimplex u k - 2 * (sqSimplex u k) ^ 2 + S2 * sqSimplex u k) := by
    intro k; ring
  rw [Finset.sum_congr rfl fun k _ => hexp k, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.2]
  dsimp [S2]
  ring

/-- **Theorem 21 (`sqJac_vertex_bound`)**:
Sharp near-vertex Frobenius collapse of the spherical-square Jacobian for `d ≥ 2`:
if `sqSimplex u jStar = 1 - η`, then
`‖J_{sqSimplex}(u)‖_F² ≤ (4 / ‖u‖₂²) (2η - (d / (d - 1)) η²) ≤ 8η / ‖u‖₂²`. -/
theorem sqJac_vertex_bound {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℝ) (hu : 0 < normSq u)
    (jStar : Fin d) (η : ℝ) (hη : sqSimplex u jStar = 1 - η) :
    (∑ j : Fin d, ∑ k : Fin d, (sqJac u j k) ^ 2) ≤
      (4 / normSq u) * (2 * η - ((d : ℝ) / ((d : ℝ) - 1)) * η ^ 2) ∧
    (∑ j : Fin d, ∑ k : Fin d, (sqJac u j k) ^ 2) ≤ 8 * η / normSq u := by
  have hq := (sqSimplex_mem_simplex u hu).1
  rw [sqJac_frob_sq u hu]
  set E : Finset (Fin d) := Finset.univ.erase jStar
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hd
    simpa using h
  have hE_card : (E.card : ℝ) = (d : ℝ) - 1 := by
    dsimp [E]
    rw [Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ, Fintype.card_fin]
    have hd1 : 1 ≤ d := by omega
    rw [Nat.cast_sub hd1, Nat.cast_one]
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith [hd_ge2]
  have hE_sum : (∑ k ∈ E, sqSimplex u k) = η := by
    have hsplit := Finset.add_sum_erase Finset.univ (sqSimplex u) (Finset.mem_univ jStar)
    linarith [hq.2, hη, hsplit]
  have hcs := sq_sum_le_card_mul_sum_sq E (sqSimplex u)
  rw [hE_sum, hE_card] at hcs
  have htail_lb : η ^ 2 / ((d : ℝ) - 1) ≤ ∑ k ∈ E, (sqSimplex u k) ^ 2 :=
    (div_le_iff₀ hd1_pos).mpr (by linarith [hcs])
  have hS2_lb :
      1 - 2 * η + ((d : ℝ) / ((d : ℝ) - 1)) * η ^ 2 ≤ ∑ k : Fin d, (sqSimplex u k) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k => (sqSimplex u k) ^ 2) (Finset.mem_univ jStar),
        hη]
    have hrew : (1 - η) ^ 2 + η ^ 2 / ((d : ℝ) - 1) =
        1 - 2 * η + ((d : ℝ) / ((d : ℝ) - 1)) * η ^ 2 := by
      field_simp [hd1_pos.ne']
      ring
    linarith [htail_lb, hrew]
  have h1S2 : 1 - ∑ k : Fin d, (sqSimplex u k) ^ 2 ≤
      2 * η - ((d : ℝ) / ((d : ℝ) - 1)) * η ^ 2 := by linarith [hS2_lb]
  have hpref : 0 < 4 / normSq u := div_pos (by norm_num) hu
  have hsharp := mul_le_mul_of_nonneg_left h1S2 hpref.le
  have hcrude :
      (4 / normSq u) * (2 * η - ((d : ℝ) / ((d : ℝ) - 1)) * η ^ 2) ≤ 8 * η / normSq u := by
    have hnn : 0 ≤ ((d : ℝ) / ((d : ℝ) - 1)) * η ^ 2 :=
      mul_nonneg (div_nonneg (by linarith [hd_ge2]) hd1_pos.le) (sq_nonneg η)
    have hle : 2 * η - ((d : ℝ) / ((d : ℝ) - 1)) * η ^ 2 ≤ 2 * η := by linarith [hnn]
    have h1 := mul_le_mul_of_nonneg_left hle hpref.le
    have h2 : (4 / normSq u) * (2 * η) = 8 * η / normSq u := by ring
    linarith [h1, h2]
  exact ⟨hsharp, le_trans hsharp hcrude⟩

/-- **Theorem 22 (`softmaxJac_frob_sq`)**:
Exact Frobenius-norm identity for the Softmax Jacobian (`S₂ = ∑ s_k²`, `S₃ = ∑ s_k³`):
`‖J_σ(u)‖_F² = S₂ - 2 S₃ + S₂²`. -/
theorem softmaxJac_frob_sq {d : ℕ} (u : Fin d → ℝ) :
    let s := softmax u
    let S2 := ∑ k : Fin d, (s k) ^ 2
    let S3 := ∑ k : Fin d, (s k) ^ 3
    (∑ j : Fin d, ∑ k : Fin d, (softmaxJac u j k) ^ 2) = S2 - 2 * S3 + S2 ^ 2 := by
  intro s S2 S3
  rw [Finset.sum_comm]
  have hcol : ∀ k : Fin d,
      (∑ j : Fin d, (softmaxJac u j k) ^ 2) = (s k) ^ 2 * (1 - 2 * s k + S2) := by
    intro k
    have hterm : ∀ j : Fin d,
        (softmaxJac u j k) ^ 2 =
          (s k) ^ 2 * ((if j = k then (1 : ℝ) else 0) -
            2 * (if j = k then s j else 0) + (s j) ^ 2) := by
      intro j
      unfold softmaxJac
      dsimp [s]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right hjk, ite_eq_right hjk]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin d, if j = k then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hjk]) (fun h => absurd (Finset.mem_univ k) h)]
      simp
    have h2 : (∑ j : Fin d, 2 * (if j = k then s j else 0)) = 2 * s k := by
      rw [← Finset.mul_sum,
          Finset.sum_eq_single k (fun j _ hjk => by simp [hjk]) (fun h => absurd (Finset.mem_univ k) h)]
      simp
    rw [h1, h2]
  rw [Finset.sum_congr rfl fun k _ => hcol k]
  have hexp : ∀ k : Fin d, (s k) ^ 2 * (1 - 2 * s k + S2) = (s k) ^ 2 - 2 * (s k) ^ 3 + S2 * (s k) ^ 2 :=
    fun k => by ring
  rw [Finset.sum_congr rfl fun k _ => hexp k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp [S2, S3]
  ring

/-- **Theorem 23 (`softmaxJac_vertex_bound`)**:
Sharp near-vertex Frobenius bound for Softmax: for every `d ≥ 1` and every `u` with
`softmax u jStar = 1 - η` and `η ≤ 1 / 2`, `‖J_σ(u)‖_F² ≤ (2 η (1 - η))²`. -/
theorem softmaxJac_vertex_bound {d : ℕ} (hd : 0 < d) (u : Fin d → ℝ)
    (jStar : Fin d) (η : ℝ) (hη : softmax u jStar = 1 - η) (hη_half : η ≤ 1 / 2) :
    (∑ j : Fin d, ∑ k : Fin d, (softmaxJac u j k) ^ 2) ≤ (2 * η * (1 - η)) ^ 2 := by
  rw [softmaxJac_frob_sq u]
  set s := softmax u
  have hs_pos : ∀ i : Fin d, 0 < s i := softmax_pos hd u
  set E : Finset (Fin d) := Finset.univ.erase jStar
  have hE_sum : (∑ j ∈ E, s j) = η := by
    have hsplit := Finset.add_sum_erase Finset.univ s (Finset.mem_univ jStar)
    linarith [softmax_sum_one hd u, hη, hsplit]
  set T2 : ℝ := ∑ j ∈ E, (s j) ^ 2
  set T3 : ℝ := ∑ j ∈ E, (s j) ^ 3
  have hS2 : (∑ k : Fin d, (s k) ^ 2) = (1 - η) ^ 2 + T2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k => (s k) ^ 2) (Finset.mem_univ jStar), hη]
  have hS3 : (∑ k : Fin d, (s k) ^ 3) = (1 - η) ^ 3 + T3 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k => (s k) ^ 3) (Finset.mem_univ jStar), hη]
  have hT2_nn : 0 ≤ T2 := Finset.sum_nonneg fun j _ => sq_nonneg (s j)
  have hT2_le : T2 ≤ η ^ 2 := by
    have h := sum_sq_le_sq_sum E s (fun j _ => (hs_pos j).le)
    rwa [hE_sum] at h
  have hcubic : 0 ≤ 3 * η * (η ^ 2 - T2) - 2 * (η ^ 3 - T3) := by
    have hterm_nn : ∀ j ∈ E,
        0 ≤ s j * (η ^ 2 - 2 * η * s j + 2 * (s j) ^ 2 - T2) := by
      intro j hj
      have h1 := sum_sq_le_sq_sum (E.erase j) s (fun k _ => (hs_pos k).le)
      have hsum1 : (∑ k ∈ E.erase j, s k) = η - s j := by
        have hsplit := Finset.add_sum_erase E s hj
        linarith [hE_sum, hsplit]
      have hsum2 : (∑ k ∈ E.erase j, (s k) ^ 2) = T2 - (s j) ^ 2 := by
        have hsplit := Finset.add_sum_erase E (fun k => (s k) ^ 2) hj
        linarith [hsplit]
      rw [hsum1, hsum2] at h1
      have hbr : 0 ≤ η ^ 2 - 2 * η * s j + 2 * (s j) ^ 2 - T2 := by
        have hsq : (η - s j) ^ 2 - (T2 - (s j) ^ 2) = η ^ 2 - 2 * η * s j + 2 * (s j) ^ 2 - T2 := by
          ring
        linarith [h1, hsq]
      exact mul_nonneg (hs_pos j).le hbr
    have hsum_nn := Finset.sum_nonneg hterm_nn
    have hsum_eq :
        (∑ j ∈ E, s j * (η ^ 2 - 2 * η * s j + 2 * (s j) ^ 2 - T2)) =
          3 * η * (η ^ 2 - T2) - 2 * (η ^ 3 - T3) := by
      have hexp : ∀ j ∈ E,
          s j * (η ^ 2 - 2 * η * s j + 2 * (s j) ^ 2 - T2) =
            (η ^ 2 - T2) * s j - 2 * η * (s j) ^ 2 + 2 * (s j) ^ 3 := by
        intro j _; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hE_sum]
      dsimp [T2, T3]
      ring
    linarith [hsum_nn, hsum_eq]
  set S2star : ℝ := (1 - η) ^ 2 + η ^ 2
  have hcoef : 3 * η ≤ 1 + S2star + ((1 - η) ^ 2 + T2) := by
    have h1 : 0 ≤ (1 - 2 * η) * (3 - η) := mul_nonneg (by linarith [hη_half]) (by linarith [hη_half])
    have h2 : 0 ≤ η ^ 2 := sq_nonneg η
    have hrew : 1 + S2star + ((1 - η) ^ 2 + T2) - 3 * η = (1 - 2 * η) * (3 - η) + η ^ 2 + T2 := by
      dsimp [S2star]; ring
    linarith [h1, h2, hT2_nn, hrew]
  have hgap :
      (2 * η * (1 - η)) ^ 2 - (((1 - η) ^ 2 + T2) - 2 * ((1 - η) ^ 3 + T3) + ((1 - η) ^ 2 + T2) ^ 2) =
        (η ^ 2 - T2) * (1 + S2star + ((1 - η) ^ 2 + T2)) - 2 * (η ^ 3 - T3) := by
    dsimp [S2star]; ring
  have hmul := mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr hT2_le)
  rw [hS2, hS3]
  linarith [hgap, hmul, hcubic]

/-- **Theorem 24 (`softmaxJac_binary_counterexample_sqrt2`)**:
Falsification witness for the draft's `√2 · η` Softmax bound: for every `0 < η < 1 / 4`,
the binary Softmax vector `u = (log(1 - η), log η)` achieves `softmax u 0 = 1 - η` and
strictly exceeds `(√2 · η)²` with exact Frobenius square `(2 η (1 - η))²`. -/
theorem softmaxJac_binary_counterexample_sqrt2 {η : ℝ} (hη0 : 0 < η) (hη4 : η < 1 / 4) :
    let u : Fin 2 → ℝ := ![Real.log (1 - η), Real.log η]
    softmax u 0 = 1 - η ∧
    (∑ j : Fin 2, ∑ k : Fin 2, (softmaxJac u j k) ^ 2) = (2 * η * (1 - η)) ^ 2 ∧
    (Real.sqrt 2 * η) ^ 2 < ∑ j : Fin 2, ∑ k : Fin 2, (softmaxJac u j k) ^ 2 := by
  intro u
  have h1η : 0 < 1 - η := by linarith [hη4]
  have hZ : (∑ i : Fin 2, Real.exp (u i)) = 1 := by
    rw [sum_fin_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.exp_log h1η, Real.exp_log hη0]
    ring
  have hs0 : softmax u 0 = 1 - η := by
    unfold softmax; rw [hZ, div_one]
    simp only [u, Matrix.cons_val_zero, Real.exp_log h1η]
  have hs1 : softmax u 1 = η := by
    unfold softmax; rw [hZ, div_one]
    simp only [u, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.exp_log hη0]
  have hfrob : (∑ j : Fin 2, ∑ k : Fin 2, (softmaxJac u j k) ^ 2) = (2 * η * (1 - η)) ^ 2 := by
    rw [softmaxJac_frob_sq u, sum_fin_two, sum_fin_two, hs0, hs1]
    ring
  have hgt : (Real.sqrt 2 * η) ^ 2 < (2 * η * (1 - η)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hfac : (2 * η * (1 - η)) ^ 2 - 2 * η ^ 2 = 2 * η ^ 2 * (2 * (1 - η) ^ 2 - 1) := by ring
    have h34 : (3 / 4 : ℝ) < 1 - η := by linarith [hη4]
    have hsq : (9 / 16 : ℝ) < (1 - η) ^ 2 := by nlinarith [h34]
    have hpos : 0 < 2 * (1 - η) ^ 2 - 1 := by linarith [hsq]
    have hprod : 0 < 2 * η ^ 2 * (2 * (1 - η) ^ 2 - 1) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hη0)) hpos
    linarith [hfac, hprod]
  exact ⟨hs0, hfrob, by rw [hfrob]; exact hgt⟩

/-! ## Section 4: Softmax Convexity, Exact KL Gap, Sparse Non-Stationarity, & Uniform Reverse-KL -/

/-- **Theorem 25 (`lse_convex`)**:
Log-sum-exp is convex on `ℝ^d` for all `d ≥ 1` and all `θ ∈ [0, 1]`. -/
theorem lse_convex {d : ℕ} (hd : 0 < d) (u v : Fin d → ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    lse (fun i => (1 - θ) * u i + θ * v i) ≤ (1 - θ) * lse u + θ * lse v := by
  have h1θ : 0 ≤ 1 - θ := by linarith [hθ1]
  let x : Fin d → ℝ := fun i => u i - lse u
  let y : Fin d → ℝ := fun i => v i - lse v
  let m : Fin d → ℝ := fun i => (1 - θ) * x i + θ * y i
  have hsum_x : (∑ i : Fin d, Real.exp (x i)) = 1 := by
    have hterm : ∀ i : Fin d, Real.exp (x i) = softmax u i := by
      intro i
      dsimp [x]; rw [exp_sub_eq]
      unfold lse softmax
      rw [Real.exp_log (sum_exp_pos hd u)]
    rw [Finset.sum_congr rfl fun i _ => hterm i, softmax_sum_one hd u]
  have hsum_y : (∑ i : Fin d, Real.exp (y i)) = 1 := by
    have hterm : ∀ i : Fin d, Real.exp (y i) = softmax v i := by
      intro i
      dsimp [y]; rw [exp_sub_eq]
      unfold lse softmax
      rw [Real.exp_log (sum_exp_pos hd v)]
    rw [Finset.sum_congr rfl fun i _ => hterm i, softmax_sum_one hd v]
  have hpt : ∀ i : Fin d, Real.exp (m i) ≤ (1 - θ) * Real.exp (x i) + θ * Real.exp (y i) := by
    intro i
    have h1 := Real.add_one_le_exp (x i - m i)
    have h2 := Real.add_one_le_exp (y i - m i)
    have hcomb : 1 ≤ (1 - θ) * Real.exp (x i - m i) + θ * Real.exp (y i - m i) := by
      have hm1 := mul_le_mul_of_nonneg_left h1 h1θ
      have hm2 := mul_le_mul_of_nonneg_left h2 hθ0
      have hlin : (1 - θ) * (x i - m i + 1) + θ * (y i - m i + 1) = 1 := by
        dsimp [m]; ring
      linarith [hm1, hm2, hlin]
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (m i)).le
    have hrew : Real.exp (m i) * ((1 - θ) * Real.exp (x i - m i) + θ * Real.exp (y i - m i)) =
        (1 - θ) * Real.exp (x i) + θ * Real.exp (y i) := by
      have hx : Real.exp (m i) * Real.exp (x i - m i) = Real.exp (x i) := by
        rw [← Real.exp_add]; congr 1; ring
      have hy : Real.exp (m i) * Real.exp (y i - m i) = Real.exp (y i) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (m i) * ((1 - θ) * Real.exp (x i - m i) + θ * Real.exp (y i - m i))
          = (1 - θ) * (Real.exp (m i) * Real.exp (x i - m i)) +
            θ * (Real.exp (m i) * Real.exp (y i - m i)) := by ring
        _ = (1 - θ) * Real.exp (x i) + θ * Real.exp (y i) := by rw [hx, hy]
    linarith [hmul, hrew]
  have hsum_m : (∑ i : Fin d, Real.exp (m i)) ≤ 1 := by
    calc (∑ i : Fin d, Real.exp (m i))
        ≤ ∑ i : Fin d, ((1 - θ) * Real.exp (x i) + θ * Real.exp (y i)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (1 - θ) * (∑ i : Fin d, Real.exp (x i)) + θ * (∑ i : Fin d, Real.exp (y i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [hsum_x, hsum_y]; ring
  set L : ℝ := (1 - θ) * lse u + θ * lse v
  have hsum_comb :
      (∑ i : Fin d, Real.exp ((1 - θ) * u i + θ * v i)) =
        Real.exp L * ∑ i : Fin d, Real.exp (m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
    congr 1
    dsimp [L, m, x, y]
    ring
  have hle_exp : (∑ i : Fin d, Real.exp ((1 - θ) * u i + θ * v i)) ≤ Real.exp L := by
    rw [hsum_comb]
    have hmul := mul_le_mul_of_nonneg_left hsum_m (Real.exp_pos L).le
    linarith [hmul]
  have hlog := Real.log_le_log (sum_exp_pos hd _) hle_exp
  rwa [Real.log_exp] at hlog

/-- **Theorem 26 (`lse_strict_convex_mod_const`)**:
Log-sum-exp is strictly convex at interior mixing weights `θ ∈ (0, 1)` whenever `u - v` is
not a constant vector. -/
theorem lse_strict_convex_mod_const {d : ℕ} (hd : 0 < d) (u v : Fin d → ℝ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hnc : ∃ j k : Fin d, u j - v j ≠ u k - v k) :
    lse (fun i => (1 - θ) * u i + θ * v i) < (1 - θ) * lse u + θ * lse v := by
  have h1θ : 0 < 1 - θ := by linarith [hθ1]
  let x : Fin d → ℝ := fun i => u i - lse u
  let y : Fin d → ℝ := fun i => v i - lse v
  let m : Fin d → ℝ := fun i => (1 - θ) * x i + θ * y i
  have hsum_x : (∑ i : Fin d, Real.exp (x i)) = 1 := by
    have hterm : ∀ i : Fin d, Real.exp (x i) = softmax u i := by
      intro i; dsimp [x]; rw [exp_sub_eq]; unfold lse softmax
      rw [Real.exp_log (sum_exp_pos hd u)]
    rw [Finset.sum_congr rfl fun i _ => hterm i, softmax_sum_one hd u]
  have hsum_y : (∑ i : Fin d, Real.exp (y i)) = 1 := by
    have hterm : ∀ i : Fin d, Real.exp (y i) = softmax v i := by
      intro i; dsimp [y]; rw [exp_sub_eq]; unfold lse softmax
      rw [Real.exp_log (sum_exp_pos hd v)]
    rw [Finset.sum_congr rfl fun i _ => hterm i, softmax_sum_one hd v]
  have hex_ne : ∃ i0 : Fin d, x i0 ≠ y i0 := by
    by_contra hall
    obtain ⟨j, k, hjk⟩ := hnc
    have hj : x j = y j := by by_contra h; exact hall ⟨j, h⟩
    have hk : x k = y k := by by_contra h; exact hall ⟨k, h⟩
    dsimp [x, y] at hj hk
    exact hjk (by linarith [hj, hk])
  obtain ⟨i0, hi0⟩ := hex_ne
  have hpt : ∀ i : Fin d, Real.exp (m i) ≤ (1 - θ) * Real.exp (x i) + θ * Real.exp (y i) := by
    intro i
    have h1 := Real.add_one_le_exp (x i - m i)
    have h2 := Real.add_one_le_exp (y i - m i)
    have hcomb : 1 ≤ (1 - θ) * Real.exp (x i - m i) + θ * Real.exp (y i - m i) := by
      have hm1 := mul_le_mul_of_nonneg_left h1 h1θ.le
      have hm2 := mul_le_mul_of_nonneg_left h2 hθ0.le
      have hlin : (1 - θ) * (x i - m i + 1) + θ * (y i - m i + 1) = 1 := by dsimp [m]; ring
      linarith [hm1, hm2, hlin]
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (m i)).le
    have hrew : Real.exp (m i) * ((1 - θ) * Real.exp (x i - m i) + θ * Real.exp (y i - m i)) =
        (1 - θ) * Real.exp (x i) + θ * Real.exp (y i) := by
      have hx : Real.exp (m i) * Real.exp (x i - m i) = Real.exp (x i) := by
        rw [← Real.exp_add]; congr 1; ring
      have hy : Real.exp (m i) * Real.exp (y i - m i) = Real.exp (y i) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (m i) * ((1 - θ) * Real.exp (x i - m i) + θ * Real.exp (y i - m i))
          = (1 - θ) * (Real.exp (m i) * Real.exp (x i - m i)) +
            θ * (Real.exp (m i) * Real.exp (y i - m i)) := by ring
        _ = (1 - θ) * Real.exp (x i) + θ * Real.exp (y i) := by rw [hx, hy]
    linarith [hmul, hrew]
  have hpt_strict : Real.exp (m i0) < (1 - θ) * Real.exp (x i0) + θ * Real.exp (y i0) := by
    have hne : x i0 - m i0 ≠ 0 := by
      have hrew : x i0 - m i0 = θ * (x i0 - y i0) := by dsimp [m]; ring
      rw [hrew]
      exact mul_ne_zero hθ0.ne' (sub_ne_zero.mpr hi0)
    have h1 := add_one_lt_exp_of_ne_zero hne
    have h2 := Real.add_one_le_exp (y i0 - m i0)
    have hcomb : 1 < (1 - θ) * Real.exp (x i0 - m i0) + θ * Real.exp (y i0 - m i0) := by
      have hm1 := mul_lt_mul_of_pos_left h1 h1θ
      have hm2 := mul_le_mul_of_nonneg_left h2 hθ0.le
      have hlin : (1 - θ) * (x i0 - m i0 + 1) + θ * (y i0 - m i0 + 1) = 1 := by dsimp [m]; ring
      linarith [hm1, hm2, hlin]
    have hmul := mul_lt_mul_of_pos_left hcomb (Real.exp_pos (m i0))
    have hrew : Real.exp (m i0) * ((1 - θ) * Real.exp (x i0 - m i0) + θ * Real.exp (y i0 - m i0)) =
        (1 - θ) * Real.exp (x i0) + θ * Real.exp (y i0) := by
      have hx : Real.exp (m i0) * Real.exp (x i0 - m i0) = Real.exp (x i0) := by
        rw [← Real.exp_add]; congr 1; ring
      have hy : Real.exp (m i0) * Real.exp (y i0 - m i0) = Real.exp (y i0) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (m i0) * ((1 - θ) * Real.exp (x i0 - m i0) + θ * Real.exp (y i0 - m i0))
          = (1 - θ) * (Real.exp (m i0) * Real.exp (x i0 - m i0)) +
            θ * (Real.exp (m i0) * Real.exp (y i0 - m i0)) := by ring
        _ = (1 - θ) * Real.exp (x i0) + θ * Real.exp (y i0) := by rw [hx, hy]
    linarith [hmul, hrew]
  have hsum_lt : (∑ i : Fin d, Real.exp (m i)) < 1 := by
    have h := sum_lt_sum_of_le_of_lt hpt i0 hpt_strict
    have hrhs : (∑ i : Fin d, ((1 - θ) * Real.exp (x i) + θ * Real.exp (y i))) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_x, hsum_y]
      ring
    linarith [h, hrhs]
  set L : ℝ := (1 - θ) * lse u + θ * lse v
  have hsum_comb :
      (∑ i : Fin d, Real.exp ((1 - θ) * u i + θ * v i)) =
        Real.exp L * ∑ i : Fin d, Real.exp (m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
    congr 1
    dsimp [L, m, x, y]
    ring
  have hlt_exp : (∑ i : Fin d, Real.exp ((1 - θ) * u i + θ * v i)) < Real.exp L := by
    rw [hsum_comb]
    have hmul := mul_lt_mul_of_pos_left hsum_lt (Real.exp_pos L)
    linarith [hmul]
  have hlog := Real.log_lt_log (sum_exp_pos hd _) hlt_exp
  rwa [Real.log_exp] at hlog

/-- **Theorem 27 (`softmaxCE_convex`)**:
Softmax cross-entropy `C_t(u) = LSE(u) - ⟨t, u⟩` is convex on `ℝ^d`. -/
theorem softmaxCE_convex {d : ℕ} (hd : 0 < d) (t u v : Fin d → ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    softmaxCE t (fun i => (1 - θ) * u i + θ * v i) ≤
      (1 - θ) * softmaxCE t u + θ * softmaxCE t v := by
  unfold softmaxCE
  have hlse := lse_convex hd u v hθ0 hθ1
  have hdot : dot t (fun i => (1 - θ) * u i + θ * v i) = (1 - θ) * dot t u + θ * dot t v := by
    unfold dot
    have hterm : ∀ i : Fin d, t i * ((1 - θ) * u i + θ * v i) =
        (1 - θ) * (t i * u i) + θ * (t i * v i) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [hlse, hdot]

/-- **Theorem 28 (`softmaxCE_linear_empirical_convex`)**:
Empirical Softmax cross-entropy averaged over any fixed-feature dataset `(H_n, T_n)` with
nonnegative weights `w_n ≥ 0` is convex in the linear projection matrix `P ∈ ℝ^{d × D}`. -/
theorem softmaxCE_linear_empirical_convex {d D N : ℕ} (hd : 0 < d)
    (w : Fin N → ℝ) (hw : ∀ n : Fin N, 0 ≤ w n)
    (H : Fin N → Fin D → ℝ) (T : Fin N → Fin d → ℝ)
    (P₁ P₂ : Matrix (Fin d) (Fin D) ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑ n : Fin N, w n * softmaxCE (T n) (((1 - θ) • P₁ + θ • P₂).mulVec (H n))) ≤
      (1 - θ) * (∑ n : Fin N, w n * softmaxCE (T n) (P₁.mulVec (H n))) +
      θ * (∑ n : Fin N, w n * softmaxCE (T n) (P₂.mulVec (H n))) := by
  have hpt : ∀ n : Fin N,
      w n * softmaxCE (T n) (((1 - θ) • P₁ + θ • P₂).mulVec (H n)) ≤
        (1 - θ) * (w n * softmaxCE (T n) (P₁.mulVec (H n))) +
        θ * (w n * softmaxCE (T n) (P₂.mulVec (H n))) := by
    intro n
    have hlin : ((1 - θ) • P₁ + θ • P₂).mulVec (H n) =
        fun i => (1 - θ) * P₁.mulVec (H n) i + θ * P₂.mulVec (H n) i := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hterm : ∀ j : Fin D, ((1 - θ) * P₁ i j + θ * P₂ i j) * H n j =
          (1 - θ) * (P₁ i j * H n j) + θ * (P₂ i j * H n j) := fun j => by ring
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlin]
    have hc := softmaxCE_convex hd (T n) (P₁.mulVec (H n)) (P₂.mulVec (H n)) hθ0 hθ1
    have hmul := mul_le_mul_of_nonneg_left hc (hw n)
    linarith [hmul]
  calc (∑ n : Fin N, w n * softmaxCE (T n) (((1 - θ) • P₁ + θ • P₂).mulVec (H n)))
      ≤ ∑ n : Fin N,
          ((1 - θ) * (w n * softmaxCE (T n) (P₁.mulVec (H n))) +
           θ * (w n * softmaxCE (T n) (P₂.mulVec (H n)))) :=
        Finset.sum_le_sum fun n _ => hpt n
    _ = (1 - θ) * (∑ n : Fin N, w n * softmaxCE (T n) (P₁.mulVec (H n))) +
        θ * (∑ n : Fin N, w n * softmaxCE (T n) (P₂.mulVec (H n))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma lse_partial {d : ℕ} (hd : 0 < d) (u : Fin d → ℝ) (k : Fin d) :
    HasDerivAt (fun s : ℝ => lse (coordLine u k s)) (softmax u k) (u k) := by
  set C : ℝ := ∑ i ∈ Finset.univ.erase k, Real.exp (u i)
  have hsum_eq : ∀ s : ℝ, (∑ i : Fin d, Real.exp (coordLine u k s i)) = Real.exp s + C := by
    intro s
    rw [← Finset.add_sum_erase Finset.univ (fun i => Real.exp (coordLine u k s i)) (Finset.mem_univ k)]
    congr 1
    · simp [coordLine]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [coordLine, hik]
  have hsum_at : Real.exp (u k) + C = ∑ i : Fin d, Real.exp (u i) := by
    have h := hsum_eq (u k)
    rw [coordLine_self] at h
    exact h.symm
  have hfun : (fun s : ℝ => lse (coordLine u k s)) = fun s => Real.log (Real.exp s + C) :=
    funext fun s => by unfold lse; rw [hsum_eq s]
  rw [hfun]
  have hinner : HasDerivAt (fun s : ℝ => Real.exp s + C) (Real.exp (u k)) (u k) := by
    simpa using Real.hasDerivAt_exp (u k)
  have hpos : Real.exp (u k) + C ≠ 0 := by rw [hsum_at]; exact (sum_exp_pos hd u).ne'
  have hlog := hinner.log hpos
  convert hlog using 1
  unfold softmax
  rw [hsum_at]

/-- **Theorem 29 (`softmaxCE_partial`)**:
The exact coordinate derivative of Softmax cross-entropy is `∂_k C_t(u) = σ_k(u) - t_k`,
with strictly positive `σ_k(u) > 0` at every finite `u` (no `u_k = 0` vanishing identity). -/
theorem softmaxCE_partial {d : ℕ} (hd : 0 < d) (t u : Fin d → ℝ) (k : Fin d) :
    HasDerivAt (fun s : ℝ => softmaxCE t (coordLine u k s)) (softmax u k - t k) (u k) ∧
    0 < softmax u k := by
  have hlse := lse_partial hd u k
  set C : ℝ := ∑ i ∈ Finset.univ.erase k, t i * u i
  have hdot_eq : ∀ s : ℝ, dot t (coordLine u k s) = t k * s + C := by
    intro s
    unfold dot
    rw [← Finset.add_sum_erase Finset.univ (fun i => t i * coordLine u k s i) (Finset.mem_univ k)]
    congr 1
    · simp [coordLine]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [coordLine, hik]
  have hdot : HasDerivAt (fun s : ℝ => dot t (coordLine u k s)) (t k) (u k) := by
    rw [show (fun s : ℝ => dot t (coordLine u k s)) = fun s => t k * s + C from funext hdot_eq]
    simpa using (hasDerivAt_id (u k)).const_mul (t k)
  exact ⟨hlse.sub hdot, softmax_pos hd u k⟩

/-- **Theorem 30 (`softmaxCE_firstOrderGap`)**:
Exact Bregman / KL first-order gap of Softmax cross-entropy:
`C_t(v) - C_t(u) - ⟨σ(u) - t, v - u⟩ = D_KL(σ(u) ‖ σ(v)) ≥ 0`. -/
theorem softmaxCE_firstOrderGap {d : ℕ} (hd : 0 < d) (t u v : Fin d → ℝ) :
    softmaxCE t v - softmaxCE t u - ∑ k : Fin d, (softmax u k - t k) * (v k - u k) =
      klDiv (softmax u) (softmax v) ∧
    0 ≤ klDiv (softmax u) (softmax v) := by
  have hgap :
      softmaxCE t v - softmaxCE t u - ∑ k : Fin d, (softmax u k - t k) * (v k - u k) =
        klDiv (softmax u) (softmax v) := by
    unfold klDiv
    have hlog_eq : ∀ k : Fin d,
        softmax u k * Real.log (softmax u k / softmax v k) =
          softmax u k * (lse v - lse u) - softmax u k * (v k - u k) := by
      intro k
      rw [Real.log_div (softmax_pos hd u k).ne' (softmax_pos hd v k).ne',
          log_softmax hd u k, log_softmax hd v k]
      ring
    rw [Finset.sum_congr rfl fun k _ => hlog_eq k, Finset.sum_sub_distrib, ← Finset.sum_mul,
        softmax_sum_one hd u, one_mul]
    unfold softmaxCE dot
    have hlin :
        (∑ k : Fin d, (softmax u k - t k) * (v k - u k)) =
          (∑ k : Fin d, softmax u k * (v k - u k)) - (∑ k : Fin d, t k * v k) +
            (∑ k : Fin d, t k * u k) := by
      have hterm : ∀ k : Fin d,
          (softmax u k - t k) * (v k - u k) =
            softmax u k * (v k - u k) - t k * v k + t k * u k := fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith [hlin]
  have hkl_nn : 0 ≤ klDiv (softmax u) (softmax v) := by
    have hterm : ∀ k : Fin d,
        softmax u k * Real.log (softmax v k / softmax u k) ≤ softmax v k - softmax u k := by
      intro k
      have hpu := softmax_pos hd u k
      have hpv := softmax_pos hd v k
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpv hpu)
      have h2 := mul_le_mul_of_nonneg_left h1 hpu.le
      have hrew : softmax u k * (softmax v k / softmax u k - 1) = softmax v k - softmax u k := by
        field_simp [hpu.ne']
      linarith [h2, hrew]
    have hneg_le : (∑ k : Fin d, softmax u k * Real.log (softmax v k / softmax u k)) ≤ 0 := by
      calc (∑ k : Fin d, softmax u k * Real.log (softmax v k / softmax u k))
          ≤ ∑ k : Fin d, (softmax v k - softmax u k) := Finset.sum_le_sum fun k _ => hterm k
        _ = (∑ k : Fin d, softmax v k) - ∑ k : Fin d, softmax u k := by rw [Finset.sum_sub_distrib]
        _ = 0 := by rw [softmax_sum_one hd v, softmax_sum_one hd u, sub_self]
    have hneg_eq :
        (∑ k : Fin d, softmax u k * Real.log (softmax v k / softmax u k)) =
          -klDiv (softmax u) (softmax v) := by
      unfold klDiv
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.log_div (softmax_pos hd v k).ne' (softmax_pos hd u k).ne',
          Real.log_div (softmax_pos hd u k).ne' (softmax_pos hd v k).ne']
      ring
    linarith [hneg_le, hneg_eq]
  exact ⟨hgap, hkl_nn⟩

/-- **Theorem 31 (`softmaxCE_critical_iff`)**:
For any strictly interior target `t ∈ Δ^{d-1}` (`t_k > 0` for all `k`):
1. `∇ C_t(u) = 0` iff `u` lies on the unique minimizing line `u_k = log t_k + c`;
2. every stationary point is a global minimizer (`zero finite interior saddles`). -/
theorem softmaxCE_critical_iff {d : ℕ} (hd : 0 < d) (t u : Fin d → ℝ)
    (ht : IsSimplex t) (ht_pos : ∀ k : Fin d, 0 < t k) :
    ((∀ k : Fin d, softmax u k - t k = 0) ↔ ∃ c : ℝ, ∀ k : Fin d, u k = Real.log (t k) + c) ∧
    ((∀ k : Fin d, softmax u k - t k = 0) → ∀ v : Fin d → ℝ, softmaxCE t u ≤ softmaxCE t v) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hstat
    refine ⟨lse u, fun k => ?_⟩
    have hsk : softmax u k = t k := by linarith [hstat k]
    have hlog := log_softmax hd u k
    rw [hsk] at hlog
    linarith [hlog]
  · rintro ⟨c, hu⟩ k
    have hexp_k : ∀ i : Fin d, Real.exp (u i) = t i * Real.exp c := by
      intro i
      rw [hu i, Real.exp_add, Real.exp_log (ht_pos i)]
    have hZ : (∑ i : Fin d, Real.exp (u i)) = Real.exp c := by
      rw [Finset.sum_congr rfl fun i _ => hexp_k i, ← Finset.sum_mul, ht.2, one_mul]
    have hsk : softmax u k = t k := by
      unfold softmax
      rw [hexp_k k, hZ, mul_div_cancel_right₀ _ (Real.exp_pos c).ne']
    linarith [hsk]
  · intro hstat v
    obtain ⟨hgap, hkl_nn⟩ := softmaxCE_firstOrderGap hd t u v
    have hzero : (∑ k : Fin d, (softmax u k - t k) * (v k - u k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => by rw [hstat k, zero_mul]
    linarith [hgap, hkl_nn, hzero]

/-- **Theorem 32 (`softmaxCE_sparse_no_finite_stationary`)**:
For any boundary/sparse target `t` having at least one zero coordinate `t_k = 0`,
Softmax cross-entropy `C_t(u)` has ZERO finite stationary logit vectors. -/
theorem softmaxCE_sparse_no_finite_stationary {d : ℕ} (hd : 0 < d) (t : Fin d → ℝ)
    (hsparse : ∃ k : Fin d, t k = 0) (u : Fin d → ℝ) :
    ¬ (∀ k : Fin d, softmax u k - t k = 0) := by
  intro hall
  obtain ⟨k, htk⟩ := hsparse
  have hpos := softmax_pos hd u k
  linarith [hall k, htk, hpos]

private lemma softmax_partial {d : ℕ} (hd : 0 < d) (u : Fin d → ℝ) (j k : Fin d) :
    HasDerivAt (fun s : ℝ => softmax (coordLine u k s) j) (softmaxJac u j k) (u k) := by
  set C : ℝ := ∑ i ∈ Finset.univ.erase k, Real.exp (u i)
  have hsum_eq : ∀ s : ℝ, (∑ i : Fin d, Real.exp (coordLine u k s i)) = Real.exp s + C := by
    intro s
    rw [← Finset.add_sum_erase Finset.univ (fun i => Real.exp (coordLine u k s i)) (Finset.mem_univ k)]
    congr 1
    · simp [coordLine]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [coordLine, hik]
  have hsum_at : Real.exp (u k) + C = ∑ i : Fin d, Real.exp (u i) := by
    have h := hsum_eq (u k); rw [coordLine_self] at h; exact h.symm
  have hden : HasDerivAt (fun s : ℝ => Real.exp s + C) (Real.exp (u k)) (u k) := by
    simpa using Real.hasDerivAt_exp (u k)
  have hZ_pos : 0 < ∑ i : Fin d, Real.exp (u i) := sum_exp_pos hd u
  have hden_ne : Real.exp (u k) + C ≠ 0 := by rw [hsum_at]; exact hZ_pos.ne'
  by_cases hjk : j = k
  · subst hjk
    have hfun : (fun s : ℝ => softmax (coordLine u j s) j) = fun s => Real.exp s / (Real.exp s + C) :=
      funext fun s => by unfold softmax; rw [hsum_eq s]; simp [coordLine]
    rw [hfun]
    have hdiv := (Real.hasDerivAt_exp (u j)).div hden hden_ne
    convert hdiv using 1
    unfold softmaxJac softmax
    rw [hsum_at, ite_eq_left rfl]
    field_simp [hZ_pos.ne']
  · have hfun : (fun s : ℝ => softmax (coordLine u k s) j) = fun s => Real.exp (u j) / (Real.exp s + C) :=
      funext fun s => by unfold softmax; rw [hsum_eq s]; simp [coordLine, hjk]
    rw [hfun]
    have hdiv := (hasDerivAt_const (u k) (Real.exp (u j))).div hden hden_ne
    convert hdiv using 1
    unfold softmaxJac softmax
    rw [hsum_at, ite_eq_right hjk]
    field_simp [hZ_pos.ne']
    ring

/-- **Theorem 33 (`uniformKL_logit_grad`)**:
For any linear energy `vᵀ σ(u)` regularized by `λ · uniformKL(u)`, the exact logit gradient is
`σ_k(u) (v_k - vᵀ σ(u)) + λ (σ_k(u) - 1/d)`, whose regularizer component exerts a non-vanishing
restoring force `-λ/d` as `σ_k(u) → 0`. -/
theorem uniformKL_logit_grad {d : ℕ} (hd : 0 < d) (v u : Fin d → ℝ) (lam : ℝ) (k : Fin d) :
    HasDerivAt
      (fun s : ℝ => dot v (softmax (coordLine u k s)) + lam * uniformKL (coordLine u k s))
      (softmax u k * (v k - dot v (softmax u)) + lam * (softmax u k - 1 / (d : ℝ)))
      (u k) := by
  have hdot_deriv :
      HasDerivAt (fun s : ℝ => dot v (softmax (coordLine u k s)))
        (softmax u k * (v k - dot v (softmax u))) (u k) := by
    unfold dot
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (softmax_partial hd u j k).const_mul (v j)
    convert hs using 1
    have hterm : ∀ j : Fin d,
        v j * softmaxJac u j k =
          softmax u k * ((if j = k then v j else 0) - v j * softmax u j) := by
      intro j; unfold softmaxJac
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right hjk, ite_eq_right hjk]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hsingle : (∑ j : Fin d, if j = k then v j else 0) = v k := by
      rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hjk]) (fun h => absurd (Finset.mem_univ k) h)]
      simp
    rw [hsingle]
  have hukl_deriv :
      HasDerivAt (fun s : ℝ => uniformKL (coordLine u k s)) (softmax u k - 1 / (d : ℝ)) (u k) := by
    unfold uniformKL
    have hlse := lse_partial hd u k
    set C : ℝ := ∑ i ∈ Finset.univ.erase k, u i
    have hsum_eq : ∀ s : ℝ, (∑ i : Fin d, coordLine u k s i) = s + C := by
      intro s
      rw [← Finset.add_sum_erase Finset.univ (coordLine u k s) (Finset.mem_univ k)]
      congr 1
      · simp [coordLine]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        simp [coordLine, hik]
    have hlin : HasDerivAt (fun s : ℝ => (1 / (d : ℝ)) * ∑ i : Fin d, coordLine u k s i)
        (1 / (d : ℝ)) (u k) := by
      rw [show (fun s : ℝ => (1 / (d : ℝ)) * ∑ i : Fin d, coordLine u k s i) =
            fun s => (1 / (d : ℝ)) * (s + C) from funext fun s => by rw [hsum_eq s]]
      simpa using ((hasDerivAt_id (u k)).add (hasDerivAt_const (u k) C)).const_mul (1 / (d : ℝ))
    have hsub :
        HasDerivAt
          (fun s : ℝ => lse (coordLine u k s) - (1 / (d : ℝ)) * ∑ i : Fin d, coordLine u k s i)
          (softmax u k - 1 / (d : ℝ)) (u k) := hlse.sub hlin
    simpa using hsub
  exact hdot_deriv.add (hukl_deriv.const_mul lam)

/-- **Theorem 34 (`uniformKL_stationary_floor`)**:
At any stationary logit vector `u` of `vᵀ σ(u) + λ · uniformKL(u)` (`λ > 0`, `R = vmax - vmin`):
1. `λ + v_k - vᵀ σ(u) > 0` holds automatically;
2. `σ_k(u)` satisfies the elementary floor `λ / (d (λ + R)) ≤ σ_k(u)`;
3. `σ_k(u)` satisfies the sharp quadratic floor
   `2λ / (d (λ + R + √((λ + R)² - 4 R λ / d))) ≤ σ_k(u)`. -/
theorem uniformKL_stationary_floor {d : ℕ} (hd : 0 < d) (v u : Fin d → ℝ)
    {lam vmin vmax : ℝ} (hlam : 0 < lam) (hv : ∀ i : Fin d, vmin ≤ v i ∧ v i ≤ vmax)
    (k : Fin d)
    (hstat : softmax u k * (v k - dot v (softmax u)) + lam * (softmax u k - 1 / (d : ℝ)) = 0) :
    let R : ℝ := vmax - vmin
    let Δ : ℝ := (lam + R) ^ 2 - 4 * R * lam / (d : ℝ)
    0 < lam + v k - dot v (softmax u) ∧
    lam / ((d : ℝ) * (lam + R)) ≤ softmax u k ∧
    0 ≤ Δ ∧
    2 * lam / ((d : ℝ) * (lam + R + Real.sqrt Δ)) ≤ softmax u k := by
  intro R Δ
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hd
    simpa using h
  have hs_pos : 0 < softmax u k := softmax_pos hd u k
  have hR_nn : 0 ≤ R := by dsimp [R]; linarith [(hv k).1, (hv k).2]
  have hid : softmax u k * (lam + v k - dot v (softmax u)) = lam / (d : ℝ) := by
    have hrew : softmax u k * (lam + v k - dot v (softmax u)) - lam / (d : ℝ) =
        softmax u k * (v k - dot v (softmax u)) + lam * (softmax u k - 1 / (d : ℝ)) := by ring
    linarith [hstat, hrew]
  have hden_pos : 0 < lam + v k - dot v (softmax u) := by
    by_contra hle
    have hnp : softmax u k * (lam + v k - dot v (softmax u)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs_pos.le (not_lt.mp hle)
    have hrhs : 0 < lam / (d : ℝ) := div_pos hlam hdR
    linarith [hid, hnp, hrhs]
  have hv_gap : v k - dot v (softmax u) ≤ R * (1 - softmax u k) := by
    have hrew : v k - dot v (softmax u) =
        ∑ i ∈ Finset.univ.erase k, softmax u i * (v k - v i) := by
      calc v k - dot v (softmax u)
          = (∑ i : Fin d, softmax u i * v k) - ∑ i : Fin d, softmax u i * v i := by
              rw [← Finset.sum_mul, softmax_sum_one hd u, one_mul]
              congr 1
              unfold dot
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = ∑ i : Fin d, (softmax u i * v k - softmax u i * v i) := by
              rw [Finset.sum_sub_distrib]
        _ = ∑ i : Fin d, softmax u i * (v k - v i) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i ∈ Finset.univ.erase k, softmax u i * (v k - v i) := by
              rw [← Finset.add_sum_erase Finset.univ (fun i => softmax u i * (v k - v i)) (Finset.mem_univ k)]
              simp
    rw [hrew]
    calc (∑ i ∈ Finset.univ.erase k, softmax u i * (v k - v i))
        ≤ ∑ i ∈ Finset.univ.erase k, softmax u i * R := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hvi : v k - v i ≤ R := by dsimp [R]; linarith [(hv k).2, (hv i).1]
          exact mul_le_mul_of_nonneg_left hvi (softmax_pos hd u i).le
      _ = (∑ i ∈ Finset.univ.erase k, softmax u i) * R := by rw [← Finset.sum_mul]
      _ = R * (1 - softmax u k) := by
          have hsplit := Finset.add_sum_erase Finset.univ (softmax u) (Finset.mem_univ k)
          have hsub : (∑ i ∈ Finset.univ.erase k, softmax u i) = 1 - softmax u k := by
            linarith [softmax_sum_one hd u, hsplit]
          rw [hsub, mul_comm]
  have hlamR_pos : 0 < lam + R := by linarith [hlam, hR_nn]
  have helem : lam / ((d : ℝ) * (lam + R)) ≤ softmax u k := by
    have h1 : lam + v k - dot v (softmax u) ≤ lam + R := by
      have hRs : 0 ≤ R * softmax u k := mul_nonneg hR_nn hs_pos.le
      linarith [hv_gap, hRs]
    have h2 : lam / (d : ℝ) ≤ softmax u k * (lam + R) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hs_pos.le
      linarith [hid, hmul]
    rw [div_le_iff₀ (mul_pos hdR hlamR_pos)]
    have h3 : lam ≤ softmax u k * (lam + R) * (d : ℝ) := (div_le_iff₀ hdR).mp h2
    linarith [h3]
  have hΔ_nn : 0 ≤ Δ := by
    dsimp [Δ]
    have hdiv : 4 * R * lam / (d : ℝ) ≤ 4 * R * lam := by
      rw [div_le_iff₀ hdR]
      have hnn : 0 ≤ 4 * R * lam := by positivity
      have hmul := mul_le_mul_of_nonneg_left hd1 hnn
      linarith [hmul]
    have hsq : 0 ≤ (lam - R) ^ 2 := sq_nonneg _
    have hident : (lam + R) ^ 2 - 4 * R * lam = (lam - R) ^ 2 := by ring
    linarith [hdiv, hsq, hident]
  have hquad_ineq : R * (softmax u k) ^ 2 - (lam + R) * softmax u k + lam / (d : ℝ) ≤ 0 := by
    have h1 : lam / (d : ℝ) ≤ softmax u k * (lam + R * (1 - softmax u k)) := by
      have hmul := mul_le_mul_of_nonneg_left hv_gap hs_pos.le
      linarith [hid, hmul]
    linarith [h1]
  have hD_pos : 0 < lam + R + Real.sqrt Δ := by
    have hsq_nn := Real.sqrt_nonneg Δ
    linarith [hlamR_pos, hsq_nn]
  have hsharp : 2 * lam / ((d : ℝ) * (lam + R + Real.sqrt Δ)) ≤ softmax u k := by
    rw [div_le_iff₀ (mul_pos hdR hD_pos)]
    rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
    · have hΔ_val : Δ = lam ^ 2 := by dsimp [Δ]; rw [← hR0]; ring
      have hsΔ : Real.sqrt Δ = lam := by rw [hΔ_val, Real.sqrt_sq hlam.le]
      rw [← hR0, add_zero, hsΔ]
      have hlin : lam / (d : ℝ) ≤ lam * softmax u k := by rw [← hR0] at hquad_ineq; linarith
      have hmul := (div_le_iff₀ hdR).mp hlin
      linarith [hmul]
    · have hsq_le : (2 * R * softmax u k - (lam + R)) ^ 2 ≤ (Real.sqrt Δ) ^ 2 := by
        rw [Real.sq_sqrt hΔ_nn]
        have hident :
            (2 * R * softmax u k - (lam + R)) ^ 2 =
              4 * R * (R * (softmax u k) ^ 2 - (lam + R) * softmax u k + lam / (d : ℝ)) + Δ := by
          dsimp [Δ]; ring
        have hnp :
            4 * R * (R * (softmax u k) ^ 2 - (lam + R) * softmax u k + lam / (d : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [hR_pos]) hquad_ineq
        linarith [hident, hnp]
      have hlb : lam + R - Real.sqrt Δ ≤ 2 * R * softmax u k := by
        by_contra hlt
        have ha : 0 < -(2 * R * softmax u k - (lam + R)) - Real.sqrt Δ := by linarith
        have hb : 0 < -(2 * R * softmax u k - (lam + R)) + Real.sqrt Δ := by
          linarith [Real.sqrt_nonneg Δ]
        have hprod := mul_pos ha hb
        have hdiff :
            (-(2 * R * softmax u k - (lam + R)) - Real.sqrt Δ) *
              (-(2 * R * softmax u k - (lam + R)) + Real.sqrt Δ) =
              (2 * R * softmax u k - (lam + R)) ^ 2 - (Real.sqrt Δ) ^ 2 := by ring
        linarith [hprod, hdiff, hsq_le]
      have hmulD := mul_le_mul_of_nonneg_right hlb hD_pos.le
      have hdiffsq : (lam + R - Real.sqrt Δ) * (lam + R + Real.sqrt Δ) = 4 * R * lam / (d : ℝ) := by
        calc (lam + R - Real.sqrt Δ) * (lam + R + Real.sqrt Δ)
            = (lam + R) ^ 2 - (Real.sqrt Δ) ^ 2 := by ring
          _ = (lam + R) ^ 2 - Δ := by rw [Real.sq_sqrt hΔ_nn]
          _ = 4 * R * lam / (d : ℝ) := by dsimp [Δ]; ring
      rw [hdiffsq] at hmulD
      have hcancel : 2 * lam / (d : ℝ) ≤ softmax u k * (lam + R + Real.sqrt Δ) := by
        have h2R : 0 < 2 * R := by linarith [hR_pos]
        have hrew1 : 4 * R * lam / (d : ℝ) = (2 * R) * (2 * lam / (d : ℝ)) := by ring
        have hrew2 : 2 * R * softmax u k * (lam + R + Real.sqrt Δ) =
            (2 * R) * (softmax u k * (lam + R + Real.sqrt Δ)) := by ring
        rw [hrew1, hrew2] at hmulD
        exact le_of_mul_le_mul_left hmulD h2R
      have hmul_d := (div_le_iff₀ hdR).mp hcancel
      linarith [hmul_d]
  exact ⟨hden_pos, helem, hΔ_nn, hsharp⟩

/-! ## Section 5: `S_d`-Permutation Equivariance Obstruction & Shared-Scorer Covariance -/

private def swapFin {d : ℕ} (i j : Fin d) : Fin d ≃ Fin d where
  toFun x := if x = i then j else if x = j then i else x
  invFun x := if x = i then j else if x = j then i else x
  left_inv x := by
    by_cases hxi : x = i
    · subst hxi; simp
    · by_cases hxj : x = j
      · subst hxj; simp [hxi]
      · simp [hxi, hxj]
  right_inv x := by
    by_cases hxi : x = i
    · subst hxi; simp
    · by_cases hxj : x = j
      · subst hxj; simp [hxi]
      · simp [hxi, hxj]

/-- **Theorem 35 (`intertwiner_iff_rows`)**:
A linear map `P ∈ ℝ^{d × D}` intertwines a representation `ρ : S_d → ℝ^{D × D}` with
coordinate permutations `Π_π` (`P (ρ(π) h) = Π_π (P h)` for all `π, h`) if and only if
its rows `w_j = P_{j,·}` satisfy the exact dual orbit relation `ρ(π)ᵀ w_{π(j)} = w_j`. -/
theorem intertwiner_iff_rows {d D : ℕ} (P : Matrix (Fin d) (Fin D) ℝ)
    (ρ : (Fin d ≃ Fin d) → Matrix (Fin D) (Fin D) ℝ) :
    (∀ (π : Fin d ≃ Fin d) (h : Fin D → ℝ),
        P.mulVec ((ρ π).mulVec h) = permAction π (P.mulVec h)) ↔
      (∀ (π : Fin d ≃ Fin d) (j : Fin d),
        (ρ π)ᵀ.mulVec (fun c => P (π j) c) = fun c => P j c) := by
  have hadj : ∀ (π : Fin d ≃ Fin d) (i : Fin d) (h : Fin D → ℝ),
      P.mulVec ((ρ π).mulVec h) i = dot ((ρ π)ᵀ.mulVec (fun c => P i c)) h := by
    intro π i h
    simp only [Matrix.mulVec, dotProduct, dot, Matrix.transpose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
  constructor
  · intro heq π j
    funext l
    have hbasis := congrFun (heq π (basisVec l)) (π j)
    rw [hadj π (π j) (basisVec l)] at hbasis
    have hlhs : dot ((ρ π)ᵀ.mulVec (fun c => P (π j) c)) (basisVec l) =
        (ρ π)ᵀ.mulVec (fun c => P (π j) c) l := by
      unfold dot basisVec
      rw [Finset.sum_eq_single l (fun c _ hcl => by simp [hcl]) (fun h => absurd (Finset.mem_univ l) h)]
      simp
    have hrhs : permAction π (P.mulVec (basisVec l)) (π j) = P j l := by
      unfold permAction
      rw [Equiv.symm_apply_apply]
      simp only [Matrix.mulVec, dotProduct, basisVec]
      rw [Finset.sum_eq_single l (fun c _ hcl => by simp [hcl]) (fun h => absurd (Finset.mem_univ l) h)]
      simp
    linarith [hbasis, hlhs, hrhs]
  · intro hrows π h
    funext i
    rw [hadj π i h]
    have hrow_i := hrows π (π.symm i)
    rw [Equiv.apply_symm_apply] at hrow_i
    rw [hrow_i]
    rfl

/-- **Theorem 36 (`invariant_input_constant`)**:
If `P` is `S_d`-equivariant on an `S_d`-invariant input `h` (`ρ(π) h = h` for all `π`), then:
1. `P h` is constant across all coordinates;
2. `softmax (P h)` is identically uniform `1 / d`;
3. if `P h ≠ 0`, `sqSimplex (P h)` is also identically uniform `1 / d`. -/
theorem invariant_input_constant {d D : ℕ} (hd : 0 < d) (P : Matrix (Fin d) (Fin D) ℝ)
    (ρ : (Fin d ≃ Fin d) → Matrix (Fin D) (Fin D) ℝ) (h : Fin D → ℝ)
    (heq : ∀ π : Fin d ≃ Fin d, P.mulVec ((ρ π).mulVec h) = permAction π (P.mulVec h))
    (hinv : ∀ π : Fin d ≃ Fin d, (ρ π).mulVec h = h) :
    (∀ i j : Fin d, P.mulVec h i = P.mulVec h j) ∧
    (∀ i : Fin d, softmax (P.mulVec h) i = 1 / (d : ℝ)) ∧
    (0 < normSq (P.mulVec h) → ∀ i : Fin d, sqSimplex (P.mulVec h) i = 1 / (d : ℝ)) := by
  have hconst : ∀ i j : Fin d, P.mulVec h i = P.mulVec h j := by
    intro i j
    let π := swapFin i j
    have h1 := congrFun (heq π) i
    rw [hinv π] at h1
    have hsymm : π.symm i = j := by simp [π, swapFin]
    unfold permAction at h1
    rw [hsymm] at h1
    exact h1
  have hsoft : ∀ i : Fin d, softmax (P.mulVec h) i = 1 / (d : ℝ) := by
    intro i
    unfold softmax
    have hsum : (∑ j : Fin d, Real.exp (P.mulVec h j)) = (d : ℝ) * Real.exp (P.mulVec h i) := by
      have hterm : ∀ j : Fin d, Real.exp (P.mulVec h j) = Real.exp (P.mulVec h i) :=
        fun j => by rw [hconst j i]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    field_simp [hdR, (Real.exp_pos (P.mulVec h i)).ne']
  have hsq : 0 < normSq (P.mulVec h) → ∀ i : Fin d, sqSimplex (P.mulVec h) i = 1 / (d : ℝ) := by
    intro hpos i
    unfold sqSimplex
    have hsum : normSq (P.mulVec h) = (d : ℝ) * (P.mulVec h i) ^ 2 := by
      unfold normSq
      have hterm : ∀ j : Fin d, (P.mulVec h j) ^ 2 = (P.mulVec h i) ^ 2 :=
        fun j => by rw [hconst j i]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    have hsq_ne : (P.mulVec h i) ^ 2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsum
      linarith [hpos, hsum]
    rw [hsum]
    have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    rw [div_eq_div_iff (mul_ne_zero hdR hsq_ne) hdR]
    ring
  exact ⟨hconst, hsoft, hsq⟩

private lemma softmax_permAction {d : ℕ} (π : Fin d ≃ Fin d) (s : Fin d → ℝ) :
    softmax (permAction π s) = permAction π (softmax s) := by
  funext j
  unfold softmax permAction
  have hden : (∑ i : Fin d, Real.exp (s (π.symm i))) = ∑ i : Fin d, Real.exp (s i) :=
    Equiv.sum_comp π.symm (fun i => Real.exp (s i))
  rw [hden]

/-- **Theorem 37 (`sharedScorer_reindex`)**:
A weight-tied scalar scorer `s_j = Φ(H, k_j)` is automatically `S_d`-equivariant (both in
logits and after Softmax) under reindexing its key tuple `k ↦ Π_π k` at fixed context `H`. -/
theorem sharedScorer_reindex {d : ℕ} {α β : Type*} (Φ : α → β → ℝ)
    (H : α) (k : Fin d → β) (π : Fin d ≃ Fin d) :
    (fun j => Φ H (k (π.symm j))) = permAction π (fun j => Φ H (k j)) ∧
    softmax (fun j => Φ H (k (π.symm j))) = permAction π (softmax (fun j => Φ H (k j))) := by
  have hlog : (fun j => Φ H (k (π.symm j))) = permAction π (fun j => Φ H (k j)) := rfl
  exact ⟨hlog, by rw [hlog]; exact softmax_permAction π _⟩

/-- **Theorem 38 (`sharedScorer_rename`)**:
Prompt-renaming equivariance under fixed canonical anchor keys `k_0, …, k_{d-1}` holds
whenever the feature encoder and scorer satisfy the covariance identity
`Φ(H(T x), k_{π(j)}) = Φ(H(x), k_j)` (which follows in particular from any shared symmetry
action `(U_H, U_k)` with `H(T x) = U_H(H(x))`, `k_{π(j)} = U_k(k_j)`, and `Φ(U_H a, U_k b) = Φ(a, b)`). -/
theorem sharedScorer_rename {d : ℕ} {X α β : Type*} (H : X → α) (k : Fin d → β)
    (Φ : α → β → ℝ) (T : X → X) (π : Fin d ≃ Fin d) (x : X)
    (hcov : ∀ j : Fin d, Φ (H (T x)) (k (π j)) = Φ (H x) (k j)) :
    (fun j => Φ (H (T x)) (k j)) = permAction π (fun j => Φ (H x) (k j)) ∧
    softmax (fun j => Φ (H (T x)) (k j)) = permAction π (softmax (fun j => Φ (H x) (k j))) := by
  have hlog : (fun j => Φ (H (T x)) (k j)) = permAction π (fun j => Φ (H x) (k j)) := by
    funext j
    have hj := hcov (π.symm j)
    rw [Equiv.apply_symm_apply] at hj
    exact hj
  exact ⟨hlog, by rw [hlog]; exact softmax_permAction π _⟩

/-! ## Transitive Kernel Axiom Audit -/

#print axioms sqSimplex_mem_simplex
#print axioms sqSimplex_sign_scale_invariant
#print axioms sqSimplex_fiber_equiv_signs
#print axioms sqSimplex_fiber_card
#print axioms smoothCE_min_iff_threshold
#print axioms smoothCE_self_min_iff
#print axioms sqCE_midpoint_gap
#print axioms sqCE_flip_argmax_strict
#print axioms sqCE_nonmax_flip_counterexample
#print axioms linearHead_midpoint_witness
#print axioms sqSimplex_partial
#print axioms sqSimplex_radial_null
#print axioms sqCE_partial
#print axioms sqCE_spike_eval
#print axioms sqCE_wall_second_deriv
#print axioms sqCE_wall_positive_curv_counterexample
#print axioms sqCE_stationary_iff
#print axioms sqLoss_grad_bound
#print axioms affine_energy_bounds
#print axioms sqJac_frob_sq
#print axioms sqJac_vertex_bound
#print axioms softmaxJac_frob_sq
#print axioms softmaxJac_vertex_bound
#print axioms softmaxJac_binary_counterexample_sqrt2
#print axioms lse_convex
#print axioms lse_strict_convex_mod_const
#print axioms softmaxCE_convex
#print axioms softmaxCE_linear_empirical_convex
#print axioms softmaxCE_partial
#print axioms softmaxCE_firstOrderGap
#print axioms softmaxCE_critical_iff
#print axioms softmaxCE_sparse_no_finite_stationary
#print axioms uniformKL_logit_grad
#print axioms uniformKL_stationary_floor
#print axioms intertwiner_iff_rows
#print axioms invariant_input_constant
#print axioms sharedScorer_reindex
#print axioms sharedScorer_rename

end Stage12Math.C3
