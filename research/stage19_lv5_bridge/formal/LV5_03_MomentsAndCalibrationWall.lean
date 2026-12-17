import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# EM-FloatFormer Stage 19 LV5 Bridge: Moments, Calibration Wall, Metadata & Stage Composition
(`Stage19LV5.MomentsCalibrationWall`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e5`) formalization of the core mathematical engines
of Round 4 (`information/MOMENTS.md`), Round 5 (`adaptation/COMPOSITION.md`), and Round 6
(`information/METADATA.md`), compiled with `-DwarningAsError=true` and audited strictly against
`{propext, Classical.choice, Quot.sound}`.

## Contents
1. **Symmetric Constant-Diagonal Projection & Hypercontractive-Free Mass Lower Bound (`MOMENTS.md` Sec. 1)**:
   - `const_diag_eq_dim`
   - `parseval_span`
   - `linfty_le_sqrt_dim_l2`
   - `centered_pos_part_lower`
   - `symmetric_subspace_pos_mass_ge_inv_2D`
2. **Exact Repair of a Slightly Deleted Distribution (`MOMENTS.md` Sec. 3.1)**:
   - `deleted_hull_ball_radius`
   - `deleted_mean_drift_bound`
   - `repaired_moment_exact_and_tv`
3. **Adaptive Cheap-Preview TV Coupling, Calibration Wall & Discrete Convexity (`MOMENTS.md` Sec. 2.1 & 3.3)**:
   - `conditional_tv_cylinder_bound`
   - `tvDist_stepDist_le`
   - `m_reveal_tv_coupling_bound`
   - `m_reveal_preview_coupling_bound`
   - `probEvent_sub_le_tvDist`
   - `calibration_wall_risk_lower`
   - `discrete_pow_tangent_ineq`
   - `jensen_convex_pow_lower`
4. **External Metadata Accounting & Stage Composition (`METADATA.md` + `COMPOSITION.md`)**:
   - `saturated_fibre_pair_incompatible`
   - `metadata_zero_error_counting_lower`
   - `metadata_uncharged_instrument_impossible_witness`
   - `expensive_perfect_calibration_loses`
-/

namespace Stage19LV5.MomentsCalibrationWall

open scoped BigOperators

/-! ## Core Finite Probability, Uniform `L²`, Moment & Total Variation Primitives -/

/-- Uniform expectation `(1 / |Ω|) ∑_{x ∈ Ω} f(x)` on a finite universe `Ω`. -/
noncomputable def unifExp {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  ((1 : ℝ) / (Fintype.card Ω : ℝ)) * ∑ x : Ω, f x

/-- Uniform `L²(U)` inner product `(1 / |Ω|) ∑_{x ∈ Ω} f(x) g(x)`. -/
noncomputable def unifInner {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) : ℝ :=
  unifExp (fun x => f x * g x)

/-- Uniform squared `L²(U)` norm `(1 / |Ω|) ∑_{x ∈ Ω} f(x)²`. -/
noncomputable def unifL2Sq {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  unifExp (fun x => (f x) ^ 2)

/-- Orthonormality of a `D`-element family `e : Fin D → Ω → ℝ` in `L²(U)`. -/
def IsOrthonormalUnif {Ω : Type*} [Fintype Ω] {D : ℕ} (e : Fin D → Ω → ℝ) : Prop :=
  ∀ i j : Fin D, unifInner (e i) (e j) = if i = j then 1 else 0

/-- Projection diagonal `K(x, x) = ∑_{i=1}^D e_i(x)²`. -/
def projDiag {Ω : Type*} {D : ℕ} (e : Fin D → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i : Fin D, (e i x) ^ 2

/-- Linear combination `f(x) = ∑_{i=1}^D c_i e_i(x)` in the span of `e`. -/
def spanFn {Ω : Type*} {D : ℕ} (e : Fin D → Ω → ℝ) (c : Fin D → ℝ) (x : Ω) : ℝ :=
  ∑ i : Fin D, c i * e i x

/-- Strict positive support `{x ∈ Ω | f(x) > 0}`. -/
noncomputable def posSet {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : Finset Ω :=
  letI := Classical.decPred (fun x : Ω => 0 < f x)
  Finset.univ.filter (fun x : Ω => 0 < f x)

/-- Fraction `|{x ∈ Ω | f(x) > 0}| / |Ω|` of the finite universe where `f > 0`. -/
noncomputable def posFrac {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  ((posSet f).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Squared Euclidean norm `‖v‖₂² = ∑_i v_i²` on `ℝ^D`. -/
def eucNormSq {D : ℕ} (v : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, (v i) ^ 2

/-- Euclidean norm `‖v‖₂ = √(∑_i v_i²)` on `ℝ^D`. -/
noncomputable def eucNorm {D : ℕ} (v : Fin D → ℝ) : ℝ :=
  Real.sqrt (eucNormSq v)

/-- Finite probability distribution predicate on `Ω`. -/
def IsProbDist {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) : Prop :=
  (∀ x : Ω, 0 ≤ P x) ∧ (∑ x : Ω, P x = 1)

/-- Strict support predicate: `P(x) = 0` outside `G`. -/
def SupportedOn {Ω : Type*} (P : Ω → ℝ) (G : Finset Ω) : Prop :=
  ∀ x : Ω, x ∉ G → P x = 0

/-- Uniform probability distribution `U(x) = 1 / |Ω|`. -/
noncomputable def unifDist {Ω : Type*} [Fintype Ω] : Ω → ℝ :=
  fun _ => (1 : ℝ) / (Fintype.card Ω : ℝ)

/-- Uniform probability distribution `U_G` restricted to a subset `G ⊆ Ω`. -/
noncomputable def unifOn {Ω : Type*} [DecidableEq Ω] (G : Finset Ω) : Ω → ℝ :=
  fun x => if x ∈ G then (1 : ℝ) / (G.card : ℝ) else 0

/-- Expectation `E_P[f] = ∑_x P(x) f(x)`. -/
def expectation {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x : Ω, P x * f x

/-- Moment vector `E_P[φ] ∈ ℝ^D` with `i`-th coordinate `∑_x P(x) φ(x)_i`. -/
def momentVec {Ω : Type*} [Fintype Ω] {D : ℕ} (P : Ω → ℝ) (φ : Ω → Fin D → ℝ) : Fin D → ℝ :=
  fun i => expectation P (fun x => φ x i)

/-- Probability `P(A) = ∑_{x ∈ A} P(x)` of an event `A ⊆ Ω`. -/
def probEvent {Ω : Type*} (P : Ω → ℝ) (A : Finset Ω) : ℝ :=
  ∑ x ∈ A, P x

/-- Total variation distance `TV(P, Q) = (1/2) ∑_x |P(x) - Q(x)|`. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ x : Ω, |P x - Q x|

/-- Conditional distribution `P(· | A)` given an event `A ⊆ Ω`. -/
noncomputable def condDist {Ω : Type*} [DecidableEq Ω] (P : Ω → ℝ) (A : Finset Ω) : Ω → ℝ :=
  fun x => if x ∈ A then P x / probEvent P A else 0

/-- One-step joint extension `(P ⊗ K)(h, y) = P(h) · K(h, y)` by an adaptive transition kernel. -/
def stepDist {H Y : Type*} (P : H → ℝ) (K : H → Y → ℝ) : H × Y → ℝ :=
  fun p => P p.1 * K p.1 p.2

/-- Transcript space after `t` adaptive reveal rounds over observation alphabet `Y`. -/
def Hist (Y : Type*) : ℕ → Type _
  | 0 => PUnit
  | t + 1 => Hist Y t × Y

instance instFintypeHist (Y : Type*) [Fintype Y] : ∀ t : ℕ, Fintype (Hist Y t)
  | 0 => inferInstanceAs (Fintype PUnit)
  | t + 1 =>
    letI : Fintype (Hist Y t) := instFintypeHist Y t
    inferInstanceAs (Fintype (Hist Y t × Y))

/-- Transcript distribution after `m` adaptive rounds governed by kernels `K t : Hist Y t → Y → ℝ`. -/
def transcriptDist {Y : Type*} (K : (t : ℕ) → Hist Y t → Y → ℝ) : (m : ℕ) → Hist Y m → ℝ
  | 0 => fun _ => 1
  | m + 1 => stepDist (transcriptDist K m) (K m)

/-- Exact piecewise-linear convex envelope `L_a(s)` interpolating `j ↦ a^j` on `ℕ`. -/
noncomputable def piecewisePow (a s : ℝ) : ℝ :=
  let k : ℕ := Nat.floor s
  a ^ k + (a ^ (k + 1) - a ^ k) * (s - (k : ℝ))

/-! ## Private Algebraic & Analytic Helpers -/

private lemma sq_sum_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  set A : ℝ := ∑ i ∈ s, (a i) ^ 2
  set B : ℝ := ∑ i ∈ s, (b i) ^ 2
  set C : ℝ := ∑ i ∈ s, a i * b i
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  by_cases hA0 : A = 0
  · have ha0 : ∀ i ∈ s, a i = 0 := by
      intro i hi
      have hsq : (a i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (a j)).mp hA0 i hi
      exact sq_eq_zero_iff.mp hsq
    have hC0 : C = 0 := Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, zero_mul]
    rw [hC0, hA0]
    norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    set t : ℝ := C / A
    have hq : 0 ≤ ∑ i ∈ s, (b i - t * a i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp :
        ∑ i ∈ s, (b i - t * a i) ^ 2 = B - 2 * t * C + t ^ 2 * A := by
      have h1 :
          ∑ i ∈ s, (b i - t * a i) ^ 2 =
            ∑ i ∈ s, ((b i) ^ 2 + ((-2 * t) * (a i * b i) + t ^ 2 * (a i) ^ 2)) := by
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [A, B, C]
      ring
    rw [hexp] at hq
    have hval : B - 2 * t * C + t ^ 2 * A = B - C ^ 2 / A := by
      dsimp only [t]
      field_simp [hA0]
      ring
    rw [hval] at hq
    have hdiv : C ^ 2 / A ≤ B := by linarith
    exact ((div_le_iff₀ hA_pos).mp hdiv).trans_eq (mul_comm B A)

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (∑ i ∈ s, b i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (b i) ^ 2 := by
  have h := sq_sum_mul_le s (fun _ => (1 : ℝ)) b
  have h1 : (∑ i ∈ s, (1 : ℝ) * b i) = ∑ i ∈ s, b i :=
    Finset.sum_congr rfl fun _ _ => one_mul _
  have h2 : (∑ _i ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2] at h
  exact h

private lemma unifL2Sq_nonneg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : 0 ≤ unifL2Sq f := by
  unfold unifL2Sq unifExp
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun x _ => sq_nonneg (f x))

private lemma eucNormSq_nonneg {D : ℕ} (v : Fin D → ℝ) : 0 ≤ eucNormSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

private lemma tvDist_nonneg {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : 0 ≤ tvDist P Q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => abs_nonneg _)

private lemma tvDist_triangle {Ω : Type*} [Fintype Ω] (P Q R : Ω → ℝ) :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  have hsum : ∑ x : Ω, |P x - R x| ≤ ∑ x : Ω, (|P x - Q x| + |Q x - R x|) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hrew : P x - R x = (P x - Q x) + (Q x - R x) := by ring
    rw [hrew]
    exact abs_add_le (P x - Q x) (Q x - R x)
  rw [Finset.sum_add_distrib] at hsum
  linarith

private lemma tvDist_le_one_of_prob {Ω : Type*} [Fintype Ω] {P Q : Ω → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) : tvDist P Q ≤ 1 := by
  unfold tvDist
  have hsum : ∑ x : Ω, |P x - Q x| ≤ ∑ x : Ω, (P x + Q x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hPx := hP.1 x
    have hQx := hQ.1 x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Finset.sum_add_distrib, hP.2, hQ.2] at hsum
  linarith

private lemma isProbDist_unifOn {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Finset Ω} (hG : 0 < G.card) : IsProbDist (unifOn G) := by
  have hGne : (G.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hG)
  constructor
  · intro x
    unfold unifOn
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  · unfold unifOn
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel hGne]

private lemma sum_div_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ x ∈ s, f x / c) = (∑ x ∈ s, f x) / c := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]

private lemma isProbDist_condDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Ω → ℝ} {A : Finset Ω} (hP : IsProbDist P) (hPA : 0 < probEvent P A) :
    IsProbDist (condDist P A) := by
  have hPAne : probEvent P A ≠ 0 := ne_of_gt hPA
  constructor
  · intro x
    unfold condDist
    split_ifs
    · exact div_nonneg (hP.1 x) (le_of_lt hPA)
    · exact le_rfl
  · unfold condDist
    rw [Finset.sum_ite_mem, Finset.univ_inter, sum_div_aux]
    exact div_self hPAne

private lemma card_sdiff_univ_add {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (G : Finset Ω) :
    ((Finset.univ \ G).card : ℝ) + (G.card : ℝ) = (Fintype.card Ω : ℝ) := by
  have hnat : (Finset.univ \ G).card + G.card = Fintype.card Ω := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
    simpa [Finset.card_univ] using h
  exact_mod_cast hnat

private lemma bernoulli_sub_le_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ d : ℕ, 1 - (1 - a) * (d : ℝ) ≤ a ^ d
  | 0 => by simp
  | d + 1 => by
    have ih := bernoulli_sub_le_pow ha0 ha1 d
    have hmul : a * (1 - (1 - a) * (d : ℝ)) ≤ a * a ^ d :=
      mul_le_mul_of_nonneg_left ih ha0
    have hstep : 1 - (1 - a) * ((d + 1 : ℕ) : ℝ) ≤ a * (1 - (1 - a) * (d : ℝ)) := by
      have hdiff :
          a * (1 - (1 - a) * (d : ℝ)) - (1 - (1 - a) * ((d + 1 : ℕ) : ℝ)) =
            (1 - a) ^ 2 * (d : ℝ) := by
        push_cast; ring
      have hnn : 0 ≤ (1 - a) ^ 2 * (d : ℝ) := by positivity
      linarith
    calc 1 - (1 - a) * ((d + 1 : ℕ) : ℝ)
        ≤ a * (1 - (1 - a) * (d : ℝ)) := hstep
      _ ≤ a * a ^ d := hmul
      _ = a ^ (d + 1) := by ring

private lemma pow_mul_one_add_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ d : ℕ, a ^ d * (1 + (1 - a) * (d : ℝ)) ≤ 1
  | 0 => by simp
  | d + 1 => by
    have ih := pow_mul_one_add_le_one ha0 ha1 d
    have hap : 0 ≤ a ^ d := pow_nonneg ha0 d
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hdiff :
        a * (1 + (1 - a) * ((d + 1 : ℕ) : ℝ)) - (1 + (1 - a) * (d : ℝ)) =
          -((1 - a) ^ 2 * (1 + (d : ℝ))) := by
      push_cast
      ring
    have hle : a * (1 + (1 - a) * ((d + 1 : ℕ) : ℝ)) ≤ 1 + (1 - a) * (d : ℝ) := by
      have hnonneg : 0 ≤ (1 - a) ^ 2 * (1 + (d : ℝ)) := by positivity
      linarith
    calc a ^ (d + 1) * (1 + (1 - a) * ((d + 1 : ℕ) : ℝ))
        = a ^ d * (a * (1 + (1 - a) * ((d + 1 : ℕ) : ℝ))) := by ring
      _ ≤ a ^ d * (1 + (1 - a) * (d : ℝ)) := mul_le_mul_of_nonneg_left hle hap
      _ ≤ 1 := ih

/-! ## Section 1: Symmetric Constant-Diagonal Projection & Hypercontractive-Free Mass Lower Bound -/

/-- **Theorem 1 (`const_diag_eq_dim`, `MOMENTS.md` Sec. 1)**:
For any finite universe `Ω` of cardinality `N > 0` and any `L²(U)`-orthonormal family
`e₁, …, e_D : Ω → ℝ` whose projection diagonal `∑_i e_i(x)²` takes a constant value `κ` across
all `x ∈ Ω`, that constant must equal the dimension `D`. -/
theorem const_diag_eq_dim {Ω : Type*} [Fintype Ω] (hN : 0 < Fintype.card Ω)
    {D : ℕ} (e : Fin D → Ω → ℝ) (horth : IsOrthonormalUnif e)
    (κ : ℝ) (hdiag : ∀ x : Ω, projDiag e x = κ) :
    κ = (D : ℝ) := by
  have hNne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hlhs : unifExp (projDiag e) = κ := by
    unfold unifExp
    have hsum : (∑ x : Ω, projDiag e x) = (Fintype.card Ω : ℝ) * κ := by
      calc ∑ x : Ω, projDiag e x = ∑ _x : Ω, κ := Finset.sum_congr rfl fun x _ => hdiag x
        _ = (Fintype.card Ω : ℝ) * κ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum]
    field_simp [hNne]
  have hrhs : unifExp (projDiag e) = (D : ℝ) := by
    unfold unifExp projDiag
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ i : Fin D, ((1 : ℝ) / (Fintype.card Ω : ℝ)) * ∑ x : Ω, (e i x) ^ 2 = 1 := by
      intro i
      have hi := horth i i
      simp only [ite_true] at hi
      calc ((1 : ℝ) / (Fintype.card Ω : ℝ)) * ∑ x : Ω, (e i x) ^ 2
          = ((1 : ℝ) / (Fintype.card Ω : ℝ)) * ∑ x : Ω, e i x * e i x := by
            congr 1; exact Finset.sum_congr rfl fun x _ => sq (e i x)
        _ = unifInner (e i) (e i) := rfl
        _ = 1 := hi
    calc ∑ i : Fin D, ((1 : ℝ) / (Fintype.card Ω : ℝ)) * ∑ x : Ω, (e i x) ^ 2
        = ∑ _i : Fin D, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hterm i
      _ = (D : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact hlhs.symm.trans hrhs

/-- **Theorem 2 (`parseval_span`)**:
Exact Parseval identity in `L²(U)`: for any `L²(U)`-orthonormal family `e : Fin D → Ω → ℝ`
and coefficients `c : Fin D → ℝ`, `E_U[(∑_i c_i e_i)²] = ∑_i c_i²`. -/
theorem parseval_span {Ω : Type*} [Fintype Ω] {D : ℕ}
    (e : Fin D → Ω → ℝ) (horth : IsOrthonormalUnif e) (c : Fin D → ℝ) :
    unifL2Sq (spanFn e c) = ∑ i : Fin D, (c i) ^ 2 := by
  unfold unifL2Sq unifExp spanFn
  have hsq : ∀ x : Ω,
      (∑ i : Fin D, c i * e i x) ^ 2 =
        ∑ i : Fin D, ∑ j : Fin D, (c i * c j) * (e i x * e j x) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc ((1 : ℝ) / (Fintype.card Ω : ℝ)) * ∑ x : Ω, (∑ i : Fin D, c i * e i x) ^ 2
      = ((1 : ℝ) / (Fintype.card Ω : ℝ)) *
          ∑ x : Ω, ∑ i : Fin D, ∑ j : Fin D, (c i * c j) * (e i x * e j x) := by
        congr 1; exact Finset.sum_congr rfl fun x _ => hsq x
    _ = ((1 : ℝ) / (Fintype.card Ω : ℝ)) *
          ∑ i : Fin D, ∑ x : Ω, ∑ j : Fin D, (c i * c j) * (e i x * e j x) := by
        rw [Finset.sum_comm]
    _ = ∑ i : Fin D,
          ((1 : ℝ) / (Fintype.card Ω : ℝ)) *
            ∑ j : Fin D, ∑ x : Ω, (c i * c j) * (e i x * e j x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ i : Fin D, ∑ j : Fin D, (c i * c j) * unifInner (e i) (e j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold unifInner unifExp
        rw [← Finset.mul_sum]
        ring
    _ = ∑ i : Fin D, ∑ j : Fin D, (c i * c j) * (if i = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [horth i j]
    _ = ∑ i : Fin D, (c i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [sq]

/-- **Theorem 3 (`linfty_le_sqrt_dim_l2`, `MOMENTS.md` Sec. 1)**:
For any function `f = ∑_i c_i e_i` in the span of a constant-diagonal `L²(U)`-orthonormal
family `e₁, …, e_D`, every point `x ∈ Ω` satisfies the sharp `L^∞`–`L²` envelope
`(f x)² ≤ D · E_U[f²]` and `|f x| ≤ √D · √(E_U[f²])`. -/
theorem linfty_le_sqrt_dim_l2 {Ω : Type*} [Fintype Ω] (hN : 0 < Fintype.card Ω)
    {D : ℕ} (e : Fin D → Ω → ℝ) (horth : IsOrthonormalUnif e)
    (κ : ℝ) (hdiag : ∀ x : Ω, projDiag e x = κ) (c : Fin D → ℝ) (x : Ω) :
    (spanFn e c x) ^ 2 ≤ (D : ℝ) * unifL2Sq (spanFn e c) ∧
    |spanFn e c x| ≤ Real.sqrt (D : ℝ) * Real.sqrt (unifL2Sq (spanFn e c)) := by
  have hκ : κ = (D : ℝ) := const_diag_eq_dim hN e horth κ hdiag
  have hparseval : unifL2Sq (spanFn e c) = ∑ i : Fin D, (c i) ^ 2 := parseval_span e horth c
  have hsq : (spanFn e c x) ^ 2 ≤ (D : ℝ) * unifL2Sq (spanFn e c) := by
    have hcs := sq_sum_mul_le Finset.univ c (fun i => e i x)
    have hdiagx : (∑ i : Fin D, (e i x) ^ 2) = (D : ℝ) := by
      change projDiag e x = (D : ℝ)
      rw [hdiag x, hκ]
    change (∑ i : Fin D, c i * e i x) ^ 2 ≤ (D : ℝ) * unifL2Sq (spanFn e c)
    rw [hparseval, mul_comm (D : ℝ), ← hdiagx]
    exact hcs
  have habs : |spanFn e c x| ≤ Real.sqrt (D : ℝ) * Real.sqrt (unifL2Sq (spanFn e c)) := by
    calc |spanFn e c x|
        = Real.sqrt ((spanFn e c x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((D : ℝ) * unifL2Sq (spanFn e c)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (D : ℝ) * Real.sqrt (unifL2Sq (spanFn e c)) :=
          Real.sqrt_mul (Nat.cast_nonneg D) _
  exact ⟨hsq, habs⟩

/-- **Theorem 4 (`centered_pos_part_lower`, `MOMENTS.md` Sec. 1)**:
Hypercontractive-free positive-part and positive-mass lower bound: for any centered function
`f : Ω → ℝ` (`∑_x f(x) = 0`) with `E_U[f²] ≥ s²` (`s > 0`) and `|f(x)| ≤ M` (`M > 0`),
`E_U[max(f, 0)] ≥ s² / (2 M)` and `|{x | f(x) > 0}| / |Ω| ≥ s² / (2 M²)`. -/
theorem centered_pos_part_lower {Ω : Type*} [Fintype Ω] (hN : 0 < Fintype.card Ω)
    (f : Ω → ℝ) (s M : ℝ) (hM : 0 < M)
    (hcent : ∑ x : Ω, f x = 0) (hl2 : s ^ 2 ≤ unifL2Sq f) (hbound : ∀ x : Ω, |f x| ≤ M) :
    s ^ 2 / (2 * M) ≤ unifExp (fun x => max (f x) 0) ∧
    s ^ 2 / (2 * M ^ 2) ≤ posFrac f := by
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hN
  have hinv_nonneg : 0 ≤ (1 : ℝ) / (Fintype.card Ω : ℝ) := div_nonneg zero_le_one (le_of_lt hNpos)
  have hsplit : ∀ x : Ω, f x = max (f x) 0 - max (-f x) 0 := by
    intro x
    by_cases hx : 0 ≤ f x
    · rw [max_eq_left hx, max_eq_right (by linarith : -f x ≤ 0)]; ring
    · have hx' : f x ≤ 0 := le_of_not_ge hx
      rw [max_eq_right hx', max_eq_left (by linarith : 0 ≤ -f x)]; ring
  have habs_split : ∀ x : Ω, |f x| = max (f x) 0 + max (-f x) 0 := by
    intro x
    by_cases hx : 0 ≤ f x
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith : -f x ≤ 0)]; ring
    · have hx' : f x ≤ 0 := le_of_not_ge hx
      rw [abs_of_nonpos hx', max_eq_right hx', max_eq_left (by linarith : 0 ≤ -f x)]; ring
  have hbal : (∑ x : Ω, max (f x) 0) = ∑ x : Ω, max (-f x) 0 := by
    have h0 : (∑ x : Ω, (max (f x) 0 - max (-f x) 0)) = 0 := by
      calc ∑ x : Ω, (max (f x) 0 - max (-f x) 0)
          = ∑ x : Ω, f x := Finset.sum_congr rfl fun x _ => (hsplit x).symm
        _ = 0 := hcent
    rw [Finset.sum_sub_distrib] at h0
    linarith
  have hsum_abs : (∑ x : Ω, |f x|) = 2 * ∑ x : Ω, max (f x) 0 := by
    calc ∑ x : Ω, |f x|
        = ∑ x : Ω, (max (f x) 0 + max (-f x) 0) := Finset.sum_congr rfl fun x _ => habs_split x
      _ = (∑ x : Ω, max (f x) 0) + ∑ x : Ω, max (-f x) 0 := Finset.sum_add_distrib
      _ = 2 * ∑ x : Ω, max (f x) 0 := by rw [← hbal]; ring
  have hl2_le : unifL2Sq f ≤ 2 * M * unifExp (fun x => max (f x) 0) := by
    unfold unifL2Sq unifExp
    have hsum_sq : ∑ x : Ω, (f x) ^ 2 ≤ M * ∑ x : Ω, |f x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      calc (f x) ^ 2 = |f x| * |f x| := by rw [← sq_abs, sq]
        _ ≤ M * |f x| := mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
    calc ((1 : ℝ) / (Fintype.card Ω : ℝ)) * ∑ x : Ω, (f x) ^ 2
        ≤ ((1 : ℝ) / (Fintype.card Ω : ℝ)) * (M * ∑ x : Ω, |f x|) :=
          mul_le_mul_of_nonneg_left hsum_sq hinv_nonneg
      _ = ((1 : ℝ) / (Fintype.card Ω : ℝ)) * (M * (2 * ∑ x : Ω, max (f x) 0)) := by
          rw [hsum_abs]
      _ = 2 * M * (((1 : ℝ) / (Fintype.card Ω : ℝ)) * ∑ x : Ω, max (f x) 0) := by ring
  have hpos_part : s ^ 2 / (2 * M) ≤ unifExp (fun x => max (f x) 0) := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * M)]
    nlinarith [hl2, hl2_le]
  have hpos_upper : unifExp (fun x => max (f x) 0) ≤ posFrac f * M := by
    let := Classical.decPred (fun x : Ω => 0 < f x)
    have hpt : ∀ x : Ω, max (f x) 0 ≤ if 0 < f x then M else 0 := by
      intro x
      by_cases hx : 0 < f x
      · rw [ite_eq_left hx, max_eq_left (le_of_lt hx)]
        exact le_trans (le_abs_self (f x)) (hbound x)
      · rw [ite_eq_right hx, max_eq_right (le_of_not_gt hx)]
    have hsum_le : ∑ x : Ω, max (f x) 0 ≤ ((posSet f).card : ℝ) * M := by
      calc ∑ x : Ω, max (f x) 0
          ≤ ∑ x : Ω, (if 0 < f x then M else 0) := Finset.sum_le_sum fun x _ => hpt x
        _ = ∑ _x ∈ Finset.univ.filter (fun x : Ω => 0 < f x), M := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        _ = ((posSet f).card : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul]
            rfl
    unfold unifExp posFrac
    calc ((1 : ℝ) / (Fintype.card Ω : ℝ)) * ∑ x : Ω, max (f x) 0
        ≤ ((1 : ℝ) / (Fintype.card Ω : ℝ)) * (((posSet f).card : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsum_le hinv_nonneg
      _ = ((posSet f).card : ℝ) / (Fintype.card Ω : ℝ) * M := by ring
  have hfrac : s ^ 2 / (2 * M ^ 2) ≤ posFrac f := by
    have h1 : s ^ 2 / (2 * M) ≤ posFrac f * M := le_trans hpos_part hpos_upper
    rw [div_le_iff₀ (by positivity : 0 < 2 * M ^ 2)]
    have h2 : s ^ 2 ≤ posFrac f * M * (2 * M) := (div_le_iff₀ (by positivity : 0 < 2 * M)).mp h1
    nlinarith
  exact ⟨hpos_part, hfrac⟩

/-- **Theorem 5 (`symmetric_subspace_pos_mass_ge_inv_2D`, `MOMENTS.md` Sec. 1)**:
For any nonzero centered function `f = ∑_i c_i e_i` in a `D`-dimensional constant-diagonal
orthonormal subspace (`D > 0`), its positive-part expectation satisfies
`E_U[max(f, 0)] ≥ ‖f‖_{L²(U)} / (2 √D)` and its positive support has uniform mass
`|{x ∈ Ω | f(x) > 0}| / |Ω| ≥ 1 / (2 D)`. -/
theorem symmetric_subspace_pos_mass_ge_inv_2D {Ω : Type*} [Fintype Ω] (hN : 0 < Fintype.card Ω)
    {D : ℕ} (hD : 0 < D) (e : Fin D → Ω → ℝ) (horth : IsOrthonormalUnif e)
    (κ : ℝ) (hdiag : ∀ x : Ω, projDiag e x = κ) (c : Fin D → ℝ)
    (hcent : ∑ x : Ω, spanFn e c x = 0) (hne : ∃ x : Ω, spanFn e c x ≠ 0) :
    Real.sqrt (unifL2Sq (spanFn e c)) / (2 * Real.sqrt (D : ℝ)) ≤
      unifExp (fun x => max (spanFn e c x) 0) ∧
    (1 : ℝ) / (2 * (D : ℝ)) ≤ posFrac (spanFn e c) := by
  set f := spanFn e c
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hN
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrtD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hl2_pos : 0 < unifL2Sq f := by
    rcases hne with ⟨x₀, hx₀⟩
    unfold unifL2Sq unifExp
    have hterm : 0 < (f x₀) ^ 2 := sq_pos_of_ne_zero hx₀
    have hsum_ge : (f x₀) ^ 2 ≤ ∑ x : Ω, (f x) ^ 2 :=
      Finset.single_le_sum (fun x _ => sq_nonneg (f x)) (Finset.mem_univ x₀)
    exact mul_pos (div_pos zero_lt_one hNpos) (lt_of_lt_of_le hterm hsum_ge)
  set s : ℝ := Real.sqrt (unifL2Sq f)
  have hs : 0 < s := Real.sqrt_pos.mpr hl2_pos
  have hs_sq : s ^ 2 = unifL2Sq f := Real.sq_sqrt (le_of_lt hl2_pos)
  set M : ℝ := Real.sqrt (D : ℝ) * s
  have hM : 0 < M := mul_pos hsqrtD_pos hs
  have hbound : ∀ x : Ω, |f x| ≤ M := fun x => (linfty_le_sqrt_dim_l2 hN e horth κ hdiag c x).2
  have hcore := centered_pos_part_lower hN f s M hM hcent (le_of_eq hs_sq) hbound
  have hpart_eq : s ^ 2 / (2 * M) = s / (2 * Real.sqrt (D : ℝ)) := by
    dsimp only [M]
    have hsne : s ≠ 0 := ne_of_gt hs
    have hdne : Real.sqrt (D : ℝ) ≠ 0 := ne_of_gt hsqrtD_pos
    field_simp [hsne, hdne]
  have hfrac_eq : s ^ 2 / (2 * M ^ 2) = 1 / (2 * (D : ℝ)) := by
    dsimp only [M]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hDpos)]
    have hs2ne : s ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hs)
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
    field_simp [hs2ne, hDne]
  rw [hpart_eq] at hcore
  rw [hfrac_eq] at hcore
  exact hcore

/-! ## Section 2: Exact Repair of a Slightly Deleted Distribution (`MOMENTS.md` Sec. 3.1) -/

/-- **Theorem 6 (`deleted_hull_ball_radius`, `MOMENTS.md` Sec. 3.1)**:
After deleting a subset of uniform mass at most `δ ≤ 1 / (16 D)` (`D ≥ 1`) from `Ω`, any
centered unit-`L²` function `f = ∑_i c_i e_i` in the constant-diagonal orthonormal subspace `V`:
1. If `f(x) ≤ 1 / (4 √D)` on all surviving points `x ∈ G`, then
   `E_U[max(f, 0)] ≤ 5 / (16 √D) < 1 / (2 √D)`;
2. Consequently, there exists `x ∈ G` with `f(x) > 1 / (4 √D)` (certifying the open Euclidean
   ball of radius `1 / (4 √D)` inside the moment hull of `G`). -/
theorem deleted_hull_ball_radius {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hN : 0 < Fintype.card Ω) {D : ℕ} (hD : 0 < D)
    (e : Fin D → Ω → ℝ) (horth : IsOrthonormalUnif e)
    (κ : ℝ) (hdiag : ∀ x : Ω, projDiag e x = κ) (c : Fin D → ℝ)
    (hcent : ∑ x : Ω, spanFn e c x = 0) (hunit : unifL2Sq (spanFn e c) = 1)
    (G : Finset Ω) (δ : ℝ)
    (hdel : ((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ) ≤ δ)
    (hδ : δ ≤ 1 / (16 * (D : ℝ))) :
    ((∀ x ∈ G, spanFn e c x ≤ 1 / (4 * Real.sqrt (D : ℝ))) →
      unifExp (fun x => max (spanFn e c x) 0) ≤ 5 / (16 * Real.sqrt (D : ℝ)) ∧
      5 / (16 * Real.sqrt (D : ℝ)) < 1 / (2 * Real.sqrt (D : ℝ))) ∧
    (∃ x ∈ G, 1 / (4 * Real.sqrt (D : ℝ)) < spanFn e c x) := by
  set f := spanFn e c
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hNpos
  have hinv_nonneg : 0 ≤ (1 : ℝ) / (Fintype.card Ω : ℝ) := div_nonneg zero_le_one (le_of_lt hNpos)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrtD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hsqrtD_ne : Real.sqrt (D : ℝ) ≠ 0 := ne_of_gt hsqrtD_pos
  have hbound : ∀ x : Ω, |f x| ≤ Real.sqrt (D : ℝ) := by
    intro x
    have h := (linfty_le_sqrt_dim_l2 hN e horth κ hdiag c x).2
    rw [hunit, Real.sqrt_one, mul_one] at h
    exact h
  have hlower : 1 / (2 * Real.sqrt (D : ℝ)) ≤ unifExp (fun x => max (f x) 0) := by
    have h := (centered_pos_part_lower hN f 1 (Real.sqrt (D : ℝ)) hsqrtD_pos
      hcent (by rw [hunit]; norm_num) hbound).1
    simpa using h
  have hstrict : 5 / (16 * Real.sqrt (D : ℝ)) < 1 / (2 * Real.sqrt (D : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hupper : (∀ x ∈ G, f x ≤ 1 / (4 * Real.sqrt (D : ℝ))) →
      unifExp (fun x => max (f x) 0) ≤ 5 / (16 * Real.sqrt (D : ℝ)) := by
    intro hGmax
    have hsplit_sum :
        (∑ x : Ω, max (f x) 0) =
          (∑ x ∈ Finset.univ \ G, max (f x) 0) + ∑ x ∈ G, max (f x) 0 := by
      exact (Finset.sum_sdiff (Finset.subset_univ G)).symm
    have hGsum : ∑ x ∈ G, max (f x) 0 ≤ (G.card : ℝ) * (1 / (4 * Real.sqrt (D : ℝ))) := by
      calc ∑ x ∈ G, max (f x) 0
          ≤ ∑ _x ∈ G, (1 / (4 * Real.sqrt (D : ℝ))) := by
            refine Finset.sum_le_sum fun x hx => ?_
            exact max_le (hGmax x hx) (by positivity)
        _ = (G.card : ℝ) * (1 / (4 * Real.sqrt (D : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hBsum : ∑ x ∈ Finset.univ \ G, max (f x) 0 ≤
        ((Finset.univ \ G).card : ℝ) * Real.sqrt (D : ℝ) := by
      calc ∑ x ∈ Finset.univ \ G, max (f x) 0
          ≤ ∑ _x ∈ Finset.univ \ G, Real.sqrt (D : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact max_le (le_trans (le_abs_self (f x)) (hbound x)) (le_of_lt hsqrtD_pos)
        _ = ((Finset.univ \ G).card : ℝ) * Real.sqrt (D : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hGfrac : (G.card : ℝ) / (Fintype.card Ω : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast (Finset.card_le_univ G)
    have hδmul : δ * Real.sqrt (D : ℝ) ≤ 1 / (16 * Real.sqrt (D : ℝ)) := by
      have h1 : δ * Real.sqrt (D : ℝ) ≤ (1 / (16 * (D : ℝ))) * Real.sqrt (D : ℝ) :=
        mul_le_mul_of_nonneg_right hδ (le_of_lt hsqrtD_pos)
      have h2 : (1 / (16 * (D : ℝ))) * Real.sqrt (D : ℝ) = 1 / (16 * Real.sqrt (D : ℝ)) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
        have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (le_of_lt hDpos)
        nlinarith
      linarith
    unfold unifExp
    rw [hsplit_sum]
    have hcomb :
        ((1 : ℝ) / (Fintype.card Ω : ℝ)) *
            ((∑ x ∈ Finset.univ \ G, max (f x) 0) + ∑ x ∈ G, max (f x) 0)
          ≤ (((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ)) * Real.sqrt (D : ℝ) +
            ((G.card : ℝ) / (Fintype.card Ω : ℝ)) * (1 / (4 * Real.sqrt (D : ℝ))) := by
      have hsum_tot := add_le_add hBsum hGsum
      have hmul := mul_le_mul_of_nonneg_left hsum_tot hinv_nonneg
      calc ((1 : ℝ) / (Fintype.card Ω : ℝ)) *
              ((∑ x ∈ Finset.univ \ G, max (f x) 0) + ∑ x ∈ G, max (f x) 0)
          ≤ ((1 : ℝ) / (Fintype.card Ω : ℝ)) *
              (((Finset.univ \ G).card : ℝ) * Real.sqrt (D : ℝ) +
                (G.card : ℝ) * (1 / (4 * Real.sqrt (D : ℝ)))) := hmul
        _ = (((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ)) * Real.sqrt (D : ℝ) +
              ((G.card : ℝ) / (Fintype.card Ω : ℝ)) * (1 / (4 * Real.sqrt (D : ℝ))) := by
            field_simp [hNne]
    have htermB :
        (((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ)) * Real.sqrt (D : ℝ) ≤
          1 / (16 * Real.sqrt (D : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right hdel (le_of_lt hsqrtD_pos)) hδmul
    have htermG :
        ((G.card : ℝ) / (Fintype.card Ω : ℝ)) * (1 / (4 * Real.sqrt (D : ℝ))) ≤
          1 / (4 * Real.sqrt (D : ℝ)) := by
      calc ((G.card : ℝ) / (Fintype.card Ω : ℝ)) * (1 / (4 * Real.sqrt (D : ℝ)))
          ≤ 1 * (1 / (4 * Real.sqrt (D : ℝ))) :=
            mul_le_mul_of_nonneg_right hGfrac (by positivity)
        _ = 1 / (4 * Real.sqrt (D : ℝ)) := one_mul _
    have hadd_eq :
        1 / (16 * Real.sqrt (D : ℝ)) + 1 / (4 * Real.sqrt (D : ℝ)) =
          5 / (16 * Real.sqrt (D : ℝ)) := by
      field_simp [hsqrtD_ne]
      ring
    linarith
  refine ⟨fun hGmax => ⟨hupper hGmax, hstrict⟩, ?_⟩
  by_contra hno
  push Not at hno
  have hup := hupper hno
  linarith

/-- **Theorem 7 (`deleted_mean_drift_bound`, `MOMENTS.md` Sec. 3.1)**:
For any feature map `φ : Ω → ℝ^D` with uniform mean `μ = E_U[φ]` whose centered coordinates
`e_i(x) = φ(x)_i - μ_i` satisfy `∑_i e_i(x)² = D` everywhere, deleting a subset of uniform mass
at most `δ < 1` leaves `G` nonempty and shifts the surviving uniform mean `μ_G = E_{U_G}[φ]` by
at most `‖μ_G - μ‖₂ ≤ δ √D / (1 - δ)`. -/
theorem deleted_mean_drift_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hN : 0 < Fintype.card Ω) {D : ℕ} (φ : Ω → Fin D → ℝ)
    (hdiag : ∀ x : Ω, ∑ i : Fin D, (φ x i - momentVec unifDist φ i) ^ 2 = (D : ℝ))
    (G : Finset Ω) (δ : ℝ)
    (hdel : ((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ) ≤ δ)
    (hδlt : δ < 1) :
    0 < G.card ∧
    eucNorm (fun i => momentVec (unifOn G) φ i - momentVec unifDist φ i) ≤
      δ * Real.sqrt (D : ℝ) / (1 - δ) := by
  set μ := momentVec unifDist φ
  set B := Finset.univ \ G
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hNpos
  have hcard_add : (B.card : ℝ) + (G.card : ℝ) = (Fintype.card Ω : ℝ) := card_sdiff_univ_add G
  have hBfrac_lt : (B.card : ℝ) / (Fintype.card Ω : ℝ) < 1 := lt_of_le_of_lt hdel hδlt
  have hGpos_r : (0 : ℝ) < (G.card : ℝ) := by
    have hBlt : (B.card : ℝ) < (Fintype.card Ω : ℝ) := (div_lt_one hNpos).mp hBfrac_lt
    linarith
  have hGpos : 0 < G.card := by exact_mod_cast hGpos_r
  have hGne : (G.card : ℝ) ≠ 0 := ne_of_gt hGpos_r
  have hcent : ∀ i : Fin D, ∑ x : Ω, (φ x i - μ i) = 0 := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hμi : μ i = ((1 : ℝ) / (Fintype.card Ω : ℝ)) * ∑ x : Ω, φ x i := by
      dsimp only [μ, momentVec, expectation, unifDist]
      rw [← Finset.mul_sum]
    rw [hμi]
    field_simp [hNne]
    ring
  have hdrift_coord : ∀ i : Fin D,
      momentVec (unifOn G) φ i - μ i = -(((1 : ℝ) / (G.card : ℝ)) * ∑ x ∈ B, (φ x i - μ i)) := by
    intro i
    have hsplit : (∑ x ∈ B, (φ x i - μ i)) + ∑ x ∈ G, (φ x i - μ i) = 0 := by
      rw [Finset.sum_sdiff (Finset.subset_univ G)]
      exact hcent i
    have hGsum_eq : ∑ x ∈ G, (φ x i - μ i) = -(∑ x ∈ B, (φ x i - μ i)) := by linarith
    have hprobG := isProbDist_unifOn hGpos
    have hμG_sub : momentVec (unifOn G) φ i - μ i =
        ((1 : ℝ) / (G.card : ℝ)) * ∑ x ∈ G, (φ x i - μ i) := by
      unfold momentVec expectation unifOn
      have h1 : (∑ x : Ω, (if x ∈ G then (1 : ℝ) / (G.card : ℝ) else 0) * φ x i) =
          ((1 : ℝ) / (G.card : ℝ)) * ∑ x ∈ G, φ x i := by
        have hrew : (∑ x : Ω, (if x ∈ G then (1 : ℝ) / (G.card : ℝ) else 0) * φ x i) =
            ∑ x : Ω, (if x ∈ G then ((1 : ℝ) / (G.card : ℝ)) * φ x i else 0) :=
          Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp [hGne]
    rw [hμG_sub, hGsum_eq]
    ring
  have hnorm_sq : eucNormSq (fun i => momentVec (unifOn G) φ i - μ i) ≤
      ((B.card : ℝ) / (G.card : ℝ)) ^ 2 * (D : ℝ) := by
    unfold eucNormSq
    have hrew :
        ∑ i : Fin D, (momentVec (unifOn G) φ i - μ i) ^ 2 =
          ((1 : ℝ) / (G.card : ℝ)) ^ 2 * ∑ i : Fin D, (∑ x ∈ B, (φ x i - μ i)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdrift_coord i]
      ring
    have hsum_cs :
        ∑ i : Fin D, (∑ x ∈ B, (φ x i - μ i)) ^ 2 ≤ (B.card : ℝ) ^ 2 * (D : ℝ) := by
      calc ∑ i : Fin D, (∑ x ∈ B, (φ x i - μ i)) ^ 2
          ≤ ∑ i : Fin D, (B.card : ℝ) * ∑ x ∈ B, (φ x i - μ i) ^ 2 :=
            Finset.sum_le_sum fun i _ => sq_sum_le_card_mul_sum_sq B (fun x => φ x i - μ i)
        _ = (B.card : ℝ) * ∑ i : Fin D, ∑ x ∈ B, (φ x i - μ i) ^ 2 := by rw [← Finset.mul_sum]
        _ = (B.card : ℝ) * ∑ x ∈ B, ∑ i : Fin D, (φ x i - μ i) ^ 2 := by rw [Finset.sum_comm]
        _ = (B.card : ℝ) * ∑ _x ∈ B, (D : ℝ) := by
            congr 1; exact Finset.sum_congr rfl fun x _ => hdiag x
        _ = (B.card : ℝ) ^ 2 * (D : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hrew]
    calc ((1 : ℝ) / (G.card : ℝ)) ^ 2 * ∑ i : Fin D, (∑ x ∈ B, (φ x i - μ i)) ^ 2
        ≤ ((1 : ℝ) / (G.card : ℝ)) ^ 2 * ((B.card : ℝ) ^ 2 * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_cs (sq_nonneg _)
      _ = ((B.card : ℝ) / (G.card : ℝ)) ^ 2 * (D : ℝ) := by ring
  have hratio : (B.card : ℝ) / (G.card : ℝ) ≤ δ / (1 - δ) := by
    have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδlt
    rw [div_le_div_iff₀ hGpos_r h1mδ_pos]
    have hB_le : (B.card : ℝ) ≤ δ * (Fintype.card Ω : ℝ) := (div_le_iff₀ hNpos).mp hdel
    nlinarith [hcard_add, hB_le]
  have hnorm_le : eucNorm (fun i => momentVec (unifOn G) φ i - μ i) ≤
      δ * Real.sqrt (D : ℝ) / (1 - δ) := by
    unfold eucNorm
    have hBG_nonneg : 0 ≤ (B.card : ℝ) / (G.card : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hGpos_r)
    calc Real.sqrt (eucNormSq (fun i => momentVec (unifOn G) φ i - μ i))
        ≤ Real.sqrt (((B.card : ℝ) / (G.card : ℝ)) ^ 2 * (D : ℝ)) := Real.sqrt_le_sqrt hnorm_sq
      _ = ((B.card : ℝ) / (G.card : ℝ)) * Real.sqrt (D : ℝ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hBG_nonneg]
      _ ≤ (δ / (1 - δ)) * Real.sqrt (D : ℝ) :=
          mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg _)
      _ = δ * Real.sqrt (D : ℝ) / (1 - δ) := by ring
  exact ⟨hGpos, hnorm_le⟩

/-- **Theorem 8 (`repaired_moment_exact_and_tv`, `MOMENTS.md` Sec. 3.1)**:
Given deleted fraction `0 < δ ≤ 1 / (16 D)` (`D ≥ 1`), setting `ℓ = 8 D δ`, if `P_C` is a
probability distribution supported on `G` with repair target moment
`μ_C = μ + ((1 - ℓ) / ℓ) (μ - μ_G)` and `‖μ_G - μ‖₂ ≤ δ √D / (1 - δ)`, then:
1. `0 < ℓ ≤ 1 / 2`;
2. `‖μ_C - μ‖₂ ≤ 1 / (8 √D) ≤ 1 / (4 √D)` (strictly inside the certified moment hull ball);
3. `P₀ = (1 - ℓ) U_G + ℓ P_C` is a valid probability distribution strictly supported on `G`;
4. `E_{P₀}[φ] = μ` (exact moment restoration);
5. `TV(P₀, U) ≤ (1 + 8 D) δ`. -/
theorem repaired_moment_exact_and_tv {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hN : 0 < Fintype.card Ω) {D : ℕ} (hD : 0 < D)
    (G : Finset Ω) (δ : ℝ) (hδpos : 0 < δ) (hδle : δ ≤ 1 / (16 * (D : ℝ)))
    (hdel : ((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ) ≤ δ)
    (φ : Ω → Fin D → ℝ) (P_C : Ω → ℝ)
    (hPC_prob : IsProbDist P_C) (hPC_supp : SupportedOn P_C G)
    (hμG_drift :
      eucNorm (fun i => momentVec (unifOn G) φ i - momentVec unifDist φ i) ≤
        δ * Real.sqrt (D : ℝ) / (1 - δ))
    (hμC : ∀ i : Fin D,
      momentVec P_C φ i =
        momentVec unifDist φ i +
          ((1 - 8 * (D : ℝ) * δ) / (8 * (D : ℝ) * δ)) *
            (momentVec unifDist φ i - momentVec (unifOn G) φ i)) :
    let ℓ : ℝ := 8 * (D : ℝ) * δ
    let P₀ : Ω → ℝ := fun x => (1 - ℓ) * unifOn G x + ℓ * P_C x
    (0 < ℓ ∧ ℓ ≤ 1 / 2) ∧
    (eucNorm (fun i => momentVec P_C φ i - momentVec unifDist φ i) ≤
        1 / (8 * Real.sqrt (D : ℝ)) ∧
      eucNorm (fun i => momentVec P_C φ i - momentVec unifDist φ i) ≤
        1 / (4 * Real.sqrt (D : ℝ))) ∧
    (IsProbDist P₀ ∧ SupportedOn P₀ G) ∧
    momentVec P₀ φ = momentVec unifDist φ ∧
    tvDist P₀ unifDist ≤ (1 + 8 * (D : ℝ)) * δ := by
  dsimp only
  set ℓ : ℝ := 8 * (D : ℝ) * δ
  set P₀ : Ω → ℝ := fun x => (1 - ℓ) * unifOn G x + ℓ * P_C x
  set μ := momentVec unifDist φ
  set μ_G := momentVec (unifOn G) φ
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hNpos
  have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le zero_lt_one hDge1
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
  have hsqrtD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hsqrtD_ne : Real.sqrt (D : ℝ) ≠ 0 := ne_of_gt hsqrtD_pos
  have hℓ_pos : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hℓ_ne : ℓ ≠ 0 := ne_of_gt hℓ_pos
  have hℓ_le : ℓ ≤ 1 / 2 := by
    dsimp only [ℓ]
    have hmul : 8 * (D : ℝ) * δ ≤ 8 * (D : ℝ) * (1 / (16 * (D : ℝ))) :=
      mul_le_mul_of_nonneg_left hδle (by positivity)
    have hsimp : 8 * (D : ℝ) * (1 / (16 * (D : ℝ))) = 1 / 2 := by
      field_simp [hDne]
      ring
    linarith
  have h1mℓ_nonneg : 0 ≤ 1 - ℓ := by linarith
  have hδlt1 : δ < 1 := by
    have h1 : 1 / (16 * (D : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδlt1
  have hcard_add : ((Finset.univ \ G).card : ℝ) + (G.card : ℝ) = (Fintype.card Ω : ℝ) :=
    card_sdiff_univ_add G
  have hGpos_r : (0 : ℝ) < (G.card : ℝ) := by
    have hBlt : ((Finset.univ \ G).card : ℝ) < (Fintype.card Ω : ℝ) :=
      (div_lt_one hNpos).mp (lt_of_le_of_lt hdel hδlt1)
    linarith
  have hGpos : 0 < G.card := by exact_mod_cast hGpos_r
  have hGne : (G.card : ℝ) ≠ 0 := ne_of_gt hGpos_r
  have hUG_prob : IsProbDist (unifOn G) := isProbDist_unifOn hGpos
  have hnorm_C_eq :
      eucNorm (fun i => momentVec P_C φ i - μ i) =
        ((1 - ℓ) / ℓ) * eucNorm (fun i => μ_G i - μ i) := by
    unfold eucNorm eucNormSq
    have hfac_nonneg : 0 ≤ (1 - ℓ) / ℓ := div_nonneg h1mℓ_nonneg (le_of_lt hℓ_pos)
    have hsum_eq :
        ∑ i : Fin D, (momentVec P_C φ i - μ i) ^ 2 =
          ((1 - ℓ) / ℓ) ^ 2 * ∑ i : Fin D, (μ_G i - μ i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hμC i
      change (momentVec P_C φ i - μ i) ^ 2 = ((1 - ℓ) / ℓ) ^ 2 * (μ_G i - μ i) ^ 2
      rw [hi]
      ring
    rw [hsum_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_nonneg]
  have hnorm_C_8 :
      eucNorm (fun i => momentVec P_C φ i - μ i) ≤ 1 / (8 * Real.sqrt (D : ℝ)) := by
    rw [hnorm_C_eq]
    have hfac_nonneg : 0 ≤ (1 - ℓ) / ℓ := div_nonneg h1mℓ_nonneg (le_of_lt hℓ_pos)
    have h1 : ((1 - ℓ) / ℓ) * eucNorm (fun i => μ_G i - μ i) ≤
        ((1 - ℓ) / ℓ) * (δ * Real.sqrt (D : ℝ) / (1 - δ)) :=
      mul_le_mul_of_nonneg_left hμG_drift hfac_nonneg
    have hratio : (1 - ℓ) / (1 - δ) ≤ 1 := by
      rw [div_le_one h1mδ_pos]
      dsimp only [ℓ]
      nlinarith
    have hident :
        ((1 - ℓ) / ℓ) * (δ * Real.sqrt (D : ℝ) / (1 - δ)) =
          ((1 - ℓ) / (1 - δ)) * (1 / (8 * Real.sqrt (D : ℝ))) := by
      dsimp only [ℓ]
      rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (le_of_lt hDpos)
      have hlhs :
          (1 - 8 * (D : ℝ) * δ) * (δ * Real.sqrt (D : ℝ)) * ((1 - δ) * (8 * Real.sqrt (D : ℝ))) =
            (1 - 8 * (D : ℝ) * δ) * (1 - δ) * δ * 8 * Real.sqrt (D : ℝ) ^ 2 := by ring
      rw [hlhs, hsq]
      ring
    calc ((1 - ℓ) / ℓ) * eucNorm (fun i => μ_G i - μ i)
        ≤ ((1 - ℓ) / (1 - δ)) * (1 / (8 * Real.sqrt (D : ℝ))) := by linarith [h1, hident]
      _ ≤ 1 * (1 / (8 * Real.sqrt (D : ℝ))) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = 1 / (8 * Real.sqrt (D : ℝ)) := one_mul _
  have hnorm_C_4 :
      eucNorm (fun i => momentVec P_C φ i - μ i) ≤ 1 / (4 * Real.sqrt (D : ℝ)) := by
    have h84 : 1 / (8 * Real.sqrt (D : ℝ)) ≤ 1 / (4 * Real.sqrt (D : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact le_trans hnorm_C_8 h84
  have hP0_prob : IsProbDist P₀ := by
    constructor
    · intro x
      dsimp only [P₀]
      exact add_nonneg (mul_nonneg h1mℓ_nonneg (hUG_prob.1 x))
        (mul_nonneg (le_of_lt hℓ_pos) (hPC_prob.1 x))
    · dsimp only [P₀]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hUG_prob.2, hPC_prob.2]
      ring
  have hP0_supp : SupportedOn P₀ G := by
    intro x hx
    dsimp only [P₀, unifOn]
    rw [ite_eq_right hx, hPC_supp x hx]
    ring
  have hmom_exact : momentVec P₀ φ = μ := by
    funext i
    have hlin : momentVec P₀ φ i = (1 - ℓ) * μ_G i + ℓ * momentVec P_C φ i := by
      unfold momentVec expectation
      dsimp only [P₀, μ_G]
      have hrew :
          ∑ x : Ω, ((1 - ℓ) * unifOn G x + ℓ * P_C x) * φ x i =
            ∑ x : Ω, ((1 - ℓ) * (unifOn G x * φ x i) + ℓ * (P_C x * φ x i)) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    rw [hlin, hμC i]
    change (1 - ℓ) * μ_G i + ℓ * (μ i + (1 - ℓ) / ℓ * (μ i - μ_G i)) = μ i
    field_simp [hℓ_ne]
    ring
  have htv_UG_U : tvDist (unifOn G) unifDist =
      ((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ) := by
    unfold tvDist
    have hsplit :
        (∑ x : Ω, |unifOn G x - unifDist x|) =
          (∑ x ∈ Finset.univ \ G, |unifOn G x - unifDist x|) +
            ∑ x ∈ G, |unifOn G x - unifDist x| :=
      (Finset.sum_sdiff (Finset.subset_univ G)).symm
    have hBpart :
        ∑ x ∈ Finset.univ \ G, |unifOn G x - unifDist x| =
          ((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ) := by
      have hterm : ∀ x ∈ Finset.univ \ G, |unifOn G x - unifDist x| = 1 / (Fintype.card Ω : ℝ) := by
        intro x hx
        have hnot : x ∉ G := (Finset.mem_sdiff.mp hx).2
        unfold unifOn unifDist
        rw [ite_eq_right hnot, zero_sub, abs_neg, abs_of_nonneg (div_nonneg zero_le_one (le_of_lt hNpos))]
      calc ∑ x ∈ Finset.univ \ G, |unifOn G x - unifDist x|
          = ∑ _x ∈ Finset.univ \ G, (1 / (Fintype.card Ω : ℝ)) := Finset.sum_congr rfl hterm
        _ = ((Finset.univ \ G).card : ℝ) * (1 / (Fintype.card Ω : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ) := by ring
    have hGpart :
        ∑ x ∈ G, |unifOn G x - unifDist x| =
          ((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ) := by
      have hGleN : (G.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
        exact_mod_cast Finset.card_le_univ G
      have hterm : ∀ x ∈ G,
          |unifOn G x - unifDist x| = 1 / (G.card : ℝ) - 1 / (Fintype.card Ω : ℝ) := by
        intro x hx
        unfold unifOn unifDist
        rw [ite_eq_left hx]
        have hnonneg : 0 ≤ 1 / (G.card : ℝ) - 1 / (Fintype.card Ω : ℝ) := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le hGpos_r hGleN
        exact abs_of_nonneg hnonneg
      calc ∑ x ∈ G, |unifOn G x - unifDist x|
          = ∑ _x ∈ G, (1 / (G.card : ℝ) - 1 / (Fintype.card Ω : ℝ)) := Finset.sum_congr rfl hterm
        _ = (G.card : ℝ) * (1 / (G.card : ℝ) - 1 / (Fintype.card Ω : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Finset.univ \ G).card : ℝ) / (Fintype.card Ω : ℝ) := by
            field_simp [hGne, hNne]
            linarith [hcard_add]
    rw [hsplit, hBpart, hGpart]
    ring
  have htv_P0_UG : tvDist P₀ (unifOn G) ≤ ℓ := by
    have hscale : tvDist P₀ (unifOn G) = ℓ * tvDist P_C (unifOn G) := by
      unfold tvDist
      have hsum :
          ∑ x : Ω, |P₀ x - unifOn G x| = ℓ * ∑ x : Ω, |P_C x - unifOn G x| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [P₀]
        have hrew : (1 - ℓ) * unifOn G x + ℓ * P_C x - unifOn G x =
            ℓ * (P_C x - unifOn G x) := by ring
        rw [hrew, abs_mul, abs_of_pos hℓ_pos]
      rw [hsum]
      ring
    rw [hscale]
    calc ℓ * tvDist P_C (unifOn G)
        ≤ ℓ * 1 := mul_le_mul_of_nonneg_left (tvDist_le_one_of_prob hPC_prob hUG_prob) (le_of_lt hℓ_pos)
      _ = ℓ := mul_one ℓ
  have htv_total : tvDist P₀ unifDist ≤ (1 + 8 * (D : ℝ)) * δ := by
    have htri := tvDist_triangle P₀ (unifOn G) unifDist
    dsimp only [ℓ] at htv_P0_UG
    linarith [htri, htv_P0_UG, htv_UG_U, hdel]
  exact ⟨⟨hℓ_pos, hℓ_le⟩, ⟨hnorm_C_8, hnorm_C_4⟩, ⟨hP0_prob, hP0_supp⟩, hmom_exact, htv_total⟩

/-! ## Section 3: Adaptive Cheap-Preview TV Coupling, Calibration Wall & Discrete Convexity -/

/-- **Theorem 9 (`conditional_tv_cylinder_bound`, `MOMENTS.md` Sec. 2.1)**:
If two distributions `P, Q` agree on a preview event `A` (`P(A) = Q(A) = p ≥ p_min > 0`) and have
unconditional total variation `TV(P, Q) ≤ ζ`, then their conditional total variation given `A`
satisfies `TV(P(· | A), Q(· | A)) ≤ TV(P, Q) / p ≤ ζ / p_min`. -/
theorem conditional_tv_cylinder_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P Q : Ω → ℝ) (A : Finset Ω) (p p_min ζ : ℝ)
    (hPA : probEvent P A = p) (hQA : probEvent Q A = p)
    (hp_min : 0 < p_min) (hp_ge : p_min ≤ p) (htv : tvDist P Q ≤ ζ) :
    tvDist (condDist P A) (condDist Q A) ≤ ζ / p_min := by
  have hp_pos : 0 < p := lt_of_lt_of_le hp_min hp_ge
  have hζ_nonneg : 0 ≤ ζ := le_trans (tvDist_nonneg P Q) htv
  have hcond_eq :
      tvDist (condDist P A) (condDist Q A) =
        (((1 : ℝ) / 2) * ∑ x ∈ A, |P x - Q x|) / p := by
    unfold tvDist condDist
    rw [hPA, hQA]
    have hterm : ∀ x : Ω,
        |(if x ∈ A then P x / p else 0) - (if x ∈ A then Q x / p else 0)| =
          if x ∈ A then |P x - Q x| / p else 0 := by
      intro x
      by_cases hx : x ∈ A
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, ← sub_div, abs_div, abs_of_pos hp_pos]
      · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, sub_self, abs_zero]
    calc ((1 : ℝ) / 2) * ∑ x : Ω,
            |(if x ∈ A then P x / p else 0) - (if x ∈ A then Q x / p else 0)|
        = ((1 : ℝ) / 2) * ∑ x : Ω, (if x ∈ A then |P x - Q x| / p else 0) := by
          congr 1; exact Finset.sum_congr rfl fun x _ => hterm x
      _ = ((1 : ℝ) / 2) * ∑ x ∈ A, (|P x - Q x| / p) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = (((1 : ℝ) / 2) * ∑ x ∈ A, |P x - Q x|) / p := by
          rw [sum_div_aux]; ring
  have hsub_le : ∑ x ∈ A, |P x - Q x| ≤ ∑ x : Ω, |P x - Q x| :=
    Finset.sum_le_univ_sum_of_nonneg fun x => abs_nonneg _
  have hdiv_p : tvDist (condDist P A) (condDist Q A) ≤ tvDist P Q / p := by
    rw [hcond_eq]
    unfold tvDist
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (by norm_num)) (le_of_lt hp_pos)
  have hdiv_ζ : tvDist P Q / p ≤ ζ / p :=
    div_le_div_of_nonneg_right htv (le_of_lt hp_pos)
  have hdiv_pmin : ζ / p ≤ ζ / p_min :=
    div_le_div_of_nonneg_left hζ_nonneg hp_min hp_ge
  exact le_trans hdiv_p (le_trans hdiv_ζ hdiv_pmin)

/-- **Theorem 10 (`tvDist_stepDist_le`)**:
One-step adaptive kernel TV chain rule: for prefix distributions `P, Q` on `H` and adaptive
transition kernels `K, L : H → Y → ℝ`,
`TV(P ⊗ K, Q ⊗ L) ≤ TV(P, Q) + ∑_h Q(h) · TV(K(h), L(h))`. -/
theorem tvDist_stepDist_le {H Y : Type*} [Fintype H] [Fintype Y]
    (P Q : H → ℝ) (K L : H → Y → ℝ)
    (hQ : IsProbDist Q) (hK : ∀ h : H, IsProbDist (K h)) :
    tvDist (stepDist P K) (stepDist Q L) ≤
      tvDist P Q + ∑ h : H, Q h * tvDist (K h) (L h) := by
  unfold tvDist stepDist
  rw [Fintype.sum_prod_type]
  have hinner : ∀ h : H,
      ∑ y : Y, |P h * K h y - Q h * L h y| ≤
        |P h - Q h| + Q h * ∑ y : Y, |K h y - L h y| := by
    intro h
    have hpt : ∀ y : Y,
        |P h * K h y - Q h * L h y| ≤ |P h - Q h| * K h y + Q h * |K h y - L h y| := by
      intro y
      have hrew : P h * K h y - Q h * L h y =
          (P h - Q h) * K h y + Q h * (K h y - L h y) := by ring
      rw [hrew]
      calc |(P h - Q h) * K h y + Q h * (K h y - L h y)|
          ≤ |(P h - Q h) * K h y| + |Q h * (K h y - L h y)| := abs_add_le _ _
        _ = |P h - Q h| * K h y + Q h * |K h y - L h y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ((hK h).1 y), abs_of_nonneg (hQ.1 h)]
    calc ∑ y : Y, |P h * K h y - Q h * L h y|
        ≤ ∑ y : Y, (|P h - Q h| * K h y + Q h * |K h y - L h y|) :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = |P h - Q h| * (∑ y : Y, K h y) + Q h * ∑ y : Y, |K h y - L h y| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = |P h - Q h| + Q h * ∑ y : Y, |K h y - L h y| := by rw [(hK h).2, mul_one]
  have hsum :
      ∑ h : H, ∑ y : Y, |P h * K h y - Q h * L h y| ≤
        (∑ h : H, |P h - Q h|) + ∑ h : H, Q h * ∑ y : Y, |K h y - L h y| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun h _ => hinner h
  have hrhs_eq :
      ((1 : ℝ) / 2) * ∑ h : H, Q h * ∑ y : Y, |K h y - L h y| =
        ∑ h : H, Q h * (((1 : ℝ) / 2) * ∑ y : Y, |K h y - L h y|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => by ring
  linarith [hsum, hrhs_eq]

/-- **Theorem 11 (`m_reveal_tv_coupling_bound`, `MOMENTS.md` Sec. 2.1)**:
Telescoping TV coupling over `m` adaptive full-reveal rounds: if at every round `t < m` and
every adaptive prefix history `h : Hist Y t`, the round kernels satisfy
`TV(K_t(h), L_t(h)) ≤ ζ / p_min`, then the final `m`-round transcript distributions satisfy
`TV(P^{(m)}, Q^{(m)}) ≤ m · ζ / p_min`. -/
theorem m_reveal_tv_coupling_bound {Y : Type*} [Fintype Y]
    (K L : (t : ℕ) → Hist Y t → Y → ℝ)
    (hK : ∀ t (h : Hist Y t), IsProbDist (K t h))
    (hL : ∀ t (h : Hist Y t), IsProbDist (L t h))
    (ζ p_min : ℝ) (m : ℕ)
    (hstep : ∀ t, t < m → ∀ h : Hist Y t, tvDist (K t h) (L t h) ≤ ζ / p_min) :
    IsProbDist (transcriptDist K m) ∧
    IsProbDist (transcriptDist L m) ∧
    tvDist (transcriptDist K m) (transcriptDist L m) ≤ (m : ℝ) * ζ / p_min := by
  induction m with
  | zero =>
    have hP0 : IsProbDist (transcriptDist K 0) := by
      constructor
      · intro _; exact zero_le_one
      · change ∑ _x : PUnit, (1 : ℝ) = 1
        simp
    have hQ0 : IsProbDist (transcriptDist L 0) := by
      constructor
      · intro _; exact zero_le_one
      · change ∑ _x : PUnit, (1 : ℝ) = 1
        simp
    have htv0 : tvDist (transcriptDist K 0) (transcriptDist L 0) = 0 := by
      unfold tvDist transcriptDist
      simp
    refine ⟨hP0, hQ0, ?_⟩
    rw [htv0]
    simp
  | succ m ih =>
    have hstep_prev : ∀ t, t < m → ∀ h : Hist Y t, tvDist (K t h) (L t h) ≤ ζ / p_min :=
      fun t ht => hstep t (Nat.lt_succ_of_lt ht)
    rcases ih hstep_prev with ⟨hPm, hQm, htvm⟩
    have hPsucc : IsProbDist (transcriptDist K (m + 1)) := by
      constructor
      · intro p
        exact mul_nonneg (hPm.1 p.1) ((hK m p.1).1 p.2)
      · change ∑ p : Hist Y m × Y, transcriptDist K m p.1 * K m p.1 p.2 = 1
        rw [Fintype.sum_prod_type]
        calc ∑ h : Hist Y m, ∑ y : Y, transcriptDist K m h * K m h y
            = ∑ h : Hist Y m, transcriptDist K m h * ∑ y : Y, K m h y := by
              refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ h : Hist Y m, transcriptDist K m h := by
              refine Finset.sum_congr rfl fun h _ => by rw [(hK m h).2, mul_one]
          _ = 1 := hPm.2
    have hQsucc : IsProbDist (transcriptDist L (m + 1)) := by
      constructor
      · intro p
        exact mul_nonneg (hQm.1 p.1) ((hL m p.1).1 p.2)
      · change ∑ p : Hist Y m × Y, transcriptDist L m p.1 * L m p.1 p.2 = 1
        rw [Fintype.sum_prod_type]
        calc ∑ h : Hist Y m, ∑ y : Y, transcriptDist L m h * L m h y
            = ∑ h : Hist Y m, transcriptDist L m h * ∑ y : Y, L m h y := by
              refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ h : Hist Y m, transcriptDist L m h := by
              refine Finset.sum_congr rfl fun h _ => by rw [(hL m h).2, mul_one]
          _ = 1 := hQm.2
    have hchain := tvDist_stepDist_le (transcriptDist K m) (transcriptDist L m) (K m) (L m)
      hQm (hK m)
    have havg :
        ∑ h : Hist Y m, transcriptDist L m h * tvDist (K m h) (L m h) ≤ ζ / p_min := by
      calc ∑ h : Hist Y m, transcriptDist L m h * tvDist (K m h) (L m h)
          ≤ ∑ h : Hist Y m, transcriptDist L m h * (ζ / p_min) :=
            Finset.sum_le_sum fun h _ =>
              mul_le_mul_of_nonneg_left (hstep m (Nat.lt_succ_self m) h) (hQm.1 h)
        _ = (∑ h : Hist Y m, transcriptDist L m h) * (ζ / p_min) := (Finset.sum_mul _ _ _).symm
        _ = ζ / p_min := by rw [hQm.2, one_mul]
    have htv_succ :
        tvDist (transcriptDist K (m + 1)) (transcriptDist L (m + 1)) ≤
          ((m + 1 : ℕ) : ℝ) * ζ / p_min := by
      change tvDist (stepDist (transcriptDist K m) (K m))
        (stepDist (transcriptDist L m) (L m)) ≤ ((m + 1 : ℕ) : ℝ) * ζ / p_min
      have hcast : ((m + 1 : ℕ) : ℝ) * ζ / p_min = (m : ℝ) * ζ / p_min + ζ / p_min := by
        push_cast; ring
      linarith [hchain, htvm, havg, hcast]
    exact ⟨hPsucc, hQsucc, htv_succ⟩

/-- **Theorem 12 (`m_reveal_preview_coupling_bound`, `MOMENTS.md` Sec. 2.1)**:
End-to-end adaptive cheap-preview coupling: if at every round `t < m` and history `h`, the
unconditioned round kernels `K₀, L₀` agree on the preview event `A t h` with probability
`p ≥ p_min > 0` and satisfy `TV(K₀, L₀) ≤ ζ`, then the post-preview conditional `m`-round
transcript distributions satisfy `TV ≤ m · ζ / p_min`. -/
theorem m_reveal_preview_coupling_bound {Y : Type*} [Fintype Y] [DecidableEq Y]
    (K₀ L₀ : (t : ℕ) → Hist Y t → Y → ℝ)
    (A : (t : ℕ) → Hist Y t → Finset Y)
    (hK₀ : ∀ t (h : Hist Y t), IsProbDist (K₀ t h))
    (hL₀ : ∀ t (h : Hist Y t), IsProbDist (L₀ t h))
    (p_min ζ : ℝ) (hp_min : 0 < p_min) (m : ℕ)
    (hagree : ∀ t (h : Hist Y t), probEvent (K₀ t h) (A t h) = probEvent (L₀ t h) (A t h))
    (hge : ∀ t (h : Hist Y t), p_min ≤ probEvent (K₀ t h) (A t h))
    (htv_step : ∀ t, t < m → ∀ h : Hist Y t, tvDist (K₀ t h) (L₀ t h) ≤ ζ) :
    let K : (t : ℕ) → Hist Y t → Y → ℝ := fun t h => condDist (K₀ t h) (A t h)
    let L : (t : ℕ) → Hist Y t → Y → ℝ := fun t h => condDist (L₀ t h) (A t h)
    tvDist (transcriptDist K m) (transcriptDist L m) ≤ (m : ℝ) * ζ / p_min := by
  dsimp only
  set K : (t : ℕ) → Hist Y t → Y → ℝ := fun t h => condDist (K₀ t h) (A t h)
  set L : (t : ℕ) → Hist Y t → Y → ℝ := fun t h => condDist (L₀ t h) (A t h)
  have hK : ∀ t (h : Hist Y t), IsProbDist (K t h) := fun t h =>
    isProbDist_condDist (hK₀ t h) (lt_of_lt_of_le hp_min (hge t h))
  have hL : ∀ t (h : Hist Y t), IsProbDist (L t h) := fun t h =>
    isProbDist_condDist (hL₀ t h) (by rw [← hagree t h]; exact lt_of_lt_of_le hp_min (hge t h))
  have hcond_step : ∀ t, t < m → ∀ h : Hist Y t, tvDist (K t h) (L t h) ≤ ζ / p_min := by
    intro t ht h
    exact conditional_tv_cylinder_bound (K₀ t h) (L₀ t h) (A t h)
      (probEvent (K₀ t h) (A t h)) p_min ζ rfl (hagree t h).symm hp_min (hge t h) (htv_step t ht h)
  exact (m_reveal_tv_coupling_bound K L hK hL ζ p_min m hcond_step).2.2

/-- **Theorem 13 (`probEvent_sub_le_tvDist`)**:
Fundamental total-variation event bound: for any two probability distributions `P, Q` on a finite
space `T` and any event `E ⊆ T`, `|P(E) - Q(E)| ≤ TV(P, Q)`. -/
theorem probEvent_sub_le_tvDist {T : Type*} [Fintype T] [DecidableEq T]
    (P Q : T → ℝ) (hP : IsProbDist P) (hQ : IsProbDist Q) (E : Finset T) :
    |probEvent P E - probEvent Q E| ≤ tvDist P Q := by
  have hdiffE : probEvent P E - probEvent Q E = ∑ t ∈ E, (P t - Q t) := by
    unfold probEvent
    rw [Finset.sum_sub_distrib]
  have hdiff_compl : ∑ t ∈ Finset.univ \ E, (P t - Q t) = -(probEvent P E - probEvent Q E) := by
    have htot : (∑ t ∈ Finset.univ \ E, (P t - Q t)) + ∑ t ∈ E, (P t - Q t) = 0 := by
      rw [Finset.sum_sdiff (Finset.subset_univ E), Finset.sum_sub_distrib, hP.2, hQ.2, sub_self]
    linarith [htot, hdiffE]
  have h1 : |probEvent P E - probEvent Q E| ≤ ∑ t ∈ E, |P t - Q t| := by
    rw [hdiffE]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : |probEvent P E - probEvent Q E| ≤ ∑ t ∈ Finset.univ \ E, |P t - Q t| := by
    calc |probEvent P E - probEvent Q E|
        = |-(probEvent P E - probEvent Q E)| := (abs_neg _).symm
      _ = |∑ t ∈ Finset.univ \ E, (P t - Q t)| := by rw [hdiff_compl]
      _ ≤ ∑ t ∈ Finset.univ \ E, |P t - Q t| := Finset.abs_sum_le_sum_abs _ _
  have htot_abs : (∑ t ∈ Finset.univ \ E, |P t - Q t|) + ∑ t ∈ E, |P t - Q t| =
      ∑ t : T, |P t - Q t| :=
    Finset.sum_sdiff (Finset.subset_univ E)
  unfold tvDist
  linarith

/-- **Theorem 14 (`calibration_wall_risk_lower`, `MOMENTS.md` Sec. 3.3)**:
Calibration Wall lower bound: if a low-mode decision event `Low` has probability `P₀(Low) = η`,
transcript TV satisfies `TV(P₀, U_T) ≤ τ`, and nonnegative blind risk under `U_T` in low mode
satisfies `∑_{t ∈ Low} U_T(t) loss(t) ≥ D_all · U_T(Low)` (`D_all ≥ 0`), then:
1. Overall risk satisfies `E_{U_T}[loss] ≥ (η - τ) · D_all`;
2. Whenever `E_{U_T}[loss] ≤ ε`, `D_all > 0`, `ζ > 0`, `p_min > 0`, and `τ = m · ζ / p_min`,
   the reveal count must satisfy `m ≥ (η - ε / D_all) · p_min / ζ`. -/
theorem calibration_wall_risk_lower {T : Type*} [Fintype T] [DecidableEq T]
    (P₀ U_T : T → ℝ) (hP₀ : IsProbDist P₀) (hU : IsProbDist U_T)
    (Low : Finset T) (loss : T → ℝ) (hloss : ∀ t : T, 0 ≤ loss t)
    (η τ D_all : ℝ) (hD_nonneg : 0 ≤ D_all)
    (hLow : probEvent P₀ Low = η) (htv : tvDist P₀ U_T ≤ τ)
    (hblind : D_all * probEvent U_T Low ≤ ∑ t ∈ Low, U_T t * loss t) :
    (η - τ) * D_all ≤ expectation U_T loss ∧
    (∀ (ε ζ p_min : ℝ) (m : ℕ),
      expectation U_T loss ≤ ε → 0 < D_all → 0 < ζ → 0 < p_min →
      τ = (m : ℝ) * ζ / p_min →
      (η - ε / D_all) * p_min / ζ ≤ (m : ℝ)) := by
  have hshift : η - τ ≤ probEvent U_T Low := by
    have habs := probEvent_sub_le_tvDist P₀ U_T hP₀ hU Low
    have hsub : probEvent P₀ Low - probEvent U_T Low ≤ tvDist P₀ U_T :=
      le_trans (le_abs_self _) habs
    linarith
  have hrisk_ge_low : ∑ t ∈ Low, U_T t * loss t ≤ expectation U_T loss := by
    unfold expectation
    exact Finset.sum_le_univ_sum_of_nonneg fun t => mul_nonneg (hU.1 t) (hloss t)
  have hrisk_lower : (η - τ) * D_all ≤ expectation U_T loss := by
    have hmul : (η - τ) * D_all ≤ probEvent U_T Low * D_all :=
      mul_le_mul_of_nonneg_right hshift hD_nonneg
    linarith [hmul, hblind, hrisk_ge_low]
  refine ⟨hrisk_lower, ?_⟩
  intro ε ζ p_min m hε hDpos hζpos hppos hτ
  have h1 : (η - (m : ℝ) * ζ / p_min) * D_all ≤ ε := by
    rw [← hτ]
    exact le_trans hrisk_lower hε
  have h2 : η - (m : ℝ) * ζ / p_min ≤ ε / D_all := (le_div_iff₀ hDpos).mpr h1
  have h3 : η - ε / D_all ≤ (m : ℝ) * ζ / p_min := by linarith
  have h4 : (η - ε / D_all) * p_min ≤ (m : ℝ) * ζ := (le_div_iff₀ hppos).mp h3
  exact (div_le_iff₀ hζpos).mpr h4

/-- **Theorem 15 (`discrete_pow_tangent_ineq`, `MOMENTS.md` Eq. 2)**:
Exact discrete-convexity tangent inequality for `j ↦ a^j` on `ℕ`: for all `k, m : ℕ` and
`0 ≤ a ≤ 1`,
`a^k + (a^(k + 1) - a^k) · (m - k) ≤ a^m`. -/
theorem discrete_pow_tangent_ineq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k m : ℕ) :
    a ^ k + (a ^ (k + 1) - a ^ k) * ((m : ℝ) - (k : ℝ)) ≤ a ^ m := by
  rcases le_total k m with hkm | hmk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hbern := bernoulli_sub_le_pow ha0 ha1 d
    have hmul : a ^ k * (1 - (1 - a) * (d : ℝ)) ≤ a ^ k * a ^ d :=
      mul_le_mul_of_nonneg_left hbern (pow_nonneg ha0 k)
    have hlhs : a ^ k + (a ^ (k + 1) - a ^ k) * (((k + d : ℕ) : ℝ) - (k : ℝ)) =
        a ^ k * (1 - (1 - a) * (d : ℝ)) := by
      push_cast; ring
    have hrhs : a ^ (k + d) = a ^ k * a ^ d := pow_add a k d
    linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    have hdec := pow_mul_one_add_le_one ha0 ha1 d
    have hmul : a ^ m * (a ^ d * (1 + (1 - a) * (d : ℝ))) ≤ a ^ m * 1 :=
      mul_le_mul_of_nonneg_left hdec (pow_nonneg ha0 m)
    have hlhs : a ^ (m + d) + (a ^ (m + d + 1) - a ^ (m + d)) * ((m : ℝ) - ((m + d : ℕ) : ℝ)) =
        a ^ m * (a ^ d * (1 + (1 - a) * (d : ℝ))) := by
      rw [pow_add a m d, pow_succ a (m + d), pow_add a m d]
      push_cast
      ring
    linarith

/-- **Theorem 16 (`jensen_convex_pow_lower`, `MOMENTS.md` Eq. 2)**:
Exact piecewise-linear convex envelope Jensen bound for ANY finite `ℕ`-valued random variable `M`:
1. `L_a(n) = a^n` at every integer `n : ℕ`;
2. For every tangent index `k : ℕ`, `a^k + (a^(k + 1) - a^k) · (E_P[M] - k) ≤ E_P[a^M]`;
3. In particular, `L_a(E_P[M]) ≤ E_P[a^M]`. -/
theorem jensen_convex_pow_lower {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : IsProbDist P) (M : Ω → ℕ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∀ n : ℕ, piecewisePow a (n : ℝ) = a ^ n) ∧
    (∀ k : ℕ,
      a ^ k + (a ^ (k + 1) - a ^ k) * (expectation P (fun x => (M x : ℝ)) - (k : ℝ)) ≤
        expectation P (fun x => a ^ (M x))) ∧
    piecewisePow a (expectation P (fun x => (M x : ℝ))) ≤
      expectation P (fun x => a ^ (M x)) := by
  have hint : ∀ n : ℕ, piecewisePow a (n : ℝ) = a ^ n := by
    intro n
    unfold piecewisePow
    rw [Nat.floor_natCast]
    ring
  have htan : ∀ k : ℕ,
      a ^ k + (a ^ (k + 1) - a ^ k) * (expectation P (fun x => (M x : ℝ)) - (k : ℝ)) ≤
        expectation P (fun x => a ^ (M x)) := by
    intro k
    unfold expectation
    have hsum_le :
        ∑ x : Ω, P x * (a ^ k + (a ^ (k + 1) - a ^ k) * ((M x : ℝ) - (k : ℝ))) ≤
          ∑ x : Ω, P x * a ^ (M x) :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (discrete_pow_tangent_ineq ha0 ha1 k (M x)) (hP.1 x)
    have hlhs_eq :
        ∑ x : Ω, P x * (a ^ k + (a ^ (k + 1) - a ^ k) * ((M x : ℝ) - (k : ℝ))) =
          a ^ k + (a ^ (k + 1) - a ^ k) * ((∑ x : Ω, P x * (M x : ℝ)) - (k : ℝ)) := by
      have hrew :
          ∑ x : Ω, P x * (a ^ k + (a ^ (k + 1) - a ^ k) * ((M x : ℝ) - (k : ℝ))) =
            ∑ x : Ω,
              ((a ^ k - (a ^ (k + 1) - a ^ k) * (k : ℝ)) * P x +
                (a ^ (k + 1) - a ^ k) * (P x * (M x : ℝ))) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.2]
      ring
    linarith
  exact ⟨hint, htan, htan (Nat.floor (expectation P (fun x => (M x : ℝ))))⟩

/-! ## Section 4: External Metadata Accounting & Stage Composition (`METADATA.md` + `COMPOSITION.md`) -/

/-- Zero-error recovery of `task : X → Y` through a sealed encoder `enc : X → M`. -/
def ZeroErrorRecoverable {X M Y : Type*} (enc : X → M) (task : X → Y) : Prop :=
  ∃ dec : M → Y, ∀ x : X, dec (enc x) = task x

/-- Saturated fibre incompatibility: two partitions `(task₁, task₂)` jointly distinguish strictly
more states on a witness subset `S ⊆ X` than the entire sealed alphabet `M` can hold. -/
def SaturatedFibreIncompatible {X M Y : Type*} [Fintype M] (task₁ task₂ : X → Y) : Prop :=
  ∃ S : Finset X, Fintype.card M < S.card ∧
    ∀ x₁ ∈ S, ∀ x₂ ∈ S, task₁ x₁ = task₁ x₂ → task₂ x₁ = task₂ x₂ → x₁ = x₂

/-- **Theorem 17 (`saturated_fibre_pair_incompatible`, `METADATA.md`)**:
If `(task₁, task₂)` are saturated-fibre incompatible for sealed alphabet `M`, then no single sealed
encoder `enc : X → M` can achieve zero-error recovery for both `task₁` and `task₂` (even with
distinct decoders). -/
theorem saturated_fibre_pair_incompatible {X M Y : Type*} [Fintype M]
    {task₁ task₂ : X → Y} (hinc : SaturatedFibreIncompatible (M := M) task₁ task₂)
    (enc : X → M) (h1 : ZeroErrorRecoverable enc task₁) (h2 : ZeroErrorRecoverable enc task₂) :
    False := by
  rcases hinc with ⟨S, hcard, hinj_pair⟩
  rcases h1 with ⟨dec₁, hdec₁⟩
  rcases h2 with ⟨dec₂, hdec₂⟩
  have hinj_enc : Set.InjOn enc (S : Set X) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have ht1 : task₁ x₁ = task₁ x₂ := by rw [← hdec₁ x₁, ← hdec₁ x₂, heq]
    have ht2 : task₂ x₁ = task₂ x₂ := by rw [← hdec₂ x₁, ← hdec₂ x₂, heq]
    exact hinj_pair x₁ hx₁ x₂ hx₂ ht1 ht2
  have hle : S.card ≤ Fintype.card M := by
    calc S.card ≤ (Finset.univ : Finset M).card :=
          Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj_enc
      _ = Fintype.card M := Finset.card_univ
  omega

/-- **Theorem 18 (`metadata_zero_error_counting_lower`, `METADATA.md`)**:
If a family of `K` world partitions `task : Fin K → X → Y` is pairwise saturated-fibre incompatible
for sealed alphabet `M`, and an external-hint protocol `(hint : Fin K → H, enc : H → X → M)`
achieves zero-error recovery for every world `w : Fin K`, then:
1. `hint : Fin K → H` is injective (each hint value serves at most 1 partition);
2. `K ≤ |H|`;
3. For any hint bit-width `B_hint` with `|H| ≤ 2 ^ B_hint`, we must have `K ≤ 2 ^ B_hint`. -/
theorem metadata_zero_error_counting_lower {X M Y H : Type*} [Fintype M] [Fintype H]
    {K : ℕ} (task : Fin K → X → Y)
    (hpair : ∀ w₁ w₂ : Fin K, w₁ ≠ w₂ → SaturatedFibreIncompatible (M := M) (task w₁) (task w₂))
    (hint : Fin K → H) (enc : H → X → M)
    (hrec : ∀ w : Fin K, ZeroErrorRecoverable (enc (hint w)) (task w)) :
    Function.Injective hint ∧
    K ≤ Fintype.card H ∧
    (∀ B_hint : ℕ, Fintype.card H ≤ 2 ^ B_hint → K ≤ 2 ^ B_hint) := by
  have hinj : Function.Injective hint := by
    intro w₁ w₂ hEq
    by_contra hne
    have h1 := hrec w₁
    have h2 := hrec w₂
    rw [← hEq] at h2
    exact saturated_fibre_pair_incompatible (hpair w₁ w₂ hne) (enc (hint w₁)) h1 h2
  have hcard : K ≤ Fintype.card H := by
    have h := Fintype.card_le_of_injective hint hinj
    simpa [Fintype.card_fin] using h
  exact ⟨hinj, hcard, fun _ hB => le_trans hcard hB⟩

/-- Concrete 3-partition family on `Fin 4`: three pairwise-independent 1-bit parities. -/
def parityWitnessTask : Fin 3 → Fin 4 → Bool
  | ⟨0, _⟩, x => decide (x.val < 2)
  | ⟨1, _⟩, x => decide (x.val % 2 = 0)
  | ⟨2, _⟩, x => decide (x.val = 0 ∨ x.val = 3)

/-- **Theorem 19 (`metadata_uncharged_instrument_impossible_witness`, `METADATA.md`)**:
Concrete `B_sealed = 1` (`M = Bool`) witness on `X = Fin 4` with `K = 3` world partitions:
1. Every individual partition `w : Fin 3` is zero-error recoverable with 1 sealed bit (`M = Bool`);
2. Any zero-error external-hint protocol across all 3 worlds forces `3 ≤ |H|`, hence `2 ≤ B_hint`
   for any binary hint width `|H| ≤ 2 ^ B_hint` — certifying that `B_sealed + B_hint ≥ 3` and
   partition bits cannot be hidden in a 0-bit or 1-bit uncharged external instrument. -/
theorem metadata_uncharged_instrument_impossible_witness :
    (∀ w : Fin 3, ∃ enc : Fin 4 → Bool, ZeroErrorRecoverable enc (parityWitnessTask w)) ∧
    (∀ (H : Type) [Fintype H] (hint : Fin 3 → H) (enc : H → Fin 4 → Bool),
      (∀ w : Fin 3, ZeroErrorRecoverable (enc (hint w)) (parityWitnessTask w)) →
      3 ≤ Fintype.card H ∧
      (∀ B_hint : ℕ, Fintype.card H ≤ 2 ^ B_hint → 2 ≤ B_hint)) := by
  refine ⟨?_, ?_⟩
  · intro w
    exact ⟨parityWitnessTask w, id, fun _ => rfl⟩
  · intro H _ hint enc hrec
    have hpair : ∀ w₁ w₂ : Fin 3, w₁ ≠ w₂ →
        SaturatedFibreIncompatible (M := Bool) (parityWitnessTask w₁) (parityWitnessTask w₂) := by
      intro w₁ w₂ hne
      refine ⟨Finset.univ, by decide, ?_⟩
      intro x₁ _ x₂ _ h1 h2
      fin_cases w₁ <;> fin_cases w₂ <;> first | exact absurd rfl hne | (
        fin_cases x₁ <;> fin_cases x₂ <;> simp [parityWitnessTask] at h1 h2 ⊢)
    have hlow := metadata_zero_error_counting_lower parityWitnessTask hpair hint enc hrec
    refine ⟨hlow.2.1, ?_⟩
    intro B_hint hB
    have h3 : 3 ≤ 2 ^ B_hint := hlow.2.2 B_hint hB
    by_contra hlt
    have hle1 : B_hint ≤ 1 := by omega
    have h2 : 2 ^ B_hint ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle1
    omega

/-- Three-world state space `Fin 4 × Bool × Bool` (16 states) for Stage 5 budget composition. -/
abbrev CompState := Fin 4 × Bool × Bool

/-- Three-world task family on `CompState`:
- World 0 reads `a : Fin 4` (4 classes = 2 bits);
- World 1 reads `b : Bool` (2 classes = 1 bit);
- World 2 reads `c : Bool` (2 classes = 1 bit).
Jointly `{1, 2}` takes only 2 bits (`Bool × Bool`), while `{0, 1, 2}` takes 4 bits (`16` states). -/
def compTask : Fin 3 → CompState → ℕ
  | ⟨0, _⟩, (a, _, _) => a.val
  | ⟨1, _⟩, (_, b, _) => if b then 1 else 0
  | ⟨2, _⟩, (_, _, c) => if c then 1 else 0

/-- Cheap 1-bit partial calibration separating World 0 (`0`) from `{World 1, World 2}` (`1`). -/
def cheapPartialCalib : Fin 3 → Fin (2 ^ 1)
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

/-- Feasibility of a two-stage adaptive protocol under total prefix budget `B_total`:
Stage 1 spends `B_cal ≤ B_total` bits to observe `out : Fin 3 → Fin (2 ^ B_cal)`, and Stage 2
spends the residual budget `B_rem = B_total - B_cal` bits on an outcome-conditioned sealed encoder
`enc : Fin (2 ^ B_cal) → CompState → Fin (2 ^ B_rem)` recovering every world with zero error. -/
def TwoStageFeasible (B_total B_cal : ℕ) (out : Fin 3 → Fin (2 ^ B_cal)) : Prop :=
  B_cal ≤ B_total ∧
  ∃ enc : Fin (2 ^ B_cal) → CompState → Fin (2 ^ (B_total - B_cal)),
    ∀ w : Fin 3, ZeroErrorRecoverable (enc (out w)) (compTask w)

/-- **Theorem 20 (`expensive_perfect_calibration_loses`, `COMPOSITION.md`)**:
Exact 3-world two-stage budget composition theorem under total prefix budget `B_total = 3`:
1. **No calibration (`B_cal = 0`) is infeasible**: even with all 3 residual bits (`2³ = 8` codes),
   no single encoder can simultaneously solve all 3 worlds (`16` joint classes);
2. **Cheap 1-bit partial calibration (`cheapPartialCalib`, `B_cal = 1`, `B_rem = 2`) is strictly
   feasible**: separating World 0 from `{World 1, World 2}` leaves 2 residual bits (`2² = 4` codes),
   which solve `{0}` and `{1, 2}` with zero error;
3. **Every perfect calibration (`Function.Injective out`) strictly refines `cheapPartialCalib` yet
   is provably infeasible**: distinguishing 3 worlds over a binary channel forces `B_cal ≥ 2`,
   exhausting the residual budget to `B_rem ≤ 1` (`2¹ = 2 < 4` codes for World 0).
Thus a strictly MORE informative / accurate calibration experiment is strictly WORSE! -/
theorem expensive_perfect_calibration_loses :
    (∀ out : Fin 3 → Fin (2 ^ 0), ¬ TwoStageFeasible 3 0 out) ∧
    TwoStageFeasible 3 1 cheapPartialCalib ∧
    (∀ (B_cal : ℕ) (out : Fin 3 → Fin (2 ^ B_cal)),
      Function.Injective out →
      (∀ w₁ w₂ : Fin 3, out w₁ = out w₂ → cheapPartialCalib w₁ = cheapPartialCalib w₂) ∧
      (∃ w₁ w₂ : Fin 3, cheapPartialCalib w₁ = cheapPartialCalib w₂ ∧ out w₁ ≠ out w₂) ∧
      2 ≤ B_cal ∧
      ¬ TwoStageFeasible 3 B_cal out) := by
  refine ⟨?_, ?_, ?_⟩
  · intro out ⟨_, enc, hrec⟩
    have h0 := hrec ⟨0, by decide⟩
    have h1 := hrec ⟨1, by decide⟩
    have h2 := hrec ⟨2, by decide⟩
    have hout1 : out ⟨1, by decide⟩ = out ⟨0, by decide⟩ := by
      have hlt1 := (out ⟨1, by decide⟩).isLt
      have hlt0 := (out ⟨0, by decide⟩).isLt
      exact Fin.ext (by omega)
    have hout2 : out ⟨2, by decide⟩ = out ⟨0, by decide⟩ := by
      have hlt2 := (out ⟨2, by decide⟩).isLt
      have hlt0 := (out ⟨0, by decide⟩).isLt
      exact Fin.ext (by omega)
    rw [hout1] at h1
    rw [hout2] at h2
    rcases h0 with ⟨d0, hd0⟩
    rcases h1 with ⟨d1, hd1⟩
    rcases h2 with ⟨d2, hd2⟩
    have hinj : Function.Injective (enc (out ⟨0, by decide⟩)) := by
      rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ heq
      have ha : a₁.val = a₂.val := by
        simpa [compTask] using (hd0 (a₁, b₁, c₁)).symm.trans (by rw [heq]; exact hd0 (a₂, b₂, c₂))
      have hb : (if b₁ then (1 : ℕ) else 0) = (if b₂ then 1 else 0) := by
        simpa [compTask] using (hd1 (a₁, b₁, c₁)).symm.trans (by rw [heq]; exact hd1 (a₂, b₂, c₂))
      have hc : (if c₁ then (1 : ℕ) else 0) = (if c₂ then 1 else 0) := by
        simpa [compTask] using (hd2 (a₁, b₁, c₁)).symm.trans (by rw [heq]; exact hd2 (a₂, b₂, c₂))
      have ha' : a₁ = a₂ := Fin.ext ha
      have hb' : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hb ⊢
      have hc' : c₁ = c₂ := by cases c₁ <;> cases c₂ <;> simp at hc ⊢
      rw [ha', hb', hc']
    have hcard := Fintype.card_le_of_injective _ hinj
    simp [CompState] at hcard
  · refine ⟨by decide, ?_⟩
    let enc : Fin (2 ^ 1) → CompState → Fin (2 ^ (3 - 1)) := fun o s =>
      if o.val = 0 then
        ⟨s.1.val, by omega⟩
      else
        ⟨(if s.2.1 then 2 else 0) + (if s.2.2 then 1 else 0), by
          cases s.2.1 <;> cases s.2.2 <;> decide⟩
    refine ⟨enc, fun w => ?_⟩
    fin_cases w
    · refine ⟨fun m => m.val, fun s => ?_⟩
      rcases s with ⟨a, b, c⟩
      simp [enc, cheapPartialCalib, compTask]
    · refine ⟨fun m => m.val / 2, fun s => ?_⟩
      rcases s with ⟨a, b, c⟩
      cases b <;> cases c <;> simp [enc, cheapPartialCalib, compTask]
    · refine ⟨fun m => m.val % 2, fun s => ?_⟩
      rcases s with ⟨a, b, c⟩
      cases b <;> cases c <;> simp [enc, cheapPartialCalib, compTask]
  · intro B_cal out hinj
    have href : ∀ w₁ w₂ : Fin 3, out w₁ = out w₂ → cheapPartialCalib w₁ = cheapPartialCalib w₂ := by
      intro w₁ w₂ heq
      rw [hinj heq]
    have hstrict_ref :
        ∃ w₁ w₂ : Fin 3, cheapPartialCalib w₁ = cheapPartialCalib w₂ ∧ out w₁ ≠ out w₂ := by
      refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, rfl, fun heq => ?_⟩
      have h12 : (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := hinj heq
      exact (by decide : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩) h12
    have hcard_cal : 3 ≤ 2 ^ B_cal := by
      have h := Fintype.card_le_of_injective out hinj
      simpa [Fintype.card_fin] using h
    have hB2 : 2 ≤ B_cal := by
      by_contra hlt
      have hle1 : B_cal ≤ 1 := by omega
      have h2 : 2 ^ B_cal ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle1
      omega
    refine ⟨href, hstrict_ref, hB2, ?_⟩
    rintro ⟨_, enc, hrec⟩
    rcases hrec ⟨0, by decide⟩ with ⟨d0, hd0⟩
    let f : Fin 4 → Fin (2 ^ (3 - B_cal)) := fun a => enc (out ⟨0, by decide⟩) (a, false, false)
    have hf_inj : Function.Injective f := by
      intro a₁ a₂ heq
      have h1 : d0 (f a₁) = a₁.val := hd0 (a₁, false, false)
      have h2 : d0 (f a₂) = a₂.val := hd0 (a₂, false, false)
      exact Fin.ext (by rw [← h1, ← h2, heq])
    have h4 : 4 ≤ 2 ^ (3 - B_cal) := by
      have h := Fintype.card_le_of_injective f hf_inj
      simpa [Fintype.card_fin] using h
    have hrem_le : 3 - B_cal ≤ 1 := by omega
    have hpow_le : 2 ^ (3 - B_cal) ≤ 2 := by
      have hle : 2 ^ (3 - B_cal) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hrem_le
      simpa using hle
    omega

/-! ## Transitive Kernel Axiom Audit (1:1 Coverage of All Public Theorems) -/

#print axioms const_diag_eq_dim
#print axioms parseval_span
#print axioms linfty_le_sqrt_dim_l2
#print axioms centered_pos_part_lower
#print axioms symmetric_subspace_pos_mass_ge_inv_2D
#print axioms deleted_hull_ball_radius
#print axioms deleted_mean_drift_bound
#print axioms repaired_moment_exact_and_tv
#print axioms conditional_tv_cylinder_bound
#print axioms tvDist_stepDist_le
#print axioms m_reveal_tv_coupling_bound
#print axioms m_reveal_preview_coupling_bound
#print axioms probEvent_sub_le_tvDist
#print axioms calibration_wall_risk_lower
#print axioms discrete_pow_tangent_ineq
#print axioms jensen_convex_pow_lower
#print axioms saturated_fibre_pair_incompatible
#print axioms metadata_zero_error_counting_lower
#print axioms metadata_uncharged_instrument_impossible_witness
#print axioms expensive_perfect_calibration_loses

end Stage19LV5.MomentsCalibrationWall
