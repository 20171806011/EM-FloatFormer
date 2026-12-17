import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! U5 absolute risk for one scalar task and arbitrary real Hilbert-space
observation rows. The support function of the residual box replaces the
isotropic penalty. The exact descent test needs only one nonzero coordinate. -/
namespace M9.AbsoluteCone

open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def support (r w : J → ℝ) := ∑ j, r j * |w j|

theorem box_support (r w : J → ℝ) (hr : ∀ j, 0 ≤ r j) :
    (∀ z : J → ℝ, (∀ j, |z j| ≤ r j) → |∑ j, w j*z j| ≤ support r w) ∧
    ∃ z : J → ℝ, (∀ j, |z j| = r j) ∧ (∑ j, w j*z j) = support r w := by
  constructor
  · intro z hz
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul, mul_comm (r j)]
    exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
  · refine ⟨fun j => if 0 ≤ w j then r j else -r j, ?_, ?_⟩
    · intro j
      by_cases h : 0 ≤ w j <;> simp [h, abs_of_nonneg (hr j)]
    · apply Finset.sum_congr rfl
      intro j _
      dsimp only
      split
      · rename_i h
        rw [abs_of_nonneg h, mul_comm]
      · rename_i h
        rw [abs_of_nonpos (le_of_not_ge h)]
        ring

def risk (a : J → E) (v : E) (r : J → ℝ) (R T σ : ℝ) (w : J → ℝ) :=
  (R * ‖(∑ j, w j • a j) - v‖ + support r w + T)^2 + σ^2 * ∑ j, (w j)^2

/-- Exact absolute bias support for the unknown signal, signed residuals and
target offset. All radius constraints are attained at the maximizing box corner. -/
theorem absolute_bias_support (d : E) (r w : J → ℝ) (R T : ℝ)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hr : ∀ j, 0 ≤ r j) :
    (∀ θ : E, ∀ z : J → ℝ, ∀ b : ℝ, ‖θ‖ ≤ R → (∀ j, |z j| ≤ r j) → |b| ≤ T →
      |⟪d,θ⟫ + (∑ j, w j*z j) - b| ≤ R*‖d‖ + support r w + T) ∧
    ∃ θ : E, ∃ z : J → ℝ, ‖θ‖ ≤ R ∧ (∀ j, |z j| = r j) ∧ |(-T)| ≤ T ∧
      ⟪d,θ⟫ + (∑ j, w j*z j) - (-T) = R*‖d‖ + support r w + T := by
  obtain ⟨hs, z, hz, he⟩ := box_support r w hr
  constructor
  · intro θ x b hθ hx hb
    have hid := abs_real_inner_le_norm d θ
    have hi : |⟪d,θ⟫| ≤ R*‖d‖ := by
      rw [mul_comm R]
      exact hid.trans (mul_le_mul_of_nonneg_left hθ (norm_nonneg _))
    calc
      _ ≤ |⟪d,θ⟫ + (∑ j, w j*x j)| + |b| := abs_sub _ _
      _ ≤ (|⟪d,θ⟫| + |∑ j, w j*x j|) + |b| := add_le_add_left (abs_add_le _ _) _
      _ ≤ _ := add_le_add (add_le_add hi (hs x hx)) hb
  · have attain : ∃ θ : E, ‖θ‖ ≤ R ∧ ⟪d,θ⟫ = R*‖d‖ := by
      by_cases hd : d = 0
      · exact ⟨0, by simpa using hR, by simp [hd]⟩
      have hp := norm_pos_iff.mpr hd
      refine ⟨(R/‖d‖) • d, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hp.le),
          div_mul_cancel₀ _ hp.ne']
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
    obtain ⟨θ, hθ, hi⟩ := attain
    exact ⟨θ, z, hθ, hz, by simp [abs_of_nonneg hT], by rw [he, hi, sub_neg_eq_add]⟩

theorem anchor_risk (a : J → E) (v : E) (r : J → ℝ) (R T σ : ℝ) :
    risk a v r R T σ (fun _ => 0) = (R * ‖v‖ + T)^2 := by simp [risk, support]

/-- A support-plane bound rejects every direction whose row gains cannot
pay for its box support. It applies also to a zero task. -/
theorem outside (a : J → E) (v : E) (r w : J → ℝ) (R T σ : ℝ)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hr : ∀ j, 0 ≤ r j)
    (h : ∀ j, R * (w j * ⟪a j, v⟫) ≤ ‖v‖ * (r j * |w j|)) :
    risk a v r R T σ (fun _ => 0) ≤ risk a v r R T σ w := by
  let q := ∑ j, w j • a j
  have hs : 0 ≤ support r w := Finset.sum_nonneg fun j _ => mul_nonneg (hr j) (abs_nonneg _)
  have hb : R * ‖v‖ ≤ R * ‖q-v‖ + support r w := by
    by_cases hv : v = 0
    · subst v
      simpa using add_nonneg (mul_nonneg hR (norm_nonneg q)) hs
    have hp := norm_pos_iff.mpr hv
    have hc := real_inner_le_norm (v-q) v
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev] at hc
    have hsum : R * ⟪q,v⟫ ≤ ‖v‖ * support r w := by
      unfold q support
      simp only [sum_inner, real_inner_smul_left, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => h j
    apply le_of_mul_le_mul_right (a := ‖v‖) _ hp
    nlinarith only [mul_le_mul_of_nonneg_left hc hR, hsum]
  rw [anchor_risk]
  have hsq := pow_le_pow_left₀ (add_nonneg (mul_nonneg hR (norm_nonneg _)) hT)
    (add_le_add_left hb T) 2
  have hnoise : 0 ≤ σ^2 * ∑ j, (w j)^2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  unfold risk
  dsimp only [q] at hsq
  linarith only [hsq, hnoise]

/-- Quantitative descent under a negative one-sided slope, including nonzero
feedback noise and the upper constraint on the step length. -/
theorem small_step (A D K N : ℝ) (q : ℝ → ℝ)
    (hA : 0 < A) (hD : 0 < D) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hq : ∀ t, 0 ≤ t → 0 ≤ q t ∧ q t ≤ A-D*t+K*t^2) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ (q t)^2 + N*t^2 < A^2 := by
  let B := (D/2)^2+N+1
  have hB : 0 < B := by dsimp [B]; linarith [sq_nonneg (D/2)]
  let t := min 1 (min (D/(2*(K+1))) (A*D/(2*B)))
  have ht : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have htK : t ≤ D/(2*(K+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have htB : t ≤ A*D/(2*B) := (min_le_right _ _).trans (min_le_right _ _)
  have hk : K*t ≤ D/2 := by
    have := (le_div_iff₀ (by positivity)).mp htK
    linarith
  have hq' : q t ≤ A - D/2*t := by
    nlinarith only [(hq t ht.le).2, mul_le_mul_of_nonneg_right hk ht.le]
  have hs := pow_le_pow_left₀ (hq t ht.le).1 hq' 2
  have hb := (le_div_iff₀ (by positivity)).mp htB
  have neg : ((D/2)^2+N)*t < A*D := by
    dsimp [B] at hb
    nlinarith only [hb, ht, mul_pos hA hD]
  refine ⟨t, ht, min_le_left _ _, ?_⟩
  nlinarith only [hs, mul_lt_mul_of_pos_right neg ht]

theorem axis_descent (a v : E) (r R T σ : ℝ) (hR : 0 < R) (hT : 0 ≤ T) (hr : 0 ≤ r)
    (h : r*‖v‖ < R*⟪a,v⟫) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ (R*‖t • a-v‖+r*t+T)^2 + σ^2*t^2 < (R*‖v‖+T)^2 := by
  have hv : 0 < ‖v‖ := by
    by_contra! hn
    have hz := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    simp [hz] at h
  let D := R*⟪a,v⟫/‖v‖ - r
  have hD : 0 < D := sub_pos.mpr ((lt_div_iff₀ hv).mpr h)
  apply small_step (R*‖v‖+T) D (R*(‖a‖^2/(2*‖v‖))) (σ^2)
    (fun t => R*‖t • a-v‖+r*t+T) (by positivity) hD (by positivity) (sq_nonneg _)
  intro t ht
  refine ⟨by positivity, ?_⟩
  have he : ‖t • a-v‖^2 = t^2*‖a‖^2 - 2*t*⟪a,v⟫ + ‖v‖^2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, real_inner_smul_left]
    ring
  have hn : ‖t • a-v‖ ≤ (2*‖v‖^2 - 2*t*⟪a,v⟫ + t^2*‖a‖^2)/(2*‖v‖) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [he, sq_nonneg (‖t • a-v‖ - ‖v‖)]
  calc
    _ ≤ R*((2*‖v‖^2 - 2*t*⟪a,v⟫ + t^2*‖a‖^2)/(2*‖v‖))+r*t+T :=
      add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hn hR.le) _) _
    _ = _ := by dsimp only [D]; field_simp [hv.ne']; ring

def axis [DecidableEq J] (i : J) (t : ℝ) (j : J) := if i = j then t else 0

theorem axis_risk [DecidableEq J] (a : J → E) (v : E) (r : J → ℝ)
    (R T σ : ℝ) (i : J) (t : ℝ) :
    risk a v r R T σ (axis i t) = (R*‖t • a i-v‖+r i*|t|+T)^2 + σ^2*t^2 := by
  have hq : (∑ j, axis i t j • a j) = t • a i := by
    rw [Finset.sum_eq_single i] <;> simp_all [axis, eq_comm]
  have hs : support r (axis i t) = r i*|t| := by
    unfold support
    rw [Finset.sum_eq_single i] <;> simp_all [axis, eq_comm]
  have hn : (∑ j, (axis i t j)^2) = t^2 := by
    rw [Finset.sum_eq_single i] <;> simp_all [axis, eq_comm]
  simp [risk, hq, hs, hn]

theorem signed_gate (a : J → E) (v : E) (r : J → ℝ) (R T σ : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T) (hr : ∀ j, 0 ≤ r j) :
    (∃ w : J → ℝ, (∀ j, |w j| ≤ 1) ∧
      risk a v r R T σ w < risk a v r R T σ (fun _ => 0)) ↔
      ∃ j, r j * ‖v‖ < R * |⟪a j,v⟫| := by
  classical
  constructor
  · rintro ⟨w, _, hw⟩
    by_contra! hn
    apply (not_lt_of_ge (outside a v r w R T σ hR.le hT hr ?_)) hw
    intro j
    have hu : w j*⟪a j,v⟫ ≤ |w j| * |⟪a j,v⟫| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith only [mul_le_mul_of_nonneg_left hu hR.le,
      mul_le_mul_of_nonneg_left (hn j) (abs_nonneg (w j))]
  · rintro ⟨i, hi⟩
    let s : ℝ := if 0 ≤ ⟪a i,v⟫ then 1 else -1
    have hs : |s| = 1 := by dsimp [s]; split <;> norm_num
    have hI : ⟪s • a i,v⟫ = |⟪a i,v⟫| := by
      rw [real_inner_smul_left]
      dsimp only [s]
      split
      · rename_i h
        simp [abs_of_nonneg h]
      · rename_i h
        simp [abs_of_nonpos (le_of_not_ge h)]
    obtain ⟨t, ht, h1, hd⟩ := axis_descent (s • a i) v (r i) R T σ hR hT (hr i)
      (hI ▸ hi)
    refine ⟨axis i (t*s), ?_, ?_⟩
    · intro j
      unfold axis
      split <;> simp [abs_mul, hs, abs_of_pos ht, h1]
    · rw [axis_risk, anchor_risk, mul_smul, abs_mul, hs, mul_one, abs_of_pos ht]
      have hsq : s^2 = 1 := by rw [← sq_abs, hs]; norm_num
      simpa only [mul_pow, hsq, mul_one] using hd

theorem nonnegative_gate (a : J → E) (v : E) (r : J → ℝ) (R T σ : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T) (hr : ∀ j, 0 ≤ r j) :
    (∃ w : J → ℝ, (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧
      risk a v r R T σ w < risk a v r R T σ (fun _ => 0)) ↔
      ∃ j, r j * ‖v‖ < R * ⟪a j,v⟫ := by
  classical
  constructor
  · rintro ⟨w, hw, hlt⟩
    by_contra! hn
    apply (not_lt_of_ge (outside a v r w R T σ hR.le hT hr ?_)) hlt
    intro j
    rw [abs_of_nonneg (hw j).1]
    nlinarith only [mul_le_mul_of_nonneg_left (hn j) (hw j).1]
  · rintro ⟨i, hi⟩
    obtain ⟨t, ht, h1, hd⟩ := axis_descent (a i) v (r i) R T σ hR hT (hr i) hi
    refine ⟨axis i t, ?_, ?_⟩
    · intro j
      unfold axis
      split <;> simp [ht.le, h1]
    · rwa [axis_risk, anchor_risk, abs_of_pos ht]

end
end M9.AbsoluteCone

open M9.AbsoluteCone
#print axioms box_support
#print axioms absolute_bias_support
#print axioms anchor_risk
#print axioms outside
#print axioms small_step
#print axioms axis_descent
#print axioms axis_risk
#print axioms signed_gate
#print axioms nonnegative_gate
