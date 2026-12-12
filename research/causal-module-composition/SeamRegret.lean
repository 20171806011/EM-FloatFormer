import SeamPrice

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {V R M D I X : Type} [Fintype V] [Fintype R] [Fintype M] [Fintype I] [Fintype X]

def posterior (A : Plate V R D) (f : V → ℝ) (r : R) : ℝ :=
  (∑ v, A.k v r * f v) / weight A r

omit [Fintype R] in
theorem posterior_id (A : Plate V R D) (f : V → ℝ) (r : R) :
    weight A r * posterior A f r = ∑ v, A.k v r * f v :=
  mul_div_cancel₀ _ (A.live r).ne'

omit [Fintype R] in
theorem posterior_unit (A : Plate V R D) (f : V → ℝ) (h : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (r : R) : 0 ≤ posterior A f r ∧ posterior A f r ≤ 1 := by
  unfold posterior
  constructor
  · exact div_nonneg (sum_nonneg fun v _ => mul_nonneg (A.nn _ _) (h v).1) (A.live r).le
  · apply (div_le_iff₀ (A.live r)).mpr
    rw [one_mul]
    exact sum_le_sum fun v _ => mul_le_of_le_one_right (A.nn v r) (h v).2

omit [Fintype R] in
theorem local_square (A : Plate V R D) (f : V → ℝ) (r s : R) :
    ∑ v, A.k v r * ((posterior A f s - f v)^2 - (posterior A f r - f v)^2) =
      weight A r * (posterior A f r - posterior A f s)^2 := by
  have e (v) : A.k v r * ((posterior A f s - f v)^2 - (posterior A f r - f v)^2) =
      A.k v r * ((posterior A f s)^2 - (posterior A f r)^2) -
      (A.k v r * f v) * (2 * (posterior A f s - posterior A f r)) := by ring
  simp only [e,sum_sub_distrib,← sum_mul]
  rw [← posterior_id]
  change weight A r * _ - _ = _
  ring

def moved (A : Plate V R D) (T : Channel R R) (v : V) (s : R) :=
  ∑ r, A.k v r * T.p r s

def driftMass (A : Plate V R D) (T : Channel R R) :=
  ∑ v, variation (moved A T v) (A.k v)

def displacement (A : Plate V R D) (T : Channel R R) (f : V → ℝ) :=
  ∑ r, ∑ s, weight A r * T.p r s * (posterior A f r - posterior A f s)^2

theorem movement_loss (A : Plate V R D) (T : Channel R R) (f : R → ℝ) (v : V) :
    ∑ s, moved A T v s * f s - ∑ r, A.k v r * f r =
      ∑ r, ∑ s, A.k v r * T.p r s * (f s - f r) := by
  simp only [moved,sum_mul,mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun s r => A.k v r * T.p r s * f s)]
  simp only [← sum_mul,← mul_sum,T.rows,mul_one]

theorem displaced_score (A : Plate V R D) (T : Channel R R) (f : V → ℝ) :
    ∑ v, ((∑ s, moved A T v s * (posterior A f s - f v)^2) -
      ∑ r, A.k v r * (posterior A f r - f v)^2) = displacement A T f := by
  have e (v) := movement_loss A T (fun s => (posterior A f s - f v)^2) v
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [mul_right_comm,← local_square, sum_mul]
  apply sum_congr rfl
  intro v _
  rw [mul_right_comm]

theorem displacement_bound (A : Plate V R D) (T : Channel R R) (f : V → ℝ)
    (h : ∀ v, 0 ≤ f v ∧ f v ≤ 1) : displacement A T f ≤ driftMass A T := by
  rw [← displaced_score]
  apply sum_le_sum
  intro v _
  apply test_le_variation (moved A T v) (A.k v) (fun s => (posterior A f s - f v)^2)
  intro s
  have hp := posterior_unit A f h s
  constructor
  · exact sq_nonneg _
  · have h₀ : 0 ≤ 1 - (posterior A f s - f v) := by linarith [(h v).1]
    have h₁ : 0 ≤ 1 + (posterior A f s - f v) := by linarith [(h v).2]
    nlinarith [mul_nonneg h₀ h₁]

def overlap (F : Channel R M) (r t : R) := ∑ m, min (F.p r m) (F.p t m)

theorem overlap_mix (F : Channel R M) (G : Channel M R) (r t : R) :
    overlap F r t ≤ overlap (mix F G) r t := by
  let b := fun m => min (F.p r m) (F.p t m)
  have e : overlap F r t = ∑ s, ∑ m, b m * G.p m s := by
    rw [sum_comm]
    simp only [← mul_sum,G.rows,mul_one]
    rfl
  rw [e]
  apply sum_le_sum
  intro s _
  exact le_min (sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (G.nn m s))
    (sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (G.nn m s))

theorem two_variance (a b u v z : ℝ) :
    a*b*(u-v)^2 ≤ (a+b)*(a*(u-z)^2 + b*(v-z)^2) := by
  nlinarith only [sq_nonneg (a*(u-z)+b*(v-z))]

theorem two_displacement (A : Plate V R D) (T : Channel R R) (f : V → ℝ)
    (r t : R) (hne : r ≠ t) :
    overlap T r t * (weight A r * weight A t * (posterior A f r - posterior A f t)^2) ≤
      (weight A r + weight A t) * displacement A T f := by
  let q := posterior A f
  let cost := fun a s => weight A a * T.p a s * (q a - q s)^2
  have nn (a s) : 0 ≤ cost a s :=
    mul_nonneg (mul_nonneg (A.live a).le (T.nn a s)) (sq_nonneg _)
  have hab : 0 ≤ weight A r + weight A t := add_nonneg (A.live _).le (A.live _).le
  have le : (∑ s, cost r s + ∑ s, cost t s) ≤ displacement A T f := by
    have h := sum_le_sum_of_subset_of_nonneg (s := {r,t}) (t := univ)
      (f := fun a => ∑ s, cost a s) (subset_univ _)
      (fun a _ _ => sum_nonneg (fun s _ => nn a s))
    simp only [sum_insert,mem_singleton,hne,not_false_eq_true,sum_singleton] at h
    exact h
  apply le_trans _ (mul_le_mul_of_nonneg_left le hab)
  unfold overlap
  rw [sum_mul,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro s _
  let k := min (T.p r s) (T.p t s)
  have hk : 0 ≤ k := le_min (T.nn _ _) (T.nn _ _)
  apply le_trans (mul_le_mul_of_nonneg_left
    (two_variance (weight A r) (weight A t) (q r) (q t) (q s)) hk)
  rw [mul_left_comm k,mul_add k]
  apply mul_le_mul_of_nonneg_left _ hab
  apply add_le_add
  · unfold cost
    rw [← mul_assoc, mul_comm k]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (A.live r).le) (sq_nonneg _)
  · unfold cost
    rw [← mul_assoc, mul_comm k]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (A.live t).le) (sq_nonneg _)

theorem overlap_bound (A : Plate V R D) (F : Channel R M) (G : Channel M R) (f : V → ℝ)
    (h : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (r t : R) (hne : r ≠ t) :
    overlap F r t * (weight A r * weight A t * (posterior A f r - posterior A f t)^2) ≤
      (weight A r + weight A t) * driftMass A (mix F G) := by
  exact (mul_le_mul_of_nonneg_right (overlap_mix F G r t)
    (mul_nonneg (mul_nonneg (A.live r).le (A.live t).le) (sq_nonneg _))).trans
    ((two_displacement A (mix F G) f r t hne).trans
      (mul_le_mul_of_nonneg_left (displacement_bound A (mix F G) f h)
        (add_nonneg (A.live r).le (A.live t).le)))

theorem marks_drift (A : Kernel I (X × R) D) (hl : Live A) (F : Channel R M) (G : Channel M R) :
    driftMass (marks A hl) (mix F G) = ∑ i, variation (redraw A F G i) (A.p i) := by
  simp only [driftMass,variation,Fintype.sum_prod_type,moved,marks,redraw,mix]

theorem contextual_overlap (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (hl : Live A)
    (F : Channel R M) {e : ℝ}
    (h : ContextMargin (freeGate X R D) (decoded A F Set.univ) {A} e)
    (f : I × X → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (r t : R) (hne : r ≠ t) :
    overlap F r t * (weight (marks A hl) r * weight (marks A hl) t *
      (posterior (marks A hl) f r - posterior (marks A hl) f t)^2) ≤
      (weight (marks A hl) r + weight (marks A hl) t) * (Fintype.card I * e) := by
  obtain ⟨G,_,hg⟩ := (price_iff A ha F e).mp h
  apply le_trans (overlap_bound (marks A hl) F G f hf r t hne)
  apply mul_le_mul_of_nonneg_left _ (add_nonneg ((marks A hl).live r).le ((marks A hl).live t).le)
  rw [marks_drift]
  have hs := sum_le_sum (s := univ) (fun i _ => hg i)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using hs

end Seam

#print axioms Seam.posterior_id
#print axioms Seam.posterior_unit
#print axioms Seam.local_square
#print axioms Seam.movement_loss
#print axioms Seam.displaced_score
#print axioms Seam.displacement_bound
#print axioms Seam.overlap_mix
#print axioms Seam.two_variance
#print axioms Seam.two_displacement
#print axioms Seam.overlap_bound
#print axioms Seam.marks_drift
#print axioms Seam.contextual_overlap
