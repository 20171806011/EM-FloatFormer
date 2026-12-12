import SeamBarrier
import SeamPair

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {I X R M D : Type} [Fintype X] [Fintype R] [Fintype M]

theorem expanded_jump (F : Channel R M) (G : Channel M R) (z : X × R)
    (D : Type) (w : ℝ) (f : X × R → ℝ) :
    (∑ u, w * (rowOnly X D (mix F G)).p z u * (f u - f z)) =
      ∑ m, ∑ s, w * (F.p z.2 m * G.p m s) * (f (z.1,s) - f z) := by
  simp only [Fintype.sum_prod_type,rowOnly,mix,mul_ite,mul_zero,
    ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,mul_sum,sum_mul]
  rw [sum_comm]

theorem fractional_barrier (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R)
    (safe : LedgerSafe A F G) (i : I) (x : X) (r t : R) (d : D)
    (hi : 0 < A.p i (x,t)) (gap : A.peak i (x,r) d < A.peak i (x,t) d) :
    A.p i (x,r) * exposure F r t ≤ variation (redraw A F G i) (A.p i) := by
  let f := fun z : X × R => if A.peak i (x,t) d ≤ A.peak i z d then (1:ℝ) else 0
  have unit (z) : 0 ≤ f z ∧ f z ≤ 1 := by unfold f; split <;> norm_num
  rw [← redraw_eq]
  apply le_trans _ (test_le_variation _ _ f unit)
  rw [moving_payoff]
  simp only [expanded_jump]
  have nn (z : X × R) (m : M) (s : R) :
      0 ≤ A.p i z * (F.p z.2 m * G.p m s) * (f (z.1,s) - f z) := by
    rcases (A.nn i z).eq_or_lt with zero|pos
    · simp [← zero]
    rcases (F.nn z.2 m).eq_or_lt with zero|write
    · simp [← zero]
    rcases (G.nn m s).eq_or_lt with zero|read
    · simp [← zero]
    apply mul_nonneg (mul_nonneg pos.le (mul_nonneg write.le read.le))
    apply sub_nonneg.mpr
    have mono := (safe m s read z.2 write i z.1 pos).2 d
    change A.peak i z d ≤ A.peak i (z.1,s) d at mono
    unfold f
    split_ifs <;> first | omega | norm_num
  apply le_trans _ (single_le_sum (fun z _ =>
    sum_nonneg fun m _ => sum_nonneg fun s _ => nn z m s) (mem_univ (x,r)))
  unfold exposure
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  by_cases high : 0 < F.p t m
  · rw [ite_eq_left high]
    calc
      _ = ∑ s, A.p i (x,r) * (F.p r m * G.p m s) := by rw [← mul_sum,← mul_sum,G.rows,mul_one]
      _ ≤ _ := by
        refine sum_le_sum fun s _ => ?_
        rcases (G.nn m s).eq_or_lt with z|p
        · simp [← z]
        have h := (safe m s p t high i x hi).2 d
        simp [f,h,not_le.mpr gap]
  · rw [ite_eq_right high,mul_zero]
    exact sum_nonneg fun s _ => nn (x,r) m s

theorem contextual_jump [Fintype I] (A : Kernel I (X × R) D) (ok : ∀ i, A.ok i)
    (F : Channel R M) {e : ℝ}
    (price : ContextMargin (freeGate X R D) (decoded A F Set.univ) {A} e)
    (i : I) (x : X) (r t : R) (d : D)
    (hi : 0 < A.p i (x,t)) (gap : A.peak i (x,r) d < A.peak i (x,t) d) :
    A.p i (x,r) * exposure F r t ≤ e := by
  obtain ⟨G,hg,hv⟩ := (price_iff A ok F e).mp price
  exact (fractional_barrier A F G hg i x r t d hi gap).trans (hv i)

end Seam

#print axioms Seam.expanded_jump
#print axioms Seam.fractional_barrier
#print axioms Seam.contextual_jump
