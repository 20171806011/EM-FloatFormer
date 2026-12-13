import SeamBayes

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {I X R M D : Type} [Fintype I] [Fintype X] [Fintype R] [Fintype M]

def unitLoss (w : Ask I X R → ℝ) (i : I) (z : X × R) :=
  ∑ E : Finset (X × R), if z ∈ E then w (i,E) else 0

theorem weighted_cells (w : Ask I X R → ℝ) (P : I → X × R → ℝ) :
    weightedLoss w P = ∑ i, ∑ z, unitLoss w i z * P i z := by
  unfold weightedLoss unitLoss event
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm (f := fun z (E : Finset (X × R)) => if z ∈ E then w (i,E)*P i z else 0)]
  apply sum_congr rfl
  intro E _
  rw [← sum_filter]
  simp [mul_sum]

theorem weighted_dispatch (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R)
    (w : Ask I X R → ℝ) :
    weightedLoss w (redraw A F G) =
      ∑ m, ∑ s, shadow A F (unitLoss w) m s * G.p m s := by
  rw [weighted_cells,← delivered_payment]
  simp only [delivered_redraw]

theorem least_dispatch (A : Kernel I (X × R) D) (F : Channel R M)
    (w : Ask I X R → ℝ) (has : Serviceable A F) :
    ∃ f : M → R, BidOK A F (deterministic f) ∧ ∀ G : Channel M R, BidOK A F G →
      weightedLoss w (redraw A F (deterministic f)) ≤ weightedLoss w (redraw A F G) := by
  let price := shadow A F (unitLoss w)
  have h (m : M) : ∃ s, Eligible A F m s ∧ ∀ r, Eligible A F m r → price m s ≤ price m r := by
    obtain ⟨s,hs⟩ := has m
    obtain ⟨r,hr,hmin⟩ := exists_min_image (univ.filter (Eligible A F m))
      (price m) ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    exact ⟨r,(mem_filter.mp hr).2,fun j hj => hmin _ (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  choose f live cheaper using h
  refine ⟨f,(bid_safe _ _ _).mpr ?_,?_⟩
  · intro m s hs
    exact ((deterministic_pos _ _ _).mp hs) ▸ live m
  intro G ok
  rw [weighted_dispatch,weighted_dispatch]
  apply sum_le_sum
  intro m _
  calc
    _ = price m (f m) := by simp [price,deterministic,mul_ite]
    _ = ∑ s, price m (f m)*G.p m s := by rw [← mul_sum,G.rows,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro s _
      rcases (G.nn m s).eq_or_lt with z|p
      · rw [← z,mul_zero,mul_zero]
      have valid := (bid_safe _ _ _).mp ok m s p
      exact mul_le_mul_of_nonneg_right (cheaper m s valid) p.le

/-- Choose one deterministic reply table per scalar task, uniformly over all
full-record benchmarks. The compressed writer is held fixed throughout. -/
theorem pure_bayes (A : Kernel I (X × R) D) (ok : ∀ i, A.ok i)
    (F : Channel R M) (e : ℝ) :
    ContextMargin (freeGate X R D) (decoded A F Set.univ) {A} e ↔
      ∀ w : Ask I X R → ℝ, (∀ j, 0 ≤ w j) → ∃ f : M → R, BidOK A F (deterministic f) ∧
      ∀ B : Channel R R, Offered A B → weightedLoss w (redraw A F (deterministic f)) ≤
        weightedLoss w (A ⋄ rowOnly X D B).p + (∑ j, w j)*e := by
  constructor
  · intro h w nn
    have has := ((contextual_lp A ok F e).mp h).1
    obtain ⟨f,hf,best⟩ := least_dispatch A F w has
    refine ⟨f,hf,?_⟩
    intro B hb
    obtain ⟨G,hg,le⟩ := (bayes_complete A ok F e).mpr h w nn B hb
    exact (best _ hg).trans le
  · intro tests
    apply (bayes_complete A ok F e).mp
    intro w nn B hb
    obtain ⟨f,hf,best⟩ := tests w nn
    exact ⟨_,hf,best B hb⟩

end Seam

#print axioms Seam.weighted_cells
#print axioms Seam.weighted_dispatch
#print axioms Seam.least_dispatch
#print axioms Seam.pure_bayes
