import SeamChain

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {M : Type} [Fintype M] {n : ℕ}

theorem mass_nonempty (p : Mass n) : 0 < n := by
  by_contra! h
  have hn : n = 0 := by omega
  have z := p.total
  subst n
  simp at z

theorem below_by_record (p : Mass n) (F : Channel (Fin n) M) (t : M → Fin n) (k : Fin n) :
    below (imageMass p F t) k.val =
      ∑ r, p.p r * ∑ m, if t m < k then F.p r m else 0 := by
  rw [image_below]
  simp only [labelMass,ite_sum_zero,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  rfl

def Hits (p : Mass n) (t : M → Fin n) (e : ℝ) :=
  ∀ r : Fin n, ∃ m, r ≤ t m ∧ below p (t m).val - below p r.val ≤ e

theorem hitting_needed (p : Mass n) (full : ∀ i, 0 < p.p i) (F : Channel (Fin n) M)
    (t : M → Fin n) (ht : PeakLabel F t) {e : ℝ} (h : TierPrice p full F e) :
    Hits p t e := by
  intro r
  obtain ⟨a,ha⟩ := channel_some F r
  obtain ⟨m,hm,hmin⟩ := exists_min_image (univ.filter fun b => r ≤ t b) t
    ⟨a,mem_filter.mpr ⟨mem_univ _,ht.1 r a ha⟩⟩
  refine ⟨m,(mem_filter.mp hm).2,?_⟩
  apply le_trans _ ((tier_formula p full F t ht e).mp h (t m))
  apply sub_le_sub_left
  rw [below_by_record]
  unfold below
  refine sum_le_sum fun s _ => ?_
  split
  · apply mul_le_of_le_one_right (p.nn s)
    rw [← F.rows s]
    apply sum_le_sum
    intro b _
    split
    · exact le_rfl
    exact F.nn _ _
  · rename_i hs
    have hr : r ≤ s := le_of_not_gt hs
    apply le_of_eq
    rw [show (∑ b, if t b < t m then F.p s b else 0) = 0 from ?_,mul_zero]
    apply sum_eq_zero
    intro b _
    split
    · rename_i hb
      refine le_antisymm (le_of_not_gt fun hp => ?_) (F.nn _ _)
      exact not_le.mpr hb (hmin b (mem_filter.mpr ⟨mem_univ _,hr.trans (ht.1 s b hp)⟩))
    rfl

theorem bounded_labels (p : Mass n) (full : ∀ i, 0 < p.p i) (f : Fin n → M)
    (t : M → Fin n) {e : ℝ} (valid : ∀ r, r ≤ t (f r))
    (short : ∀ r, below p (t (f r)).val - below p r.val ≤ e) :
    TierPrice p full (deterministic f) e := by
  obtain ⟨w,hw⟩ := max_label (deterministic f) ⟨0,mass_nonempty p⟩
  apply (tier_formula p full (deterministic f) w hw e).mpr
  intro k
  obtain ⟨r,hr,hmin⟩ := exists_min_image (univ.filter fun s => k ≤ t (f s)) id
    ⟨k,mem_filter.mpr ⟨mem_univ _,valid k⟩⟩
  apply le_trans _ (short r)
  apply sub_le_sub (below_mono p (mem_filter.mp hr).2)
  rw [below_by_record]
  unfold below
  refine sum_le_sum fun s _ => ?_
  split
  · rename_i hs
    have lt : t (f s) < k := lt_of_not_ge (fun h =>
      not_le.mpr (show s < r from hs) (hmin s (mem_filter.mpr ⟨mem_univ _,h⟩)))
    have le : w (f s) ≤ t (f s) := by
      have ht := hw.2 (f s) ⟨s,(deterministic_pos _ _ _).mpr rfl⟩
      have same := (deterministic_pos _ _ _).mp ht
      simpa only [same] using valid (w (f s))
    have z : (∑ m, if w m < k then (deterministic f).p s m else 0) = 1 := by
      rw [← (deterministic f).rows s]
      apply sum_congr rfl
      intro m _
      by_cases eq : f s = m
      · subst m
        exact ite_eq_left (le.trans_lt lt)
      simp [deterministic,eq]
    rw [z,mul_one]
  · apply mul_nonneg (p.nn _)
    apply sum_nonneg
    intro m _
    split
    · exact Channel.nn _ _ _
    exact le_rfl

/-- Joint optimization over all stochastic writers and readers equals hitting intervals
on the line. A deterministic writer implements any feasible system of endpoints. -/
theorem memory_windows (p : Mass n) (full : ∀ i, 0 < p.p i)
    (M : Type) [Fintype M] (e : ℝ) :
    (∃ F : Channel (Fin n) M, TierPrice p full F e) ↔ ∃ t : M → Fin n, Hits p t e := by
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨t,ht⟩ := max_label F ⟨0,mass_nonempty p⟩
    exact ⟨t,hitting_needed p full F t ht h⟩
  · rintro ⟨t,h⟩
    unfold Hits at h
    choose f hf he using h
    exact ⟨deterministic f,bounded_labels p full f t hf he⟩

end Seam

#print axioms Seam.mass_nonempty
#print axioms Seam.below_by_record
#print axioms Seam.hitting_needed
#print axioms Seam.bounded_labels
#print axioms Seam.memory_windows
