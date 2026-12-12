import CarryCDF

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} [Fintype I] [LinearOrder I] {q p : Law I} {d : ℝ}

def topI (q : Law I) := univ.max' (show (univ : Finset I).Nonempty from by
  obtain ⟨i,_⟩ := positive_member q
  exact ⟨i,mem_univ _⟩)

theorem le_topI (q : Law I) (i : I) : i ≤ topI q := le_max' _ _ (mem_univ _)

theorem cdf_top (p q : Law I) : cdf p (topI q) = 1 := by
  rw [← low_value]
  exact val_on _ _ fun i _ => by simp [low,le_topI q i]

/-- For a scalar TV allowance, remove d from the lower tail of the cost
distribution and add d at the last record. -/
def trim (q : Law I) (a : 0 ≤ d) (b : d ≤ 1) : Law I where
  p i := (pp (cdf q i - d) - pp (before q i - d)) + if i = topI q then d else 0
  nn i := add_nonneg (sub_nonneg.mpr (pp_mono (sub_le_sub (before_le q i) le_rfl)))
    (by split; exact a; exact le_rfl)
  total := by
    have w := telescope q (fun x => pp (x-d))
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,w,pp_zero _ (sub_nonpos.mpr a),
      pp_id _ (sub_nonneg.mpr b),sub_zero,sub_add_cancel]

theorem trim_prefix (a : 0 ≤ d) (b : d ≤ 1) {i : I} (e : i ≠ topI q) :
    cdf (trim q a b) i = pp (cdf q i - d) := by
  have z : topI q ∉ univ.filter (· ≤ i) :=
    fun t => e (le_antisymm (le_topI _ _) (mem_filter.mp t).2)
  have w := telescope_aux q (fun x => pp (x-d)) (univ.filter (· ≤ i))
    (fun _ g _ k => mem_filter.mpr ⟨mem_univ _,k.trans (mem_filter.mp g).2⟩)
  unfold cdf
  simp only [trim,sum_add_distrib,sum_ite_eq',z,ite_false,add_zero,w,
    pp_zero _ (sub_nonpos.mpr a),sub_zero]

theorem trim_low (a : 0 ≤ d) (b : d ≤ 1) : ∀ i, cdf (trim q a b) i ≤ cdf q i := by
  intro i
  by_cases e : i = topI q
  · rw [e,cdf_top,cdf_top]
  · rw [trim_prefix a b e]
    exact max_le (sub_le_self _ a) (cdf_nn _ _)

theorem trim_allowed (q : Law I) (a : 0 ≤ d) (b : d ≤ 1) :
    tv (⟨trim q a b,q⟩ : Pair I) ≤ d := by
  have w (i : I) : pp ((trim q a b).p i - q.p i) ≤ if i = topI q then d else 0 := by
    have m := pp_add (q.p i) (before q i - d)
    rw [pp_id _ (q.nn i),← add_sub_assoc,← cdf_add] at m
    refine max_le ?_ (by split; exact a; exact le_rfl)
    simp only [trim]
    linarith
  simp only [tv,tail,one_mul]
  exact (sum_le_sum (s := univ) (fun i _ => w i)).trans_eq (by simp)

theorem trim_required (a : 0 ≤ d) (b : d ≤ 1) (h : tv (⟨p,q⟩ : Pair I) ≤ d) (i : I) :
    cdf (trim q a b) i ≤ cdf p i := by
  by_cases e : i = topI q
  · rw [e,cdf_top,cdf_top]
  rw [trim_prefix a b e]
  have w := (reward_le (⟨p,q⟩ : Pair I) 1 1 (high i) (high_range i)).trans h
  change 1 * value p (high i) - 1 * value q (high i) ≤ d at w
  rw [high_value,high_value] at w
  exact max_le (by linarith) (cdf_nn _ _)

end Carry

#print axioms Carry.le_topI
#print axioms Carry.cdf_top
#print axioms Carry.trim_prefix
#print axioms Carry.trim_low
#print axioms Carry.trim_allowed
#print axioms Carry.trim_required
