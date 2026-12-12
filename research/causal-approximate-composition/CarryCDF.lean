import CarryGrid

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

def low (i : I) (x : I) : ℝ := if x ≤ i then 1 else 0
def high (i : I) (x : I) : ℝ := 1 - low i x
def cdf (q : Law I) (i : I) : ℝ := ∑ x ∈ univ.filter (· ≤ i), q.p x
def before (q : Law I) (i : I) : ℝ := ∑ x ∈ univ.filter (· < i), q.p x

omit [Fintype I] in
theorem low_range (i x : I) : 0 ≤ low i x ∧ low i x ≤ 1 := by
  unfold low
  split <;> norm_num

omit [Fintype I] in
theorem high_range (i x : I) : 0 ≤ high i x ∧ high i x ≤ 1 := by
  unfold high
  have h := low_range i x
  constructor <;> linarith

theorem low_value (q : Law I) (i : I) : value q (low i) = cdf q i := by
  simp [value,low,cdf,mul_ite,sum_filter]

theorem high_value (q : Law I) (i : I) : value q (high i) = 1-cdf q i := by
  unfold high
  rw [val_sub,val_const,low_value]

theorem cdf_nn (q : Law I) (i : I) : 0 ≤ cdf q i := sum_nonneg fun x _ => q.nn x

theorem cdf_le (q : Law I) (i : I) : cdf q i ≤ 1 :=
  (sum_le_univ_sum_of_nonneg q.nn).trans_eq q.total

theorem before_nn (q : Law I) (i : I) : 0 ≤ before q i := sum_nonneg fun x _ => q.nn x

theorem cdf_add (q : Law I) (i : I) : cdf q i = q.p i + before q i := by
  have h : univ.filter (· ≤ i) = insert i (univ.filter (· < i)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    exact le_iff_eq_or_lt
  rw [cdf,h,sum_insert (by simp)]
  rfl

theorem before_le (q : Law I) (i : I) : before q i ≤ cdf q i := by
  rw [cdf_add]
  exact le_add_of_nonneg_left (q.nn _)

theorem cdf_mono (q : Law I) {x y : I} (h : x ≤ y) : cdf q x ≤ cdf q y :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ a => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.trans h⟩)
    (fun _ _ _ => q.nn _)

theorem cdf_before (q : Law I) {x y : I} (h : x < y) : cdf q x ≤ before q y :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ a => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp a).2 h⟩)
    (fun _ _ _ => q.nn _)

theorem cdf_full {q : Law I} (h : ∀ i, 0 < q.p i) (i : I) : 0 < cdf q i := by
  rw [cdf_add]
  exact add_pos_of_pos_of_nonneg (h i) (before_nn _ _)

omit [LinearOrder I] in
theorem cdf_mix (q : Law I) (k : Channel I J) (i : J) :
    cdf (mix q k) i = value q (fun x => cdf (k x) i) := by
  simp only [← low_value,mix_test]

theorem cdf_witness (q : Law I) (i : I) : 0 < cdf q i ↔ ∃ x, x ≤ i ∧ 0 < q.p x := by
  constructor
  · intro a
    by_contra! b
    exact a.not_ge (sum_nonpos fun _ w => b _ (mem_filter.mp w).2)
  · rintro ⟨x,h,p⟩
    exact p.trans_le (single_le_sum (f := q.p) (fun _ _ => q.nn _)
      (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem telescope_aux (q : Law I) (g : ℝ → ℝ) (s : Finset I)
    (h : ∀ x ∈ s, ∀ y, y ≤ x → y ∈ s) :
    ∑ i ∈ s, (g (cdf q i) - g (before q i)) = g (∑ i ∈ s, q.p i) - g 0 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s b ih =>
    have a : i ∉ s := fun e => (b i e).false
    have u : s = univ.filter (· < i) := by
      ext x
      constructor
      · exact fun p => mem_filter.mpr ⟨mem_univ _,b x p⟩
      · intro p
        have k := (mem_filter.mp p).2
        exact (mem_insert.mp (h i (mem_insert_self _ _) x k.le)).resolve_left k.ne
    have d : ∀ x ∈ s, ∀ y, y ≤ x → y ∈ s := by
      intro x k y e
      rw [u]
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt e (b x k)⟩
    have v : ∑ i ∈ s, q.p i = before q i := by rw [u,before]
    rw [sum_insert a,sum_insert a,ih d,v,cdf_add]
    ring

theorem telescope (q : Law I) (g : ℝ → ℝ) :
    ∑ i, (g (cdf q i) - g (before q i)) = g 1 - g 0 := by
  rw [telescope_aux q g _ (fun _ _ _ _ => mem_univ _),q.total]

end Carry

#print axioms Carry.low_range
#print axioms Carry.high_range
#print axioms Carry.low_value
#print axioms Carry.high_value
#print axioms Carry.cdf_nn
#print axioms Carry.cdf_le
#print axioms Carry.before_nn
#print axioms Carry.cdf_add
#print axioms Carry.before_le
#print axioms Carry.cdf_mono
#print axioms Carry.cdf_before
#print axioms Carry.cdf_full
#print axioms Carry.cdf_mix
#print axioms Carry.cdf_witness
#print axioms Carry.telescope_aux
#print axioms Carry.telescope
