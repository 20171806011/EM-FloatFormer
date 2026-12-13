import CarryLeast

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} [Fintype I] [LinearOrder I]
variable {p q r : Law I} {cap : I → ℝ}

omit [LinearOrder I] in
theorem cut_scale (p q : Law I) (full : ∀ i, 0 < q.p i) (u v : ℝ) (i : I) :
    reject (⟨p,q⟩ : Pair I) u v i = if v < u*(p.p i/q.p i) then 1 else 0 := by
  simp only [reject,← mul_div_assoc,lt_div_iff₀ (full i)]

theorem cut_mono (g : Minimal q p cap) (full : ∀ i, 0 < q.p i)
    {u : ℝ} (nu : 0 ≤ u) (v : ℝ) :
    Monotone (reject (⟨p,q⟩ : Pair I) u v) := by
  intro i j h
  have y := mul_le_mul_of_nonneg_left (ratio_order g full h) nu
  rw [cut_scale p q full,cut_scale p q full]
  dsimp only at y
  split_ifs <;> linarith

/-- One upper event supporting the least row is simultaneously no
cheaper under every output row with the same capacity constraints. -/
theorem cut_supports (g : Minimal q p cap) (full : ∀ i, 0 < q.p i)
    (row : beneath r cap) {u : ℝ} (nu : 0 ≤ u) (v : ℝ) :
    value p (reject (⟨p,q⟩ : Pair I) u v) ≤ value r (reject (⟨p,q⟩ : Pair I) u v) := by
  let l (i : I) := u*(p.p i/q.p i)
  let f := reject (⟨p,q⟩ : Pair I) u v
  change value p f ≤ value r f
  have Y (i : I) (z : v < l i) : f i = 1 := (cut_scale p q full u v i).trans (ite_eq_left z)
  have N (i : I) (z : l i ≤ v) : f i = 0 :=
    (cut_scale p q full u v i).trans (ite_eq_right z.not_gt)
  let L := univ.filter fun i => l i ≤ v
  let R := univ.filter fun i => v < l i
  by_cases a : L.Nonempty
  · by_cases d : R.Nonempty
    · let i := L.max' a
      let j := R.min' d
      have x : l i ≤ v := (mem_filter.mp (max'_mem L a)).2
      have y : v < l j := (mem_filter.mp (min'_mem R d)).2
      have k (s : I) (z : i < s) : v < l s := lt_of_not_ge fun t =>
        z.not_ge (le_max' L s (mem_filter.mpr ⟨mem_univ _,t⟩))
      have near (s : I) (z : i < s) : j ≤ s :=
        min'_le R s (mem_filter.mpr ⟨mem_univ _,k s z⟩)
      have jump : p.p i/q.p i < p.p j/q.p j :=
        lt_of_not_ge fun t => (x.trans_lt y).not_ge (mul_le_mul_of_nonneg_left t nu)
      have e := kink_contact g full jump near
      have h : f = high i := by
        funext s
        rcases le_or_gt s i with t|t
        · have w : l s ≤ l i := mul_le_mul_of_nonneg_left (ratio_order g full t) nu
          simp [high,low,t,N s (w.trans x)]
        · simp [high,low,t.not_ge,Y s (k s t)]
      rw [h,high_value,high_value,e]
      exact sub_le_sub_left (row i) _
    · have h : f = fun _ => 0 := by
        funext i
        exact N _ (le_of_not_gt fun z => d ⟨i,mem_filter.mpr ⟨mem_univ _,z⟩⟩)
      rw [h,val_const,val_const]
  · have h : f = fun _ => 1 := by
      funext i
      exact Y _ (lt_of_not_ge fun z => a ⟨i,mem_filter.mpr ⟨mem_univ _,z⟩⟩)
    rw [h,val_const,val_const]


end Carry

#print axioms Carry.cut_scale
#print axioms Carry.cut_mono
#print axioms Carry.cut_supports
