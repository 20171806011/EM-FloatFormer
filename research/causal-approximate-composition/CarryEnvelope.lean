import CarryFloor

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} [Fintype I] [LinearOrder I] {f g : ℝ → ℝ}

theorem line_convex (z c : ℝ) : ConvexRay (fun x => c+z*x) := by
  intro x y w _ _ _
  exact le_of_eq (by ring)

theorem peak_convex (h : ConvexRay f) (d : ConvexRay g) :
    ConvexRay (fun x => max (f x) (g x)) := by
  intro x y z a b c
  dsimp only
  rcases le_total (f y) (g y) with u|u
  · rw [max_eq_right u]
    exact (d x y z a b c).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr c))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr b)))
  · rw [max_eq_left u]
    exact (h x y z a b c).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr c))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr b)))

theorem subtract_convex (h : ConvexRay f) (w : ℝ) :
    ConvexRay (fun x => f x - w*x) := by
  intro x y z a b c
  linarith [h x y z a b c]

theorem uphill (h : ConvexRay f) {x y z : ℝ}
    (a : 0 ≤ x) (b : x < y) (c : y ≤ z) (r : f x < f y) : f y ≤ f z := by
  have k := h x y z a b.le c
  exact le_of_mul_le_mul_left (by
    linarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr r.le)] :
      (y-x)*f y ≤ (y-x)*f z) (sub_pos.mpr b)

/-- First strictly positive increment starts the terminal increasing tail. -/
theorem rising_sum (q : Law I) (h : ConvexRay f) {u : ℝ} (d : 0 ≤ u)
    (pay : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f 1 - f t ≤ u) :
    ∑ i, pp (f (cdf q i) - f (before q i)) ≤ u := by
  let S := univ.filter fun i => f (before q i) < f (cdf q i)
  by_cases e : S.Nonempty
  · let x := S.min' e
    have pos : f (before q x) < f (cdf q x) := (mem_filter.mp (min'_mem S e)).2
    have jump : before q x < cdf q x :=
      (before_le q x).lt_of_ne fun v => pos.ne (congrArg f v)
    let u' (t : ℝ) := if t ≤ before q x then f (before q x) else f t
    have local_eq (i : I) :
        pp (f (cdf q i) - f (before q i)) = u' (cdf q i) - u' (before q i) := by
      rcases lt_trichotomy i x with a|a|a
      · have k := cdf_before q a
        have l := (before_le q i).trans k
        have s : f (cdf q i) ≤ f (before q i) :=
          le_of_not_gt fun v => a.not_ge (min'_le S i (mem_filter.mpr ⟨mem_univ _,v⟩))
        rw [pp_zero _ (sub_nonpos.mpr s)]
        simp [u',k,l]
      · subst i
        rw [pp_id _ (sub_nonneg.mpr pos.le)]
        simp [u',jump.not_ge]
      · have k := cdf_before q a
        have m := jump.trans_le k
        have l := m.trans_le (before_le q i)
        have p := pos.trans_le (uphill h (before_nn q x) jump k pos)
        have v := uphill h (before_nn q x) m (before_le q i) p
        rw [pp_id _ (sub_nonneg.mpr v)]
        simp [u',m.not_ge,l.not_ge]
    simp only [local_eq]
    rw [telescope]
    have z := jump.trans_le (cdf_le q x)
    simpa [u',z.not_ge,before_nn q x] using pay (before q x) (before_nn _ _) z.le
  · refine (sum_nonpos fun i _ => ?_).trans d
    have k : f (cdf q i) ≤ f (before q i) :=
      le_of_not_gt fun v => e ⟨i,mem_filter.mpr ⟨mem_univ _,v⟩⟩
    exact (pp_zero _ (sub_nonpos.mpr k)).le

structure Rising (f : ℝ → ℝ) : Prop where
  mono : Monotone f
  convex : ConvexRay f
  zero : f 0 = 0
  one : f 1 = 1

def increments (q : Law I) (a : Rising f) : Law I where
  p i := f (cdf q i) - f (before q i)
  nn i := sub_nonneg.mpr (a.mono (before_le q i))
  total := by rw [telescope,a.zero,a.one,sub_zero]

theorem increments_below (q : Law I) (a : Rising f) (i : I) :
    cdf (increments q a) i = f (cdf q i) := by
  have h := telescope_aux q f (univ.filter (· ≤ i)) (fun _ e _ b =>
    mem_filter.mpr ⟨mem_univ _,b.trans (mem_filter.mp e).2⟩)
  rw [a.zero,sub_zero] at h
  exact h

theorem price_cap (q : Law I) (a : Rising f) (z : ℝ) {u : ℝ} (k : 0 ≤ u)
    (e : ∀ x, 0 ≤ x → x ≤ 1 → 1-z*(1-x)-u ≤ f x) :
    profile (⟨increments q a,q⟩ : Pair I) z ≤ u := by
  have h (x) (b : 0 ≤ x) (c : x ≤ 1) :
      (f 1-z*1)-(f x-z*x) ≤ u := by rw [a.one]; linarith [e x b c]
  refine le_trans ?_ (rising_sum q (subtract_convex a.convex z) k h)
  apply sum_le_sum
  intro i _
  apply pp_mono
  simp only [increments,one_mul,cdf_add]
  exact le_of_eq (by ring)

end Carry

#print axioms Carry.line_convex
#print axioms Carry.peak_convex
#print axioms Carry.subtract_convex
#print axioms Carry.uphill
#print axioms Carry.rising_sum
#print axioms Carry.increments_below
#print axioms Carry.price_cap
