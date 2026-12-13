import CarryMoment

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- Abstract data on one sign. The two signs have identical cross moment. -/
structure Half (m u p n : ℝ) : Prop where
  nonneg : 0 ≤ p
  reverse : 0 ≤ n
  max_p : p ≤ m
  max_n : n ≤ u-m
  trade : (u-m)*p + m*n ≤ m*(u-m)

theorem half_data {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (U : Sample I) (V : Sample J) (W : Sample K) :
    Half (cross U V) (mean U) (change U V W) (change U W V) :=
  ⟨change_low _ _ _,change_low _ _ _,change_cap _ _ _,change_other _ _ _,side_bound _ _ _⟩

theorem short_half {m u p n : ℝ} (h : Half m u p n) (le : u-m ≤ m) : p+n ≤ m := by
  have s := h.reverse.trans h.max_n
  rcases s.eq_or_lt with z|z
  · linarith [h.max_n,h.max_p]
  apply le_of_mul_le_mul_left _ z
  linarith [h.trade,mul_le_mul_of_nonneg_right le h.reverse]

theorem weight_half {m u p n w : ℝ} (h : Half m u p n) (le : u ≤ w) :
    (w-m)*p + m*n ≤ m*(w-m) := by
  linarith [h.trade,mul_le_mul_of_nonneg_left h.max_p (sub_nonneg.mpr le)]

theorem long_half {m u v p n q r : ℝ}
    (a : Half m u p n) (b : Half m v q r) (le : v ≤ u)
    (hi : 1/3 < p+q) (lo : 1/3 < n+r) : 2/3 < u := by
  have mpos : 0 < m := by linarith [a.max_p,b.max_p]
  have up : 0 < u-m := by linarith [a.max_n,b.max_n]
  have e : u/3 < 2*m*(u-m) := by
    linarith only [a.trade,weight_half b le,mul_lt_mul_of_pos_left hi up,
      mul_lt_mul_of_pos_left lo mpos]
  have upos : 0 < u := by linarith
  apply lt_of_mul_lt_mul_left _ upos.le
  linarith only [e,sq_nonneg (u-2*m)]

theorem cap_last {a b c : ℝ} (na : 0 ≤ a) (ab : a ≤ b) (ub : b ≤ 1/3)
    (g : (1-c)*(1/3+a) ≤ a+b) : (1-c)*(1/3+b) ≤ 2*b := by
  have z := mul_le_mul_of_nonneg_right g (show 0 ≤ 1/3+b by linarith)
  have k := mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr ub)
  apply le_of_mul_le_mul_right _ (show 0 < 1/3+a by linarith)
  linarith only [k,z]

theorem thirds_bound {m u v p n q r : ℝ} (a : Half m u p n) (b : Half m v q r)
    (le : v ≤ u) (tot : u+v ≤ 1)
    (moment : v ≤ 1/3 → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      2*p ≤ (1-c)*(1-m-n) ∧ n ≤ c*u+(1-c)/3-m) :
    min (p+q) (n+r) ≤ 1/3 := by
  by_contra! bad
  obtain ⟨hi,lo⟩ := lt_min_iff.mp bad
  have h := long_half a b le hi lo
  have vm : m ≤ v := by linarith [b.reverse,b.max_n]
  have hm : 1/6 < m := by linarith [a.max_p,b.max_p]
  have vsmall : v ≤ 1/3 := by linarith
  have sh := short_half b (by linarith)
  obtain ⟨c,nc,hc,k,j⟩ := moment vsmall
  have s := cap_last (a := 1/3-m) (b := 1/3-m+r) (c := c)
    (by linarith) (by linarith [b.reverse]) (by linarith [b.max_n])
    (by linarith [mul_le_mul_of_nonneg_left (show u ≤ 1-m by linarith) nc])
  have t := mul_le_mul_of_nonneg_left (show 1-m-n ≤ 1/3+(1/3-m+r) by linarith)
    (sub_nonneg.mpr hc)
  linarith

/-- A dimension-free cap on the gain from changing the second rule after
seeing the first result. The two alternative samples need not be coupled. -/
theorem one_third {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (U : Sample I) (V : Sample J) (W : Sample K) (Z : Sample L)
    (h : mean U + mean V ≤ 1) (w : mean W ≤ 1) (z : mean Z ≤ 1) :
    min (change U V W + change V U Z) (change U W V + change V Z U) ≤ 1/3 := by
  have a := half_data U V W
  have b := half_data V U Z
  rw [cross_swap V U] at b
  rcases le_total (mean V) (mean U) with g|g
  · exact thirds_bound a b g h (fun v => fit_side U V W v w)
  · rw [add_comm (change U V W),add_comm (change U W V)]
    apply thirds_bound b a g (by linarith)
    intro hv
    have p := fit_side V U Z hv z
    rw [cross_swap V U] at p
    exact p

end Carry

#print axioms Carry.half_data
#print axioms Carry.short_half
#print axioms Carry.weight_half
#print axioms Carry.long_half
#print axioms Carry.cap_last
#print axioms Carry.thirds_bound
#print axioms Carry.one_third
