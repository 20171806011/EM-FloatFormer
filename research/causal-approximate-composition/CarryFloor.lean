import CarryFlow

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

/-- Send the smallest likelihood ratios of the box to the cheapest
reference records, splitting atoms on the common quantile scale. -/
def lowest (A : Pair J) (q : Law I) := mix A.left (quantiles A.right q)

theorem lowest_ok (A : Pair J) (q : Law I) :
    Weaker (⟨lowest A q,q⟩ : Pair I) A := by
  have h := post_weaker A (quantiles A.right q)
  simpa only [post,lowest,quantile_output] using h

def touched (u : Law J) (q : Law I) (i : I) : Finset J :=
  univ.filter fun j => 0 < u.p j ∧ 0 < cdf (quantiles u q j) i

theorem last_touch (u : Law J) {q : Law I} (full : ∀ i, 0 < q.p i) (i : I) :
    ∃ j ∈ touched u q i, ∀ k ∈ touched u q i, k ≤ j := by
  have h : 0 < (mix u (quantiles u q)).p i := by rw [quantile_output]; exact full _
  obtain ⟨j,p,a⟩ := (mix_pos _ _ _).mp h
  have g : j ∈ touched u q i :=
    mem_filter.mpr ⟨mem_univ _,p,(cdf_witness _ _).mpr ⟨i,le_rfl,a⟩⟩
  exact ⟨_,max'_mem _ ⟨j,g⟩,fun _ w => le_max' _ _ w⟩

theorem lower_row {u : Law J} {q : Law I} {i : I} {j k : J}
    (g : j ∈ touched u q i) (a : k < j) (h : 0 < u.p k) :
    value (quantiles u q k) (high i) = 0 := by
  obtain ⟨p,b⟩ := (mem_filter.mp g).2
  obtain ⟨y,d,z⟩ := (cdf_witness _ _).mp b
  have s := mul_pos p z
  rw [joint_quantile] at s
  apply val_on
  intro x v
  have w := mul_pos h v
  rw [joint_quantile] at w
  have e : x ≤ i := le_of_not_gt fun m => a.not_ge (uncrossed s w (d.trans_lt m))
  simp [high,low,e]

theorem upper_row {u : Law J} {q : Law I} {i : I} {j k : J}
    (g : ∀ z ∈ touched u q i, z ≤ j) (a : j < k) (h : 0 < u.p k) :
    value (quantiles u q k) (high i) = 1 := by
  have z : cdf (quantiles u q k) i = 0 :=
    le_antisymm (le_of_not_gt fun p => a.not_ge (g k (mem_filter.mpr ⟨mem_univ _,h,p⟩)))
      (cdf_nn _ _)
  rw [high_value,z,sub_zero]

theorem pivot_eq {A : Pair J} {q : Law I} {i : I} {j : J}
    (a : Shared A) (o : Monotone (odds A)) (w : j ∈ touched A.right q i)
    (e : ∀ k ∈ touched A.right q i, k ≤ j) (k : J) :
    pp (A.left.p k - odds A j * A.right.p k) =
      (A.left.p k - odds A j * A.right.p k) * value (quantiles A.right q k) (high i) := by
  rw [← odds_back a k,mul_comm _ (A.right.p k),← mul_sub,pp_mul (A.right.nn k)]
  rcases (A.right.nn k).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_mul]
  rcases lt_trichotomy k j with s|s|s
  · rw [lower_row w s h,pp_zero _ (sub_nonpos.mpr (o s.le)),mul_zero,mul_zero]
  · subst k
    rw [sub_self,pp_zero _ le_rfl,mul_zero,zero_mul]
  · rw [upper_row e s h,pp_id _ (sub_nonneg.mpr (o s.le)),mul_one]

theorem supporting_price {A : Pair J} {q : Law I}
    (a : Shared A) (o : Monotone (odds A)) (full : ∀ i, 0 < q.p i) (i : I) :
    ∃ z ∈ knots A, profile A z = 1 - cdf (lowest A q) i - z*(1-cdf q i) := by
  obtain ⟨j,w,e⟩ := last_touch A.right full i
  let z := odds A j
  let f (k : J) := value (quantiles A.right q k) (high i)
  refine ⟨z,knot_odds A j,?_⟩
  have l : value A.left f = 1 - cdf (lowest A q) i := by
    rw [← high_value,lowest,mix_test]
  have r : value A.right f = 1 - cdf q i := by
    have g := mix_test A.right (quantiles A.right q) (high i)
    rw [quantile_output,high_value] at g
    exact g.symm
  rw [← l,← r,profile,tail,value,value,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [one_mul,← mul_assoc,← sub_mul]
  exact pivot_eq a o w e k

/-- Any law passing the entire profile is forced to supply at least this
much mass to every lower-cost prefix, all at the same time. -/
theorem prefix_floor {A : Pair J} {p q : Law I} (a : Shared A) (o : Monotone (odds A))
    (full : ∀ i, 0 < q.p i) (h : Weaker (⟨p,q⟩ : Pair I) A) (i : I) :
    cdf (lowest A q) i ≤ cdf p i := by
  obtain ⟨z,w,e⟩ := supporting_price a o full i
  have g := (reward_le (⟨p,q⟩ : Pair I) 1 z (high i) (high_range i)).trans
    (h z (knot_nonneg w))
  change 1 * value p (high i) - z * value q (high i) ≤ _ at g
  rw [high_value,high_value,e] at g
  linarith

end Carry

#print axioms Carry.lowest_ok
#print axioms Carry.last_touch
#print axioms Carry.lower_row
#print axioms Carry.upper_row
#print axioms Carry.pivot_eq
#print axioms Carry.supporting_price
#print axioms Carry.prefix_floor
