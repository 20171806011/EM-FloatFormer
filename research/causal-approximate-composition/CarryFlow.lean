import CarryCDF

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

/-- Length of intersection of the two quantile intervals. -/
def bond (q : Law I) (p : Law J) (i : I) (j : J) :=
  (min (cdf q i) (cdf p j) - min (before q i) (cdf p j)) -
  (min (cdf q i) (before p j) - min (before q i) (before p j))

theorem bond_symm (q : Law I) (p : Law J) (i : I) (j : J) :
    bond q p i j = bond p q j i := by
  rw [bond,bond,min_comm (cdf q i) (cdf p j),min_comm (before q i) (cdf p j),
    min_comm (cdf q i) (before p j),min_comm (before q i) (before p j)]
  ring

theorem lump_mono {x y a b : ℝ} (h : x ≤ y) (k : a ≤ b) :
    min y a - min x a ≤ min y b - min x b := by
  rcases le_total a x with u|u
  · rw [min_eq_right (u.trans h),min_eq_right u,sub_self]
    exact sub_nonneg.mpr (min_le_min h le_rfl)
  · rw [min_eq_left u,min_eq_left (u.trans k)]
    exact sub_le_sub (min_le_min le_rfl k) le_rfl

theorem bond_nn (q : Law I) (p : Law J) (i : I) (j : J) : 0 ≤ bond q p i j :=
  sub_nonneg.mpr (lump_mono (before_le q i) (before_le p j))

theorem bond_sum (q : Law I) (p : Law J) (i : I) : ∑ j, bond q p i j = q.p i := by
  refine (telescope p (fun x => min (cdf q i) x - min (before q i) x)).trans ?_
  rw [min_eq_left (cdf_le q i),min_eq_left ((before_le q i).trans (cdf_le q i)),
    min_eq_right (cdf_nn q i),min_eq_right (before_nn q i),cdf_add]
  ring

theorem bond_col (q : Law I) (p : Law J) (j : J) : ∑ i, bond q p i j = p.p j :=
  (sum_congr rfl fun i _ => bond_symm q p i j).trans (bond_sum p q j)

theorem flows_before {q : Law I} {p : Law J} {i : I} {j : J}
    (h : 0 < bond q p i j) : before q i < cdf p j := by
  by_contra! e
  have a := before_le p j
  have b := before_le q i
  rw [bond,min_eq_right (e.trans b),min_eq_right e,min_eq_right (a.trans (e.trans b)),
    min_eq_right (a.trans e)] at h
  linarith

theorem uncrossed {q : Law I} {p : Law J} {i x : I} {j y : J}
    (h : 0 < bond q p i j) (k : 0 < bond q p x y) (u : j < y) : i ≤ x := by
  by_contra! a
  rw [bond_symm] at k
  exact (lt_of_le_of_lt (cdf_before q a) (flows_before h)).not_ge
    ((cdf_before p u).trans (flows_before k).le)

def quantiles (q : Law I) (p : Law J) : Channel I J := fun i =>
  if h : 0 < q.p i then {
    p j := bond q p i j / q.p i
    nn j := div_nonneg (bond_nn _ _ _ _) h.le
    total := by simp only [div_eq_mul_inv,← sum_mul,bond_sum,mul_inv_cancel₀ h.ne'] }
  else p

theorem joint_quantile (q : Law I) (p : Law J) (i : I) (j : J) :
    q.p i * (quantiles q p i).p j = bond q p i j := by
  unfold quantiles
  split
  · rename_i h
    exact mul_div_cancel₀ _ h.ne'
  · rename_i h
    have z := le_antisymm (le_of_not_gt h) (q.nn i)
    have u : bond q p i j ≤ ∑ y, bond q p i y :=
      single_le_sum (f := bond q p i) (fun _ _ => bond_nn _ _ _ _) (mem_univ _)
    rw [bond_sum,z] at u
    rw [z,zero_mul]
    exact le_antisymm (bond_nn _ _ _ _) u

theorem quantile_output (q : Law I) (p : Law J) : mix q (quantiles q p) = p := by
  apply law_ext
  intro j
  simp only [mix,joint_quantile,bond_col]

end Carry

#print axioms Carry.bond_symm
#print axioms Carry.lump_mono
#print axioms Carry.bond_nn
#print axioms Carry.bond_sum
#print axioms Carry.bond_col
#print axioms Carry.flows_before
#print axioms Carry.uncrossed
#print axioms Carry.joint_quantile
#print axioms Carry.quantile_output
