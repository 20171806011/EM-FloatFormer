import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace M3GridSelection

/-- Two distinct queries have actions at distance at most 4/n and individual losses
at most four times the average. The weights and actions may be entirely correlated. -/
theorem good_pair {n : ℕ} (hn : 16 ≤ n) (a w : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hw : ∀ i, 0 ≤ w i) :
    ∃ i j : Fin n, i ≠ j ∧ |a i - a j| ≤ 4/(n:ℝ) ∧
      w i ≤ 4*(∑ k, w k)/n ∧ w j ≤ 4*(∑ k, w k)/n := by
  classical
  let W := ∑ k, w k
  let bad := Finset.univ.filter fun i ↦ 4*W < (n:ℝ)*w i
  let good := Finset.univ \ bad
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ ↦ hw i)
  have hcard : 4*bad.card ≤ n := by
    rcases eq_or_lt_of_le hW with hz | hp
    · have van (i : Fin n) : w i = 0 := by
        have hu : w i ≤ W := Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)
        linarith [hw i]
      have he : bad = ∅ := by ext i; simp [bad, van, ← hz]
      simp [he]
    have hsum : (bad.card : ℝ) * (4*W) ≤ (n : ℝ)*W := by
      calc
        _ = ∑ _i ∈ bad, 4*W := by simp
        _ ≤ ∑ i ∈ bad, (n:ℝ)*w i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le
        _ = (n:ℝ)*(∑ i ∈ bad, w i) := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hw i)) hnR.le
    have hc : (4*(bad.card : ℝ))*W ≤ (n:ℝ)*W := by linarith only [hsum]
    exact_mod_cast (le_of_mul_le_mul_right hc hp)
  have part : good.card + bad.card = n := by
    simpa [good] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  have plenty : (Finset.range (n/2+1)).card < good.card := by
    rw [Finset.card_range]
    omega
  let coord (i : Fin n) : ℝ := (n:ℝ)*a i/4
  let key (i : Fin n) : ℕ := ⌊coord i⌋₊
  have co_non (i : Fin n) : 0 ≤ coord i := div_nonneg (mul_nonneg hnR.le (ha i).1) (by norm_num)
  have maps : Set.MapsTo key good (Finset.range (n/2+1)) := by
    intro i _
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    have hn' : (n : ℝ) ≤ 4*((n/2 : ℕ):ℝ) := by exact_mod_cast (show n ≤ 4*(n/2) by omega)
    have hi := mul_le_mul_of_nonneg_left (ha i).2 hnR.le
    unfold coord
    linarith
  obtain ⟨i,hi,j,hj,hij,heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to plenty maps
  have weight (k : Fin n) (hk : k ∈ good) : w k ≤ 4*W/n := by
    have hb : k ∉ bad := (Finset.mem_sdiff.mp hk).2
    have h : ¬ 4*W < (n:ℝ)*w k := fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    apply (le_div_iff₀ hnR).mpr
    simpa only [mul_comm (w k)] using le_of_not_gt h
  refine ⟨i,j,hij,?_,weight i hi,weight j hj⟩
  have il : (key i:ℝ) ≤ coord i := Nat.floor_le (co_non i)
  have iu : coord i < (key i:ℝ)+1 := Nat.lt_floor_add_one _
  have jl : (key j:ℝ) ≤ coord j := Nat.floor_le (co_non j)
  have ju : coord j < (key j:ℝ)+1 := Nat.lt_floor_add_one _
  rw [heq] at il iu
  dsimp only [coord] at il iu jl ju
  apply (le_div_iff₀ hnR).mpr
  rw [← abs_of_nonneg hnR.le, ← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith only [il,iu,jl,ju]

#print axioms good_pair

end M3GridSelection
