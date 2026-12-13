import CarryOrdered
import CarrySharp
import CarryBoard
import CarryDyadic
import Mathlib.Order.Interval.Finset.Fin

open Finset
open scoped Classical
noncomputable section
namespace Carry

def standard : Pair Bool where
  left := toss (2/3) (by norm_num) (by norm_num)
  right := toss (1/3) (by norm_num) (by norm_num)

theorem standard_ok : Shared standard := by
  intro i _
  cases i <;> norm_num [standard,toss]

theorem standard_sorted : Monotone (odds standard) := by
  intro i j h
  cases i <;> cases j <;> norm_num [standard,toss,odds] at h ⊢
  exact (by decide : ¬true ≤ false) h

theorem standard_values :
    profile standard 0 = 1 ∧ profile standard (1/2) = 1/2 ∧
      profile standard 2 = 0 ∧ tv standard = 1/3 := by
  norm_num [profile,tv,tail,standard,toss,pp,max_def]

theorem standard_grid {z : ℝ} (h : z ∈ knots standard) :
    z = 0 ∨ z = 1/2 ∨ z = 2 := by
  rcases mem_insert.mp h with u|u
  · exact Or.inl u
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  cases i <;> norm_num [standard,toss,odds]

variable {I : Type} [Fintype I] [LinearOrder I] {q : Law I}

theorem floor_inequality (q : Law I) (i : I) {z : ℝ} (h : 0 ≤ z) :
    1 - cdf (lowest standard q) i - z*(1 - cdf q i) ≤ profile standard z := by
  have b := (reward_le (⟨lowest standard q,q⟩ : Pair I) 1 z (high i) (high_range i)).trans
    (lowest_ok standard q z h)
  simpa only [high_value,one_mul] using b

theorem standard_floor (w : ∀ j, 0 < q.p j) (i : I) :
    cdf (lowest standard q) i = max (cdf q i/2) (2*cdf q i-1) := by
  obtain ⟨u,v,d,_⟩ := standard_values
  have x := floor_inequality q i (show (0:ℝ) ≤ 1/2 by norm_num)
  have y := floor_inequality q i (show (0:ℝ) ≤ 2 by norm_num)
  rw [v] at x
  rw [d] at y
  refine le_antisymm ?_ (max_le (by linarith) (by linarith))
  obtain ⟨z,e,r⟩ := supporting_price standard_ok standard_sorted w i
  rcases standard_grid e with rfl|rfl|rfl
  · rw [u] at r
    exact le_max_of_le_left (by linarith [cdf_nn q i])
  · rw [v] at r
    exact le_max_of_le_left (by linarith)
  · rw [d] at r
    exact le_max_of_le_right (by linarith)

variable {n : ℕ}

def fare (x : Fin n) : ℝ := rank x

theorem fare_mono : Monotone (fare (n := n)) := by
  intro x y h
  exact Nat.cast_le.mpr (Nat.add_le_add_right h 1)

theorem fare_rank {x y : Fin n} : fare x ≤ fare y + 0 ↔ rank x ≤ rank y := by
  rw [add_zero,fare,fare,Nat.cast_le]

variable [NeZero n]

theorem uniform_full (i : Fin n) : 0 < (uniform n).p i := by
  simp only [uniform,inv_pos,Nat.cast_pos]
  exact Nat.pos_of_ne_zero (NeZero.ne n)

theorem uniform_rank (i : Fin n) : cdf (uniform n) i = (rank i : ℝ) / n := by
  have g : univ.filter (· ≤ i) = Iic i := by ext; simp
  simp only [cdf,g,uniform,sum_const,nsmul_eq_mul,Fin.card_Iic,rank,div_eq_mul_inv]

theorem live_uniform (i : Fin n) : 0 < cdf (lowest standard (uniform n)) i := by
  rw [standard_floor uniform_full]
  exact lt_max_of_lt_left (half_pos (cdf_full uniform_full i))

theorem numeric_window (i x : Fin n) :
    (fare x ≤ fare i + 0 ∧ cdf (lowest standard (uniform n)) i ≤ cdf (uniform n) x) ↔
      Window n (rank i) (rank x) := by
  have d : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [fare_rank,standard_floor uniform_full,uniform_rank,uniform_rank,max_le_iff,Window]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right d,mul_comm]
    exact_mod_cast Iff.rfl
  · have h : 2*((rank i:ℝ)/n)-1 = (2*rank i - (n:ℝ))/n := by field_simp
    rw [h,div_le_div_iff_of_pos_right d,sub_le_iff_le_add,add_comm]
    exact_mod_cast Iff.rfl

end Carry

#print axioms Carry.standard_ok
#print axioms Carry.standard_sorted
#print axioms Carry.standard_values
#print axioms Carry.standard_grid
#print axioms Carry.floor_inequality
#print axioms Carry.standard_floor
#print axioms Carry.fare_mono
#print axioms Carry.fare_rank
#print axioms Carry.uniform_full
#print axioms Carry.uniform_rank
#print axioms Carry.live_uniform
#print axioms Carry.numeric_window
