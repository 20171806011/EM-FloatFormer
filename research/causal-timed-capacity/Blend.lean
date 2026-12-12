import Relax
namespace Reveal
open Finset
variable {J : Type} [Fintype J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y : J → K} {L b t : ℕ}

def blend (x y : J → K) (L t : ℕ) : J → K :=
  fun j => (((L:K)-t)*x j+t*y j)/L

omit [Fintype J] in
theorem blend_begin (x y : J → K) (pos : 0<L) : blend x y L 0=x := by
  have p : (L:K)≠0 := by positivity
  funext j
  simp [blend,mul_comm,p]

omit [Fintype J] in
theorem blend_end (x y : J → K) (pos : 0<L) : blend x y L L=y := by
  have p : (L:K)≠0 := by positivity
  funext j
  simp [blend,mul_comm,p]

omit [Fintype J] in
theorem blend_box (pos : 0<L) (first : box x) (last : box y) (time : t≤L) :
    box (blend x y L t) := by
  have a : (0:K)<L := by positivity
  have c : (0:K)≤t := by positivity
  have h : (0:K)≤(L:K)-t := sub_nonneg.mpr (Nat.cast_le.mpr time)
  intro j
  unfold blend
  rw [le_div_iff₀ a,div_le_iff₀ a]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (first j).1 h, mul_le_mul_of_nonneg_left (last j).1 c]
  · linarith [mul_le_mul_of_nonneg_left (first j).2 h, mul_le_mul_of_nonneg_left (last j).2 c]

theorem blend_cost (pos : 0<L) (budget : gap x y≤((b*L : ℕ) : K)) (t : ℕ) :
    gap (blend x y L t) (blend x y L (t+1))≤b := by
  have a : (0:K)<L := by positivity
  rw [←mul_le_mul_iff_right₀ a]
  unfold gap at *
  rw [mul_sum]
  rw [Nat.cast_mul,mul_comm (b:K)] at budget
  suffices e : ∀ j, (L:K)*|blend x y L t j-blend x y L (t+1) j|=|x j-y j| from
    (sum_congr rfl (fun j _ => e j)).le.trans budget
  intro j
  rw [←abs_of_pos a,←abs_mul]
  congr 1
  unfold blend
  push_cast
  field_simp
  ring

#print axioms blend_begin
#print axioms blend_end
#print axioms blend_box
#print axioms blend_cost
end Reveal
