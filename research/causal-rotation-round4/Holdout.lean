import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace R4Holdout
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem threshold_stable (x y th margin : F)
    (gap : |x| + margin ≤ th ∨ th + margin ≤ |x|)
    (small : |y-x| < margin) : (|x| ≤ th ↔ |y| ≤ th) := by
  have hm : 0 < margin := lt_of_le_of_lt (abs_nonneg _) small
  have upper := abs_add_le (y-x) x
  have lower := abs_add_le (x-y) y
  have s : y-x+x=y := by ring
  have t : x-y+y=x := by ring
  rw [s] at upper
  rw [t, abs_sub_comm x y] at lower
  rcases gap with l | u
  · have hx : |x| ≤ th := by linarith
    have hy : |y| ≤ th := by linarith
    exact iff_of_true hx hy
  · have hx : ¬ |x| ≤ th := by linarith
    have hy : ¬ |y| ≤ th := by linarith
    exact iff_of_false hx hy

theorem rational_norm_bound :
    (4*((1:ℚ)/2-249/500)^2/((1+((1:ℚ)/2)^2)*(1+(249/500:ℚ)^2))) < 1/90000 := by
  norm_num

def x (w : Fin 8) : Int := -(7 : Int)*(w.val/4 : Nat) + 15*(w.val/2%2 : Nat) + 25*(w.val%2 : Nat)
def y (w : Fin 8) : Int := (24*(w.val/4)+20*(w.val/2%2) : Nat)
def coord (i : Fin 2) (w : Fin 8) : Int := if i=0 then x w else y w

theorem grid_margin_noise : ∀ i x y,
    4*(coord i x-coord i y).natAbs+1 ≤ 75 ∨ 76 ≤ 4*(coord i x-coord i y).natAbs := by decide

theorem grid_margin_target : ∀ i x y,
    8*(coord i x-coord i y).natAbs+3 ≤ 75 ∨ 78 ≤ 8*(coord i x-coord i y).natAbs := by decide

theorem no_read_sole_pair : ∀ v w, v≠w →
    (x v-x w).natAbs ≤ 9 → (y v-y w).natAbs ≤ 9 →
    ((v=2 ∧ w=5) ∨ (v=5 ∧ w=2)) := by decide

#print axioms threshold_stable
#print axioms rational_norm_bound
#print axioms grid_margin_noise
#print axioms grid_margin_target
#print axioms no_read_sole_pair
end R4Holdout
