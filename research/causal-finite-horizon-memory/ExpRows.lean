import Scaled
import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section
namespace Marginal.Horizon
open Real

variable {x y h z a u v g r θ t w : ℝ}

theorem exp_small (b : |x| ≤ 1) : exp x ≤ 1+x+x^2 := by
  have f := (abs_le.mp (Real.exp_bound b (by decide : 0 < 2))).2
  norm_num [Finset.sum_range_succ,Nat.factorial,sq_abs] at f
  linarith [sq_nonneg x]

theorem two_exps (b : |x| ≤ |y|) :
    exp x + exp (-x) ≤ exp y + exp (-y) := by
  have f (t : ℝ) : exp |t| + exp (-|t|) = exp t + exp (-t) := by
    rcases le_total 0 t with a|a
    · rw [abs_of_nonneg a]
    rw [abs_of_nonpos a,neg_neg,add_comm]
  rw [← f x,← f y]
  have p := sub_nonneg.mpr (exp_le_exp.mpr b)
  have q := sub_nonneg.mpr (exp_le_exp.mpr
    (show -|y|-|x| ≤ 0 by linarith [abs_nonneg x,abs_nonneg y]))
  rw [exp_zero] at q
  have z := mul_nonneg p q
  rw [sub_mul,mul_sub,mul_sub,← exp_add,← exp_add] at z
  rw [show |y|+(-|y|-|x|) = -|x| by ring,show |x|+(-|y|-|x|) = -|y| by ring] at z
  linarith

theorem small_spread (b : |z| *h ≤ 1) (d : |x-v| ≤ h) (a : ℝ) :
    exp (a+z*x) ≤ exp (a+z*v)*(1+z*(x-v)+z^2*(x-v)^2) := by
  have p : |z*(x-v)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left d (abs_nonneg _)).trans b
  have t := exp_small p
  rw [mul_pow] at t
  rw [show a+z*x = a+z*v+z*(x-v) by ring,exp_add (a+z*v)]
  exact mul_le_mul_of_nonneg_left t (exp_pos _).le

theorem mix_exp (h0 : 0 < h) (l : 0 ≤ θ) (k : θ ≤ 1) (e : g+h ≤ u)
    (v0 : v = g+θ*h) (b : |z| *h ≤ 1) (p : z^2*h ≤ r) (a : ℝ) :
    (1-θ)*exp (a+z*g) + θ*exp (a+z*(g+h)) ≤ exp (a+z*v+r*(u-v)) := by
  have c := mul_le_mul_of_nonneg_right l h0.le
  have d := mul_le_mul_of_nonneg_right k h0.le
  have j := sub_nonneg.mpr k
  have gx : |g-v| ≤ h := by rw [abs_le]; constructor <;> linarith
  have hx : |g+h-v| ≤ h := by rw [abs_le]; constructor <;> linarith
  have q := add_le_add (mul_le_mul_of_nonneg_left (small_spread b gx a) j)
    (mul_le_mul_of_nonneg_left (small_spread b hx a) l)
  have sp : θ*(1-θ)*h^2 ≤ h*(u-v) := by
    rw [v0]
    linarith [mul_nonneg h0.le (sub_nonneg.mpr e),sq_nonneg ((1-θ)*h)]
  have q1 : z^2*(θ*(1-θ)*h^2) ≤ r*(u-v) := by
    linarith [mul_le_mul_of_nonneg_left sp (sq_nonneg z),
      mul_le_mul_of_nonneg_right p (show 0 ≤ u-v by linarith)]
  apply q.trans
  calc
    _ = exp (a+z*v)*(1+z^2*(θ*(1-θ)*h^2)) := by rw [v0]; ring
    _ ≤ exp (a+z*v)*exp (r*(u-v)) := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (r*(u-v))]) (exp_pos _).le
    _ = _ := (exp_add _ _).symm

def potential (l r δ u x : ℝ) :=
  exp (r*u-l*δ+l*(u-x))+exp (r*u-l*δ-l*(u-x))

theorem potential_nonneg (l r δ u x : ℝ) : 0 ≤ potential l r δ u x :=
  add_nonneg (exp_pos _).le (exp_pos _).le

theorem pot_mono {l δ : ℝ} (d : |v-y| ≤ |u-x|) :
    exp (r*u-l*δ+l*(v-y))+exp (r*u-l*δ-l*(v-y)) ≤ potential l r δ u x := by
  have z : |l*(v-y)| ≤ |l*(u-x)| := by
    rw [abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_left d (abs_nonneg _)
  have k := mul_le_mul_of_nonneg_left (two_exps z) (exp_pos (r*u-l*δ)).le
  rw [mul_add,mul_add,← exp_add,← exp_add,← exp_add,← exp_add] at k
  simpa only [potential,sub_eq_add_neg] using k

end Marginal.Horizon
#print axioms Marginal.Horizon.exp_small
#print axioms Marginal.Horizon.two_exps
#print axioms Marginal.Horizon.small_spread
#print axioms Marginal.Horizon.mix_exp
#print axioms Marginal.Horizon.potential_nonneg
#print axioms Marginal.Horizon.pot_mono
