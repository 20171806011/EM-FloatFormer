import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite rational averages and elementary binary channel facts. -/
namespace ChoiceBarrier
open Finset
variable {A B : Type} [Fintype A] [Fintype B]

def mean (f : A → ℚ) : ℚ := (∑ a, f a) / Fintype.card A

theorem mean_const [Nonempty A] (x : ℚ) : mean (fun _ : A => x) = x := by
  rw [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem mean_add (f g : A → ℚ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  rw [mean,Finset.sum_add_distrib,add_div]; rfl

theorem mean_mul (c : ℚ) (f : A → ℚ) :
    mean (fun a => c * f a) = c * mean f := by
  unfold mean
  rw [←Finset.mul_sum,mul_div_assoc]

theorem mean_sub (f g : A → ℚ) :
    mean (fun a => f a - g a) = mean f - mean g := by
  rw [mean,Finset.sum_sub_distrib,sub_div]; rfl

theorem mean_mono {f g : A → ℚ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

theorem mean_swap (f : A → B → ℚ) :
    mean (fun a => mean (f a)) = mean (fun b => mean (fun a => f a b)) := by
  simp only [mean, div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

theorem mean_bool (f : Bool → ℚ) : mean f = (f false + f true)/2 := by
  unfold mean
  simp [add_comm]

def one (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

theorem one_nonneg (p : Prop) [Decidable p] : 0 ≤ one p := by unfold one; split <;> norm_num

theorem one_le (p : Prop) [Decidable p] : one p ≤ 1 := by unfold one; split <;> norm_num

theorem fair_hit (b : Bool) : mean (fun u : Bool => one (b = u)) = 1/2 := by
  rw [mean_bool]
  cases b <;> norm_num [one]

theorem complemented (f : Bool → ℚ) :
    mean (fun x : Bool => f (!x)) = mean f := by
  simp only [mean_bool,Bool.not_false,Bool.not_true,add_comm]

def bsc (q : ℚ) (source receipt : Bool) : ℚ := if source = receipt then q else 1-q

theorem bsc_fair (q : ℚ) (y : Bool) : mean (fun u : Bool => bsc q u y) = 1/2 := by
  rw [mean_bool]
  cases y <;> norm_num [bsc]

theorem best_cell (q : ℚ) (h : 1/2 ≤ q) (y a : Bool) :
    mean (fun u : Bool => bsc q u y * one (a = u)) ≤ q/2 := by
  rw [mean_bool]
  cases y <;> cases a <;> norm_num [bsc,one] <;> linarith

theorem best_cell_exact (q : ℚ) (y : Bool) :
    mean (fun u : Bool => bsc q u y * one (y = u)) = q/2 := by
  rw [mean_bool]
  cases y <;> norm_num [bsc,one]

theorem bias_from_noisy_beacon (q : ℚ) (z r : Bool) :
    mean (fun w : Bool => bsc q w z * one (r = w)) = bsc q r z /2 := by
  rw [mean_bool]
  cases z <;> cases r <;> norm_num [bsc,one]

end ChoiceBarrier
