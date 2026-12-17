import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace QueryFrontier
open Finset
open scoped Classical
variable {I : Type} [Fintype I]

def likelihoodCode (p e : I → ℕ) (s : I → Bool) : ℕ :=
  ∏ i, if s i then p i else 2^(e i)

theorem prime_in_code (p e : I → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (hne : ∀ i, p i ≠ 2) (hi : Function.Injective p) (s : I → Bool) (j : I) :
    p j ∣ likelihoodCode p e s ↔ s j = true := by
  rw [likelihoodCode,(hp j).prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i,_,hd⟩
    by_cases ht : s i = true
    · simp only [ht,ite_true] at hd
      have he := hi ((Nat.prime_dvd_prime_iff_eq (hp j) (hp i)).mp hd)
      simpa only [← he] using ht
    · have hf : s i = false := Bool.eq_false_of_not_eq_true ht
      simp only [hf,Bool.false_eq_true,ite_false] at hd
      exact (hne j ((Nat.prime_dvd_prime_iff_eq (hp j) Nat.prime_two).mp ((hp j).dvd_of_dvd_pow hd))).elim
  · intro h
    exact ⟨j,mem_univ _,by simp [h]⟩

theorem code_injective (p e : I → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (hne : ∀ i, p i ≠ 2) (hi : Function.Injective p) :
    Function.Injective (likelihoodCode p e) := by
  intro s t he
  funext j
  have h : (s j = true) ↔ t j = true := by
    rw [← prime_in_code p e hp hne hi s j,he,prime_in_code p e hp hne hi t j]
  cases hx : s j <;> cases hy : t j <;> simp_all

theorem code_positive (p e : I → ℕ) (hp : ∀ i, 0 < p i) (s : I → Bool) :
    0 < likelihoodCode p e s := by
  unfold likelihoodCode
  apply prod_pos (fun i _ => ?_)
  split
  · exact hp i
  · exact Nat.pow_pos (by decide) 

theorem code_upper (p e : I → ℕ) (hp : ∀ i, 2^(e i) ≤ p i) (s : I → Bool) :
    likelihoodCode p e s ≤ ∏ i, p i := by
  unfold likelihoodCode
  apply prod_le_prod (fun i _ => ?_)
  split
  · rfl
  · exact hp i

omit [Fintype I] in
theorem ratio_gap {a b D : ℕ} (hb : 0 < b) (hD : b ≤ D) (h : a ≠ b) :
    (1:ℝ) / D ≤ |(a:ℝ)/b-1| := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hD' : (b:ℝ) ≤ (D:ℝ) := by exact_mod_cast hD
  have hd : 0 < (D:ℝ) := hb'.trans_le hD'
  calc
    _ ≤ (1:ℝ)/b := one_div_le_one_div_of_le hb' hD'
    _ ≤ |(a:ℝ)/b-1| := by
      rw [div_sub_one hb'.ne',abs_div,abs_of_pos hb',div_le_div_iff_of_pos_right hb']
      rcases lt_or_gt_of_ne h with hab|hab
      · have hlt : (a:ℝ)+1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hab)
        exact (by linarith : 1 ≤ -((a:ℝ)-b)).trans (neg_le_abs _)
      · have hlt : (b:ℝ)+1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt hab)
        exact (by linarith : 1 ≤ (a:ℝ)-b).trans (le_abs_self _)

theorem uniform_ratio_gap (p e : I → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (hne : ∀ i, p i ≠ 2) (hin : Function.Injective p) (hbig : ∀ i, 2^(e i) ≤ p i)
    {s t : I → Bool} (h : s ≠ t) :
    (1:ℝ) / (∏ i, p i : ℕ) ≤
       |(likelihoodCode p e s : ℝ) / (likelihoodCode p e t : ℝ) - 1| := by
  exact ratio_gap (code_positive p e (fun i => (hp i).pos) t) (code_upper p e hbig t)
     ((code_injective p e hp hne hin).ne h)

omit [Fintype I] in
theorem update_grid (D Q A u : ℝ) (a v m k h : ℝ)
    (hD : D ≠ 0) (hQ : Q ≠ 0) (hu : u ≠ 0)
    (dv : A = u*h) :
    (a / D + (v/4-m/(D*Q)) / (u/k)) * (4*D*Q*A) =
    4 * Q * A * a + (v*D*Q-4*m)*k*h := by
  rw [dv]
  field_simp

end QueryFrontier

