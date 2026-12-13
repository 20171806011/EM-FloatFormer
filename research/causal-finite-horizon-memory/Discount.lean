import Stairs
noncomputable section
namespace Marginal

def acc (q : ℝ) (N : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ Finset.range N, q^j * f j

variable {q a : ℝ} {N : ℕ} {f g : ℕ → ℝ}

theorem acc_mono (h : 0 ≤ q) (z : ∀ i, i < N → f i ≤ g i) :
    acc q N f ≤ acc q N g :=
  Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (z i (Finset.mem_range.mp hi)) (pow_nonneg h _)

theorem acc_plus (q : ℝ) (N : ℕ) (f g : ℕ → ℝ) :
    acc q N (fun n => f n + g n) = acc q N f + acc q N g := by
  simp only [acc,mul_add,Finset.sum_add_distrib]

theorem acc_minus (q : ℝ) (N : ℕ) (f g : ℕ → ℝ) :
    acc q N (fun n => f n - g n) = acc q N f - acc q N g := by
  simp only [acc,mul_sub,Finset.sum_sub_distrib]

theorem acc_times (q : ℝ) (N : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    acc q N (fun n => a*f n) = a*acc q N f := by
  rw [acc,acc,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem acc_nonneg (h : 0 ≤ q) (z : ∀ i, 0 ≤ f i) : 0 ≤ acc q N f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg h _) (z _)

theorem telescope (q : ℝ) (N : ℕ) (f : ℕ → ℝ) :
    q*acc q N (fun n => f (n+1)) = acc q N f - f 0 + q^N*f N := by
  induction N with
  | zero => simp [acc]
  | succ n ih =>
    unfold acc at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,pow_succ]
    linear_combination ih

theorem acc_constant (q : ℝ) (N : ℕ) (a : ℝ) :
    (1-q)*acc q N (fun _ => a) = a*(1-q^N) := by
  linarith [telescope q N (fun _ => a)]

theorem acc_bias (q : ℝ) (N : ℕ) :
    (1+q)*((1-q)*acc q N (fun n => 1-q^n)) = (1-q^N)*(q-q^N) := by
  have u := telescope q N (fun n => q^n)
  have b : (fun n : ℕ => q^(n+1)) = fun n => q*q^n := funext fun n => pow_succ' q n
  rw [b,acc_times,pow_zero] at u
  rw [acc_minus]
  have v := acc_constant q N 1
  linear_combination (1+q)*v + u

theorem deficit (h : 1/2 ≤ q) (u : q ≤ 1) (short : q^N ≤ 1/8) :
    1/8 ≤ (1-q)*acc q N (fun n => 1-q^n) := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1+q)
  rw [acc_bias]
  have g : (3:ℝ)/8 ≤ q-q^N := by linarith
  have z : (7:ℝ)/8 ≤ 1-q^N := by linarith
  linarith [mul_le_mul z g (by norm_num) (by linarith)]

theorem acc_cap (h : 0 ≤ q) (u : q ≤ 1) (b : 0 ≤ a) (z : ∀ j, j < N → f j ≤ a) :
    (1-q)*acc q N f ≤ a := by
  calc
    _ ≤ (1-q)*acc q N (fun _ => a) :=
      mul_le_mul_of_nonneg_left (acc_mono h z) (sub_nonneg.mpr u)
    _ ≤ _ := by rw [acc_constant]; nlinarith [pow_nonneg h N]

end Marginal
#print axioms Marginal.acc_mono
#print axioms Marginal.acc_plus
#print axioms Marginal.acc_minus
#print axioms Marginal.acc_times
#print axioms Marginal.acc_nonneg
#print axioms Marginal.telescope
#print axioms Marginal.acc_constant
#print axioms Marginal.acc_bias
#print axioms Marginal.deficit
#print axioms Marginal.acc_cap
