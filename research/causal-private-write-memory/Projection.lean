import Discount
noncomputable section
namespace Marginal

variable {M : Type} [Fintype M] {q : ℝ} {N : ℕ}
variable (C : Private M)

def proxyErr (q : ℝ) (y : M → ℝ) (n : ℕ) :=
  avg (idleLaw C n) (fun i => (q^n-y i)^2)

structure Fit (q : ℝ) (N : ℕ) (y : M → ℝ) : Prop where
  lo : ∀ i, 0 ≤ y i
  hi : ∀ i, y i ≤ 1
  orth : ∀ b : M → ℝ, acc q N (fun n =>
    avg (idleLaw C n) (fun i => (q^n-y i)*b i)) = 0

theorem fit_exists (hq : 0 ≤ q) (u : q ≤ 1) (N : ℕ) : ∃ y, Fit C q N y := by
  let W := fun i => acc q N (fun n => (idleLaw C n).wt i)
  let J := fun i => acc q N (fun n => (idleLaw C n).wt i*q^n)
  have j0 (i : M) : 0 ≤ J i :=
    acc_nonneg hq (fun n => mul_nonneg ((idleLaw C n).nn i) (pow_nonneg hq n))
  have jw (i : M) : J i ≤ W i := by
    apply acc_mono hq
    intro n _
    exact mul_le_of_le_one_right ((idleLaw C n).nn i)
      (by simpa using pow_le_pow_left₀ hq u n)
  let y := fun i => J i/W i
  have eq (i : M) : J i = W i * y i := by
    rcases eq_or_lt_of_le ((j0 i).trans (jw i)) with h|h
    · rw [← h,zero_mul]
      exact le_antisymm ((jw i).trans h.ge) (j0 i)
    unfold y
    field_simp
  refine ⟨y,fun i => div_nonneg (j0 i) ((j0 i).trans (jw i)),?_,?_⟩
  · intro i
    rcases eq_or_lt_of_le ((j0 i).trans (jw i)) with h|h
    · simp [y,← h]
    exact (div_le_iff₀ h).mpr (by simpa using jw i)
  intro b
  unfold acc avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  calc
    _ = (J i-W i*y i)*b i := by
      unfold J W acc
      simp only [Finset.sum_mul,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    _ = _ := by rw [eq i,sub_self,zero_mul]

variable {y : M → ℝ}

theorem optimal_fit (h : Fit C q N y) (h0 : 0 ≤ q) (z : M → ℝ) :
    acc q N (proxyErr C q y) ≤ acc q N (proxyErr C q z) := by
  let b := fun i => 2*(y i-z i)
  let r := fun n => avg (idleLaw C n) (fun i => (q^n-y i)*b i)
  have e : acc q N r=0 := h.orth b
  calc
    _ = acc q N (fun n => proxyErr C q y n + r n) := by rw [acc_plus,e,add_zero]
    _ ≤ _ := by
      apply acc_mono h0
      intro n _
      unfold proxyErr r
      rw [← avg_add]
      apply avg_mono
      intro i
      unfold b
      nlinarith [sq_nonneg (y i-z i)]

theorem mean_match (h : Fit C q N y) :
    acc q N (fun n => avg (idleLaw C n) (fun i => 1-y i)) =
      acc q N (fun n => 1-q^n) := by
  have e := h.orth (fun _ => 1)
  simp only [mul_one,avg_sub,avg_const,acc_minus] at e ⊢
  linarith

theorem bounded_error (h : Fit C q N y) (h0 : 0 ≤ q) (u : q ≤ 1) (n : ℕ) :
    proxyErr C q y n ≤ 1 := by
  have a := pow_nonneg h0 n
  have b : q^n ≤ 1 := by simpa using pow_le_pow_left₀ h0 u n
  apply avg_upper
  intro i
  have d := h.lo i
  have e := h.hi i
  nlinarith [mul_nonneg (show 0 ≤ 1-(q^n-y i) by linarith)
    (show 0 ≤ 1+(q^n-y i) by linarith)]

end Marginal
#print axioms Marginal.fit_exists
#print axioms Marginal.optimal_fit
#print axioms Marginal.mean_match
#print axioms Marginal.bounded_error
