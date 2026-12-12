import Sparseness
noncomputable section
namespace Reference

variable {w v : ℝ} {d k : ℕ}

def SparseApproximants (w : ℝ) := ∀ p N : ℕ, ∃ d : ℕ, ∃ v : ℝ,
  N < d ∧ Denom v d ∧ 0 < w-v ∧ (w-v)*d^p < 1

theorem sparse_fast : SparseApproximants alpha := by
  intro p N
  let n := p+N
  have b : N < baseD n := by have := growD n; unfold n at *; omega
  obtain ⟨f,g⟩ := truncation n
  have y := base_pos (n+1)
  have x := base_pos n
  refine ⟨baseD n,sparse n,b,sparse_denom n,lt_of_lt_of_le (by positivity) f,?_⟩
  have v : (baseD n:ℝ)^(p+1) ≤ baseD (n+1) := by
    rw [baseD,Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith) (by unfold n; omega)
  rw [pow_succ] at v
  have z := mul_lt_mul_of_pos_left (show (2:ℝ) < baseD n by linarith)
    (show (0:ℝ) < (baseD n:ℝ)^p by positivity)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (baseD n:ℝ)^p)) ?_
  field_simp
  linarith

theorem rational_spacing (p : Denom w d) (q : Denom v k) (h : 0 < w-v) :
    1 ≤ (w-v)*d*k := by
  obtain ⟨x,a,r⟩ := p
  obtain ⟨y,b,t⟩ := q
  have z : ((a*(k:ℤ)-b*(d:ℤ):ℤ):ℝ)=(w-v)*d*k := by
    push_cast; rw [← r,← t]; ring
  have m : 0 < a*(k:ℤ)-b*(d:ℤ) := by
    exact_mod_cast (show (0:ℝ) < ((a*(k:ℤ)-b*(d:ℤ):ℤ):ℝ) by rw [z]; positivity)
  rw [← z]
  exact_mod_cast (show (1:ℤ) ≤ a*(k:ℤ)-b*(d:ℤ) by omega)

theorem sparse_irrational (h : SparseApproximants w) : ¬Rational w := by
  rintro ⟨d,q⟩
  obtain ⟨k,v,x,p,t,a⟩ := h 2 d
  have u := rational_spacing q p t
  have b : (d:ℝ) ≤ k := by exact_mod_cast x.le
  linarith [mul_le_mul_of_nonneg_right b (show 0 ≤ (w-v)*k by positivity)]

theorem sparse_nonbad (h : SparseApproximants w) : ¬Bad w := by
  rintro ⟨c,p,q⟩
  obtain ⟨N,b⟩ := exists_nat_gt (1/c)
  obtain ⟨k,v,x,⟨f,a,m⟩,t,u⟩ := h 3 N
  have r : (1:ℝ) < c*k := by
    rw [div_lt_iff₀ p] at b
    have g : (N:ℝ) < k := by exact_mod_cast x
    linarith [mul_lt_mul_of_pos_left g p]
  have l := q k a f
  rw [← m,← sub_mul,abs_of_pos (by positivity : 0 < (w-v)*k)] at l
  linarith [mul_le_mul_of_nonneg_right l (show (0:ℝ) ≤ k by positivity)]

theorem alpha_oscillates : ¬Rational alpha ∧ Dips alpha ∧ Peaks alpha :=
  ⟨sparse_irrational sparse_fast,nonbad_dips alpha_cal (sparse_nonbad sparse_fast),
   irrational_peaks alpha_cal (sparse_irrational sparse_fast)⟩

end Reference

#print axioms Reference.sparse_fast
#print axioms Reference.rational_spacing
#print axioms Reference.sparse_irrational
#print axioms Reference.sparse_nonbad
#print axioms Reference.alpha_oscillates
