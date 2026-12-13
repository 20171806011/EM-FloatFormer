import Contraction
import Exact
import Quadratic
noncomputable section
namespace Reference

variable {w ε : ℝ} {M P : Type} {C : Machine M P} {d N : ℕ}

def Fits (w ε : ℝ) (n : ℕ) := ∃ (S : Type) (_ : Fintype S) (A : Machine S (Fin 3)),
  Fintype.card S ≤ n ∧ Works A w ε

theorem matching_exact (h : Cal w) (p : Reduced w d) :
    Fits w 0 ((12*d)^2+1) ∧ ∀ n, Fits w 0 n → d^2 ≤ 256*n := by
  obtain ⟨inst,c⟩ := bounded (exact_upper h p.1)
  refine ⟨⟨_,inst,_,c,works_exact w⟩,?_⟩
  rintro n ⟨S,st,A,z,u⟩
  exact (reduced_bound h u p).trans (Nat.mul_le_mul_left _ z)

theorem choose_scale (p : 0 < ε) (q : ε ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ 1 ≤ ε*(K:ℝ)^2 ∧ ε*(K:ℝ)^2 ≤ 4 := by
  classical
  have t : ∃ K : ℕ, 1 ≤ ε*(K:ℝ)^2 := by
    obtain ⟨u,r⟩ := exists_nat_gt (1/ε)
    have s : (1:ℝ) < u*ε := (div_lt_iff₀ p).mp r
    have k : u ≤ u^2 := by nlinarith
    have b : (u:ℝ) ≤ (u:ℝ)^2 := by exact_mod_cast k
    exact ⟨u,by linarith [mul_le_mul_of_nonneg_left b p.le]⟩
  let K := Nat.find t
  have lo : 1 ≤ ε*(K:ℝ)^2 := Nat.find_spec t
  have k : 0 < K := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at lo
    norm_num at lo
  refine ⟨K,k,lo,?_⟩
  by_cases m : K=1
  · rw [m]; push_cast; linarith
  have r : ¬ 1 ≤ ε*((K-1:ℕ):ℝ)^2 := Nat.find_min t (show K-1 < K by omega)
  have s : (K:ℝ)^2 ≤ 4*((K-1:ℕ):ℝ)^2 := by
    have j : (2:ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
    rw [Nat.cast_sub (show 1 ≤ K by omega)]
    push_cast; nlinarith
  linarith [mul_le_mul_of_nonneg_left s p.le]

theorem approx_count (h : Cal w) (p : 0 < ε) (q : ε ≤ 1) :
    ∃ n, Fits w ε n ∧ ε*n ≤ 5777 := by
  obtain ⟨K,k,a,b⟩ := choose_scale p q
  obtain ⟨inst,d⟩ := bounded (audit_labels w K)
  have v : (1:ℝ) ≤ K := by exact_mod_cast k
  have e : 1/(K:ℝ)^2 ≤ ε := (div_le_iff₀ (by positivity)).mpr a
  refine ⟨_,⟨_,inst,compile w (view w K),d,fun x => (approx_upper h k x).trans e⟩,?_⟩
  push_cast
  have g : (26*(K:ℝ)+12)^2 ≤ 1444*(K:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left g p.le]

theorem sqrt_obstruction [Fintype M] (ok : Works C sqrtTest ε) (p : 0 ≤ ε) :
    1 ≤ 67108864*ε*(Fintype.card M:ℝ) := by
  let n := Fintype.card M
  have y : 0 < n := @Fintype.card_pos M _ ⟨C.root⟩
  have ex : ∃ k : ℕ, 256*n < k^2 := ⟨17*(n+1),by nlinarith⟩
  let k := Nat.find ex
  have a : 256*n < k^2 := Nat.find_spec ex
  have b : 2 ≤ k := by
    by_contra! d
    interval_cases k <;> norm_num at a; omega
  have v : ¬ 256*n < (k-1)^2 := Nat.find_min ex (show k-1 < k by omega)
  have t : k^2 ≤ 1024*n := by
    have r : k ≤ 2*(k-1) := by omega
    nlinarith [Nat.mul_le_mul r r]
  have r : (k:ℝ)^2 ≤ 1024*n := by exact_mod_cast t
  have c : 1 ≤ 65536*(k:ℝ)^2*ε := by
    by_contra! d
    exact a.not_ge (quadratic_bound ok p (show 0 < k by omega) d)
  change 1 ≤ 67108864*ε*(n:ℝ)
  linarith [mul_le_mul_of_nonneg_right r p]

theorem sqrt_not_rational : ¬ Rational sqrtTest := by
  intro h
  obtain ⟨M,i,C,t⟩ := (exact_iff irrational_witness.1).mpr h
  have z := sqrt_obstruction t le_rfl
  norm_num at z

theorem matching_approx (p : 0 < ε) (q : ε ≤ 1) :
    (∃ n, Fits sqrtTest ε n ∧ ε*n ≤ 5777) ∧
    ∀ n, Fits sqrtTest ε n → 1 ≤ 67108864*ε*n := by
  refine ⟨approx_count irrational_witness.1 p q,?_⟩
  rintro n ⟨S,st,A,z,t⟩
  exact (sqrt_obstruction t p.le).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast z) (by positivity))

end Reference

#print axioms Reference.matching_exact
#print axioms Reference.choose_scale
#print axioms Reference.approx_count
#print axioms Reference.sqrt_obstruction
#print axioms Reference.sqrt_not_rational
#print axioms Reference.matching_approx
