import Flow
noncomputable section
namespace Marginal
variable {M : Type} [Fintype M] {q : ℝ} {N : ℕ} {y : M → ℝ}
variable (C : Private M)

theorem rail (V : M → ℝ) (s : ∀ i j, V j-V i ≤ (y i-y j)^2) (n : ℕ) :
    avg (idleLaw C (n+1)) V - avg (idleLaw C n) V ≤ transport C 1 y n := by
  rw [markov_step,← avg_sub]
  apply avg_mono
  intro i
  rw [← avg_const (C.step .idle i) (V i),← avg_sub]
  apply avg_mono
  intro j
  simpa using s i j

theorem bill_lower (h : Fit C q N y) (a : 1/2 ≤ q) (u : q ≤ 1) (short : q^N ≤ 1/8) :
    1/64 ≤ (Fintype.card M:ℝ)*bill C q N y := by
  obtain ⟨V,nn,start,cap,jump⟩ := price_labels y h.hi
  let v := fun n => avg (idleLaw C n) V
  have q0 : 0 ≤ q := by linarith
  have root : v 0 ≤ proxyErr C q y 0 := by
    unfold v proxyErr
    rw [pow_zero]
    exact avg_mono _ start
  have path := acc_mono (N:=N) q0 (fun i _ => rail C V jump i)
  rw [acc_minus] at path
  have f : (1-q)*acc q N v ≤ bill C q N y := by
    have e := telescope q N v
    have z : 0 ≤ v N := avg_lower (idleLaw C N) nn
    unfold bill
    change acc q N (fun j => v (j+1)) - acc q N v ≤ _ at path
    linarith [mul_le_mul_of_nonneg_left path q0, mul_nonneg (pow_nonneg q0 N) z]
  let m := (Fintype.card M:ℝ)
  have point (n : ℕ) :
      1/4*avg (idleLaw C n) (fun i => 1-y i) - 1/64 ≤ m*v n := by
    unfold v
    rw [← avg_mul,← avg_const (idleLaw C n) (1/64),← avg_sub,← avg_mul]
    apply avg_mono
    intro i
    change 1/4*(1-y i) -1/64 ≤ (Fintype.card M:ℝ)*V i
    linarith [sq_nonneg (1-y i-1/8),cap i]
  have summ := acc_mono (N:=N) q0 (fun i _ => point i)
  rw [acc_minus,acc_times,acc_times,mean_match C h] at summ
  have scaling := mul_le_mul_of_nonneg_left summ (sub_nonneg.mpr u)
  have t := acc_constant q N (1/64)
  have b := deficit a u short
  have m0 : 0 ≤ m := by unfold m; positivity
  change 1/64 ≤ m*_
  linarith [mul_le_mul_of_nonneg_left f m0,pow_nonneg q0 N]

/-- A finite-horizon lower bound uniform in the duration of the run.
    Only the homogeneous single-letter kernel is used here. -/
theorem markov_price (a : 1/2 ≤ q) (u : q < 1) (d : ℝ)
    (hd : 0 ≤ d) (ok : ∀ N : ℕ, ∃ z : M → ℝ, ∀ n, n < N → proxyErr C q z n ≤ d) :
    1/64 ≤ (Fintype.card M:ℝ)*(6*d+4*(1-q)) := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one
    (show 0 < min (1-q) (1/8) by simp; linarith) u
  obtain ⟨i,j⟩ := lt_min_iff.mp hN
  obtain ⟨z,v⟩ := ok N
  have q0 : 0 ≤ q := by linarith
  obtain ⟨y,h⟩ := fit_exists C q0 u.le N
  exact (bill_lower C h a u.le j.le).trans
    (mul_le_mul_of_nonneg_left
      (bill_upper C h q0 u.le i.le d hd z v) (by positivity))

end Marginal
#print axioms Marginal.rail
#print axioms Marginal.bill_lower
#print axioms Marginal.markov_price
