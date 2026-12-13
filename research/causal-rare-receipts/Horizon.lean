import Width

-- Horizon
noncomputable section
namespace Rare

variable {H A O W : Type}


/-- Algebraic certificates for the separate wait/exit example. -/
theorem earliest {M T V W : ℝ}
    (m : 3/4 ≤ M)
    (x : M/4-T ≤ V)
    (y : V ≤ max ((1-M)/4) (1/4-M*T))
    (z : W=max 0 (1/4-T)) :
    (V=0 → W ≤ 1/16) ∧ (W=0 → V ≤ 1/16) := by
  constructor
  · intro v
    rw [z]
    exact max_le (by norm_num) (by linarith)
  intro w
  have h := (le_max_right (0:ℝ) (1/4-T)).trans_eq (z.symm.trans w)
  exact y.trans (max_le (by linarith) (by nlinarith))

theorem exponential (k : ℕ) : (k:ℝ) ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=k)]

theorem exit_tradeoff {N k : ℕ} {α β δ : ℝ}
    (p : 0 ≤ β) (q : β ≤ δ) (z : δ*2^N ≤ α) (u : k ≤ N) :
    β*N/16 ≤ β*k/16 + (if k=N then 0 else α/2^k/16) := by
  split
  · next e => rw [e]; linarith
  have h : (N:ℝ)-k ≤ 2^(N-k) := by
    rw [← Nat.cast_sub u]
    exact exponential _
  have g : β*2^(N-k) ≤ α/2^k := by
    rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,Nat.sub_add_cancel u]
    exact (mul_le_mul_of_nonneg_right q (by positivity)).trans z
  linarith [mul_le_mul_of_nonneg_left h p]

theorem stay {δ : ℝ} (u : δ ≤ 1) (N : ℕ) :
    1 - N*δ ≤ (1-δ)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ,pow_succ]
    have q := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr u)
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg δ)]

theorem lower_gain {δ : ℝ} {N : ℕ} (e : 16 ≤ N) (z : 0 ≤ δ)
    (u : (N:ℝ)*δ ≤ 1/4) (B : Fin N → ℝ)
    (h : ∀ i, δ/2*N/16 ≤ B i) :
    1/8+(N:ℝ)^2*δ/128 ≤ (1-δ)^N/8+(∑ i, B i)/2 := by
  have a : (16:ℝ) ≤ N := by exact_mod_cast e
  have p : δ ≤ 1 := by nlinarith
  have q := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  linarith [stay p N,mul_nonneg (sub_nonneg.mpr a)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) z)]

theorem early_bound {δ : ℝ} {N : ℕ} (z : 0 ≤ δ)
    (q : δ*2^N*N ≤ 1/4) (u : (N:ℝ)*δ ≤ 1/4) :
    1/8+(N:ℝ)^2*δ/128 ≤ (3/4+(1-N*δ))/8 := by
  have e := mul_le_mul_of_nonneg_right (exponential N)
    (mul_nonneg z (Nat.cast_nonneg (α:=ℝ) N))
  linarith

end Rare
end

#print axioms Rare.earliest
#print axioms Rare.exponential
#print axioms Rare.exit_tradeoff
#print axioms Rare.stay
#print axioms Rare.lower_gain
#print axioms Rare.early_bound
