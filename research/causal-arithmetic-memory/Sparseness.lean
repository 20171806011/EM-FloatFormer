import Peaks
noncomputable section
namespace Reference

def baseD : ℕ → ℕ
  | 0 => 4
  | n+1 => baseD n ^ (n+3)

def sparse : ℕ → ℝ
  | 0 => 1/2
  | n+1 => sparse n + 1/baseD (n+1)

def alpha : ℝ := sSup (Set.range sparse)

theorem growD (n : ℕ) : n+4 ≤ baseD n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [baseD]
    have x : baseD n ^ 2 ≤ baseD n ^ (n+3) := pow_le_pow_right₀ (by omega) (by omega)
    nlinarith

theorem base_pos (n : ℕ) : (4:ℝ) ≤ baseD n := by
  exact_mod_cast (show 4 ≤ baseD n by have := growD n; omega)

theorem base_jump (n : ℕ) : (baseD n:ℝ)^3 ≤ baseD (n+1) := by
  rw [baseD,Nat.cast_pow]
  exact pow_le_pow_right₀ (by linarith [base_pos n]) (by omega)

theorem sparse_denom (n : ℕ) : Denom (sparse n) (baseD n) := by
  induction n with
  | zero => exact ⟨by decide,2,by norm_num [baseD,sparse]⟩
  | succ n ih =>
    obtain ⟨p,a,k⟩ := ih
    have g : (0:ℝ) < baseD (n+1) := by linarith [base_pos (n+1)]
    refine ⟨by have := growD (n+1); omega,a*(baseD n:ℤ)^(n+2)+1,?_⟩
    rw [sparse,add_mul,one_div_mul_cancel g.ne']
    rw [baseD,Nat.cast_pow,pow_succ]
    push_cast
    rw [← k]
    ring

theorem sparse_increasing : Monotone sparse := by
  apply monotone_nat_of_le_succ
  intro n
  rw [sparse]
  exact le_add_of_nonneg_right (by have := base_pos (n+1); positivity)

theorem sparse_cap (n j : ℕ) : sparse j ≤ sparse n + 2/(baseD (n+1):ℝ) := by
  by_cases a : j ≤ n
  · exact (sparse_increasing a).trans (le_add_of_nonneg_right (by have := base_pos (n+1); positivity))
  have t (k : ℕ) : sparse (k+1)+2/(baseD (k+2):ℝ) ≤ sparse k+2/(baseD (k+1):ℝ) := by
    have p := base_pos (k+1)
    have q := base_pos (k+2)
    have z : 2*(baseD (k+1):ℝ) ≤ baseD (k+2) := by
      apply le_trans _ (base_jump (k+1))
      nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ (baseD (k+1):ℝ)^2 by nlinarith)
        (by linarith : (0:ℝ) ≤ baseD (k+1))]
    have r : 2/(baseD (k+2):ℝ) ≤ 1/(baseD (k+1):ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [sparse,show 2/(baseD (k+1):ℝ)=1/(baseD (k+1):ℝ)+1/(baseD (k+1):ℝ) by ring]
    linarith
  have h : Antitone (fun i => sparse i + 2/(baseD (i+1):ℝ)) := antitone_nat_of_succ_le t
  exact (le_add_of_nonneg_right (by have := base_pos (j+1); positivity)).trans
    (h (le_of_not_ge a))

theorem truncation (n : ℕ) :
    1/(baseD (n+1):ℝ) ≤ alpha-sparse n ∧ alpha-sparse n ≤ 2/(baseD (n+1):ℝ) := by
  have b : BddAbove (Set.range sparse) := by
    refine ⟨sparse n + 2/(baseD (n+1):ℝ),?_⟩
    rintro _ ⟨i,rfl⟩
    exact sparse_cap n i
  have t : sparse (n+1) ≤ alpha := le_csSup b (Set.mem_range_self _)
  rw [sparse] at t
  refine ⟨by linarith,sub_le_iff_le_add'.mpr ?_⟩
  apply csSup_le (Set.range_nonempty sparse)
  rintro _ ⟨j,rfl⟩
  exact sparse_cap n j

theorem alpha_cal : Cal alpha := by
  obtain ⟨x,y⟩ := truncation 0
  norm_num [baseD,sparse] at x y
  exact ⟨by linarith,by linarith⟩

end Reference

#print axioms Reference.growD
#print axioms Reference.base_pos
#print axioms Reference.base_jump
#print axioms Reference.sparse_denom
#print axioms Reference.sparse_increasing
#print axioms Reference.sparse_cap
#print axioms Reference.truncation
#print axioms Reference.alpha_cal
