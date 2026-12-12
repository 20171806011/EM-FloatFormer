import Peaks
noncomputable section
namespace Reference

variable {w c ε v : ℝ} {N d : ℕ}

def SmallPrice (w c : ℝ) := ∀ η : ℝ, 0 < η →
    ∃ ε, 0 < ε ∧ ε < η ∧ ∃ n, Fits w ε n ∧ ε*n < c

def SmallRotation (w c : ℝ) := ∀ N : ℕ,
    ∃ d : ℕ, ∃ a : ℤ, N < d ∧ (d:ℝ)*|w*d-a| < c

theorem price_positive (h : SmallPrice w c) : 0 < c := by
  obtain ⟨ε,p,_,n,_,u⟩ := h 1 zero_lt_one
  exact lt_of_le_of_lt (by positivity) u

theorem rotation_positive (h : SmallRotation w c) : 0 < c := by
  obtain ⟨d,a,_,t⟩ := h 0
  exact lt_of_le_of_lt (by positivity) t

theorem valid_surrogate (h : Cal w) (q : 0 < d) {j : ℤ}
    (f : |w*d-j| < 1/2) : Cal ((j:ℝ)/d) := by
  have k : (0:ℝ) < d := by positivity
  obtain ⟨l,u⟩ := abs_lt.mp f
  have m : (d:ℤ) ≤ 2*j := by
    by_contra! a
    have g : 2*(j:ℝ)+1 ≤ d := by exact_mod_cast (show 2*j+1 ≤ (d:ℤ) by omega)
    linarith [mul_le_mul_of_nonneg_right h.1 k.le]
  have n : j ≤ (d:ℤ) := by
    by_contra! a
    have g : (d:ℝ)+1 ≤ j := by exact_mod_cast (show (d:ℤ)+1 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right h.2 k.le]
  have i : (d:ℝ) ≤ 2*j := by exact_mod_cast m
  have s : (j:ℝ) ≤ d := by exact_mod_cast n
  rw [Cal,le_div_iff₀ k,div_le_iff₀ k]
  exact ⟨by linarith,by linarith⟩

theorem small_rotation_price (h : Cal w) (f : SmallRotation w c) :
    SmallPrice w (145*c/2) := by
  have p := rotation_positive f
  intro η u
  obtain ⟨N,e⟩ := exists_nat_gt (max 1 (max (2*c) (c/η)))
  obtain ⟨d,j,r,q⟩ := f N
  have e' := e.trans (show (N:ℝ) < d by exact_mod_cast r)
  rw [max_lt_iff,max_lt_iff] at e'
  obtain ⟨a,b,g⟩ := e'
  have dp : 0 < d := by omega
  have x : (0:ℝ) < d := by positivity
  have k : |w*d-j| < 1/2 := by
    apply lt_of_mul_lt_mul_left _ x.le
    linarith
  have z := valid_surrogate h dp k
  have m : Denom ((j:ℝ)/d) d := ⟨dp,j,div_mul_cancel₀ _ x.ne'⟩
  let ε := c/(2*(d:ℝ)^2)
  have t : 0 < ε := by unfold ε; positivity
  have v : 2*ε*(d:ℝ)^2=c := by unfold ε; field_simp
  have y : |w-(j:ℝ)/d| ≤ 2*ε := by
    apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ)^2 by positivity)
    rw [v,show w-(j:ℝ)/d=(w*d-j)/d by field_simp,abs_div,abs_of_pos x]
    field_simp
    linarith
  refine ⟨ε,t,?_,_,surrogate z m y,?_⟩
  · rw [div_lt_iff₀ u] at g
    have l : (d:ℝ) ≤ 2*(d:ℝ)^2 := by nlinarith
    unfold ε
    rw [div_lt_iff₀ (by positivity : 0 < 2*(d:ℝ)^2)]
    linarith [mul_le_mul_of_nonneg_right l u.le]
  push_cast
  have r : (12*(d:ℝ))^2+1 < 145*(d:ℝ)^2 := by nlinarith
  linarith [mul_lt_mul_of_pos_left r t]

theorem rational_recurrence (h : Rational w) (p : 0 < c) : SmallRotation w c := by
  obtain ⟨d,u,a,e⟩ := h
  intro N
  refine ⟨d*(N+1),a*((N:ℤ)+1),by nlinarith,?_⟩
  push_cast
  rw [← mul_assoc,e,sub_self,abs_zero,mul_zero]
  exact p

end Reference

#print axioms Reference.price_positive
#print axioms Reference.rotation_positive
#print axioms Reference.valid_surrogate
#print axioms Reference.small_rotation_price
#print axioms Reference.rational_recurrence
