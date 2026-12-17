import QueryArithmetic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-! Kernels for a positive-mass paired-state converse for the actual old cache.
The source change of variables and full coding-risk theorem are written. -/
namespace AliasPair
open A2Curvature ProbabilityTheory
open scoped NNReal ENNReal

/-- Actual Dirichlet approximation, with numerator inside the action range. -/
theorem action_approx (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (N : ℕ) (hN : 0 < N) :
    ∃ p q : ℤ, 0 < q ∧ q ≤ N ∧ 0 ≤ p ∧ p ≤ q ∧
      |(p:ℝ)-a*q| ≤ 1/(N:ℝ) := by
  obtain ⟨p,q,hq,hqN,he⟩ := Real.exists_int_int_abs_mul_sub_le a hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hsmall : (1:ℝ)/((N:ℝ)+1) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  have herr : |(q:ℝ)*a-p| < 1 := he.trans_lt hsmall
  have hp : 0 ≤ p := by
    by_contra hh
    have hh' : p ≤ -1 := by omega
    have hhR : (p:ℝ) ≤ -1 := by exact_mod_cast hh'
    have hqa := mul_nonneg hqr.le ha.1
    have hab := (abs_lt.mp herr).2
    linarith
  have hpq : p ≤ q := by
    by_contra hh
    have hh' : q+1 ≤ p := by omega
    have hhR : (q:ℝ)+1 ≤ p := by exact_mod_cast hh'
    have hqa := mul_le_mul_of_nonneg_left ha.2 hqr.le
    have hab := (abs_lt.mp herr).1
    linarith
  refine ⟨p,q,hq,hqN,hp,hpq,?_⟩
  have hfrac : (1:ℝ)/((N:ℝ)+1) ≤ 1/(N:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hNr).mpr
    linarith
  simpa [abs_sub_comm,mul_comm] using he.trans hfrac

/-- A quantitative irrationality bound for the actual fourth question. -/
theorem quadratic_gap (p q : ℤ) (hq : 0 < q) (hp : 0 ≤ p) (hpq : p ≤ q) :
    1/(4*(q:ℝ)) ≤ |(p:ℝ)-(Real.sqrt 2-1)*q| := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hpr : (0:ℝ) ≤ p := by exact_mod_cast hp
  have hpqr : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  have hs2 : Real.sqrt 2 < 2 := by nlinarith
  let D : ℤ := (p+q)^2-2*q^2
  have hid : (D:ℝ) = ((p:ℝ)-(Real.sqrt 2-1)*q)*
      ((p:ℝ)+(Real.sqrt 2+1)*q) := by
    dsimp [D]
    push_cast
    have hmul := congrArg (fun x : ℝ => x*(q:ℝ)^2) hs
    nlinarith
  have he : (p:ℝ)-(Real.sqrt 2-1)*q ≠ 0 := by
    intro hz
    apply QueryArithmetic.explicit_irrational_query.1.ne_rational p q
    apply (eq_div_iff (ne_of_gt hqr)).mpr
    linarith
  have hf : 0 < (p:ℝ)+(Real.sqrt 2+1)*q := by positivity
  have hD : D ≠ 0 := by
    intro hz
    have hzR : (D:ℝ)=0 := by exact_mod_cast hz
    rw [hid] at hzR
    exact (mul_ne_zero he (ne_of_gt hf)) hzR
  have hi : (1:ℝ) ≤ |(D:ℝ)| := by exact_mod_cast Int.one_le_abs hD
  rw [hid,abs_mul,abs_of_pos hf] at hi
  have hupper : (p:ℝ)+(Real.sqrt 2+1)*q ≤ 4*(q:ℝ) := by nlinarith
  have hb := mul_le_mul_of_nonneg_left hupper
    (abs_nonneg ((p:ℝ)-(Real.sqrt 2-1)*q))
  apply (div_le_iff₀ (by positivity : (0:ℝ)<4*(q:ℝ))).mpr
  nlinarith

/-- The real quantizer and the finite residue are both preserved exactly. -/
theorem quotient_translation (x H Δ : ℝ) (K n : ℤ)
    (hΔ : Δ ≠ 0) (hH : H=Δ*K) :
    (⌊(x+H*n)/Δ⌋:ℤ)%K = ⌊x/Δ⌋%K := by
  have hid : (x+H*n)/Δ=x/Δ+((K*n:ℤ):ℝ) := by
    rw [hH]
    push_cast
    field_simp
    <;> ring
  rw [hid,Int.floor_add_intCast]
  simp [Int.add_emod,Int.mul_emod]

theorem coarse_coordinate_invariant (z v H p c : ℝ) (hc : c ≠ 0) :
    (z+2*H*p)-c*(v+2*H*p/c)=z-c*v := by field_simp; ring

theorem target_shift (s s' z H p q t : ℝ)
    (hF : F 1 s'-F 1 s=2*H*q) :
    target 1 t s' (z+2*H*p)-target 1 t s z=2*H*(p-t*q) := by
  unfold target
  have ht := congrArg (fun x : ℝ => t*x) hF
  nlinarith

/-- Remainders are those of the actual exponential, not a new function axiom. -/
theorem remainder_difference {s s' s₀ h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (he : Real.exp s₀ ≤ 2) (hs : |s-s₀| ≤ h) (hs' : |s'-s₀| ≤ h) :
    |(F 1 s'-F 1 s₀-slope 1 s₀*(s'-s₀))-
      (F 1 s-F 1 s₀-slope 1 s₀*(s-s₀))| ≤ 4*h^2 := by
  have ha := remainder_bound (show (0:ℝ) ≤ 1 by norm_num) he (hs.trans hh1)
  have hb := remainder_bound (show (0:ℝ) ≤ 1 by norm_num) he (hs'.trans hh1)
  have hsa : (s-s₀)^2 ≤ h^2 := by nlinarith [abs_le.mp hs, sq_abs (s-s₀)]
  have hsb : (s'-s₀)^2 ≤ h^2 := by nlinarith [abs_le.mp hs', sq_abs (s'-s₀)]
  exact (abs_sub _ _).trans (by nlinarith)

theorem sensor_shift (s s' s₀ z v H p q a : ℝ)
    (hc : slope 1 s₀ ≠ 0) (hF : F 1 s'-F 1 s=2*H*q) :
    sensor a s' (v+2*H*p/slope 1 s₀)-sensor a s v =
      (2*H*(p-a*q)+a*((F 1 s'-F 1 s₀-slope 1 s₀*(s'-s₀))-
        (F 1 s-F 1 s₀-slope 1 s₀*(s-s₀))))/slope 1 s₀ := by
  unfold sensor
  apply (eq_div_iff hc).mpr
  field_simp
  have ht := congrArg (fun x : ℝ => a*x) hF
  nlinarith

theorem sensor_close {a H N c R p q σ : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hH : 0 ≤ H) (hN : 0 < N)
    (hc : 2 ≤ c) (hσ : 0 ≤ σ) (he : |p-a*q| ≤ 1/N)
    (hR : |R| ≤ σ) (hscale : H/N ≤ σ) :
    |(2*H*(p-a*q)+a*R)/c| ≤ 2*σ := by
  have hc0 : 0 < c := by linarith
  rw [abs_div,abs_of_pos hc0]
  apply (div_le_iff₀ hc0).mpr
  have h1 : |2*H*(p-a*q)| ≤ 2*σ := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*H)]
    calc
      _ ≤ 2*H*(1/N) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 2*(H/N) := by ring
      _ ≤ 2*σ := by linarith
  have h2 : |a*R| ≤ σ := by
    rw [abs_mul,abs_of_nonneg ha.1]
    nlinarith [mul_le_mul_of_nonneg_right ha.2 (abs_nonneg R)]
  have ht := abs_add_le (2*H*(p-a*q)) (a*R)
  nlinarith

theorem scaled_gap {H N q d σ : ℝ} (hH : 0 < H) (hN : 0 < N)
    (hq : 0 < q) (hqN : q ≤ N) (hd : 1/(4*q) ≤ |d|)
    (hscale : σ/2 ≤ H/N) : σ/4 ≤ |2*H*d| := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*H)]
  have hfrac : 1/(4*N) ≤ 1/(4*q) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  have he := mul_le_mul_of_nonneg_left (hfrac.trans hd) (by positivity : 0 ≤ 2*H)
  have hid : 2*H*(1/(4*N))=(H/N)/2 := by ring
  rw [hid] at he
  linarith

theorem gaussian_pdf_lower (m y : ℝ) (v : ℝ≥0) (hv : 0 < (v:ℝ))
    (hnear : (y-m)^2 ≤ 9*(v:ℝ)) :
    (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹*Real.exp (-(9:ℝ)/2) ≤ gaussianPDFReal m v y := by
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ (by positivity : 0 < 2*(v:ℝ))).mpr
  nlinarith

theorem pair_squared (d T T' : ℝ) : (T'-T)^2/2 ≤ (d-T)^2+(d-T')^2 := by
  nlinarith [sq_nonneg (2*d-T-T')]

theorem weighted_pair {f g κ d T T' : ℝ} (hf : κ ≤ f) (hg : κ ≤ g)
    (hκ : 0 ≤ κ) : κ*(T'-T)^2/2 ≤ f*(d-T)^2+g*(d-T')^2 := by
  have h1 := mul_le_mul_of_nonneg_right hf (sq_nonneg (d-T))
  have h2 := mul_le_mul_of_nonneg_right hg (sq_nonneg (d-T'))
  have h3 := mul_le_mul_of_nonneg_left (pair_squared d T T') hκ
  nlinarith

theorem integrated_budget {risk paired mass κ σ : ℝ}
    (hp : paired ≤ 7*risk) (hl : mass*κ*σ^2/32 ≤ paired) :
    mass*κ*σ^2/224 ≤ risk := by linarith
end AliasPair

#print axioms AliasPair.action_approx
#print axioms AliasPair.quadratic_gap
#print axioms AliasPair.quotient_translation
#print axioms AliasPair.coarse_coordinate_invariant
#print axioms AliasPair.target_shift
#print axioms AliasPair.remainder_difference
#print axioms AliasPair.sensor_shift
#print axioms AliasPair.sensor_close
#print axioms AliasPair.scaled_gap
#print axioms AliasPair.gaussian_pdf_lower
#print axioms AliasPair.pair_squared
#print axioms AliasPair.weighted_pair
#print axioms AliasPair.integrated_budget
