import BinCertificates
import Mathlib.RingTheory.Real.Irrational
import Mathlib.Tactic

namespace SensorBins
/-- Rectangular-grid norm bound: numerator and denominator may have EITHER sign.
This is a grid-specific arithmetic input, not an assumption on arbitrary cells. -/
theorem rectangular_irrational_gap (k N : ℤ) (m : ℝ)
    (hm : 0<m) (hk : |(k:ℝ)|≤m) (hN : |(N:ℝ)|≤m)
    (hnz : k≠0 ∨ N≠0) :
    1/(4*m)≤|(k:ℝ)-(Real.sqrt 2-1)*N| := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  have hs2 : Real.sqrt 2<2 := by nlinarith
  let A : ℤ := (k+N)^2-2*N^2
  have hid : (A:ℝ)=((k:ℝ)-(Real.sqrt 2-1)*N)*
      ((k:ℝ)+(Real.sqrt 2+1)*N) := by
    dsimp [A]
    push_cast
    have hh := congrArg (fun x : ℝ => x*(N:ℝ)^2) hs
    nlinarith
  have he : (k:ℝ)-(Real.sqrt 2-1)*N≠0 := by
    intro hz
    by_cases hN0 : N=0
    · subst N
      simp only [Int.cast_zero,mul_zero,sub_zero] at hz
      exact hnz.elim (fun h => h (by exact_mod_cast hz)) (fun h => h rfl)
    · apply irrational_sqrt_two.ne_rational (k+N) N
      apply (eq_div_iff (by exact_mod_cast hN0 : (N:ℝ)≠0)).mpr
      push_cast
      nlinarith
  have hf : (k:ℝ)+(Real.sqrt 2+1)*N≠0 := by
    intro hz
    by_cases hN0 : N=0
    · subst N
      simp only [Int.cast_zero,mul_zero,add_zero] at hz
      exact hnz.elim (fun h => h (by exact_mod_cast hz)) (fun h => h rfl)
    · apply irrational_sqrt_two.ne_rational (-(k+N)) N
      apply (eq_div_iff (by exact_mod_cast hN0 : (N:ℝ)≠0)).mpr
      push_cast
      nlinarith
  have hA : A≠0 := by
    intro hz
    have hzR : (A:ℝ)=0 := by exact_mod_cast hz
    rw [hid] at hzR
    exact (mul_ne_zero he hf) hzR
  have hi : (1:ℝ)≤|(A:ℝ)| := by exact_mod_cast Int.one_le_abs hA
  rw [hid,abs_mul] at hi
  have hb : |(k:ℝ)+(Real.sqrt 2+1)*N|≤4*m := by
    calc
      _ ≤ |(k:ℝ)|+|(Real.sqrt 2+1)*N| := abs_add_le _ _
      _ = |(k:ℝ)|+(Real.sqrt 2+1)*|(N:ℝ)| := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤Real.sqrt 2+1)]
      _ ≤ 4*m := by nlinarith
  have hb' := mul_le_mul_of_nonneg_left hb
    (abs_nonneg ((k:ℝ)-(Real.sqrt 2-1)*N))
  apply (div_le_iff₀ (by positivity : 0<4*m)).mpr
  nlinarith

/-- Telescoping is the ordered finite-packing kernel. Sorting a finite separated
set and applying this lemma is an explicitly documented written step. -/
theorem separated_telescope (y : ℕ→ℝ) (δ : ℝ) (n : ℕ)
    (hstep : ∀ i<n, δ≤y (i+1)-y i) : (n:ℝ)*δ≤y n-y 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast := hstep n (Nat.lt_succ_self n)
    push_cast
    linarith

theorem interval_packing (y : ℕ→ℝ) (δ W : ℝ) (n : ℕ)
    (hδ : 0<δ) (hstep : ∀ i<n, δ≤y (i+1)-y i)
    (hwidth : y n-y 0≤W) : (n:ℝ)+1≤1+W/δ := by
  have h := separated_telescope y δ n hstep
  have hh : (n:ℝ)≤W/δ := (le_div_iff₀ hδ).mpr (h.trans hwidth)
  linarith

/-- Count cost after normalizing x=D/sigma and eta=(8d+32rho)/sigma. -/
theorem concentration_fraction {C m x η : ℝ}
    (hC : 1≤C) (hx : 1≤x) (hm : 8*C*x≤m)
    (hη : 0≤η) (hηC : C*η≤3/16) :
    C*(2+m*x)*(1+m*η/x)/m^2 ≤ 25/64 := by
  have hC0 : 0<C := by linarith
  have hx0 : 0<x := by linarith
  have hmC : 8*C≤m := by nlinarith
  have hm8 : 8≤m := by nlinarith
  have hm0 : 0<m := by linarith
  have hm2 : 64*C≤m^2 := by
    have hs := mul_self_le_mul_self (by positivity : 0≤8*C) hmC
    nlinarith [sq_nonneg (C-1)]
  have ha : 2*C/m^2≤1/32 := by
    apply (div_le_iff₀ (by positivity : 0<m^2)).mpr
    nlinarith
  have hb : C*x/m≤1/8 := by
    apply (div_le_iff₀ hm0).mpr
    nlinarith
  have hc : 2/(m*x)≤1/4 := by
    apply (div_le_iff₀ (mul_pos hm0 hx0)).mpr
    nlinarith
  have hprod : C*η*(1+2/(m*x))≤15/64 := by
    have hh := mul_le_mul hηC (show 1+2/(m*x)≤5/4 by linarith)
      (by positivity : 0≤1+2/(m*x)) (by norm_num : (0:ℝ)≤3/16)
    norm_num at hh
    exact hh
  have hid : C*(2+m*x)*(1+m*η/x)/m^2 =
      2*C/m^2+C*x/m+C*η*(1+2/(m*x)) := by
    field_simp
    <;> ring
  rw [hid]
  linarith

/-- Explicit perturbation budget for the sigma-scale target grouping. -/
theorem target_width_budget {C σ ρ : ℝ} (hC : 0<C) (hσ : 0<σ)
    (hρ : 0≤ρ) (hsmall : ρ≤σ/(256*C)) :
    0≤(8*(σ/(128*C))+32*ρ)/σ ∧
    C*((8*(σ/(128*C))+32*ρ)/σ)≤3/16 := by
  constructor
  · positivity
  · have hb := (le_div_iff₀ (by positivity : 0<256*C)).mp hsmall
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hσ).mpr
    have hid : C*(8*(σ/(128*C))+32*ρ)=σ/16+32*C*ρ := by
      field_simp
      <;> ring
    rw [hid]
    nlinarith

/-- Conservative final constant: paired mass at least p/2. -/
theorem diffuse_risk {R p σ C κ : ℝ} (hC : 0<C)
    (hr : κ*(σ/(128*C))^2/4*(p/2)≤R) :
    κ*p*σ^2/(131072*C^2)≤R := by
  have hid : κ*(σ/(128*C))^2/4*(p/2)=κ*p*σ^2/(131072*C^2) := by ring
  rwa [hid] at hr

/-- The critical path forces qualifying source/seed mass O(C^2 r). -/
theorem critical_diffuse_mass {p r σ C κ R : ℝ}
    (hκ : 0<κ) (hC : 0<C) (hr : 0<r) (hscale : σ^2=r)
    (hlo : κ*p*σ^2/(131072*C^2)≤R) (hbudget : R≤r^2) :
    p≤(131072*C^2/κ)*r := by
  rw [hscale] at hlo
  have hh := (div_le_iff₀ (by positivity : 0<131072*C^2)).mp (hlo.trans hbudget)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hκ).mpr
  apply (mul_le_mul_right hr).mp
  nlinarith
end SensorBins

#print axioms SensorBins.rectangular_irrational_gap
#print axioms SensorBins.separated_telescope
#print axioms SensorBins.interval_packing
#print axioms SensorBins.concentration_fraction
#print axioms SensorBins.target_width_budget
#print axioms SensorBins.diffuse_risk
#print axioms SensorBins.critical_diffuse_mass
