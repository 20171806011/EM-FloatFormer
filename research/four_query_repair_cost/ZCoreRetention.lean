import FiberCost

/-! A stronger converse keeps only anchor and two residues, not W.
The nuisance Gaussian integrates to one before any code-cell restriction. -/
namespace CoreRetention
open A2Curvature MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem gaussian_reflection (y v a s : ℝ) (ν : ℝ≥0) :
    gaussianPDFReal (v-a*s) ν y = gaussianPDFReal (y+a*s) ν v := by
  have hs : (y-(v-a*s))^2=(v-(y+a*s))^2 := by ring
  simp only [gaussianPDFReal,hs]

/-- Actual continuous integration over the nuisance state coordinate. -/
theorem nuisance_integral (y a s : ℝ) (ν : ℝ≥0) (hν : ν ≠ 0) :
    (∫⁻ v : ℝ, ENNReal.ofReal (gaussianPDFReal (v-a*s) ν y)) = 1 := by
  simp_rw [gaussian_reflection]
  exact lintegral_gaussianPDFReal_eq_one (y+a*s) hν

theorem per_message_budget {mass J Δ r : ℝ}
    (hJ0 : 0 ≤ J) (hJ : J ≤ 10) (hr : 0 ≤ r)
    (hΔ : Δ ≤ r/8) (hm : mass ≤ J*4*(4*Δ)*(8*r)) :
    mass ≤ 160*r^2 := by
  have h₁ := mul_le_mul_of_nonneg_left hΔ (show 0 ≤ J*128*r by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hJ (sq_nonneg r)
  nlinarith

theorem complete_message_count {success N r : ℝ}
    (hg : (7/8:ℝ) ≤ success) (hc : success ≤ N*(160*r^2)) :
    (7:ℝ)/1280 ≤ N*r^2 := by nlinarith

/-- Nearby points can occupy only adjacent anchor bins; parity determines which. -/
theorem anchor_parity (s s' h : ℝ) (hh : 0 < h) (hd : |s'-s| ≤ h)
    (hpar : (⌊s'/h⌋:ℤ)%2=(⌊s/h⌋:ℤ)%2) :
    (⌊s'/h⌋:ℤ)=⌊s/h⌋ := by
  have hsl := (le_div_iff₀ hh).mp (Int.floor_le (s/h))
  have hs'l := (le_div_iff₀ hh).mp (Int.floor_le (s'/h))
  have hsu := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (s/h))
  have hs'u := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (s'/h))
  have hab := abs_le.mp hd
  have h₁ : (⌊s'/h⌋:ℤ) ≤ ⌊s/h⌋+1 := by
    by_contra hn
    have hz : (⌊s/h⌋:ℤ)+2 ≤ ⌊s'/h⌋ := by omega
    have hzR : (⌊s/h⌋:ℝ)+2 ≤ (⌊s'/h⌋:ℝ) := by exact_mod_cast hz
    nlinarith
  have h₂ : (⌊s/h⌋:ℤ) ≤ ⌊s'/h⌋+1 := by
    by_contra hn
    have hz : (⌊s'/h⌋:ℤ)+2 ≤ ⌊s/h⌋ := by omega
    have hzR : (⌊s'/h⌋:ℝ)+2 ≤ (⌊s/h⌋:ℝ) := by exact_mod_cast hz
    nlinarith
  omega

/-- The two full fine indices determine s to at most 4 Delta. -/
theorem full_indices_near (s s' z z' Δ : ℝ) (hΔ : 0 < Δ)
    (hA : (⌊(z'/2)/Δ⌋:ℤ)=⌊(z/2)/Δ⌋)
    (hB : (⌊((z'-F 1 s')/2)/Δ⌋:ℤ)=⌊((z-F 1 s)/2)/Δ⌋) :
    |s'-s| ≤ 4*Δ := by
  obtain ⟨n,hn⟩ := RepairCost.residue_gap (z/2) (z'/2) Δ 0 0 hΔ (by simp) (by simpa using hA)
  obtain ⟨m,hm⟩ := RepairCost.residue_gap ((z-F 1 s)/2) ((z'-F 1 s')/2)
    Δ 0 0 hΔ (by simp) (by simpa using hB)
  simp only [zero_mul,sub_zero] at hn hm
  have hid : F 1 s'-F 1 s =
      2*((z'/2-z/2)-((z'-F 1 s')/2-(z-F 1 s)/2)) := by ring
  have he : |F 1 s'-F 1 s| ≤ 4*Δ := by
    rw [hid,abs_mul]
    norm_num
    have ht := abs_sub (z'/2-z/2) ((z'-F 1 s')/2-(z-F 1 s)/2)
    linarith
  exact (expanding (show (0:ℝ) ≤ 1 by norm_num)).trans he

/-- The full fine indices plus one parity bit retain the old anchor exactly. -/
theorem indices_and_parity_retain_anchor (s s' z z' Δ h : ℝ)
    (hΔ : 0 < Δ) (hh : 0 < h) (hsmall : 4*Δ ≤ h)
    (hA : (⌊(z'/2)/Δ⌋:ℤ)=⌊(z/2)/Δ⌋)
    (hB : (⌊((z'-F 1 s')/2)/Δ⌋:ℤ)=⌊((z-F 1 s)/2)/Δ⌋)
    (hpar : (⌊s'/h⌋:ℤ)%2=(⌊s/h⌋:ℤ)%2) :
    (⌊s'/h⌋:ℤ)=⌊s/h⌋ :=
  anchor_parity s s' h hh ((full_indices_near s s' z z' Δ hΔ hA hB).trans hsmall) hpar
end CoreRetention

#print axioms CoreRetention.gaussian_reflection
#print axioms CoreRetention.nuisance_integral
#print axioms CoreRetention.per_message_budget
#print axioms CoreRetention.complete_message_count
#print axioms CoreRetention.anchor_parity
#print axioms CoreRetention.full_indices_near
#print axioms CoreRetention.indices_and_parity_retain_anchor
