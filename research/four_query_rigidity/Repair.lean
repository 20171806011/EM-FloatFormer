import AliasPair
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Checked reconstruction kernels for added state bits or a second reading.
These do not change the first milestone's fixed-cache one-read claim. -/
namespace CacheRepair

/-- The actual nonlinear target coordinate is 3-Lipschitz on the source. -/
theorem F_lipschitz {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hy : y ∈ Set.Icc (0:ℝ) (Real.log 2)) :
    |A2Curvature.F 1 x-A2Curvature.F 1 y| ≤ 3*|x-y| := by
  have hf : ∀ z ∈ Set.Icc (0:ℝ) (Real.log 2),
      HasDerivWithinAt (A2Curvature.F 1) (1+Real.exp z)
        (Set.Icc (0:ℝ) (Real.log 2)) z := by
    intro z hz
    have hid : A2Curvature.F 1 = id + Real.exp := by
      funext x
      simp [A2Curvature.F]
    rw [hid]
    exact ((hasDerivAt_id z).add (Real.hasDerivAt_exp z)).hasDerivWithinAt
  have hb : ∀ z ∈ Set.Icc (0:ℝ) (Real.log 2), ‖1+Real.exp z‖ ≤ (3:ℝ) := by
    intro z hz
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+Real.exp z)]
    have he := Real.exp_le_exp.mpr hz.2
    rw [Real.exp_log (show (0:ℝ)<2 by norm_num)] at he
    linarith
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (convex_Icc (0:ℝ) (Real.log 2)) hy hx
  simpa only [Real.norm_eq_abs] using hh

theorem unroll_identity (A B H n m t : ℝ) :
    2*(1-t)*(A+H*n)+2*t*(B+H*m) =
      2*A-2*t*((A-B)+H*(n-m))+2*H*n := by ring

theorem anchor_guard {E d Δ H r : ℝ} (hr : 0 < r)
    (hd : d ≤ H/12) (hΔ : Δ ≤ r/8) (hH : 4*r ≤ H)
    (he : |E| ≤ 3*d/2+2*Δ) : |E| < H/2 := by linarith

theorem convex_quantization {A B Aq Bq t r : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : |Aq-A| ≤ r/8) (hb : |Bq-B| ≤ r/8) :
    |(2*(1-t)*Aq+2*t*Bq)-(2*(1-t)*A+2*t*B)| ≤ r/4 := by
  have h0 : 0 ≤ 2*(1-t) := by linarith [ht.2]
  have h1 : 0 ≤ 2*t := by linarith [ht.1]
  have htri : |(2*(1-t)*Aq+2*t*Bq)-(2*(1-t)*A+2*t*B)| ≤
      2*(1-t)*|Aq-A|+2*t*|Bq-B| := by
    calc
      _ = |2*(1-t)*(Aq-A)+2*t*(Bq-B)| := by ring_nf
      _ ≤ |2*(1-t)*(Aq-A)|+|2*t*(Bq-B)| := abs_add_le _ _
      _ = _ := by rw [abs_mul (2*(1-t)) (Aq-A),abs_of_nonneg h0,
        abs_mul (2*t) (Bq-B),abs_of_nonneg h1]
  have hA := mul_le_mul_of_nonneg_left ha h0
  have hB := mul_le_mul_of_nonneg_left hb h1
  nlinarith

theorem repaired_risk {R p r : ℝ} (hp : p ≤ r^2/64)
    (hR : R ≤ r^2/16+16*p) : R ≤ 5*r^2/16 := by linarith

theorem two_read_coordinate_bounds {z f zh fh σ U : ℝ}
    (hz : |zh-z| ≤ σ/2+3*σ*U) (hf : |fh-f| ≤ 6*σ*U) :
    |zh/2-z/2| ≤ σ/4+3*σ*U/2 ∧
    |(zh-fh)/2-(z-f)/2| ≤ σ/4+9*σ*U/2 := by
  constructor
  · rw [← sub_div,abs_div]
    norm_num
    linarith
  · have h : (zh-fh)-(z-f)=(zh-z)-(fh-f) := by ring
    rw [← sub_div,abs_div,h]
    norm_num
    have he := abs_sub (zh-z) (fh-f)
    linarith

theorem two_read_guard {σ U r H E : ℝ}
    (hσ : 0 < σ) (hU : 0 ≤ U) (hr : 0 ≤ r)
    (hH : 4*(σ+r)+12*σ*U ≤ H)
    (hE : |E| ≤ σ/4+9*σ*U/2+r/8) : |E| < H/2 := by
  nlinarith [mul_nonneg hσ.le hU]

theorem two_read_risk {R p r : ℝ} (hp : p ≤ r^2/32)
    (hR : R ≤ r^2/16+16*p) : R ≤ 9*r^2/16 := by linarith

theorem storage_exponent (logσ logH logr : ℝ) :
    (-(3/2:ℝ)*logσ+2*(logH-logr))+((1/2:ℝ)*logσ-logH) =
      -2*logr+logH-logσ := by ring
end CacheRepair

#print axioms CacheRepair.unroll_identity
#print axioms CacheRepair.anchor_guard
#print axioms CacheRepair.convex_quantization
#print axioms CacheRepair.repaired_risk
#print axioms CacheRepair.two_read_coordinate_bounds
#print axioms CacheRepair.two_read_guard
#print axioms CacheRepair.two_read_risk
#print axioms CacheRepair.storage_exponent

#print axioms CacheRepair.F_lipschitz
