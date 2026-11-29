import Curvature
import Mathlib.RingTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
namespace CubicAddress
noncomputable section

def alpha : ℝ := (2:ℝ) ^ ((1:ℝ)/3)
theorem alpha_cube : alpha^3=2 := by
  unfold alpha
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  norm_num

theorem alpha_bounds : 1<alpha ∧ alpha<2 ∧ alpha^2<2 := by
  have h1 : 1<alpha := Real.one_lt_rpow (by norm_num) (by norm_num)
  have h2 : alpha<2 := by
    have h:=Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (by norm_num : (1:ℝ)/3<1)
    simpa [alpha] using h
  have h3 : alpha^2<2 := by
    unfold alpha
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    have h:=Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (by norm_num : ((1:ℝ)/3)*2<1)
    simpa using h
  exact ⟨h1,h2,h3⟩

theorem alpha_irrational : Irrational alpha := by
  apply irrational_nrt_of_notint_nrt 3 2 alpha_cube _ (by norm_num)
  rintro ⟨z,hz⟩
  have h1 : (1:ℝ)<z := by rw [← hz]; exact alpha_bounds.1
  have h2 : (z:ℝ)<2 := by rw [← hz]; exact alpha_bounds.2.1
  have hz1 : (1:ℤ)<z := by exact_mod_cast h1
  have hz2 : z<(2:ℤ) := by exact_mod_cast h2
  omega

def value (a b c : ℤ) : ℝ := (a:ℝ)+(b:ℝ)*alpha+(c:ℝ)*alpha^2
def internalSq (a b c : ℤ) : ℝ :=
  ((a:ℝ)-((b:ℝ)*alpha+(c:ℝ)*alpha^2)/2)^2+
    (3/4:ℝ)*((b:ℝ)*alpha-(c:ℝ)*alpha^2)^2

theorem complex_pair_sq (a b c : ℤ) :
    Complex.normSq (⟨(a:ℝ)-((b:ℝ)*alpha+(c:ℝ)*alpha^2)/2,
       Real.sqrt 3/2*((b:ℝ)*alpha-(c:ℝ)*alpha^2)⟩:ℂ) = internalSq a b c := by
  have hs:=Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  simp only [Complex.normSq_apply,internalSq]
  nlinarith [congrArg (fun t : ℝ => t*((b:ℝ)*alpha-(c:ℝ)*alpha^2)^2) hs]

theorem norm_identity (a b c : ℤ) :
    value a b c * internalSq a b c = ((a^3+2*b^3+4*c^3-6*a*b*c:ℤ):ℝ) := by
  have h3:=alpha_cube
  have h6 : alpha^6=4 := by calc
    _=(alpha^3)^2 := by ring
    _=4 := by rw [h3]; norm_num
  unfold value internalSq
  push_cast
  linear_combination (b:ℝ)^3*h3+(c:ℝ)^3*h6-3*(a:ℝ)*(b:ℝ)*(c:ℝ)*h3

theorem internal_nonzero (a b c : ℤ) (hv : value a b c≠0) : 0 < internalSq a b c := by
  have hs1:=sq_nonneg ((a:ℝ)-((b:ℝ)*alpha+(c:ℝ)*alpha^2)/2)
  have hs2:=sq_nonneg ((b:ℝ)*alpha-(c:ℝ)*alpha^2)
  by_contra hn
  unfold internalSq at hn
  have hz1 : (a:ℝ)-((b:ℝ)*alpha+(c:ℝ)*alpha^2)/2=0 := by nlinarith
  have hz2 : (b:ℝ)*alpha-(c:ℝ)*alpha^2=0 := by nlinarith
  have hab : (b:ℝ)=(c:ℝ)*alpha := by nlinarith [alpha_bounds.1]
  by_cases hc : c=0
  · have hb : b=0 := by rw [hc] at hab; norm_num at hab; exact_mod_cast hab
    have ha : a=0 := by rw [hb,hc] at hz1; norm_num at hz1; exact_mod_cast hz1
    apply hv
    simp [value,ha,hb,hc]
  · apply alpha_irrational.ne_rational b c
    apply (eq_div_iff (show (c:ℝ)≠0 by exact_mod_cast hc)).mpr
    linarith

theorem cubic_gap (a b c : ℤ) (M : ℝ) (hM : 0<M)
    (hv : value a b c≠0) (hc : internalSq a b c≤M) : 1/M≤|value a b c| := by
  have hN : a^3+2*b^3+4*c^3-6*a*b*c≠0 := by
    intro hz
    have hzR : ((a^3+2*b^3+4*c^3-6*a*b*c:ℤ):ℝ)=0 := by exact_mod_cast hz
    rw [← norm_identity] at hzR
    exact (mul_ne_zero hv (ne_of_gt (internal_nonzero a b c hv))) hzR
  have hn : (1:ℝ)≤|((a^3+2*b^3+4*c^3-6*a*b*c:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hN
  rw [← norm_identity,abs_mul,abs_of_pos (internal_nonzero a b c hv)] at hn
  apply (div_le_iff₀ hM).mpr
  nlinarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (value a b c))]

theorem rounding_real (ea eb ec : ℝ) (ha : |ea|≤1/2) (hb : |eb|≤1/2) (hc : |ec|≤1/2) :
    |ea+eb*alpha+ec*alpha^2|≤3 := by
  have h1:=abs_add_le (ea+eb*alpha) (ec*alpha^2)
  have h2:=abs_add_le ea (eb*alpha)
  rw [abs_mul,abs_of_pos (by nlinarith [alpha_bounds.1] : (0:ℝ)<alpha)] at h2
  rw [abs_mul,abs_of_nonneg (sq_nonneg alpha)] at h1
  have hb':=mul_le_mul_of_nonneg_right hb (show 0≤alpha by linarith [alpha_bounds.1])
  have hc':=mul_le_mul_of_nonneg_right hc (sq_nonneg alpha)
  nlinarith [alpha_bounds.2.1,alpha_bounds.2.2]

/-- The ideal inverse-embedding coordinates cancel at the complex place. -/
theorem complex_cancellation (x H : ℝ) (hH : H≠0) :
    x/(3*H)-(x/(3*alpha*H)*alpha+x/(3*alpha^2*H)*alpha^2)/2=0 ∧
    x/(3*alpha*H)*alpha-x/(3*alpha^2*H)*alpha^2=0 := by
  have ha : alpha≠0 := by linarith [alpha_bounds.1]
  constructor <;> field_simp <;> ring

theorem projection_closure (a b c d e f : ℤ) :
    value a b c-(alpha-1)*value d e f =
      value (a+d-2*f) (b-d+e) (c-e+f) := by
  unfold value
  push_cast
  linear_combination -(f:ℝ)*alpha_cube

theorem norm_pair_squared (x y u v : ℝ)
    (hx : x^2+y^2≤576) (hu : u^2+v^2≤576) :
    (x-u)^2+(y-v)^2≤2304 := by nlinarith [sq_nonneg (x+u),sq_nonneg (y+v)]

theorem scaled_gap (H d : ℝ) (hH : 0<H) (hd : 1/(2304:ℝ)≤|d|) :
    H/4608≤|H*d/2| := by
  rw [abs_div,abs_mul,abs_of_pos hH]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left hd hH.le]

theorem guard (σ U r : ℝ) (hσ : 0<σ) (hU : 1≤U) (hr : 0<r) (hrs : r≤σ) :
    2*(σ+3*σ*U+r/4)<(65536*σ*U)/4608 := by
  have hsu : σ≤σ*U := by nlinarith
  nlinarith
end
end CubicAddress
#print axioms CubicAddress.alpha_cube
#print axioms CubicAddress.alpha_bounds
#print axioms CubicAddress.alpha_irrational
#print axioms CubicAddress.complex_pair_sq
#print axioms CubicAddress.norm_identity
#print axioms CubicAddress.internal_nonzero
#print axioms CubicAddress.cubic_gap
#print axioms CubicAddress.rounding_real
#print axioms CubicAddress.complex_cancellation
#print axioms CubicAddress.projection_closure
#print axioms CubicAddress.norm_pair_squared
#print axioms CubicAddress.scaled_gap
#print axioms CubicAddress.guard
