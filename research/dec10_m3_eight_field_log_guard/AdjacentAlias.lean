import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory
namespace AdjacentAlias

/-- A source index, not a transmitted field. -/
def idx (y b : ℝ) : ℤ := ⌊y / b⌋
def zIdx (z delta sig : ℝ) (p : ℤ) : ℤ := ⌊z / delta - sig * p⌋

theorem idxStep (y b : ℝ) (hb : b ≠ 0) : idx (y+b) b = idx y b + 1 := by
  unfold idx
  rw [add_div, div_self hb, Int.floor_add_one]

theorem noCarry (P K : ℤ) (hK : 0 < K) (hp : P % K + 1 < K) :
    (P+1)/K = P/K ∧ (P+1)%K = P%K+1 := by
  have he := Int.emod_add_mul_ediv P K
  have h0 := Int.emod_nonneg P (ne_of_gt hK)
  have h1 : P+1 = (P%K+1) + K*(P/K) := by linarith
  constructor
  · rw [h1, Int.add_mul_ediv_left _ _ (ne_of_gt hK), Int.ediv_eq_zero_of_lt (by omega) hp, zero_add]
  · rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hp]

theorem zIdxStep (z delta sig : ℝ) (p : ℤ) (hd : delta ≠ 0) :
    zIdx (z + sig*delta) delta sig (p+1) = zIdx z delta sig p := by
  unfold zIdx
  congr 1
  push_cast
  field_simp
  ring

theorem resYStep (y b : ℝ) (P : ℤ) :
    y+b - b*((P+1:ℤ):ℝ) = y-b*(P:ℝ) := by push_cast; ring

theorem resZStep (z delta sig : ℝ) (W p : ℤ) :
    z+sig*delta-delta*((W:ℝ)+sig*((p+1:ℤ):ℝ)) =
         z-delta*((W:ℝ)+sig*(p:ℝ)) := by push_cast; ring

theorem moveXYZ (u z v h sig delta : ℝ) :
    ((u+sig*delta)-(z+sig*delta) = u-z) ∧
    ((v+h)-(z+sig*delta) = (v-z)+(h-sig*delta)) := by constructor <;> ring

theorem wShift (z delta sig : ℝ) (p j : ℤ) (hd : delta ≠ 0) :
    zIdx (z + (j:ℝ)*delta) delta sig p = zIdx z delta sig p + j := by
  unfold zIdx
  have h : (z+(j:ℝ)*delta)/delta - sig*p = z/delta-sig*p+(j:ℝ) := by
    field_simp
    ring
  rw [h, Int.floor_add_intCast]

theorem bothDiffStay (u v z jdelta : ℝ) :
    (u+jdelta)-(z+jdelta)=u-z ∧ (v+jdelta)-(z+jdelta)=v-z := by
  constructor <;> ring

theorem wRemainderStays (z delta sig : ℝ) (W p j : ℤ) :
    z+(j:ℝ)*delta - delta*(((W+j:ℤ):ℝ)+sig*(p:ℝ)) =
        z - delta*((W:ℝ)+sig*(p:ℝ)) := by push_cast; ring

theorem anchorStays (x q H : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (h : x+q < H) :
    0 ≤ x+q ∧ x+q < H := ⟨add_nonneg hx hq,h⟩

/-- If d >= 2 sigma and F' >= 2, the physical shift ds
is less than or equal to dv; no legal action increases the separation. -/
theorem actionCap (a dv ds : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (hs : 0 ≤ ds) (h : ds ≤ dv) : |dv-a*ds| ≤ dv := by
  have h' : a*ds ≤ ds := by simpa using mul_le_mul_of_nonneg_right h1 hs
  rw [abs_of_nonneg (by linarith : 0 ≤ dv-a*ds)]
  linarith [mul_nonneg h0 hs]

theorem pointRisk (w p q a z z' : ℝ) (hw : 0 ≤ w) (hp : w ≤ p) (hq : w ≤ q) :
    (z-z')^2/2*w ≤ p*(a-z)^2+q*(a-z')^2 := by
  have h := mul_nonneg (sq_nonneg (2*a-z-z')) hw
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (a-z)),
             mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (a-z'))]

/-- Analytic core: integrate an overlap window under any pair of likelihoods. -/
theorem integralRisk {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : Set X) (hI : MeasurableSet I) (w z z' : ℝ)
    (p q a : X → ℝ) (hw : 0 ≤ w)
    (hwin : ∀ x ∈ I, w ≤ p x ∧ w ≤ q x)
    (hc : IntegrableOn (fun _ : X => (z-z')^2/2*w) I μ)
    (hpos : 0 ≤ᵐ[μ] (fun x => p x*(a x-z)^2+q x*(a x-z')^2))
    (hint : Integrable (fun x => p x*(a x-z)^2+q x*(a x-z')^2) μ) :
    μ.real I * ((z-z')^2/2*w) ≤ ∫ x, p x*(a x-z)^2+q x*(a x-z')^2 ∂μ := by
  calc
    _ = ∫ _ in I, (z-z')^2/2*w ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in I, p x*(a x-z)^2+q x*(a x-z')^2 ∂μ :=
      setIntegral_mono_on hc hint.integrableOn hI
        (fun x hx => pointRisk w (p x) (q x) (a x) z z' hw (hwin x hx).1 (hwin x hx).2)
    _ ≤ _ := setIntegral_le_integral hint hpos

/-- Squared Gaussian exponents deteriorate by at most 3 on a
1/(1+x) window adjacent to the testing midpoint. -/
theorem gaussianWindowSq (x : ℝ) (hx : 0 ≤ x) :
    (x + 1/(1+x))^2 ≤ x^2+3 := by
  have hc : 0 < 1+x := by linarith
  field_simp
  nlinarith [sq_nonneg x]

theorem gaussianWindowDensity (t x : ℝ) (hx : 0 ≤ x)
    (ht : |t| ≤ x + 1/(1+x)) :
    Real.exp (-(x^2+3)/2) ≤ Real.exp (-(t^2)/2) := by
  apply Real.exp_le_exp.mpr
  have ht' := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  nlinarith [gaussianWindowSq x hx]

/-- Cell-volume accounting after counting K^3 digit choices, one
box per period; the separate physical volume bound has an absolute factor. -/
theorem cellVolume (K h r : ℝ) (hK : K ≠ 0) (hh : h ≠ 0) :
    K^3*(r/64)^2*(h/1536)/(64*K*(100*K*h)) =
        K*r^2/40265318400 := by
  field_simp
  ring

theorem asymptoticCoefficient (k D : ℝ) (hD : 0 < D)
    (h : 2/3 ≤ k^2/(8*D^2)) : 16 * D^2 ≤ 3*k^2 := by
  apply (le_div_iff₀ (by positivity : 0 < 8*D^2)).mp at h
  linarith

end AdjacentAlias
#print axioms AdjacentAlias.idxStep
#print axioms AdjacentAlias.noCarry
#print axioms AdjacentAlias.zIdxStep
#print axioms AdjacentAlias.resYStep
#print axioms AdjacentAlias.resZStep
#print axioms AdjacentAlias.moveXYZ
#print axioms AdjacentAlias.wShift
#print axioms AdjacentAlias.bothDiffStay
#print axioms AdjacentAlias.wRemainderStays
#print axioms AdjacentAlias.anchorStays
#print axioms AdjacentAlias.actionCap
#print axioms AdjacentAlias.pointRisk
#print axioms AdjacentAlias.integralRisk
#print axioms AdjacentAlias.gaussianWindowSq
#print axioms AdjacentAlias.gaussianWindowDensity
#print axioms AdjacentAlias.cellVolume
#print axioms AdjacentAlias.asymptoticCoefficient
