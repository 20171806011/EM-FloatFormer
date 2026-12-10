import AffineChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace M2Permutation
open MeasureTheory Set

/-- The kth open interval of width h maps by translation to the reversed kth
interval, preserving actual Lebesgue mass on that chart. -/
theorem interval_transport (h j : ℝ) :
    MeasurePreserving (fun t : ℝ => t+(1-(2*j+1)*h))
      ((volume : Measure ℝ).restrict (Ioo (j*h) ((j+1)*h)))
      ((volume : Measure ℝ).restrict (Ioo (1-(j+1)*h) (1-j*h))) := by
  let c := 1-(2*j+1)*h
  have shift : MeasurePreserving (fun t : ℝ => t+c) volume volume :=
    measurePreserving_add_right volume c
  have eq : (fun t : ℝ => t+c) ⁻¹' Ioo (1-(j+1)*h) (1-j*h) = Ioo (j*h) ((j+1)*h) := by
    ext t
    unfold c
    change (_ < t + _ ∧ t + _ < _) ↔ (_ < t ∧ t < _)
    constructor <;> (intro z; constructor <;> nlinarith only [z.1,z.2])
  have req := shift.restrict_preimage
    (s:=Ioo (1-(j+1)*h) (1-j*h)) measurableSet_Ioo
  rw [eq] at req
  exact req

/-- Positive local slope coexists with opposite coarse orientation. -/
theorem coarse_distance {h j t : ℝ} (h₁ : j*h ≤ t) (h₂ : t ≤ (j+1)*h) :
    |(t+(1-(2*j+1)*h))-(1-t)| ≤ h := by
  apply abs_le.mpr
  constructor <;> nlinarith only [h₁,h₂]

/-- True residual under a nearly reverse action, including the perturbation. -/
theorem leftover (z v s q c d a t f : ℝ) :
    z-t*f+d*(v-a*s)-(q-t*c) =
      (z+d*v-d*s-q)-t*(f-d*s-c)+d*(1-t-a)*s := by ring

/-- The legal read uses the opposite sign to the fictitious residual oracle.
The latter now carries a strong multiple of the new noise. -/
theorem wrong_sign (T X Y Q B g d σ G δ E : ℝ)
    (hy : Y=X+σ*G) (hq : Q=T-g*X+δ*E) :
    Q+(g+d)*Y-B=(T+d*X-B)+(g+d)*σ*G+δ*E := by
  rw [hy,hq]
  ring

theorem risk_slack {p r R : ℝ} 
    (h : R ≤ (1-p)*p*r^2/4+(1-p)*r^2+p*r^2/4) :
    R ≤ (1-p/2)*r^2 := by
  nlinarith only [h, mul_nonneg (sq_nonneg p) (sq_nonneg r)]

end M2Permutation
#print axioms M2Permutation.interval_transport
#print axioms M2Permutation.coarse_distance
#print axioms M2Permutation.leftover
#print axioms M2Permutation.wrong_sign
#print axioms M2Permutation.risk_slack
