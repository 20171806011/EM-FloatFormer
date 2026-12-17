import Std

/-! Algebra of the critical-strip perturbation. The phases are quarter-turns,
so at a fixed observation the sine values are u,v,-u,-v, u²+v²=1.
Four times the risk is used to avoid divisions. -/
namespace Dec08Sine
open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem phase_risk (e a u v : R) (unit : u^2+v^2=1) :
    (e+a*u)^2+(e+a*v)^2+(e-a*u)^2+(e-a*v)^2 = 4*e^2+2*a^2 := by
  have h := congrArg (fun y => (2*a^2)*y) unit
  grind

/-- When u,v are cosine and sine, a quarter-turn has cosine at most -1/2. -/
theorem negative_phase (u v : R) (unit : u^2+v^2=1) :
    2*u ≤ -1 ∨ 2*v ≤ -1 ∨ 2*(-u) ≤ -1 ∨ 2*(-v) ≤ -1 := by
  by_cases h₁ : 2*u ≤ -1
  · exact Or.inl h₁
  by_cases h₂ : 2*v ≤ -1
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : 2*(-u) ≤ -1
  · exact Or.inr (Or.inr (Or.inl h₃))
  by_cases h₄ : 2*(-v) ≤ -1
  · exact Or.inr (Or.inr (Or.inr h₄))
  have hU := OrderedRing.mul_pos (show 0 < 1-2*u by grind) (show 0 < 1+2*u by grind)
  have hV := OrderedRing.mul_pos (show 0 < 1-2*v by grind) (show 0 < 1+2*v by grind)
  grind

/-- Damping by the symmetric noise multiplies the derivative oscillation by
a positive constant. gamma includes that damping and the amplitude. -/
theorem favorable_gain (d tangent c gamma phase : R)
    (hd : 2 ≤ d) (ht : tangent ≤ d) (hc : 0 ≤ c)
    (hg : 0 ≤ gamma) (hp : 2*phase ≤ -1) (h : c=tangent+gamma*phase) :
    gamma^2 ≤ (d^2-c^2)^2 ∧ 0 ≤ d^2-c^2 := by
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hp hg
  have hgap : gamma ≤ 2*(d-c) := by grind
  have hpos := OrderedRing.mul_nonneg (show 0 ≤ d-c by grind) (show 0 ≤ d+c-2 by grind)
  have hlo : gamma ≤ d^2-c^2 := by grind
  have hsq := OrderedRing.mul_nonneg (show 0 ≤ d^2-c^2-gamma by grind)
    (show 0 ≤ d^2-c^2+gamma by grind)
  grind

/-- Square error on the central source region for noise-averaged predictions. -/
theorem bulk_bias (e b h : R) (hh : 0 ≤ h) (h₁ : -h ≤ 2*e) (h₂ : 2*e ≤ h)
    (h₃ : -h ≤ 8*b) (h₄ : 8*b ≤ h) : (e+b)^2 ≤ h^2 := by
  have hprod := OrderedRing.mul_nonneg (show 0 ≤ h-(e+b) by grind)
    (show 0 ≤ h+(e+b) by grind)
  grind

/-- Extra average risk from the perturbation uses less than the strip slack. -/
theorem strip_slack (risk base slack budget : R) (hs : 0 ≤ slack)
    (hbase : 2*base ≤ 2*budget-slack)
    (hextra : 128*risk ≤ 128*base+slack) : risk ≤ budget := by grind

#print axioms phase_risk
#print axioms negative_phase
#print axioms favorable_gain
#print axioms bulk_bias
#print axioms strip_slack
end Dec08Sine
