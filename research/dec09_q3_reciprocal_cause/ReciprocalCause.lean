import Std
set_option autoImplicit false
namespace ReciprocalCause

def forward (tA rB p : Int) := tA+rB+p
def reverse (tB rA p : Int) := tB+rA+p
def loop (t r : Int) := t+r

theorem rectangleDoublesPath (tA rA tB rB p : Int) :
    forward tA rB p + reverse tB rA p - loop tA rA - loop tB rB = 2*p := by
  unfold forward reverse loop
  omega

theorem continuousHardwareGauge (tA rA tB rB p s : Int) :
    forward (tA+s) (rB-s) p = forward tA rB p ∧
    reverse (tB+s) (rA-s) p = reverse tB rA p ∧
    loop (tA+s) (rA-s) = loop tA rA ∧
    loop (tB+s) (rB-s) = loop tB rB := by
  unfold forward reverse loop
  omega

theorem anyFourReportsHaveLift (f r la lb : Int) :
    let p := f+r-la-lb
    let tA := (0:Int)
    let rA := 2*la-tA
    let rB := 2*f-p-tA
    let tB := 2*lb-rB
    forward tA rB p = 2*f ∧ reverse tB rA p = 2*r ∧
    loop tA rA = 2*la ∧ loop tB rB = 2*lb := by
  dsimp [forward, reverse, loop]
  omega

def mf (t r p : Int) := t*p*r
def ml (t r : Int) := t*r

theorem remotePhaseSignGauge (tA rA tB rB p : Int) :
    mf tA (-rB) (-p) = mf tA rB p ∧
    mf (-tB) rA (-p) = mf tB rA p ∧ ml (-tB) (-rB) = ml tB rB := by
  simp [mf, ml, Int.mul_neg, Int.neg_mul]

theorem homePhaseSignGauge (tA rA tB rB p : Int) :
    mf (-tA) rB (-p) = mf tA rB p ∧
    mf tB (-rA) (-p) = mf tB rA p ∧ ml (-tA) (-rA) = ml tA rA := by
  simp [mf, ml, Int.mul_neg, Int.neg_mul]

theorem skewedRectangleLoading
    (tA_f rB_f p_f tB_r rA_r p_r tA_a rA_a tB_b rB_b p₀ : Int) :
    forward tA_f rB_f p_f + reverse tB_r rA_r p_r
      - loop tA_a rA_a - loop tB_b rB_b - 2*p₀ =
    (tA_f-tA_a)+(rB_f-rB_b)+(tB_r-tB_b)+(rA_r-rA_a)+(p_f-p₀)+(p_r-p₀) := by
  unfold forward reverse loop
  omega

theorem skewedNoiseMatch
    (a b c d e f A B C D E F : Int)
    (ha : a≤A) (hb : b≤B) (hc : c≤C) (hd : d≤D) (he : e≤E) (hf : f≤F) :
    a+b+c+d+e+f≤A+B+C+D+E+F := by omega

theorem selectFasterLeg (wFast wSlow d₁ d₂ total : Int)
    (hW : wSlow ≤ wFast) (hD : 0 ≤ d₁) (hT : total ≤ d₁+d₂) (h₀ : 0≤wSlow) :
    wSlow*total ≤ wFast*d₁+wSlow*d₂ := by
  have h₁ := Int.mul_le_mul_of_nonneg_right hW hD
  have h₂ := Int.mul_le_mul_of_nonneg_left hT h₀
  rw [Int.mul_add] at h₂
  omega

theorem wrappedLiftWindowDisjoint (joint half prior r x y a b : Int)
    (hc : 2*joint < half) (hr : prior+r=joint) (hb : b-a=half)
    (hx : -prior≤x ∧ x≤prior ∧ -r≤x-a ∧ x-a≤r)
    (hy : -prior≤y ∧ y≤prior ∧ -r≤y-b ∧ y-b≤r) : False := by omega

theorem wrappedLiftThresholdWitness (quarter prior r : Int)
    (h₁ : r≤quarter) (h₂ : quarter≤prior+r) :
    let x := -(quarter-r);
    let y := quarter-r;
    (-prior≤x ∧ x≤prior ∧ -prior≤y ∧ y≤prior ∧
    x - (-quarter) = r ∧ quarter - y = r) := by
  dsimp
  omega

#print axioms rectangleDoublesPath
#print axioms continuousHardwareGauge
#print axioms anyFourReportsHaveLift
#print axioms remotePhaseSignGauge
#print axioms homePhaseSignGauge
#print axioms skewedRectangleLoading
#print axioms skewedNoiseMatch
#print axioms selectFasterLeg
#print axioms wrappedLiftWindowDisjoint
#print axioms wrappedLiftThresholdWitness
end ReciprocalCause
