import Std
namespace CrossClockRevision

structure Old where
  a : Int
  b : Int

def pick (x : Old) (q : Bool) : Int := if q then x.b else x.a
def goal (x : Old) (q : Bool) (v : Int) : Int := v - pick x q

-- With one shared future measured value even, the late query recovers both
-- independently variable old coordinates from a zero-error cache message.
theorem lateQueryForcesInjective {C : Type} (encode : Old → C)
    (decode : C → Bool → Int → Int) (fresh : Int)
    (h : ∀ x q, decode (encode x) q fresh = goal x q fresh) :
    ∀ x y, encode x = encode y → x = y := by
  intro x y he
  have ea : goal x false fresh = goal y false fresh := by rw [← h x false, ← h y false, he]
  have eb : goal x true fresh = goal y true fresh := by rw [← h x true, ← h y true, he]
  simp [goal, pick] at ea eb
  cases x; cases y; simp_all

-- The same authenticated receipt and old cache can't resolve two compatible
-- worlds whose requested current (as opposed to actually received) values differ.
theorem cannotRecoverUnobservedCurrent (old seen0 seen1 out : Int) (h : seen0 ≠ seen1) :
    ¬ (out=seen0-old ∧ out=seen1-old) := by omega

theorem sharedRateCalibration {f1 f2 ft d1 d2 dt F L : Int}
    (h1 : d1*F=f1-L) (h2 : d2*F=f2-L) (ht : dt*F=ft-L) :
    (d2-d1)*F=f2-f1 ∧ (dt-d1)*F=ft-f1 := by
  rw [Int.sub_mul,Int.sub_mul,h2,h1,ht]
  omega

theorem exactNumericAliasingBeforeSecondReference :
    (1000 : Int) = 10*(100-0) ∧ 2*1000 = 10*(200-0) ∧
    (1200 : Int) = 10*(100-(-20)) ∧ 2*1200 = 10*(220-(-20)) ∧
    200-(200 : Int) ≠ 220-200 ∧ 300*1200 ≠ 320*1000 := by decide

-- Clearing denominators: an interval on each positive quotient is maintained
-- by weighted mixture (weights can be absorbed into the numerators/denominators).
theorem mixPreservesRatioBounds (lo hi p₀ p₁ d₀ d₁ : Int)
    (a : lo*d₀≤p₀) (b : p₀≤hi*d₀) (c : lo*d₁≤p₁) (d : p₁≤hi*d₁) :
    lo*(d₀+d₁)≤p₀+p₁ ∧ p₀+p₁≤hi*(d₀+d₁) := by
  simp [Int.mul_add]
  omega

#print axioms lateQueryForcesInjective
#print axioms cannotRecoverUnobservedCurrent
#print axioms sharedRateCalibration
#print axioms exactNumericAliasingBeforeSecondReference
#print axioms mixPreservesRatioBounds

end CrossClockRevision
