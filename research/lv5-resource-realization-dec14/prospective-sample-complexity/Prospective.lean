import Std
/-! Integer numerator formulas for the decision target and a simultaneous certificate.
    Probabilities are divided by one common strictly positive denominator in prose. -/
namespace ProspectiveGap
set_option maxHeartbeats 3000000

def twiceRisk (unit corr : Int) : Int := unit-corr

theorem declared_gap (unit target margin parity leak : Int)
    (hu : target+margin≤parity) (hl : leak≤target-margin) :
    twiceRisk unit parity ≤ unit-target-margin ∧
    unit-target+margin ≤ twiceRisk unit leak ∧
    2*margin ≤ twiceRisk unit leak-twiceRisk unit parity := by
  unfold twiceRisk
  omega

theorem fixed_risk_fails (unit target margin parity : Int) (h : parity≤target-margin) :
    unit-target+margin≤twiceRisk unit parity := by
  simp [twiceRisk]
  omega

theorem cheap_risk_fails_lower_bound (unit target margin leak : Int)
    (h : target+margin≤leak) : twiceRisk unit leak≤unit-target-margin := by
  simp [twiceRisk]
  omega

theorem signed_cap {x e : Int} (h1 : x≤e) (h2 : -x≤e) :
    max x (-x) ≤ e := by omega

theorem simultaneous_sound {F : Type} (est truth radius target : Int)
    (estLeak truthLeak : F → Int)
    (hTop : est-radius≤truth) (hAll : ∀ i, estLeak i-radius≤truthLeak i ∧ truthLeak i≤estLeak i+radius)
    (aTop : target+3*radius≤est)
    (aAll : ∀ i, estLeak i≤target-3*radius ∧ -(estLeak i)≤target-3*radius) :
    target+2*radius≤truth ∧ ∀ i, max (truthLeak i) (-truthLeak i)≤target-2*radius := by
  constructor
  · omega
  · intro i
    obtain ⟨h1,h2⟩ := hAll i
    obtain ⟨a1,a2⟩ := aAll i
    apply signed_cap <;> omega

theorem simultaneous_complete {F : Type} (est truth radius target : Int)
    (estLeak truthLeak : F → Int)
    (hTop : truth-radius≤est) (hAll : ∀ i, truthLeak i-radius≤estLeak i ∧ estLeak i≤truthLeak i+radius)
    (gTop : target+4*radius≤truth)
    (gAll : ∀ i, truthLeak i≤target-4*radius ∧ -(truthLeak i)≤target-4*radius) :
    target+3*radius≤est ∧ ∀ i, estLeak i≤target-3*radius ∧ -(estLeak i)≤target-3*radius := by
  constructor
  · omega
  · intro i
    obtain ⟨h1,h2⟩ := hAll i
    obtain ⟨a1,a2⟩ := gAll i
    constructor <;> omega

theorem promise_bad_top_rejected (est truth radius target : Int)
    (h : est≤truth+radius) (bad : truth≤target-4*radius) (hr : 0<radius) :
    ¬target+3*radius≤est := by omega

theorem promise_bad_shortcut_rejected (est truth radius target : Int)
    (h1 : truth-radius≤est) (h2 : est≤truth+radius)
    (bad : target+4*radius≤max truth (-truth)) (hr : 0<radius) :
    ¬(est≤target-3*radius ∧ -est≤target-3*radius) := by
  intro contra
  have hle : max truth (-truth) ≤ target-2*radius := signed_cap (by omega) (by omega)
  omega

end ProspectiveGap
