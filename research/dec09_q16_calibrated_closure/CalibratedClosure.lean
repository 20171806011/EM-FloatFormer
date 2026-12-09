import Std
set_option autoImplicit false
namespace CrossedFactors

def link (p : Fin 4 → Int) (u v : Fin 4) : Int := p v - p u

/-- In signed log-amplitudes, a three-edge path telescopes. -/
theorem rectangleTelescopes (p : Fin 4 → Int) :
    link p 0 3 = link p 0 1 + link p 1 2 + link p 2 3 := by
  unfold link
  omega

/-- Choose a normalized representative for any three observations on this path. -/
def fromEdges (a b c : Int) (v : Fin 4) : Int :=
  if v = 0 then 0 else if v = 1 then a else if v = 2 then a+b else a+b+c

theorem pathSaturated (a b c : Int) :
    link (fromEdges a b c) 0 1 = a ∧
    link (fromEdges a b c) 1 2 = b ∧
    link (fromEdges a b c) 2 3 = c ∧
    link (fromEdges a b c) 0 3 = a+b+c := by
  simp (config := {decide := true}) [link, fromEdges] <;> omega

inductive Route (p : Fin 4 → Int) : Fin 4 → Fin 4 → Int → Prop where
  | nil (u : Fin 4) : Route p u u 0
  | cons {u v w : Fin 4} {step rest : Int} :
      link p u v ≤ step → Route p v w rest → Route p u w (step + rest)

theorem anyRouteUpper {p : Fin 4 → Int} {u v : Fin 4} {s : Int}
    (h : Route p u v s) : link p u v ≤ s := by
  induction h with
  | nil w => simp [link]
  | cons hb _ hi =>
    unfold link at hb hi ⊢
    omega

theorem twoSidedRectangle
    (p : Fin 4 → Int) (a b c ea eb ec : Int)
    (ha : a-ea ≤ link p 0 1 ∧ link p 0 1 ≤ a+ea)
    (hb : b-eb ≤ link p 1 2 ∧ link p 1 2 ≤ b+eb)
    (hc : c-ec ≤ link p 2 3 ∧ link p 2 3 ≤ c+ec) :
    a+b+c-(ea+eb+ec) ≤ link p 0 3 ∧ link p 0 3 ≤ a+b+c+(ea+eb+ec) := by
  have ht := rectangleTelescopes p
  omega

/-- Both ends of the rectangle uncertainty interval are feasible (e ≥ 0). -/
theorem rectangleEndpoints (a b c ea eb ec : Int)
    (hea : 0 ≤ ea) (heb : 0 ≤ eb) (hec : 0 ≤ ec) :
    (∃ p : Fin 4 → Int,
      a-ea ≤ link p 0 1 ∧ link p 0 1 ≤ a+ea ∧
      b-eb ≤ link p 1 2 ∧ link p 1 2 ≤ b+eb ∧
      c-ec ≤ link p 2 3 ∧ link p 2 3 ≤ c+ec ∧
      link p 0 3 = a+b+c-(ea+eb+ec)) ∧
    (∃ p : Fin 4 → Int,
      a-ea ≤ link p 0 1 ∧ link p 0 1 ≤ a+ea ∧
      b-eb ≤ link p 1 2 ∧ link p 1 2 ≤ b+eb ∧
      c-ec ≤ link p 2 3 ∧ link p 2 3 ≤ c+ec ∧
      link p 0 3 = a+b+c+(ea+eb+ec)) := by
  constructor
  · refine ⟨fromEdges (a-ea) (b-eb) (c-ec), ?_⟩
    obtain ⟨h1,h2,h3,h4⟩ := pathSaturated (a-ea) (b-eb) (c-ec)
    omega
  · refine ⟨fromEdges (a+ea) (b+eb) (c+ec), ?_⟩
    obtain ⟨h1,h2,h3,h4⟩ := pathSaturated (a+ea) (b+eb) (c+ec)
    omega

/-- Distinct directed training/anchor intervals have an exact hypothesis test. -/
theorem disjointIntervals (l u y η : Int) (hlu : l ≤ u) (hη : 0 ≤ η) :
    (¬ ∃ t : Int, l ≤ t ∧ t ≤ u ∧ y-η ≤ t ∧ t ≤ y+η)
      ↔ (y+η < l ∨ u < y-η) := by
  constructor
  · intro h
    by_cases h' : y+η < l ∨ u < y-η
    · exact h'
    · exfalso
      apply h
      refine ⟨max l (y-η), ?_⟩
      omega
  · intro h ht
    obtain ⟨t, ht⟩ := ht
    omega

/-- Worst-case guarantee before the held instrument's report is revealed. -/
theorem rejectAllAnchorReadings (l u t η : Int) (hlu : l ≤ u) (hη : 0 ≤ η) :
    (∀ y : Int, t-η ≤ y → y ≤ t+η → (y+η < l ∨ u < y-η))
      ↔ (t+2*η < l ∨ u < t-2*η) := by
  constructor
  · intro h
    by_cases h' : t+2*η < l ∨ u < t-2*η
    · exact h'
    · exfalso
      let target := max l (t-2*η)
      let y := max (target-η) (t-η)
      have ht1 : l ≤ target := by unfold target; omega
      have ht2 : target ≤ u := by unfold target; omega
      have ht3 : t-2*η ≤ target := by unfold target; omega
      have ht4 : target ≤ t+2*η := by unfold target; omega
      have hc := h y (by unfold y; omega) (by unfold y; omega)
      unfold y at hc
      omega
  · intro h y h₁ h₂
    omega

/-- The anchor cannot cut a path when there is no physical calibration on its middle edge. -/
theorem middleUnanchored (a b target : Int) :
    ∃ p : Fin 4 → Int, link p 0 1 = a ∧ link p 2 3 = b ∧ link p 0 3 = target := by
  refine ⟨fromEdges a (target-a-b) b, ?_⟩
  obtain ⟨h1,_,h3,h4⟩ := pathSaturated a (target-a-b) b
  omega

#print axioms rectangleTelescopes
#print axioms pathSaturated
#print axioms anyRouteUpper
#print axioms twoSidedRectangle
#print axioms rectangleEndpoints
#print axioms disjointIntervals
#print axioms rejectAllAnchorReadings
#print axioms middleUnanchored
end CrossedFactors
