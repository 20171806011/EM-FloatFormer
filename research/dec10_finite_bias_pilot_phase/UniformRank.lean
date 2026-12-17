import Std

namespace UniformRank

def center (a : Int) (p : Bool) : Int := if p then a else -a

def Fits {I : Type} (eta a : Int) (y : I → Int) (p : I → Bool) (b : Int) : Prop :=
  ∀ i, -eta ≤ y i - (center a (p i) + b) ∧ y i - (center a (p i) + b) ≤ eta

theorem flip_requires_gap {I : Type} (eta a : Int) (y : I → Int)
    (p q : I → Bool) (b c : Int) (hp : Fits eta a y p b) (hq : Fits eta a y q c)
    (i : I) (h₁ : p i = true) (h₂ : q i = false) :
    2 * (a-eta) ≤ c-b := by
  have h := hp i
  have h' := hq i
  simp [center,h₁,h₂] at h h'
  omega

theorem noReverse {I : Type} (eta a : Int) (y : I → Int)
    (p q : I → Bool) (b c : Int) (hp : Fits eta a y p b) (hq : Fits eta a y q c)
    (ha : eta < a) (hbc : b ≤ c) (i : I) :
    ¬ (p i = false ∧ q i = true) := by
  rintro ⟨x,z⟩
  have h := flip_requires_gap eta a y q p c b hq hp i z x
  omega

theorem distinct_flip {I : Type} (p q : I → Bool) (hneq : p ≠ q)
    (hn : ∀ i, ¬ (p i = false ∧ q i = true)) :
    ∃ i, p i = true ∧ q i = false := by
  apply Classical.byContradiction
  intro h
  apply hneq
  funext i
  have h₁ : ¬ (p i = true ∧ q i = false) := fun H => h ⟨i,H⟩
  have h₂ := hn i
  cases hp : p i <;> cases hq : q i <;> simp_all

/-- When the common bias has certified radius B, any channel count and
three distinct compatible worlds give two consecutive flips and a total
bias span of at least 4(a-η). Thus a>η+B/2 excludes every triple. -/
theorem cannot_three {I : Type} (eta B a : Int) (y : I → Int)
    (p q r : I → Bool) (u v w : Int)
    (hpu : Fits eta a y p u) (hqv : Fits eta a y q v) (hrw : Fits eta a y r w)
    (hpq : p ≠ q) (hqr : q ≠ r)
    (huv : u ≤ v) (hvw : v ≤ w) (hB0 : -B ≤ u) (hB1 : w ≤ B)
    (ha : eta < a) (h : B < 2*(a-eta)) : False := by
  obtain ⟨i,hp,hq⟩ := distinct_flip p q hpq (noReverse eta a y p q u v hpu hqv ha huv)
  obtain ⟨j,hq',hr⟩ := distinct_flip q r hqr (noReverse eta a y q r v w hqv hrw ha hvw)
  have f := flip_requires_gap eta a y p q u v hpu hqv i hp hq
  have g := flip_requires_gap eta a y q r v w hqv hrw j hq' hr
  omega

theorem six_middle_lower_band_arithmetic (eta B : Int) :
    (7*eta+4*B < 6*(eta+B)) ↔ eta < 2*B := by omega

#print axioms flip_requires_gap
#print axioms noReverse
#print axioms distinct_flip
#print axioms cannot_three
#print axioms six_middle_lower_band_arithmetic

end UniformRank
