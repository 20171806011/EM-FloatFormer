import Std

namespace LateRoute

def parity (x y : Bool) : Bool := xor x y

theorem cancelKnownLeft (a b c : Bool)
    (h : parity a b = parity a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all [parity]

theorem cancelKnownRight (a b c : Bool)
    (h : parity a c = parity b c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all [parity]

theorem recoverRight (a b : Bool) : parity a (parity a b) = b := by
  cases a <;> cases b <;> decide

theorem recoverLeft (a b : Bool) : parity b (parity a b) = a := by
  cases a <;> cases b <;> decide

variable {L R : Type} (edge : L → R → Prop)
variable (C : ((L → Bool) × (R → Bool)) → Prop)

def leftRecoverable (i : L) :=
  ∀ s t, C s → C t → s.2 = t.2 → s.1 i = t.1 i

def rightRecoverable (j : R) :=
  ∀ s t, C s → C t → s.1 = t.1 → s.2 j = t.2 j

theorem coverFromCorrectActions
    (route : L → R → Bool)
    (readX : L → R → (L → Bool) → Bool)
    (readY : L → R → (R → Bool) → Bool)
    (correctX : ∀ i j s, edge i j → C s → route i j = true →
      readX i j s.1 = parity (s.1 i) (s.2 j))
    (correctY : ∀ i j s, edge i j → C s → route i j = false →
      readY i j s.2 = parity (s.1 i) (s.2 j)) :
    ∀ i j, edge i j → leftRecoverable C i ∨ rightRecoverable C j := by
  intro i j e
  cases h : route i j with
  | false =>
    left
    intro s t hs ht hy
    have hs' := correctY i j s e hs h
    have ht' := correctY i j t e ht h
    rw [hy] at hs'
    exact cancelKnownRight _ _ _ (hs'.symm.trans ht')
  | true =>
    right
    intro s t hs ht hx
    have hs' := correctX i j s e hs h
    have ht' := correctX i j t e ht h
    rw [hx] at hs'
    exact cancelKnownLeft _ _ _ (hs'.symm.trans ht')

theorem injectWithRightOmitted (T : R → Prop)
    (h : ∀ j, T j → rightRecoverable C j) :
    ∀ s t, C s → C t → s.1 = t.1 →
      (∀ j, ¬ T j → s.2 j = t.2 j) → s = t := by
  intro s t hs ht hx hy
  apply Prod.ext hx
  funext j
  by_cases hj : T j
  · exact h j hj s t hs ht hx
  · exact hy j hj

theorem injectWithLeftOmitted (S : L → Prop)
    (h : ∀ i, S i → leftRecoverable C i) :
    ∀ s t, C s → C t → s.2 = t.2 →
      (∀ i, ¬ S i → s.1 i = t.1 i) → s = t := by
  intro s t hs ht hy hx
  apply Prod.ext _ hy
  funext i
  by_cases hi : S i
  · exact h i hi s t hs ht hy
  · exact hx i hi

theorem pairwiseSeparation (s t : (L → Bool) × (R → Bool)) (h : s ≠ t) :
    s.1 ≠ t.1 ∨ s.2 ≠ t.2 := by
  by_cases hx : s.1 = t.1
  · right
    intro hy
    exact h (Prod.ext hx hy)
  · exact Or.inl hx

#print axioms pairwiseSeparation
#print axioms coverFromCorrectActions
#print axioms injectWithRightOmitted
#print axioms injectWithLeftOmitted
#print axioms recoverRight
#print axioms recoverLeft

end LateRoute
