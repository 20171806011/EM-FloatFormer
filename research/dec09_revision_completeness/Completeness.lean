import Std
namespace RevisionCompleteness

def changed (t : Nat → Int) (old new : Int) (i : Nat) : Prop :=
  old < t i ∧ t i ≤ new

theorem guardsCertifyComplete {t : Nat → Int} {old new : Int} {l r : Nat}
    (mono : ∀ i j, i ≤ j → t i ≤ t j)
    (left : t l ≤ old) (right : new < t r)
    (mid : ∀ i, l < i → i < r → changed t old new i) (i : Nat) :
    changed t old new i ↔ l < i ∧ i < r := by
  constructor
  · intro h
    have hL : l < i := by
      by_cases good : l < i
      · exact good
      have hl := mono i l (by omega)
      have h1 := h.1
      omega
    have hR : i < r := by
      by_cases good : i < r
      · exact good
      have hr := mono r i (by omega)
      have h2 := h.2
      omega
    exact ⟨hL, hR⟩
  · intro h
    exact mid i h.1 h.2

def gap (p i : Nat) : Int := if i ≤ p then 0 else 2
def hidden (p i : Nat) : Int := if i < p then 0 else if i = p then 1 else 2

theorem hidePreservesSort (p i j : Nat) (h : i ≤ j) :
    hidden p i ≤ hidden p j := by
  unfold hidden
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem hideAtLeftGuard (p i : Nat) (h : i ≠ p) :
    hidden p i = gap p i := by
  unfold hidden gap
  simp only [h, if_false]
  split <;> split <;> omega

theorem hideAtRightGuard (p i : Nat) (h : i ≠ p+1) :
    hidden (p+1) i = gap p i := by
  unfold hidden gap
  simp only [h, if_false]
  split <;> split <;> omega

theorem createsChangeAtHiddenGuard (p : Nat) :
    changed (hidden p) 0 1 p := by simp [changed, hidden]

theorem noChangeAtAnyGap (p i : Nat) :
    ¬changed (gap p) 0 1 i := by
  unfold changed gap
  split <;> omega

-- An arbitrary deterministic checker, after fixing a claimed proof string.
inductive Tree
  | leaf (ok : Bool)
  | node (row : Nat) (isZero isOne isTwo : Tree)

def run (t : Nat → Int) : Tree → Bool
  | .leaf ok => ok
  | .node row isZero isOne isTwo =>
    if t row = 0 then run t isZero else if t row = 1 then run t isOne else run t isTwo

def trace (t : Nat → Int) : Tree → List Nat
  | .leaf _ => []
  | .node row isZero isOne isTwo => row ::
    (if t row = 0 then trace t isZero else if t row = 1 then trace t isOne else trace t isTwo)

theorem unreadMutationInvisible {a b : Nat → Int} (T : Tree)
    (h : ∀ i, i ∈ trace a T → a i = b i) :
    run a T = run b T := by
  induction T with
  | leaf ok => rfl
  | node row isZero isOne isTwo hz ho ht =>
    have hrow : a row = b row := h row (by simp [trace])
    by_cases hz0 : a row = 0
    · have hz1 : b row = 0 := by omega
      simp [run, hz0, hz1]
      apply hz
      intro i hi
      apply h
      simp [trace, hz0, hi]
    · have hz1 : b row ≠ 0 := by omega
      by_cases ho0 : a row = 1
      · have ho1 : b row = 1 := by omega
        simp [run, hz0, hz1, ho0, ho1]
        apply ho
        intro i hi
        apply h
        simp [trace, hz0, ho0, hi]
      · have ho1 : b row ≠ 1 := by omega
        simp [run, hz0, hz1, ho0, ho1]
        apply ht
        intro i hi
        apply h
        simp [trace, hz0, ho0, hi]

theorem ignoreLeftMakesFalseAcceptance (T : Tree) (p : Nat)
    (h : p ∉ trace (gap p) T) (ok : run (gap p) T = true) :
    run (hidden p) T = true := by
  have e : run (gap p) T = run (hidden p) T := by
    apply unreadMutationInvisible
    intro i hi
    have hne : i ≠ p := by
      intro same
      subst i
      exact h hi
    exact (hideAtLeftGuard p i hne).symm
  exact e.symm.trans ok

theorem ignoreRightMakesFalseAcceptance (T : Tree) (p : Nat)
    (h : p+1 ∉ trace (gap p) T) (ok : run (gap p) T = true) :
    run (hidden (p+1)) T = true := by
  have e : run (gap p) T = run (hidden (p+1)) T := by
    apply unreadMutationInvisible
    intro i hi
    have hne : i ≠ p+1 := by
      intro same
      subst i
      exact h hi
    exact (hideAtRightGuard p i hne).symm
  exact e.symm.trans ok

theorem soundEmptyProofReadsBoth (T : Tree) (p : Nat)
    (soundL : run (hidden p) T = false)
    (soundR : run (hidden (p+1)) T = false)
    (ok : run (gap p) T = true) :
    p ∈ trace (gap p) T ∧ p+1 ∈ trace (gap p) T := by
  constructor
  · by_cases h : p ∈ trace (gap p) T
    · exact h
    · have e := ignoreLeftMakesFalseAcceptance T p h ok
      simp [soundL] at e
  · by_cases h : p+1 ∈ trace (gap p) T
    · exact h
    · have e := ignoreRightMakesFalseAcceptance T p h ok
      simp [soundR] at e

#print axioms guardsCertifyComplete
#print axioms hidePreservesSort
#print axioms hideAtLeftGuard
#print axioms hideAtRightGuard
#print axioms createsChangeAtHiddenGuard
#print axioms noChangeAtAnyGap
#print axioms unreadMutationInvisible
#print axioms ignoreLeftMakesFalseAcceptance
#print axioms ignoreRightMakesFalseAcceptance
#print axioms soundEmptyProofReadsBoth

end RevisionCompleteness
