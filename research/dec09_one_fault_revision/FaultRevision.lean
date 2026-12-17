import Std
namespace OneFaultRevision

theorem disagreementCovered {E L : Type} (first second read : E → Bool)
    (group : E → L) (a b : L)
    (ha : ∀ e, group e ≠ a → first e = read e)
    (hb : ∀ e, group e ≠ b → second e = read e)
    (e : E) (hne : first e ≠ second e) : group e = a ∨ group e = b := by
  classical
  by_cases h1 : group e = a
  · exact Or.inl h1
  by_cases h2 : group e = b
  · exact Or.inr h2
  exact False.elim (hne ((ha e h1).trans (hb e h2).symm))

theorem splitTwoLineages {E L : Type} [DecidableEq L]
    (first second : E → Bool) (group : E → L) (a b : L)
    (support : ∀ e, first e ≠ second e → group e = a ∨ group e = b) :
    let read := fun e => if group e = a then second e else first e
    (∀ e, group e ≠ a → first e = read e) ∧
    (∀ e, group e ≠ b → second e = read e) := by
  dsimp
  constructor
  · intro e h
    simp [h]
  · intro e h
    by_cases h1 : group e = a
    · simp [h1]
    · simp only [h1, if_false]
      by_cases eq : first e = second e
      · exact eq.symm
      · exact False.elim ((support e eq).elim h1 h)

theorem preservedEdgeMeansSameSide (u v u' v' : Bool) :
    xor u v = xor u' v' ↔ xor u u' = xor v v' := by
  cases u <;> cases v <;> cases u' <;> cases v' <;> decide

structure World where
  b : Bool
  v : Bool
  w : Bool
  c : Bool
  p : Bool

def oldRead := [false,false,false,false,true]
def oldTruth (x : World) :=
  [xor x.b x.v, xor x.v x.c, xor x.v x.w, xor x.w x.c, xor x.b x.c]
abbrev oneFault (x : World) : Prop :=
  ((oldTruth x).zip oldRead |>.filter (fun p => p.1 != p.2)).length ≤ 1

def pathVotes : List Bool := [xor false false, xor (xor false false) false,true]
def case0 : World := ⟨false,false,false,false,false⟩
def case1 : World := ⟨true,false,false,false,true⟩

theorem unsafeStrictPathMajority :
    (pathVotes.filter (· == false)).length = 2 ∧
    oneFault case0 ∧ oneFault case1 ∧
    xor case0.p case0.b = false ∧ xor case1.p case1.b = false ∧
    xor case0.p case0.c = false ∧ xor case1.p case1.c = true := by decide

theorem endpointRelationAlreadyCertified (x : World) :
    oneFault x → xor x.w x.c = false := by
  rcases x with ⟨b,v,w,c,p⟩
  cases b <;> cases v <;> cases w <;> cases c <;> cases p <;> decide

theorem differentFreshPairCertifies (x : World) :
    oneFault x → xor x.b x.w = xor x.b x.c := by
  intro h
  have e := endpointRelationAlreadyCertified x h
  rcases x with ⟨b,v,w,c,p⟩
  cases b <;> cases w <;> cases c <;> simp_all

#print axioms disagreementCovered
#print axioms splitTwoLineages
#print axioms preservedEdgeMeansSameSide
#print axioms unsafeStrictPathMajority
#print axioms endpointRelationAlreadyCertified
#print axioms differentFreshPairCertifies

end OneFaultRevision
