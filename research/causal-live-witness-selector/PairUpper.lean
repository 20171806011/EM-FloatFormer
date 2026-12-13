import Stream
namespace Select
open Finset
variable {I U : Type} [DecidableEq I]

variable [Nonempty I]

/-- Immutable field: the bit and two addresses. Only the final switch can flip. -/
abbrev PairStore (I : Type) := (Bool × I × I) × Bool

noncomputable def chooseOne (S : Finset I) : I := by
  classical
  exact if h : S.Nonempty then Classical.choose h else Classical.choice ‹Nonempty I›

omit [DecidableEq I] in
theorem goodChoice (S : Finset I) (g : S.Nonempty) : chooseOne S∈S := by
  classical
  simp only [chooseOne,dite_eq_left g]
  exact Classical.choose_spec g

noncomputable def pairStart (x : World I) : PairStore I :=
  let i := chooseOne x.2
  ((x.1,i,chooseOne (x.2.erase i)),false)

def pairNext (q : PairStore I) (j : I) : PairStore I :=
  (q.1, decide (j=q.1.2.1))

def pairRead (q : PairStore I) : Report I :=
  (q.1.1, if q.2 then q.1.2.2 else q.1.2.1)

noncomputable def pairMachine (I : Type) [DecidableEq I] [Nonempty I] :
    Machine I (PairStore I) := ⟨pairStart,pairNext,pairRead⟩

theorem enough_pair : bounded (pairMachine I) 1 := by
  rw [local_test]
  constructor
  · exact fun x a => ⟨rfl,goodChoice _ a⟩
  · intro x j g
    refine ⟨rfl,?_⟩
    by_cases eq : j=chooseOne x.2
    · subst j
      simpa [pairMachine,pairStart,pairNext,pairRead,dropAt] using
        goodChoice (x.2.erase (chooseOne x.2)) g
    · have a : chooseOne x.2∈x.2.erase j := mem_erase.mpr ⟨Ne.symm eq,
        goodChoice _ (earlier_one g)⟩
      simpa [pairMachine,pairStart,pairNext,pairRead,dropAt,eq] using a

def pairCost (d : I → I → ℕ) (q r : PairStore I) :=
  (if q.1.1=r.1.1 then 0 else 1) + d q.1.2.1 r.1.2.1 + d q.1.2.2 r.1.2.2 +
  (if q.2=r.2 then 0 else 1)

theorem pair_paid (d : I → I → ℕ) (zero : ∀ i, d i i=0) :
    paid (pairMachine I) (pairCost d) 1 := by
  intro q j
  simp [pairMachine,pairNext,pairCost,zero]
  by_cases e : q.2=decide (j=q.1.2.1) <;> simp [e]

#print axioms goodChoice
#print axioms enough_pair
#print axioms pair_paid
end Select
