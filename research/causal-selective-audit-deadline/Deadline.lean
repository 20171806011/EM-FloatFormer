import Adversary
import Dispatch
namespace Patch
open Finset
variable {I J : Type} [Fintype I]
variable {e T : ℕ} {A : I → Finset J} {f : Target I J}

def implement (D : Plan e T A) (f : Target I J) : Policy I J where
  reads _ := used D
  bits u t j b := decide (D.write j<t ∧ f (vote e u) j=b)

theorem flips (D : Plan e T A) (f : Target I J) (u : Tape I) (t : ℕ)
    (j : J) (b : Bool)
    (changeBit : (implement D f).bits u t j b ≠ (implement D f).bits u (t+1) j b) :
    D.write j=t ∧ b=f (vote e u) j := by
  by_cases m : f (vote e u) j=b
  · refine ⟨?_,m.symm⟩
    by_contra no
    have eq : (D.write j<t) ↔ D.write j<t+1 := by omega
    simp [implement,m,eq] at changeBit
  · simp [implement,m] at changeBit

theorem physical_one (D : Plan e T A) (f : Target I J) (u : Tape I) (t : ℕ)
    (j k : J) (b c : Bool)
    (x : (implement D f).bits u t j b ≠ (implement D f).bits u (t+1) j b)
    (y : (implement D f).bits u t k c ≠ (implement D f).bits u (t+1) k c) :
    j=k ∧ b=c := by
  obtain ⟨a,m⟩ := flips D f u t j b x
  obtain ⟨d,n⟩ := flips D f u t k c y
  have h := D.unique (a.trans d.symm)
  subst k
  exact ⟨rfl,m.trans n.symm⟩

variable [DecidableEq I]
theorem sufficient (deps : Support A f) (D : Plan e T A) :
    Works e T f (implement D f) := by
  constructor
  · exact fun _ t => polls D t
  · intro _ t s le i
    simp only [implement,used]
    apply card_le_card
    intro r m
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp m).2 le⟩
  · intro u v t eq
    funext j b
    by_cases yes : D.write j<t
    · have agree : f (vote e u) j = f (vote e v) j := by
        apply deps.determined
        intro i hit
        have count : (implement D f).reads u t i=need e := done D i j hit t yes
        have same : (range (need e)).filter (fun r => u i r=true)=
            (range (need e)).filter (fun r => v i r=true) := by
          apply filter_congr
          intro r m
          rw [eq i r (by rw [count];exact mem_range.mp m)]
        simp only [vote,same]
      simp [implement,agree]
    · simp [implement,yes]
  · intro u j b
    simp [implement]
  · intro u t j k h g
    obtain ⟨b,x⟩ := Function.ne_iff.mp h
    obtain ⟨c,y⟩ := Function.ne_iff.mp g
    exact (physical_one D f u t j k b c x y).1
  · intro z u legal t _ j
    simp [implement,majority legal]
  · intro z u legal j
    simp [implement,majority legal,D.last j]

variable [DecidableEq J] [Fintype J]
theorem exact_deadline (deps : Support A f) :
    (∃ P, Works e T f P) ↔ Achievable A e T := by
  constructor
  · rintro ⟨P,ok⟩
    exact necessary deps ok
  · intro h
    obtain ⟨D⟩ := build deps.sourced h
    exact ⟨_,sufficient deps D⟩

theorem fixed_iff (deps : Support A f) :
    Nonempty (Plan e T A) ↔ Achievable A e T := by
  constructor
  · rintro ⟨D⟩
    exact necessary deps (sufficient deps D)
  · exact build deps.sourced

#print axioms flips
#print axioms physical_one
#print axioms sufficient
#print axioms exact_deadline
#print axioms fixed_iff
end Patch
